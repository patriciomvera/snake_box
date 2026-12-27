import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227925) (lf 8560009910810986151962) (lf 90117)) (node (lf 10625612834976808796176) (lf 109960223506504) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575583) (lf 1117004865827848268) (lf 12953575583) (lf 12953575583)) (node (lf 120410684874907) (lf 1044923081459761160) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1400971) (lf 3227973) (lf 828753601907441700) (lf 1400971)) (node (lf 15503515811) (lf 15435874311) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 126452293779558) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683))) (node (node (lf 10134659219) (lf 3375481) (lf 7674728336952530599984) (lf 10134659219)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 1103496268653133856) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 855760899712466956) (lf 15638241481) (lf 15638241481))) (node (node (lf 10404368998033136959498) (lf 864790088797028363) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642742935) (lf 1035927978309894198) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602707) (lf 1103509466953613406) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 1044916484390305812) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1138823) (lf 3473693) (lf 999883785980395546) (lf 1138823)) (node (lf 2617548835) (lf 963886874261880843) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 14228111444) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 1044926379994693640) (lf 1826911) (lf 1826911))) (node (node (lf 385041) (lf 3342673) (lf 1071946878650204196) (lf 385041)) (node (lf 15637881009) (lf 8412490002516081475612) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 16443179016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801187861) (lf 85770966892555) (lf 1071964475802632260) (lf 46732801187861)) (node (lf 12953460911) (lf 8264961099116549947444) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 1103486373450989606) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 7231799298206673846292) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1279039888305635340) (lf 12080701492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1515703) (lf 8412724209487914467392) (lf 1515703) (lf 1515703)) (node (lf 14295802005) (lf 1044912086343319560) (lf 14295802005) (lf 14295802005)) (node (lf 9445854497302812360888) (lf 828750302432985110) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7674593220167616217120) (lf 1409392645)) (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 1117010363788755030) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195735) (lf 12348604424) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1302663) (lf 3539291) (lf 8191210143922015158310) (lf 1302663)) (node (lf 26941055131685) (lf 981870487788011548) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532530700077023240) (lf 1103503963892465676) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 56631493189671) (lf 720652910891106316) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516339626117) (lf 918820090991050763) (lf 999903577189695550) (lf 99516339626117)) (node (lf 12282388643) (lf 8265105214304626065460) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 1103489672657010736) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059))) (node (node (lf 8117414157133615939724) (lf 12214255627) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819259547) (lf 8265105225299742343240) (lf 12819259547) (lf 12819259547)) (node (lf 14967038103) (lf 693636807732150280) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 8781397859094644441110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3408183) (lf 1044936279357980704) (lf 319495)) (node (lf 15369281669) (lf 1026943867054456843) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 9150612004428334268512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556703776) (lf 999906875724562440) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 5436088337) (lf 3309929) (lf 8560081977201117233194) (lf 5436088337)) (node (lf 846773498580123812) (lf 98967589650476) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410282221763) (lf 1103478675795738646) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108016365787996326) (lf 765688907164893196) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14429905047) (lf 1116978478555529244) (lf 8560289163674697580624) (lf 14429905047)) (node (lf 9002857884217955877012) (lf 12080627764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322190992) (lf 1103509464806129726) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 7453277320681902964756) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 105562176995392) (lf 12819112095) (lf 12819112095)) (node (lf 12685058205) (lf 8412670172889455689804) (lf 12685058205) (lf 12685058205)) (node (lf 1843401) (lf 882790193923571720) (lf 1843401) (lf 1843401)) (node (lf 3227913) (lf 8191237156723686408214) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 747682205236772890) (lf 155659)) (node (lf 10805829789) (lf 981896874993221643) (lf 10805829789) (lf 10805829789)) (node (lf 864796144030826654) (lf 117661971955796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 990912328639266970) (lf 855774093314916360) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 828759099465662500) (lf 81000833945388945089052676)) (node (lf 100617059360931) (lf 126452897923174) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670170696942895236) (lf 16643981418) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459523) (lf 6493920523659648335884) (lf 7181459523) (lf 7181459523))) (node (node (lf 10403111059) (lf 3473785) (lf 7674755358550294872112) (lf 10403111059)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1103478676735262756) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181459531) (lf 936825693676290060) (lf 7181459531) (lf 7181459531))) (node (node (lf 14698127515) (lf 918833285130780683) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651925158) (lf 8265042170506912530496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 675616911396012040) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8191291198819703324692) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3211553) (lf 6272631663363885400096) (lf 1204363)) (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 9150566962934502342742) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701911) (lf 93463186325512) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 385055) (lf 3424597) (lf 828759099599880230) (lf 385055)) (node (lf 127555698213028) (lf 6715425576528734748700) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120453701) (lf 134703730999304) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 7453160222693544607756) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10537312403) (lf 109960223064075) (lf 127555697705030) (lf 10537312403)) (node (lf 12953460881) (lf 7896071253637961613364) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 1103496269055787046) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 8781325800401094754324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88521223397517) (lf 98965107228724) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 9150611986836148224064) (lf 12953526453) (lf 12953526453)) (node (lf 52232641470535) (lf 738671705165299720) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 7674566193072293806102) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 765699902281170976) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 14362001419) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 8486529214475047567450) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 127555697704968) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1695903) (lf 3408225) (lf 909818389160575014) (lf 1695903)) (node (lf 3020251173) (lf 8486529180390187106332) (lf 3020251173) (lf 3020251173)) (node (lf 15638012101) (lf 1103473178103300116) (lf 15638012101) (lf 15638012101)) (node (lf 108203214755541699262988326) (lf 6125057699778824273932) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7822230220957683957892) (lf 963856087935844363) (lf 999906875724578884) (lf 7822230220957683957892)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 101553310987325458780586000) (lf 1103503966308384816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 6494001592850987663380) (lf 2007267) (lf 2007267))) (node (node (lf 2214846491) (lf 900825483422728203) (lf 2214846491) (lf 2214846491)) (node (lf 104466222563482) (lf 119860189937736) (lf 104466222563482) (lf 104466222563482)) (node (lf 14430150857) (lf 792716001010696200) (lf 14430150857) (lf 14430150857)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188959098322862084) (lf 3244351) (lf 8560145022098342395936) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 15033491552) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571876035) (lf 15033253984) (lf 125907571876035) (lf 125907571876035)) (node (lf 17248821471) (lf 122052099489800) (lf 17248821471) (lf 17248821471))) (node (node (lf 14026940557) (lf 3457387) (lf 909820588183830570) (lf 14026940557)) (node (lf 846773498580074636) (lf 864785693569187884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981897982156300426) (lf 1103509462121775126) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 57731273498697) (lf 7231916387398939181068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805764245) (lf 918828891312324652) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1103512763743715396) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 936849887495585812) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 963880280480464968) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211743) (lf 963882477557563468) (lf 35738356211743) (lf 35738356211743)) (node (lf 1794139) (lf 1044919782924828680) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 936831191234428950) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 882806692369694746) (lf 548883)) (node (lf 12953329821) (lf 1026932871938015243) (lf 12953329821) (lf 12953329821)) (node (lf 175926223028256) (lf 1026937270387376212) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853197) (lf 792724797103849480) (lf 14832853197) (lf 14832853197))) (node (node (lf 95118293049477) (lf 3162443) (lf 936849888569327652) (lf 95118293049477)) (node (lf 12416508069) (lf 1138794) (lf 12416508069) (lf 12416508069)) (node (lf 56629748359235) (lf 134700106678280) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 666609715362562060) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161240211) (lf 3219847) (lf 936853188446388286) (lf 14161240211)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 134701180829732) (lf 121510062301325) (lf 121510062301325)) (node (lf 876645) (lf 8781559983183671934988) (lf 876645) (lf 876645))) (node (node (lf 14698111123) (lf 963869282075574283) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 918839884214009920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186922681647172) (lf 765688905285599240) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924200) (lf 5903651740395191353366) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1597587) (lf 3195173) (lf 738678304516898848) (lf 1597587)) (node (lf 11476967587) (lf 116556688949255) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 1026938369899003990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825364451415) (lf 855780690384781320) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1187979) (lf 3359063) (lf 882806693175001126) (lf 1187979)) (node (lf 10994466657705893576714) (lf 864776897476165660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 134706147213320) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003056068993060733092) (lf 6272586616372495335436) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 117108525670547) (lf 123154362793995) (lf 999913478834339920) (lf 117108525670547)) (node (lf 3557187619) (lf 105565196386356) (lf 3557187619) (lf 3557187619)) (node (lf 7449862223) (lf 1103478677137915946) (lf 7449862223) (lf 7449862223)) (node (lf 16040902862) (lf 8191048004439824875540) (lf 16040902862) (lf 16040902862))) (node (node (lf 103914386186381) (lf 954863185621057590) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581241) (lf 12885770304) (lf 1581241) (lf 1581241)) (node (lf 65426780905495) (lf 855765297221763080) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438225983) (lf 738672806958759958) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 792721500045443104) (lf 13221601413)) (node (lf 99517413499043) (lf 1008926172358901850) (lf 99517413499043) (lf 99517413499043)) (node (lf 1017928978064244931) (lf 126458467762266) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1008928926440472734) (lf 909831583300042760) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1140957193) (lf 3539297) (lf 1071947978161831974) (lf 1140957193)) (node (lf 97318390292645) (lf 126454307012636) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 1103489670777962516) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777063) (lf 828753600296828940) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10256632915856606773254) (lf 1026906486007955484) (lf 8560226106682844512324) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1008905281033994292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912858317001) (lf 134703329247300) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 7674593213570546450452) (lf 2023635) (lf 2023635))) (node (node (lf 2080595991) (lf 981890277923356683) (lf 2080595991) (lf 2080595991)) (node (lf 1581245) (lf 8486529204579442917448) (lf 1581245) (lf 1581245)) (node (lf 1761481) (lf 909809593067159560) (lf 1761481) (lf 1761481)) (node (lf 3326211) (lf 936849887629803542) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188989885118226438) (lf 3375425) (lf 8560172043696106668064) (lf 1188989885118226438)) (node (lf 56628540137507) (lf 123154363039840) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747322053) (lf 1117015861346893920) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 1044946171204288520) (lf 15101305041) (lf 15101305041))) (node (node (lf 936845490254913676) (lf 3285391) (lf 882806693846089776) (lf 936845490254913676)) (node (lf 4228259887) (lf 900814490588217388) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 134700509741082) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361843598311496) (lf 8560081960708442816524) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 12416458901) (lf 94565113888775) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 963870384271835190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107619411) (lf 134705744511046) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 8781505944386189901844) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 1008916274136809483) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 8412724216084984234060) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224275482) (lf 792721498568917000) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 7674755344256643710998) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 882790194058133530) (lf 1138821)) (node (lf 123708011454621) (lf 13690830859) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421873) (lf 1035944470984310868) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101304989) (lf 91264163037192) (lf 15101304989) (lf 15101304989))) (node (node (lf 6346382602072256233604) (lf 3342667) (lf 7674728330355460833316) (lf 6346382602072256233604)) (node (lf 15637880999) (lf 16643981323) (lf 15637880999) (lf 15637880999)) (node (lf 56630687883331) (lf 134701180551176) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047258211) (lf 8559955859918876213260) (lf 7047258211) (lf 7047258211))) (node (node (lf 46731190509587) (lf 3408255) (lf 909834889216999492) (lf 46731190509587)) (node (lf 1369121227842879504) (lf 136350985551916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990904631520952460) (lf 1103509463061299236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 827437) (lf 5903633724897170210836) (lf 827437) (lf 827437))) (node (node (lf 18143888236557) (lf 1026919677798285319) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614297269) (lf 116561118134336) (lf 136901614297269) (lf 136901614297269)) (node (lf 186922681532436) (lf 76970511663112) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018089) (lf 8191048005539336503318) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 872488965) (lf 3211559) (lf 6494001599448057430048) (lf 872488965)) (node (lf 12013854883) (lf 981902372551442443) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1035945570495938646) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 936845484885409800) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1695889) (lf 3359067) (lf 999900283486847014) (lf 1695889)) (node (lf 11611234467) (lf 918820093004709916) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 1103473177566429196) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273482279) (lf 6125039685380314759180) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14295474325) (lf 819740903148535836) (lf 882809985267433534) (lf 14295474325)) (node (lf 1482931) (lf 918833287144243252) (lf 1482931) (lf 1482931)) (node (lf 14966972619) (lf 1103503965905731626) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 7674566191972782178324) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 103914386137229) (lf 1008906381149601846) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819341483) (lf 9150503904843137646664) (lf 12819341483) (lf 12819341483)) (node (lf 12618104422856248573974) (lf 936830091722391560) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018081) (lf 7231871356900223533078) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 882795696851353733) (lf 3424565) (lf 882806692772347936) (lf 882795696851353733)) (node (lf 11611185285) (lf 14630469643) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 1117012562812010586) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818512) (lf 1071961172301299720) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 2214731785) (lf 3539301) (lf 8781587019075087368230) (lf 2214731785)) (node (lf 103915460059277) (lf 10470015004) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385855918090) (lf 1103512760522489876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108016365787996386) (lf 7674593209172499939340) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 12282159251) (lf 85770967531548) (lf 1044949469739221062) (lf 12282159251)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 134705074077790) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 7674611227969055965204) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 105562176831552) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 13422641224) (lf 12953559221) (lf 12953559221)) (node (lf 16711852233) (lf 1071939182068416520) (lf 16711852233) (lf 16711852233)) (node (lf 3547567) (lf 855766397270605846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 3522881) (lf 1044923081460072480) (lf 352267)) (node (lf 10847144912192639614982) (lf 15301640203) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 125352782151780) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101206689) (lf 1044957166320730120) (lf 15101206689) (lf 15101206689))) (node (node (lf 3422724115) (lf 3473779) (lf 1044936280431722544) (lf 3422724115)) (node (lf 7449468971) (lf 112161729380396) (lf 7449468971) (lf 7449468971)) (node (lf 5167996941) (lf 1103478676466827296) (lf 5167996941) (lf 5167996941)) (node (lf 16712016103) (lf 936849886958714892) (lf 16712016103) (lf 16712016103))) (node (node (lf 101165808402580) (lf 11543863340) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505339063) (lf 1026920777712959542) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150867) (lf 1103512764146368586) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 8560172037099036901396) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342732817) (lf 13422878792) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251527134608588390430) (lf 9150611993433217990732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610379350171) (lf 87965628104712) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 8560289131788860375062) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8781370839695903424538) (lf 155653)) (node (lf 10625756950164884652048) (lf 109959619084299) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372703) (lf 112158642618444) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867210) (lf 1071944679626637320) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1663115) (lf 3162439) (lf 747687702794911780) (lf 1663115)) (node (lf 12282355879) (lf 15436144742) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 136354877866086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483))) (node (node (lf 10403094675) (lf 3408249) (lf 8191237171017337569328) (lf 10403094675)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301387) (lf 1103503965234642976) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712016073) (lf 7453340366678639755276) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671595675) (lf 864790093830291508) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322647) (lf 12214681654) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 1103512765488545886) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 7674755343157132083220) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204359) (lf 3490077) (lf 1044919782925189146) (lf 1204359)) (node (lf 2885984291) (lf 981901273039798283) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 8412697199984778100822) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034775) (lf 1071947978161569800) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647185) (lf 3277139) (lf 8560226089090658467876) (lf 647185)) (node (lf 101166882275492) (lf 8486276978811053899804) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768226848774) (lf 134702925594632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778560549) (lf 828744804203675660) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801122309) (lf 98965106622475) (lf 111063023042630) (lf 46732801122309)) (node (lf 12953460909) (lf 100067638165556) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 1103489671985922086) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 675621312663830548) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1279038238836817932) (lf 12080021515) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622839) (lf 8486511185782886891584) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 675621309442588680) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105589) (lf 7010483406417541988374) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 8191102054232423186464) (lf 2483134469)) (node (lf 55528894275619) (lf 117656804737110) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644359235) (lf 8412724223781565628506) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195727) (lf 111063023042568) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433735) (lf 3318163) (lf 882796791127900198) (lf 1433735)) (node (lf 26941055131661) (lf 119857237147676) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532530700077006856) (lf 1103509461450686476) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61029808136231) (lf 7674566187574735667212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108525670533) (lf 954848891969896476) (lf 8560226103384309628990) (lf 117108525670533)) (node (lf 12282388627) (lf 117659824472116) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 134701986136112) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 738671707447132180) (lf 679987) (lf 679987))) (node (node (lf 8117414155484147122316) (lf 1116992772206690358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819194011) (lf 117661166649416) (lf 12819194011) (lf 12819194011)) (node (lf 16577650839) (lf 720658405899026440) (lf 16577650839) (lf 16577650839)) (node (lf 3187075) (lf 7674611229068567592982) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 3424567) (lf 1071957877122252832) (lf 581639)) (node (lf 99517413499013) (lf 1035951068658057312) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 1026943868799320160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321437) (lf 1044942872669356040) (lf 15101321437) (lf 15101321437))) (node (node (lf 5436219409) (lf 3342697) (lf 101166478835754) (lf 5436219409)) (node (lf 792728653582860428) (lf 8264961094718503436332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416439491) (lf 134702523662358) (lf 120410416439491) (lf 120410416439491)) (node (lf 1108016365720846502) (lf 7453250294686092181516) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 118209782145171) (lf 85770967695388) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 8265006136212335362102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229322158224) (lf 134703328313412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007221) (lf 7674638249566820237332) (lf 2007221) (lf 2007221))) (node (node (lf 14966595743) (lf 105561572507659) (lf 14966595743) (lf 14966595743)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 2040033) (lf 84667093172232) (lf 2040033) (lf 2040033)) (node (lf 3260681) (lf 8560172038198548529174) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3227927) (lf 7674593216869081333786) (lf 286731)) (node (lf 12953329823) (lf 1008918473160097803) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 936838887815544840) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 7674638258362913259556) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 868359) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 1032298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459491) (lf 828743704692031500) (lf 7181459491) (lf 7181459491))) (node (node (lf 12013723795) (lf 3506553) (lf 8191291214212866113584) (lf 12013723795)) (node (lf 12819226795) (lf 1008900881645305900) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 134702523777060) (lf 121509793849485) (lf 121509793849485)) (node (lf 7181459499) (lf 999876089399001100) (lf 7181459499) (lf 7181459499))) (node (node (lf 10671579283) (lf 954862086109429812) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8043744303020015894674) (lf 693631310173929480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 8560226080294565445652) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1335435) (lf 3244321) (lf 6493992592248802672672) (lf 1335435)) (node (lf 3422871587) (lf 14228185172) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695665) (lf 8412724221582542372950) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690001951) (lf 909820588183601160) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 647199) (lf 3473749) (lf 792724798580326438) (lf 647199)) (node (lf 127555698294950) (lf 8486313007608072929308) (lf 127555698294950) (lf 127555698294950)) (node (lf 57729259987013) (lf 134704133701640) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 7674521151578461880332) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 112159246352395) (lf 130854232637510) (lf 12147925139)) (node (lf 864788446912544912) (lf 8043645206227906461748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 1103503965637296166) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 828747003763834900) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86322065875085) (lf 98964502642699) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515701) (lf 1026926276613275712) (lf 1515701) (lf 1515701)) (node (lf 47834326425623) (lf 747678904554258440) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 8191075027137100775446) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 8560054950105794822176) (lf 4630814725)) (node (lf 11611185315) (lf 1117010364392734806) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 1026940568922259546) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 130854232637448) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3440993) (lf 936839987327451174) (lf 1695919)) (node (lf 26941055082509) (lf 1026906484061798428) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 1103478675661520916) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777123) (lf 828752500785184780) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1237015) (lf 981870486713761803) (lf 1044942872669372484) (lf 1237015)) (node (lf 29140480991253) (lf 981883683269722164) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396576851988690042896) (lf 1103509463866605616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 828753600833699860) (lf 2007251) (lf 2007251))) (node (node (lf 2214846487) (lf 954868683179196480) (lf 2214846487) (lf 2214846487)) (node (lf 104466222497946) (lf 981894678385999944) (lf 104466222497946) (lf 104466222497946)) (node (lf 16711868629) (lf 101165136265224) (lf 16711868629) (lf 16711868629)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3277119) (lf 882793492593016864) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 15033171979) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 1117015860944126048) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 127550328717320) (lf 15101321377) (lf 15101321377))) (node (node (lf 11879587985) (lf 3178861) (lf 936842186350706730) (lf 11879587985)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 981896882577490058) (lf 1103473178505953306) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66527500755017) (lf 792710504929165324) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1237141) (lf 954857688062918700) (lf 1237141) (lf 1237141)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 134703730999366) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 855765297758978068) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 981894678989979720) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 117661435084876) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909905995) (lf 738678302235164680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 999881586957139990) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 101165405093914) (lf 548899)) (node (lf 15100813469) (lf 1026932874555457612) (lf 15100813469) (lf 15100813469)) (node (lf 1441187619047604256) (lf 125358553464916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853149) (lf 101166210138120) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479093893) (lf 3195211) (lf 1044936279626416164) (lf 112710479093893)) (node (lf 15637733541) (lf 136348502524010) (lf 15637733541) (lf 15637733541)) (node (lf 47834058006599) (lf 134700240912392) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 999903583229689918) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 126455380754476) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 1103492970386636836) (lf 121509793800333) (lf 121509793800333)) (node (lf 876621) (lf 8191291194421656813580) (lf 876621) (lf 876621))) (node (node (lf 8043492070650799079562) (lf 981883680853491723) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 112163071557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 186922681647124) (lf 792710503452475400) (lf 186922681647124) (lf 186922681647124)) (node (lf 141303956300009) (lf 828747003898052630) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1597603) (lf 3227941) (lf 7674584212968361459744) (lf 1597603)) (node (lf 12013838499) (lf 116557293273172) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 125358687682646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 52232909938719) (lf 882802288551657480) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1187975) (lf 3408215) (lf 101166210400294) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1103463281961631756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099004218327990436) (lf 828747003226963980) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117110136283283) (lf 126452897726475) (lf 1044949475108126800) (lf 117110136283283)) (node (lf 3557187603) (lf 109963242962996) (lf 3557187603) (lf 3557187603)) (node (lf 14027448523) (lf 134702523826218) (lf 14027448523) (lf 14027448523)) (node (lf 16040902830) (lf 8559982885914686996500) (lf 16040902830) (lf 16040902830))) (node (node (lf 88521223348365) (lf 963870384875814966) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672326) (lf 882786895388639240) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563640414) (lf 7674584207470803320854) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11074183301) (lf 3326257) (lf 7674638256163890004000) (lf 11074183301)) (node (lf 125905692565667) (lf 1008926169741606923) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 14630600794) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 936853181466918920) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731789) (lf 3391845) (lf 7674755353052736733222) (lf 2214731789)) (node (lf 103915728511147) (lf 1035913684658733084) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829174300739) (lf 134700107087892) (lf 58829174300739) (lf 58829174300739)) (node (lf 135805324288167) (lf 7231871351402665394188) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10256777031044682629126) (lf 1026906483658555403) (lf 8560289157077627813956) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 1026919678201331764) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 16443179078) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 8191102047635353419796) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 1008911878707740736) (lf 4228112411) (lf 4228112411)) (node (lf 1548469) (lf 125357748158536) (lf 1548469) (lf 1548469)) (node (lf 2040023) (lf 936831191234035720) (lf 2040023) (lf 2040023)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3408193) (lf 909815090625691680) (lf 1138699)) (node (lf 56628540203047) (lf 123153758814219) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 126459138850916) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304993) (lf 999913472794427400) (lf 15101304993) (lf 15101304993))) (node (node (lf 1204243) (lf 3482023) (lf 101166881488944) (lf 1204243)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 5436448843) (lf 1103503964831989786) (lf 5436448843) (lf 5436448843)) (node (lf 136904835916005) (lf 882806691430170636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1319061) (lf 94567328989228) (lf 1319061) (lf 1319061)) (node (lf 105015777091763) (lf 119858981978166) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151171) (lf 134706147213382) (lf 5839151171) (lf 5839151171)) (node (lf 8523800631) (lf 882786895523250196) (lf 8523800631) (lf 8523800631))) (node (node (lf 35736342749213) (lf 1026930675263766600) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823216672799) (lf 1008918473831350348) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558297154224209946) (lf 101165807435784) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8191291199919214952470) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 7674728324857902694426) (lf 1204357)) (node (lf 15101075617) (lf 13691347020) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 14227947604) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 909818389160312840) (lf 14832804045) (lf 14832804045))) (node (node (lf 7526974222789667537028) (lf 3178833) (lf 936838887815823396) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 1106046) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 134701314785288) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778806309) (lf 8781316788803793485836) (lf 6778806309) (lf 6778806309))) (node (node (lf 46732801122323) (lf 3441023) (lf 936856486981271620) (lf 46732801122323)) (node (lf 1369129474381430800) (lf 11543756844) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 990906280989720716) (lf 1103512761596231716) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 630829) (lf 6051207677487115059220) (lf 630829) (lf 630829))) (node (node (lf 15944730714125) (lf 1026919677798285323) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 8265105220901695832128) (lf 12953526455) (lf 12953526455)) (node (lf 14295916741) (lf 909804095508938760) (lf 14295916741) (lf 14295916741)) (node (lf 141303956185273) (lf 8781343815899115896854) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 828753601639006240) (lf 1409359877)) (node (lf 12013887651) (lf 1008923973335646294) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 14362165334) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 1044931877552914440) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1302667) (lf 3391835) (lf 1044936279760633894) (lf 1302667)) (node (lf 11745452195) (lf 112160655638556) (lf 11745452195) (lf 11745452195)) (node (lf 57729796874249) (lf 134702523580428) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616135) (lf 6493974566855176880140) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12147925125) (lf 900805696441352220) (lf 7674728344649111994430) (lf 12147925125)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 1103509463463952426) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 8191075026037589147668) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6936696433977169445004) (lf 1008906378532012043) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819341467) (lf 116561655005256) (lf 12819341467) (lf 12819341467)) (node (lf 14967038163) (lf 999880487445102600) (lf 14967038163) (lf 14967038163)) (node (lf 17249018049) (lf 747680006213517334) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3506485) (lf 101165807747104) (lf 1105927)) (node (lf 15369347237) (lf 1117012563415990362) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 8486529217773582450784) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556818464) (lf 107756837699592) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 3288473609) (lf 3457383) (lf 8560289140584953397286) (lf 3288473609)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1103469879702585366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394278) (lf 8191102043237306908684) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429642899) (lf 10469212167) (lf 1044957166320730182) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 1035926878798266420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322191048) (lf 134705745166440) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1108019663920054450) (lf 8191120062033862934548) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375858207) (lf 12886007872) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 136352864600136) (lf 12953559213) (lf 12953559213)) (node (lf 1745097) (lf 720660604922314760) (lf 1745097) (lf 1745097)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614411) (lf 3547567) (lf 1071944679626948640) (lf 614411)) (node (lf 10847144912193109417990) (lf 15301959780) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 136354743648356) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821409) (lf 1071978764487606280) (lf 17248821409) (lf 17248821409))) (node (node (lf 1812127763) (lf 3506547) (lf 1071957878195994672) (lf 1812127763)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 5436448837) (lf 134702523744288) (lf 5436448837) (lf 5436448837)) (node (lf 15638257865) (lf 999900281742016524) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269787) (lf 1116987274648551468) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 1103503968455868496) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 909808493555925012) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528777233) (lf 13422362635) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732696719070564040734) (lf 1026932873683042380) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 121510733373595) (lf 909815090625380360) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 738675005982015514) (lf 286725)) (node (lf 87046201075363972919820304) (lf 954875280248963148) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819292335) (lf 136353133035596) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867162) (lf 792723697592205320) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1155085) (lf 3211591) (lf 828755800930730020) (lf 1155085)) (node (lf 15503581351) (lf 15435874315) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 15436071014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323))) (node (node (lf 12013707411) (lf 3424633) (lf 936845484885590064) (lf 12013707411)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 1103509462792863776) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 882782497476739084) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10537361555) (lf 900818890580885556) (lf 10537361555) (lf 10537361555)) (node (lf 135801968320663) (lf 136351656640566) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 1103512766159634536) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 8191264177221939052564) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3522845) (lf 8560226083593100328986) (lf 1335431)) (node (lf 3422855203) (lf 1026937272333533268) (lf 3422855203) (lf 3422855203)) (node (lf 106115557171377) (lf 981902373625217110) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701915) (lf 101166478606344) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 385035) (lf 3375445) (lf 8781587017975575740452) (lf 385035)) (node (lf 1044936280432230564) (lf 774704904928591900) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821735768159698950) (lf 134703328296968) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134550210374361710628) (lf 7231799293808627335180) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10182836931262867980292) (lf 100064618266635) (lf 114361557975110) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 7379562419573154644020) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 134701315047462) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324303) (lf 7674521155976508391444) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1279039888305586188) (lf 12080734260) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622839) (lf 123158187999296) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 693635708220506120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105565) (lf 7231844335302459260950) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 8560036935707285307424) (lf 4630618117)) (node (lf 55528894341157) (lf 117657073172566) (lf 55528894341157) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 123159932829786) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245099727) (lf 114361557975048) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695879) (lf 3342687) (lf 7674728331454972461094) (lf 1695879)) (node (lf 3288703019) (lf 123155772080156) (lf 3288703019) (lf 3288703019)) (node (lf 14027399365) (lf 1103512759985618956) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 8191075021639542636556) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136348821) (lf 954848888546885643) (lf 8781587032269226901566) (lf 117110136348821)) (node (lf 1466531) (lf 963869284760207412) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 1103492971191943216) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 7674584206371291693076) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8117414157133615890572) (lf 100064618856502) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12013887643) (lf 963880279876485192) (lf 12013887643) (lf 12013887643)) (node (lf 1108007568553951382) (lf 738672804676943880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 7231916392896497319958) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3522871) (lf 855771894828744736) (lf 1237127)) (node (lf 125906229502117) (lf 123154362876000) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 126458870415456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212113) (lf 111055641034760) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10805715085) (lf 3391851) (lf 936849888971980842) (lf 10805715085)) (node (lf 846773498580123788) (lf 100067101294636) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043708269824413548682) (lf 1103489670912180246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 8560054939110678544396) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 85770362912779) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 1103496271069052996) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 882806691967041556) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 918844284206678088) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 2040009) (lf 909811792090447880) (lf 2040009) (lf 2040009)) (node (lf 3293449) (lf 8781532967083465801750) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 765696603746287642) (lf 548875)) (node (lf 123708011454623) (lf 1026932871938015239) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356162593) (lf 1008922871877861460) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1071946878649925640) (lf 15101305051) (lf 15101305051))) (node (node (lf 112710479126669) (lf 3342663) (lf 8560081973902582349860) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 1106026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167501956) (lf 16644030584) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3539321) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1103486373316771876) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 1044912086343794700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 120407194820755) (lf 954862082686615563) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076626847213796245654) (lf 900825487046672448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 720652908340805640) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 8781587009179482718228) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597579) (lf 3277089) (lf 7010501426313609642016) (lf 1597579)) (node (lf 6644097059) (lf 14227767307) (lf 6644097059) (lf 6644097059)) (node (lf 141300197630113) (lf 123159664394326) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825498701903) (lf 936842186350477320) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 647215) (lf 3490133) (lf 7674638259462424887334) (lf 647215)) (node (lf 127555698294948) (lf 98966515908636) (lf 127555698294948) (lf 127555698294948)) (node (lf 40136939708425) (lf 134705073340424) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099005867797004484) (lf 8191029985643268849676) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14295408787) (lf 116557292929035) (lf 936859785516154954) (lf 14295408787)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 1103509463195516966) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 693635711173345300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 103914386186389) (lf 864791193073483830) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 126456722931776) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 792714901499052040) (lf 65427317907527) (lf 65427317907527)) (node (lf 1810621) (lf 8560009908611962896406) (lf 1810621) (lf 1810621)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 828759099197227040) (lf 10000375941)) (node (lf 12148056227) (lf 117656804900950) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 125358956118106) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973726) (lf 882809985133166600) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 7600842271574581133446) (lf 3490145) (lf 999890383050162214) (lf 7600842271574581133446)) (node (lf 3288703013) (lf 125354795368476) (lf 3288703013) (lf 3288703013)) (node (lf 127557309112516) (lf 134702523645972) (lf 127557309112516) (lf 127557309112516)) (node (lf 128108608643239) (lf 7674584201973245181964) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 47832446984211) (lf 1008892087498440732) (lf 7674755369545411149892) (lf 47832446984211)) (node (lf 169328347856932) (lf 1008905279691817012) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396644407632502292496) (lf 1103512762401538096) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 7231871355800711905300) (lf 2007219) (lf 2007219))) (node (node (lf 4228128799) (lf 954868679756480523) (lf 4228128799) (lf 4228128799)) (node (lf 103366039781530) (lf 123158724870216) (lf 103366039781530) (lf 103366039781530)) (node (lf 1761493) (lf 882787994900283400) (lf 1761493) (lf 1761493)) (node (lf 3293443) (lf 101165136658454) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205138888510980100) (lf 3309887) (lf 7674728328156437577760) (lf 9740205138888510980100)) (node (lf 1368103) (lf 1117015861950873696) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 136354475212896) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490641) (lf 936859778536783880) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14027071633) (lf 3162479) (lf 1044928579018211370) (lf 14027071633)) (node (lf 3288719403) (lf 864785694911365164) (lf 3288719403) (lf 3288719403)) (node (lf 981897982089117834) (lf 1103478676064174106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500738633) (lf 7674638245168773726220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1319063) (lf 963864887317676076) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503578662) (lf 116560447045686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933443) (lf 134704133701702) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 7674701299961603538964) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 981894675969933323) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956079) (lf 8412697194487219961932) (lf 69823350956079) (lf 69823350956079)) (node (lf 52232909840411) (lf 747685501624123400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 1044917583901933590) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 936849887898239002) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 112159515033676) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926222913568) (lf 9150611997831264501844) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305045) (lf 855775192826560520) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552835717) (lf 3244363) (lf 1071957877390688292) (lf 112711552835717)) (node (lf 12416589991) (lf 16643981319) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 134700509380616) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 7674512144379207122956) (lf 15504007331) (lf 15504007331))) (node (node (lf 1220629) (lf 3359103) (lf 1071961177267748926) (lf 1220629)) (node (lf 1450033) (lf 11543593004) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 1103496268921569316) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 876589) (lf 8560226075896518934540) (lf 876589) (lf 876589))) (node (node (lf 1286173) (lf 1008905281637974068) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 8265096213702441074752) (lf 12416639157) (lf 12416639157)) (node (lf 1531270608053633044) (lf 101164465094664) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303956299961) (lf 7231817313704694988822) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8560027928508030550048) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 116556688949259) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 1026938371241181270) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69825364451407) (lf 96761721257992) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1302673) (lf 3424599) (lf 909828290939273254) (lf 1302673)) (node (lf 10994736874783047434250) (lf 109961632350236) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874309) (lf 1103469879031496716) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099005867796758692) (lf 693631313126834188) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10537312389) (lf 1105931) (lf 1071971072872398928) (lf 10537312389)) (node (lf 3691405347) (lf 900818889976905780) (lf 3691405347) (lf 3691405347)) (node (lf 14966989007) (lf 134701583482922) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 828750302298767380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 103914654638221) (lf 981884783385329718) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 918844282260521032) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672278) (lf 81368558239752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640382) (lf 8781388851895389683734) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 8191147090228696973344) (lf 13221666949)) (node (lf 125906229436579) (lf 1035947770123173978) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336097181763) (lf 136354072559706) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843297) (lf 999903577189629960) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3457381) (lf 8191291208715307974694) (lf 3288473613)) (node (lf 97318390292621) (lf 10469851164) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 1103503964429336596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 747674508655378444) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777044239291965446) (lf 1035913685262712860) (lf 999910174259494982) (lf 10256777044239291965446)) (node (lf 103915996995733) (lf 125356405981236) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556937) (lf 134703731900490) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 8560036929110215540756) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 6375596059) (lf 6375596059)) (node (lf 1548461) (lf 9150611991234194735176) (lf 1548461) (lf 1548461)) (node (lf 15101239497) (lf 999881586956746760) (lf 15101239497) (lf 15101239497)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 3440961) (lf 936836688792567840) (lf 106507)) (node (lf 10846928735012479320070) (lf 15301640199) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 15301689444) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890896033) (lf 1044949469739221000) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1543675923) (lf 3359091) (lf 936849889374634032) (lf 1543675923)) (node (lf 3154468903) (lf 8265060173910305767468) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 1103472079396962336) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608659657) (lf 101164465569804) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1515669) (lf 11543830572) (lf 1515669) (lf 1515669)) (node (lf 101717107957927) (lf 8412724203990356328502) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151123) (lf 1103503968053215306) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 7674728321559367811092) (lf 7986798679) (lf 7986798679))) (node (node (lf 53328528793629) (lf 1035937874518523976) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732417495893667069982) (lf 123158993305676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558295504352788506) (lf 855771894291628040) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 8560226081394077073430) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 909811792090808346) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1117004866834595916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744825) (lf 1117009263874359380) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832803997) (lf 936839987327189000) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 999889283538534436) (lf 7527046280383705464964)) (node (lf 15637815461) (lf 1032203) (lf 15637815461) (lf 15637815461)) (node (lf 98530627489893313900199942) (lf 134701583253512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 5903633720499123699724) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465157) (lf 3506559) (lf 999906881764573252) (lf 29139004465157)) (node (lf 11879702701) (lf 7896026217641687826484) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1103478676869480486) (lf 1695823) (lf 1695823)) (node (lf 1639368545190641708) (lf 6124994653782087483412) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 18143888187405) (lf 1035926879402246196) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 14295916693) (lf 936825693675814920) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 6125039690877872898070) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 7231871362397781671968) (lf 2483101701)) (node (lf 15235113123) (lf 1008923970718318603) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 136353804124246) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 104465953177608) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433739) (lf 3440987) (lf 1071957877524906022) (lf 1433739)) (node (lf 783720904639398026) (lf 116558702215196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12101532530700077023300) (lf 1103486371706159116) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61029942616103) (lf 828750301761896460) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14295408773) (lf 900805692213133323) (lf 909831583300108350) (lf 14295408773)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 16040845519) (lf 134702523875376) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931))) (node (node (lf 8117288054694580748428) (lf 1035927978913873974) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684976283) (lf 9150539933640156676168) (lf 12684976283) (lf 12684976283)) (node (lf 14430134423) (lf 1044916484389896200) (lf 14430134423) (lf 14430134423)) (node (lf 17248821441) (lf 7674593214670058078230) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 73735) (lf 3522869) (lf 936849888300892192) (lf 73735)) (node (lf 12148056197) (lf 119855828156506) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 1026943867457142880) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 909834881834975240) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5435957257) (lf 3178857) (lf 828759099868315690) (lf 5435957257)) (node (lf 103915728511117) (lf 8412526040109193527340) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813212455107) (lf 1103472078725873686) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071984270166999206) (lf 8560036924712169029644) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 12282224791) (lf 10470088732) (lf 1071978764487606342) (lf 12282224791)) (node (lf 9002857885867424759956) (lf 12080463924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265082710607389065360) (lf 134706147819630) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 7231916391796985692180) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 12885426187) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 13422805064) (lf 12953559197) (lf 12953559197)) (node (lf 2040021) (lf 747682203089190920) (lf 2040021) (lf 2040021)) (node (lf 3178761) (lf 882787995034877974) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155211) (lf 3457347) (lf 7674755349754201849888) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 1117018060974129252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 15301853284) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 5534689831825006821388) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 3422740499) (lf 3539315) (lf 855780690921766960) (lf 3422740499)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1103489671583268896) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1044936278015803404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10404098780955983101962) (lf 94566456066055) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802102669479) (lf 9150611981338590085174) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916739) (lf 1103509466014089296) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 936830091722801172) (lf 16712130775) (lf 16712130775))) (node (node (lf 53330676293661) (lf 13422911560) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 126457528238156) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066955) (lf 936836688792256520) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 828750302701420570) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 828753601236353050) (lf 548869)) (node (lf 10625756967207516225552) (lf 963882476215304203) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819292319) (lf 13691240524) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253801626) (lf 101166075904008) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 8560054952304818077732) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 1117019160485757030) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 1117019159881777254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024035) (lf 6272559594774731063308) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161191059) (lf 3449251) (lf 999895880608301104) (lf 14161191059)) (node (lf 16040468655) (lf 119858310889516) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 1103473179177041956) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960491) (lf 8560172032700990390284) (lf 7449960491) (lf 7449960491))) (node (node (lf 120407060603027) (lf 900818886352863243) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 12214845494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 666609712007053320) (lf 14698569923) (lf 14698569923)) (node (lf 1117028512710705334) (lf 8560199058696801173524) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597575) (lf 3178785) (lf 6125057710773940551712) (lf 1597575)) (node (lf 6644080675) (lf 1035944471588290644) (lf 6644080675) (lf 6644080675)) (node (lf 106115557105825) (lf 119861129461846) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690001999) (lf 882798990016725000) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 385031) (lf 3391829) (lf 828755801064947750) (lf 385031)) (node (lf 127555161342116) (lf 94568469331996) (lf 127555161342116) (lf 127555161342116)) (node (lf 1646665) (lf 16442245128) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 675616914617319436) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10182981046450943836164) (lf 105562176487435) (lf 122058139484230) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 1103492970520854566) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324271) (lf 8559964871516177481748) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88521223397525) (lf 1116991672695062580) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 125357211287616) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 720657306387382280) (lf 1761367) (lf 1761367)) (node (lf 2105533) (lf 720658408449245206) (lf 2105533) (lf 2105533)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 8781397864592202580000) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 14362402902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 122058139484168) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433759) (lf 3375457) (lf 8191237165519779430438) (lf 1433759)) (node (lf 24741897609229) (lf 9150593952646429409308) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 1103464382010146836) (lf 128107132035269) (lf 128107132035269)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283269) (lf 963856091224653852) (lf 936856480001867844) (lf 117110136283269)) (node (lf 1466515) (lf 8265123228703135580212) (lf 1466515) (lf 1466515)) (node (lf 53331750363153) (lf 1103496269726875696) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 8191093040436098662420) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 900825487650652224) (lf 1302559) (lf 1302559)) (node (lf 104466222563498) (lf 8265123239698251857992) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101255893) (lf 747680004065902600) (lf 15101255893) (lf 15101255893)) (node (lf 3227907) (lf 792716002487304214) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3162431) (lf 7674701306558673305632) (lf 1368199)) (node (lf 125905692565637) (lf 15033171975) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342723) (lf 1035951068054077536) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321425) (lf 114354578571272) (lf 15101321425) (lf 15101321425))) (node (node (lf 11879456909) (lf 3441003) (lf 1044936280029069354) (lf 11879456909)) (node (lf 846771849111306380) (lf 7527136367765052981292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 927853687049044106) (lf 134700241305622) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500755045) (lf 828759097855049740) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7896026205551422750854) (lf 864785695783780396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 109963377180726) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1103509465208782916) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 101165002440724) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095707) (lf 954873081225707592) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211759) (lf 8412679180088710447180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117015867253227720) (lf 936833390257324040) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3326217) (lf 909809593067552790) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 792718201510559770) (lf 286739)) (node (lf 10805813393) (lf 1026932874287022156) (lf 10805813393) (lf 10805813393)) (node (lf 175926223028272) (lf 123159530176596) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 765703198936973320) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552868493) (lf 3457353) (lf 101166076182564) (lf 112711552868493)) (node (lf 11879637157) (lf 868363) (lf 11879637157) (lf 11879637157)) (node (lf 47833655337027) (lf 134699569741832) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789635) (lf 7231790286609372577804) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013756563) (lf 3187075) (lf 104465953243198) (lf 12013756563)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1103489671851704356) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164155175485482) (lf 8191264172823892541452) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14698143899) (lf 963869285364187188) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651826838) (lf 8265060184905422045248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 747674506507681800) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 8560289130689348747284) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1335443) (lf 3326241) (lf 7231862355198526914592) (lf 1335443)) (node (lf 11208532131) (lf 1117009264881107028) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 9150593984532266614870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825498701855) (lf 101166881308680) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81605370723245044590002182) (lf 3539285) (lf 855785095410728998) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 134705744510984) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099005867797004452) (lf 8559964867118130970636) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 99516339626131) (lf 117656804573195) (lf 1044946176573243466) (lf 99516339626131)) (node (lf 3691421747) (lf 8486367063997741006900) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 1103512761730449446) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 7674539170375017906196) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 121506572230805) (lf 900819990092513334) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 1035933475868033088) (lf 16711622837) (lf 16711622837)) (node (lf 52232641372183) (lf 101165002031112) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864720572) (lf 8781370837496880168982) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 7231916398394055458848) (lf 11074117765)) (node (lf 15369281699) (lf 117656200593419) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1026940570264436826) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 104458302767112) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1187857) (lf 3514795) (lf 1044926379994955814) (lf 1187857)) (node (lf 3288702989) (lf 9150611967044938924060) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 8560027917512914272268) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 47832447049751) (lf 1008892084880637963) (lf 8191291225207982391364) (lf 47832447049751)) (node (lf 169328347856916) (lf 123157382692916) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396644407632502259728) (lf 134702926594110) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 747678906701889556) (lf 2023651) (lf 2023651))) (node (node (lf 6375612447) (lf 963875882433953856) (lf 6375612447) (lf 6375612447)) (node (lf 104465551409306) (lf 1008916276150272072) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843415) (lf 82468069883912) (lf 1843415) (lf 1843415)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 8191237162221244547104) (lf 1188989884648439812)) (node (lf 30239724199971) (lf 1117015860944044043) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182403) (lf 15033417824) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 999910174259494920) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14027202705) (lf 3244399) (lf 8560226092389193351210) (lf 14027202705)) (node (lf 3288719399) (lf 7527172396562072010796) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 134702523695130) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 8191147079233580695564) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1515671) (lf 1026915282100977708) (lf 1515671) (lf 1515671)) (node (lf 11437512784544503578646) (lf 117659958689846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933395) (lf 134705073340486) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 8560145015501272629268) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966841503) (lf 1008916276754251848) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956063) (lf 119860458373196) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558297154224275530) (lf 765699900402040840) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 1071939182068809750) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 999900282681540634) (lf 1106053)) (node (lf 123705863938193) (lf 13691314252) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421881) (lf 126458065109076) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305037) (lf 882796790993436680) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552966797) (lf 3260747) (lf 7674701308757696561188) (lf 112711552966797)) (node (lf 15637815463) (lf 16644104312) (lf 15637815463) (lf 15637815463)) (node (lf 56630687899719) (lf 134700912082952) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 3383707) (lf 107764488126532) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 1116987273641803820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769868) (lf 1103503965503078436) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 827469) (lf 8560289126291302236172) (lf 827469) (lf 827469))) (node (node (lf 18143888236565) (lf 1008905281906409524) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 954868681233039424) (lf 12416639157) (lf 12416639157)) (node (lf 1531270608053633044) (lf 882782497342062600) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130793) (lf 693636810684973078) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1089541) (lf 3162407) (lf 8781388857392947822624) (lf 1089541)) (node (lf 11476983971) (lf 981902375571374166) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 126458199326806) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69825364451359) (lf 909823886718533640) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1433745) (lf 3490135) (lf 936849888703545382) (lf 1433745)) (node (lf 11745468587) (lf 7822338307344378200092) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1103472078054785036) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455))) (node (node (lf 12147990677) (lf 136348502523915) (lf 1044957171689521246) (lf 12147990677)) (node (lf 12282405043) (lf 8412634130898297126964) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 1103496269324222506) (lf 16040730831) (lf 16040730831)) (node (lf 16040706222) (lf 720657308937617428) (lf 16040706222) (lf 16040706222))) (node (node (lf 121506840682637) (lf 981884780365135883) (lf 121506840682637) (lf 121506840682637)) (node (lf 2039993) (lf 112163608428616) (lf 2039993) (lf 2039993)) (node (lf 12618104419007622332438) (lf 909808493555515400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563509310) (lf 828753600967917590) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 8560081971703559094304) (lf 13221798021)) (node (lf 12148121765) (lf 14630838362) (lf 12148121765) (lf 12148121765)) (node (lf 46734143692867) (lf 14630764634) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332689952801) (lf 1044939574134423560) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957261) (lf 3506533) (lf 8560226090190170095654) (lf 5435957261)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1103509461987557396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 7453232280287582666764) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279781031942) (lf 1035913685531148316) (lf 1044946171204288582) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 9150611980239078457396) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724066449) (lf 134704134553680) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 765693305211404308) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 1035933476472012864) (lf 4228112407) (lf 4228112407)) (node (lf 1548445) (lf 126457259802696) (lf 1548445) (lf 1548445)) (node (lf 1843413) (lf 1044917583901540360) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 3506497) (lf 999887084515278880) (lf 221195)) (node (lf 10847144907794593103878) (lf 15301927012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 1117018059967381604) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821457) (lf 1071971067906097160) (lf 17248821457) (lf 17248821457))) (node (node (lf 1812111379) (lf 3391859) (lf 999900284157935664) (lf 1812111379)) (node (lf 4228243499) (lf 918828889097732140) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 1103473178908606496) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 909828289194442764) (lf 15638257893) (lf 15638257893))) (node (node (lf 1515681) (lf 11543085067) (lf 1515681) (lf 1515681)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 102157552558725185994768402) (lf 1103509465611436106) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 8191237155624174780436) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293663) (lf 13422362631) (lf 53330676293663) (lf 53330676293663)) (node (lf 11732696719620923834398) (lf 125358016593996) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12765570287405265141786) (lf 882793492458504200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8781587010278994346006) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 936833390257684506) (lf 1597573)) (node (lf 1335331) (lf 963886877550231636) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 136353669906516) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832738461) (lf 999890383049900040) (lf 14832738461) (lf 14832738461))) (node (node (lf 253969) (lf 3244369) (lf 1044925280483328036) (lf 253969)) (node (lf 15637880997) (lf 136348502573176) (lf 15637880997) (lf 15637880997)) (node (lf 98531217785703672605851654) (lf 134701985955848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 6124994649384040972300) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509573) (lf 3539327) (lf 1044942878038360132) (lf 46731190509573)) (node (lf 106114751783085) (lf 8043600170231632674868) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 6493929535256949604372) (lf 1957999) (lf 1957999))) (node (node (lf 1279039888305635348) (lf 12080021511) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804037) (lf 999876089398525960) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 6493974572352735019030) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 747685503771656224) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 14362329174) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 107764488110088) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1695883) (lf 3490139) (lf 855775193363628070) (lf 1695883)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 12101532526851584983048) (lf 134699570216972) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 57731273252903) (lf 7231844329804901122060) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14295670933) (lf 918820094950866972) (lf 936853181466984510) (lf 14295670933)) (node (lf 1499315) (lf 8043744285419708792884) (lf 1499315) (lf 1499315)) (node (lf 1071978771065200842) (lf 1103486374122078256) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974899) (lf 6125057704176870785044) (lf 974899) (lf 974899))) (node (node (lf 8117414157133615939732) (lf 12214919222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819259563) (lf 8043744296414825070664) (lf 12819259563) (lf 12819259563)) (node (lf 16577716439) (lf 1071938082556772360) (lf 16577716439) (lf 16577716439)) (node (lf 141303889002688) (lf 8191102048734865047574) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 188423) (lf 3359031) (lf 999900283084193824) (lf 188423)) (node (lf 15369412773) (lf 119855223881739) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 125359358771296) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 936856480001851400) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 3288604689) (lf 3228009) (lf 792726997603581994) (lf 3288604689)) (node (lf 103915460010125) (lf 810742498040643628) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 1103473178237517846) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108013067185963174) (lf 828755799320117260) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 14429708439) (lf 10469212171) (lf 8560226109981379395658) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 136351522422836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 941365585509941392) (lf 1103489673596534846) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 792714902975676436) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 1116998269764829248) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 8265096220299510841420) (lf 12685058221) (lf 12685058221)) (node (lf 16711950537) (lf 101165404733448) (lf 16711950537) (lf 16711950537)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1269899) (lf 3195205) (lf 8560226086891635212320) (lf 1269899)) (node (lf 12282290339) (lf 125352782102535) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311429) (lf 15435907174) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 5682263784414951669772) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5570224147) (lf 3252619) (lf 882802288686039088) (lf 5570224147)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 5436448781) (lf 134700912394272) (lf 5436448781) (lf 5436448781)) (node (lf 16712016101) (lf 1071957875780075532) (lf 16712016101) (lf 16712016101))) (node (node (lf 85232590831888008332066826) (lf 819754097288069172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 1103512764549021776) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 999880487445512212) (lf 16712130743) (lf 16712130743))) (node (node (lf 53330676293649) (lf 1117002667811340360) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 13691076684) (lf 12953575599) (lf 12953575599)) (node (lf 122610245001371) (lf 999887084514967560) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 720660607472500762) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p38854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac04552df86420332401c8f110054b762068200a5b701e492752d986d248c296bc8830fb94b5629b927ea5a7017403d87d325614b4640a8884a59f169c32952cd80064b2e02e8068a5931f74948529f887e4a7a917d22f015d484617a9210a54b03bc95252c7910a224e4888892a54b020418080cc89d3020c274523580ba4a92443c0af246a054a3fac0af0fe21fd448788ff0fba221c952d2a5093913b604184eca58b02bc3f8890f113613cc2a552c380ce0c0c06652c1896e152295ec1d300ee4af295fc36924394af607d92bb86d2493a95cc03901154ade9288846a56b036c293929aa563147c02e843f25614ace02e92b18962127a957c0db0a5a1afc94d52ad9136152a955c3130e6d4aa61868736a54f19e42b152a5800e01aa3fdc7fb015d4a8e3d883faa54301740a9529f8e1a136a33ac6570ce94a76928889ea53712cc3e4c05d0f914a663f880aea52f484c13b48f7922623dc3a2528d80ba4a3294ad251109d01c69148070a5270364948c05d00e14a3e0ba81bea51b00f4034528b81b20bbc90e52898d6e1cea943c05d245501b602e806ca50b103418d523f8cae153a90ec05d247e230c41f8275001e001490e523f80ba1f94407923ea45f48bc13d43f98f620fe2435c8f110d5487e057921f040d4a0e40588169093230c42452818196158a440c8ff11012236437888ca4ff0c1c39b4aab955602ba3f9c7f3015d19d6057854f0cea1fc293ed26d082949ee9298200a4f30174068808700d649de92887eca4eb03ec0a852738ae2188c2f852718c46318a158c079056149be450886f0fdd491603e80e705b64912936c90510e91f3e3e788a08f9b230c3e6520d815e483403547d78fae22b2935c5650cb549a63b3878ca4cf246445dc9131175241648389048ff31fe40575265916e233c48e48a79226229a931c3a1071149868fc834ca4bf1dc431487b680db12e401f806ca4bb217443d890d0f1d482e072920aa4b714dc39b4915922e24548fe47ff8ffe24443ef52598a7a1cda92bc5370199210e4878842a4ab08a4361827c907723fc41d52539056494647f87e0a49b0184926524f80be02bc91a8156909b47e43c64845908a213418c524d807601a28fdd1fb0f191fae48887eaa41f483c18c5245809e0262919c07900c208a492282b310722444422522fa46620ea564c06124892aae3f8890f0fd12a8e06a82cb063120de5518aab048a2b223e9c88d0f9f02bc3e987fa8f8720dc41f87c30f9e1f74445922ea4971fd405747c9815e1fc43fa87c30f921f74443922fa45e01b2924c8ff110d491e41f88c3111549161148276a48710fc2d784a4a48303ec918523f80d2000c0a8523d810e0c5c3f5884d9222213291dc083247314cc0665237a46a02ba918d231015d202e47f880aa46b202c919c8ff0fe948c63fb919f02a121463e78850a45f001c24f520b80fa06cc9054807921e201a916c05f007a0364915c069245302bc906d20d0fb920664788818a44f220c4135219a43220da912c1d102a1488e4878836902b244440a4883921e220a44bc81911e2225a910c8270405487e9068826901b2034478883ca43b0544034921b900e486648787dca42f24443ff52158f9e20fa472c91311c9484e41f80af0f9e1fe2908c22904e9483e057884b241b243c3f8520b809a0262904d1730f1545de12f91a690cb1d9c8bb47d98fb221928dec3dd0c3e46f2903c593240b22b43c787d78fae242a901c76723fa1f6e3ed8914a40305841c651ff811a146a8fec7670f6d47ee1a791f99206215e4898856a3ef240c3c751f18ec647c23eac9050faa21d420748b191621f6e3ed89010f1d47d62b48592a3e71dd424b85b2a3e30cdc1ae51ef819619428f6c115069d47ae3a1834ea3d31d9c3c751e7846a00d28f2c1fd0cb5478e32d8569119647864548592a3bf1dcc3db51dd87ae04dc8ec51db88220dbc438885f922e217a8ecc75d06720ebc1ae51d783fa104242cc85908221f5443a51d5922a245c42a51d3865e0d3a8e8c6110f5d473e40f88a9920e22a245cc8b9122e206a8e6c8a52397245c45c51c98b66471e45291c5922e22c28e1c3c907960d1415e51c1920e21628dfc61f011a085c0e051bd842a02340e051bb87ba1eba8dcc309057946de30d847b0a2946d63c591b38cb2159648289071195156e2ad80b90ac91ab63af86aca3631dcc1f5836ca35f15a42c851ad803600c424251ab846608c41e651a987920f34040823106160af28d3c763074e0f641ad51a597ee30143738bfca3470f541e64867921e219a8d0c889233f23c4406519d87a60ce41ad519b817e031401a4235846608d43ad51998a7a03328cbc6170a2d465629a919383c6192a8c8c51f0a99463e30b851aa31b02cc060821ca31719bc8c4c5350ac519f6063821c8ceb243c44d42518256094401a466d8cfa19d43d746658cda19943d751878a6a158c05a864ea30b1d8c12f86b48c9b020c22391848c9319340648648a30b140429984e4a30709a412a8034a303187c1f187aea2ff187c3d748d39226234a8bec6170f5d45ee31a85f70a561eca8bcc107022206fa8bbc78d22eb1ed48b9c90122e3245c48a516f8ed61e3a8b6c111032545ae3b6878ea2d315f42bf8034a2cf459c38a825f16b9459e12d825f15c1459611b83090519458e31185710bdd) (ReplayFast.packedGroup 6 0x4efe30893b2a7734ee41a753bd828616929ddc6910d1e00d29dcc73f0f1d4ede2c98591022a114c0e2851b276b07c42a08660a7671d7c3d753b187aa1eba9d7c76b0f1e4eb69368410a75705141b053a98242068a9d3c25f06b54e961f28410a74708c415e53a1864610c29cfc07700ea4e760fe81a0a73749cc9ccd39511794e5e0f88432a72b24143c753938ad617d29c8c0611116492490a938fa496002c13b538d80f614ac467538b80fa039406653898c22182243ec6c711b621f29c3c05101354e160e881d503a63f6a9c1c43f09664dd2970c1e301da4b829c0c05f0b5e23e48d08156a6ff201c3f443f585e210341fa537d807e036c25c806aa6f70bc420687f910da0fd29bcc61903894dde01f84ad26eb127c9b9d2d700d54dc6183936f8a6e1cd29b6c6450b02180a9b5c0b9016e1cda9b4c6bb0e594c960439325040501a620681cd00d14d9e0eb836902a10ad617a8229037a1f7442182b4a6cb1aac2648486a6c7035c02284fd01152116160822310894d863e68276836b06d43d7535f807a01aa9aec039033202229adc61d0f5d4d66182832aa6af12cc35f806f243209da8cac369232a203413a53558cf2156a9a9c36901ea48444068150885b4a7c2424427885a109c3d7535188320caa9a7c62304054d36110928d2697486413a53498e9e1e82923d24704f14d1e19b835aa68b066410053438a46233a9a0c06503d60332212c4250f5d4cfe01c84b709fa01ac99ed27701114cee183832aa6730afc1955221900e4882997c40907ae4cba975c06525d54c660689318a66f0be4925533581961572999c61b0f5d4cc6204932f867e0f32996c40101994cae18281ef25c546660f791989067088c1598833048d4ca621d849ca5f707ac03292faa64f080c04493258fd620a2991d29f09114c8601c819900d14c7e29e930c888b111443e519986264662923d2470945200640087eca63b494c101531b89fa022298cc03925954c5e1a6885710e6103a98ac1532627467c3e5438f81ca0e3a988c5af02ad4c3e4679220a55b233c956530d86261ce2985c6670ac54c260ca8148a60f054c941817ea60b049c40187caa6070afc04e4235846a09aa980d25100d54bfe35582aaa5fb19ec3d7484585da211415952ef8d561222969c8b711454b064039224a57b49e43f652b9a4a24a4295ac00524f14ace074850f01394abe90d92caa5434adc035529f889611243ad5299857e026294bd2cb24364892945c31308114a164239279a4a24b2a419c833108d48f646686588cdb035402182cb24790e3e3368562870f0e1c3a9838ea4ab09ec921d247093d02be07180aea47b01d491e4aab80ea2aaa91fc061252d48be030922ea46701ec95a522d85de4aba48bc52725a51f0e03187c29227072c916425182760942488c0dd2581243e291923e920f0bc494248ff80f64a7a47ec2fb257923ee031925491f314a492148f580ea49e2479c1cb25dd23c60e592a091db072c94548eb8a424aca474c0752571238e17a923280df0174037406b80ba01aa0bec07702f909d60308274811701d404542b380f20aca0bfc07702fd060603b81808943018c250449f80c6127a043c075010d135e03d84d6893b018c24e44a580c61292251c063094509e6030827884fb018413e427b80c209ea0abc05f02ad054e02f815282ab017c0aa415180be054226ac07b09a9136603d84d8811301d404442b580f20ad226dc07b09b522d648388b490c7241c431481d922620723e3c8ff0f8d237e47f88de906723fc419480191fe2002467c90f25311f0648787c09123243c476487b921e224243cc87b10f1217643d885c904b21ec41248cd919e233245fc8cf117d22de46788b6915b233c4564823919e208a222c8f30889238647988e891b723cc46d488f91e6223a46ac8f311a91f4648b87d090df21bc47148c590de2312450c86f1141230e46188e0906b230c41a457791e215da416c8f110591f1648887c490ff244443f4831922220c23a2c8fd0e89228e47d874490fb23e43a247d191ea1d1238ec8eb0e3915de4518576888b21f422240158fa200523e5c7cb00291f1e3e380148f8b1f1400a47c18f820052034c0d900ba01a2908c0612421489607d805f24494be60e492f8a3b30f4c8ec51b9810246e28c5c0ed2315139604184e4813b01f404e46af8ebe1aba1afc76306bd0d863b1836089cf020c27344eb810613aa146c06705190af604082bc82cf01940b3409b80fa026a04cc07d01311ad63af86b48d631d7c35846b38ebe1aca2d2c7610b490d763b1835c86c71d8c1b1435b8ec60d6a3d0c75d0f4145b603f916c832701fc0c9519d8ec646728b2c06722c94bee189925680d349ec03452f980ee03dc0cb817ca5ef143c2af524d8f7e1eba3f0c7e111fe213c18d41bd81b649320ddc1bd0f5a06ea93ac2f101be103418b519583a601841b492748fe319bc8ca40af815e148c32b87f1121e4bd644d854c90d3202c43452f381da157a436c8c310d910d63d287ad086110be21a87a7085d22664378898a5e31fa4409c90f1025484e909827c907f01d406a82cb0086021a3e6c0150f9a20fa977c0f502a14bb603f81e925c54bae0ef80cca5d300cc24552e782b2044a972c30d0e7509de0308276815f038c29180ae8fef1fdc05752e381de4b8629a80cc9557)) (q (ReplayFast.packedGroup 6 0x54e694687dd04e6233aa9bc77f07325462a9ac32f262d4dde21d9376aa674a5418c553187ca0e42a97c0c501821df4328550f87d64302a86c27d101a055aa11c0c5016647442ae43af875e1e7c06280c10bca174c328950c875f0edc1d74955a846231a1d7c5d30bba1794a968955075e543c4de43af92aa54b406080c50ba619442f280c3224e0ebc204911314c654bc3bb84972a6154be50083eb138d298e4eb83eb1511255606280c300ce1dec39b86e0875f030406285d30ca2449c2ee85e50f7652cc3a987650ef654bca989533092e298c513865907a2232421988a7042205cc8fa8955075e04844ce55338f7617742f289e713de19641e888c90866229c108817323ea24ec1d78121130954c606080c50ca2019c5268a3b1482196446391710f661b0c35d90daaa5f0f94a989533092e2934a978a3aaa672a24a978a62aa6328044f7952f8eca48f63db923d123954b603380650efe54ae19f838caa530fac8ef9527881e247e43c891ea84b0f8ca1255258c26548e0c481be8fff049c3ff92caaa43184c3d7551f867e0e42a8ec5b5238e1642a8dd3fb06b554660338065066e0e32a8bc3e706d9543e4d789b91366543c4d8551580ce544e34686deaa231bfc24452d38eea4b4c8f9550f8ad247cc32c91c5118d543689885fb818a02cc2b14503818a009c28185fb09c948d63f18889096248d21fac1cd07e9542e90d8154aa130bbc91f47c38f8609da8edc1d103a6476aa83c7550eb208faa82c2bd2a070cfca7ac3d507914bc606b81d5033617b498d92f129e9540617e8276a6031524980889ea9ff40fc2589040a9fb02e405b8738a9f71424a7cc44709c953de075841f0cd60872a7ac0f7033605faa79c2f301aa492aa78c099013a45fe1eb917ea9df17b40c054ed80f201dc71694eb8786379a951c1db05fe4a8aa74c1d101f6055aa73c44f0eb5539617a827ca9c70c0c16a94e1846e0af2a6fc61109be4db2983c1d101f6065c98353ada75a1e42a6ec8a910e9536e3898b6aa9b32ffc38d8b14a9af1c4c5fe54d58e262be2a69c71317c553463898abaa84f0f44a1348b991720682a67c3d10f5d53363b4878aa9971e143ad54c782c21e14a63549b8e7a1cfca4d54c98c3219faa16c3972859531e2c085c4a88b0784a2254c5876652ca37ac68d0de94ff635786ad00ae4ff2a61c33d02660d82a60c6250bdd52fe1f1809705c952f62348479006952ee1f58410a973384c85884ad216552de85390b50e1a42f2a5ac77b29671eec3d054b1892e4492a57c07d0102099417354ad84ae0d8aa55d0e71dfa0b0c87c54a9a38a16d237ac6f50d59529e1ec835aa94b0b2c76f532183924c82a47c0bf0162020c03e948ea9474c4c47954a1843610da451c8a3115a1642795c61f0a2d285638d8a1492e73cd479581991d1525a64b98968a4bb49741a749738e2625caa4fc6e50d5d285638a8a14a93b15ac2c95495810601fc307949490b7216c45691f4a937164ca4cc34f292f217445754958af61822a49c07d01020b9a9c1c6cb0eb52a46293938292f32a4438a897894f729ec3888a90a9231db41b7878f0fb224329eec76327b9523e2b18516a91b18942f8548b807201ac93b88e8a9130844219548780fa01fc30c82130381505e1ed9416a90b486c0a8548380a20272a40c23b047a1d6aa3fc7a70f460d143ad823d079951f603c82ed0ff15006a0083e3013551ee293843f094a4b1c26d54798cd61942a3bc06104421f02a3ac52b087e1b0c25254738d86128aa38c0fb110d51be03d8529119d51b606a80df1b1951ae07382d5013951a6075946783c20332a32c0eb28c7078c06654618dda2f5aa2fc71918f9517637586e717a5516e48a8900941f16049e349f380ae4c8a4f2c9f313ca117450749f388be11644f95459a75a45aaa2bd3730939515693385f0a8a7226400a545181da039474a544f8a4212c49b984a2a89b00e427a8088a89717b426a47b98f721ebaa24c1d101f605f2a23d29d0a955116040830b0199510e06d92caa88303d407d8e7ea87f1f143ef543d80764b2a443c05f110d4ade95b82b0a8770b0ca1cc229056150de02b8034a86b1a4ca19c7830eb50ace176822305820acaa18c52f0d76127aa17c1e50212059a91bc1cb246e0552a16c33707c20d72a15c0e7013950a68e08874a84f0ff419f83c68c6b18d439287b2a84b187c04b81c4875f0ebc1ae5423a2e21eca9cbc3e5272d50860f8865aa83315a4a0c541f8c52497ca0ec65b2837233448e5419a4be164c454891aa82f0c8c21b541584ae0d6aa09c13f07520d72a08c7bb0f5d503e2c08604a81b1ab42298590a8171d54356540986161022a03c53d0e7150160748560a8071bfc356448d812e0ba2241c483003e1232a00c0e901394ffe028850927fb111c24253fb8eae1aca9fcc6250cb54fde19c83cc8bef18c42fb53f58ad2229c2c853f38af616929f8c26506c14fbe1d48362a7db06240e153eb82c24fa63c285c4a7cf1e141c553e58c52196a9f1c3d904be0d8a9f0c32f07d60dba9efc7550d5e1ab402b844909094f761ec87aea7b70cdc1af53d987b20d729ebc47b0d654f563c2816107154f4e3108604a7a3086421953cf87ca0f229e6c613278d4f2e45386292793232432c53c7831218129e2c69100694f0e31285f2a78315ac8f0d1e11179) (q (ReplayFast.packedGroup 6 0x12246685559807248aa7ffc803094e03140598fff0ac63da27ffc1731ffe5562aaed1b30f21556625382710bce1684aac555baab612e42569128aab7445c259911eaab3129c40185fb2aaf4494a7bc4ad22353ffe40184a700ce019401380170b4e17347ff84ad096650f46ab9131216e3f4482e911b226616fc2dd80d90396122497786a721221d6c94687dd100e23c40aa80fb06d240541e09110a87b129c2fd52ef804e005c9775107801a129284ec1b901313ffe2fd91249f63008c00b81ad07a60522401c4a704e2019c0328027002e151c0a688031aa639048598fcd224e12eca9e91291f623d9c2d085e702e612242d385bf0b76416c35386ab03961d6c847928d0fba201c478815501f60da480983c1221d3ec6401814d1c8254f489380651f9a019c85985430a8a151c25382710182045401d80f51f621f743ef87e5100e1fac90b885126ce443c7ff8ef5213a05e4a7b81a9032a404c09381d10b1a054c2d385e6a13b01947e6811500ce42cc059805b002e43cc1778319057e027404c8509224601ec46781d102f206a48094fff9c8200ec060808911d206540ce819b20b6404c1e194f721c60b0c8794fb1a87a3902401c14d00ca200c7ff8fea90073ec40a68175018a030440186511efd408601c8f0ba57a0222401cfb1094e09c42a38545029a1cf42f3858d02ee12dc06080b30046005c01d80f51ffe41dc8a4859b0b3e20047858803032a065c04d90210a12180c0c9480380ce433401d812710061f8c94681bd213a0a6c8834801833a20027ffcfb12a893ad675a8fff03363b0275ac19d032e3ad24acc9510e222562a8bc7d7235d4c163a1873f0b6548de40381509f63169c39e84b7029a150c2a384a700ca009c00b81750b9a3ec424492369f633ec42d384b700ca48dea9f8fdd02ee00ec07a923720d53ec62d384bb00ca3ec47f68f8102ee00ec07a923720f13ec62d3806700ca05dc7d88fbb207e3d3c01d80f5246f4abc4784fb182ee1aac353875f00ca48dc7918fa71fd63ec42df85bb251a1d6c3ee87e5102621449828fd90782508697c8f96a60b019448382a11f8d48de3af85a7246e4c143ee928d287a3d0a982c05b100e054c0aa800901ea03ec1b488cf1e5a3dac17a83c31ead48de0bb81d703a2072c8328fff20ee16fc2dd83c10eb537a63b387b295370da417d92368e7b053473489350a86151c06280c102ea05dc6da8df90e7a1f4e2d386508e7b01946e781cb01ea019c70c80c50182221c17a82fb1c52393c32785e907864c1c6f1456f812e146a0a6c5430a8e09c425784b109522a5c3c889031202242c453917110be23340a68a2b235e16642c8865b022a1cf43a1856f0ada07c41218de9126a019c032805b1b8e2a6c3db87b3039a0bec36187d3094937a649a81cb110e054c408888d094a0ec41d089db137e09cca8b424380ca05e20a6cde92842151450b861b0b1a37a41388a97095212c403285cd02ea05dc523824308f60ec41d582a10742276c4d089bf029a37241979491081a370a0a6c271074226fc1d889db091e2a5c2578791121a21e448188570962019c0a68ded06d21042121c0c5018239842d2857b0c95053649a805b14ee0ec41d583a113b626844df81fd065e05341a7834d008e090c98255558442542273cca770e3225d26f4c271152e12bc3c88903114e12c473c8e491bd2031406085cd0ca137a625485430a8a129c13885e71456169c2c88de90ad6295a6f4c4af096205d46de95251cf237a40bb91d09bd3072c2f480f5260e054c6f488090bfe224caa88e70aaa749ac3c85551887e1352aa7c1d128e15536060802322fe064aaa5c56b0b2222948e592f90be155264058154882f030c0608417081129f64bd89a7048a29f2aa1c85706995446a888d8d0336376aa88c19d032e362aa10c4b1095238fc2d086e504e22a5c3c8890b119a0194a108178900302244008126a38f01d403d892b1b2a142472143af910e17344974271875e471c3cf82710bba129c01380172a863904a88953caa87129c0138017096212a4aa15547aa7a3902aa0d43f00d554be72084af1c9154b66de84af1b694dd6009800526e954960328dd7095e373a8e8ce01095e37e28e3c3af04e239e406280c10ba61942138c271018a030c06083b72a5a10242f28a01238e271c1f585d30ca2444a89bc1f102f127d61eb952484e30ecc2ee87bb075e09c43d0877b2a5e39e44fa9137224d471e2f289aea26f019c89b90b893eb17944fa4703807e01ac231887f0fbd09c637c870313f209c42e98115238d27be2b491f284e31c0c13883af004e005c4f7953f09121bcc2e991c794562a0c523856923e6471c8fa49ef84e201944f789e70ba605e44f481f123c524a64f38121127509c637c91d10076550403281790422174c2f283af01ba016caa291271fa612c407a892913ce01ac4f4893b13ea1f7424c81210f8226141389537135d551606280c10ca155062e980c50182019c32890b8a3a31c0c3dd875d018a03040328027002e55044f385d302f2084449d8121130a0f6437f84891c8e38fc32591d113c9550601380172a82550ea888e3eaa830ebc2548e40aa7f54fc25884b71ee554fe6da84a91b6554f625884b7222d54ee3ee8883093944de35f9136a2b71dfc1cf94b29cf339e48ad84bb1cd139e625884af1cf1) (ReplayFast.packedGroup 6 0x1b8402d8a3b2af61ebc7d885d31bbe2a6c53680fb0886054c4328811118a18faabdc0651b96019c709805b0f3229b42218a9b10ca29c2124c2d31ece44940b9905b0cae3904124905a94a3129c37082d3004e005c3d2859f090a185c28686110a0e5534abe957b1ece449489190130bda05cc528865720b555f601380170b3e12143d286e10c225534283850d0c2e39146d78e431bbe17b40b98a510cae37caabdc4a7004e005c2cf84850f4a1b84308954d0a0e187c28687ad05a618840328023096212cc7b48fd1225a405489981490b5e17b4977835b146e55e63ac87530b891f5e3eb8590aaef07f4330557581b236c2aafc0c301821ef4204555d8a5a016c0ec85af125e4b3606d82ef119e221c3ee92cca8b7110c4325351a3a626ca984cd6d096e358a95ec6570b5e28ea84ec229247d2b2617a8ac89f1f0b2c95e88e89f13075c95f4f6da8b649a27abc6170909383e17782210596383a7a3c0b3002e4272707caab011612543f6883b04ed334603382ef05da383a512c76d109a474a370c027002e1d843af848885a73d1c66886e105a6199c51242d38dc233441698a2582ea391a169ccd11e8e1b847ab8f6d018602cc03380650cd6198c3348a2502ea175c7098dcb194237cc3d78fb11bbe03ec7c482f505f60bbc7128e3d1c5e0b4c9a84f89895238fc2538027002e121427791c700ce384c72492ef1c0e088407080651b96072c2908887092e48fa512ccd10dc25572502c189067e0f224f2c9e5140a116c5124f6d895e55727abcf570dc33d1c66886e1095a12dc2298f6d0cce3e3a370cf4719a21b84253806700ca016c01380171f12199c33586630cd2557c06c81750bae55d4244875f0f5e3ec412491251fa2405485b84b300ee03ec89992ef212200f4110928d0fba201c3e0848f11e109260138017094e122434b80d900ce019401184b109763f3489490b303964bbc847803d04424a343ef87e3106220b4124820306924c22abad53d2235557e0ba9103a0ba12c482d5021a0d612c48364f899f1205d40b9905e9f133e247c7c175224d3e2625384b11f1219c433b85d71f1d405e15091029f1f3e3c0ba911c9f1f03640138017091212143af84ef0a1e1ebc0ba8fb1202e36c477d4f8982ea44c27c2d11b0cce44727b6c1752aad3d667a287909eaf33440ba8e409e8f1b845344da59206215c8e94cd18dc229a46688db51b4a3df425d8f8101ba54fc6698f7f00ca3c8c0338f4f0dc2129c0598027002e19ac33186691e6e072c2eb92ef09123d0c3d78697007a088494687df0fc620c4416824704060afc0ca80991d2206641638f2d077a3d5a7a2c9031e73229c2cc4f31aa7e129c01380171e5f175c2424da599a23dfc333943c99a3129c06280b31b4a12c42598cd11f164c2c7c74cd19b4a129c66885fb09623da47c683b105423db47b14cd1894e36942568cd109621b84059806700ca009c00b8f310cce3c947a88f750cd6198c3348f3901b2072c2eb92ef09123d143d78697007a088494687df0fc620c4416824704060afc0ca80991d2a06641638f2f077a3d62798ccd11f123ddc33c86710cee3cec06c947109de14048108f851e62149c21f954d0bd2180c26a859b112a4bbc928928d1e8d51c606280b30abd408606c84ef0a1e3a5c6d8c19920413696aaf84a7018a02cc2e78da52a5a55a26d2c6e11b76557c2e789310b4e019c6d580651b4632446d784a700b6009c00b95730bf636e4a9f85210b9a05dc24485bb0b7e369c353875b0396038454d94711b620f046d2557380ce36ac1779571854236b2ab7c22d04561f42221c6c305fa492c92484a50022110c220924f06d60d9cab6c78b0fa22402aafcdaf2abe55ae0bb8da6aabf019c6d58dbb00ca368c6488daf094e016c01380170396557c33186670cd2178c2eb8db92a7e54b429084af0952038424492ef0d4e36a43d782212ada36fc36182fd2ad61b8c3c184171b620da44929212aadb01943338db92a7e175c253952d004e005c24480e1095212bc29085e31b4655b424b86f72ad555b638f80671b5601946d1805b125e292c54d8865149955ae5438a27148216ac2d885950fae1e2aaafd5451b751b8625380c50166195440186e12abe55a62b18db8aacf2224924919f249600240a9555f8caa557aab2c4ab1cbd382e14f8e0aaabf1b8425380c50166158caaf556392c207f44ef555f900655760ba8e449fff224c41c497b85f64afa370c6e102ea3ffa370c803094e0314059897b0dc212cca21c5631f1529f642b83528dc3200c25380c5016629f236ec6e10e9e1b724bdc803094e0314059897b14fb158c7be497b9ffe200c25384ad0bf63dd4aaf897b14fa3e3614f8f4494fb1b94ab080671ea200f413882ef1eda3e34aae83a714f93e3620580db057e0c5c93c884e9edb019c7a882ef01b608840328f25018205dc79c81cb11da4a3495f83650fba3db4911928b04ee1b0c7c6497b80ce3d44138869708f61aac7a2803d044225ec15f824710621f7c15094431ec525ee37280b3002e027474a897b059655861508f6292f755744bd555f894e12b42fd8f7500ce3d440328f2504e2009c00b85e702ee122497785a71e721a5c7a280d9039600f494682210fba1f7c40388310542055447882471ec60da407d82c11eda3cbc1e18f5899a3009c00b87610ebe)))) (q (q (ReplayFast.packedGroup 6 0x38f471284ef011206641e18dde8e7339040328dcb0b5e14b406280c3111a129435b86c30e72392a1abc35906ae05d46da4da98cee1eba1abc0af06b20d5c338896c9b4701946e684a91ba52796257956492df129c4f24357815e0d642e382d306ae1ebc33b896d82ea25aea9f8db88b8f05d4648435780ca171c1ab81751b45171e255896a86af0d5c14f896c86af16bc31081f10f5a1e9c33f852d0166005c4b685c705425004282896f1b520d5c0dc8f309b53073c02d95731b5a36dc06f807b241d25be3d587a70166005c15f94f092db05d46de45c78b8e0a840ba8dac8b8f36a42e3896b82ea36ca2e3c3d512da29442e386b312d611744b74da987a60f5c7988da90596361a215c35900ce384c0ba8daa86b3019c2158359216605d47a743599c1e00fc25c842b05a63c8479286550ce219e433b8f27039e3c8c7b38d530f5e3cb4798835923393cc601180170bae0522796c0d91e593c8e79181751f013cb60ca8f1c9e47036433b86710caa05d466987af07aa3c740ca80b3002e026474880651e463ec406c8f1d257e06647b583bb1e593c9e79b817520b53c96a1e8f219c1e12dc215912502ea3df278fc36911d93c7698e92ca9e371f749654f198596022a707c0af0856445c0ba8f7294ab1a34356442b896212b416980af094e0314059842b14aa555c2b185af0b9e291a52ac2d3094e02bc25684b1096610ac03381751e9a3de452a85cf054255747ae4dbf8542440252ac5fb1ee910ae0328fcb02ea3c82124c67920b102be25380c50166009c00b80af085612142d082491b7e12c42598a551f1536fe2538027002e12142d080c5016654b46dc8a558bae1572124c4a7004e005c21584850b4202bc12482d3018a02cc03285d70b9a05dc2ae8a551b46369c95e8db894ab019c03284b11e4a3d44aae9560885709240ba842a898701940e781d91b85110e0338e1d01c237b2215c4ef05a602bc2968249094e1b84033805b088610ac30b8e0f0b5e130c52a84b31f163d54280850f0cf219dc7c38e991e7a1ebc03d80d12aea2a6c79983bb1edd29560ec852d018a030c033805b1b7236ac52a8dbd0a02143c33c86bf1b6e361c6d388f901a6492492582fd0e6e36fa261c2490886114c372879f1e32130c44789090f222a5a78cc24905a602bc221842b1c1e16bc0ec852d00ce0a8478c8f1b0a1e14247a88f631ebe3e0a78dc06700b63a547428e890a023a4c03d92cc9e3314b42778e0f03b20a842d7806700b601d40688f190a020a7c78e8f491e823c6c94695392a153c76068803900ea019c02d92cd25963cfc3ef82cb0fd6022a78dc05b1ec23d0447c92d725193c667a18f629c1f13bc0328da31e4a12cc28786791e4e39f478c81cf1c1e0a8478f4e0f80ca368c068803909663c9c0338f1d00b6383c14f8f1a8857110c05784a705a6019421585af0bf63c92215c44305a602bc2968249094e019c0328f3109663cd42fd8f251ea207642158e950a123e0c1508f631ebf01ec02d92cc8857129c2fd84ef1e865582212c42b08493d0e068803900ce3d4402d8e0f1f193cd606280b328853cc606280b32ad1110e16980af0a5a092425884af1b7a110c52a957300ca368c0ec84ef00b61f3c07195708f9f1f3c2a64a5580ea01ec6c385091b6d110e32b956a815f0924169844314aa3df4057865702ee3cda057cdb509763e047d8879f00ca3c8c0ec852301ba019c7a784a700b602bc79a924b24a220ec79887050d6e0a7c13b82211e853cc63558f5e815f36d425d8f811f62148c0328f23094e009c00b81771e6e02bc2438f310d5624c44898f42815f01947918db51f62076406e862100b613bc30880af1d2214247bd860328de15ec3ee92ef1ebf4a347a140af80ca3c8c7d881d900b601d40578f5e9f9f088413a4fb180ce3d3c1778f5f85423d7a79ac0c500ea01ec74894fb1ef529560ba824894a301943aa874f0b89110e12482d3094e50f40ba86710dc219dc3d78679004e005c79b84431e5d18fe060802307ae064a221cdb500ca3c8c0ec84ef0a02143c7bd8e9100f614a4aba8f2d1b6a03640328f2300ce3d3c06180b300b60f441ea83bb06563dac7af836926f5092625386e1018a02cc013801714a20924221848509de143c31f8f671dea29542b14db1915e21741a94a559c82034433c867720b61ebc7d88db1202518fe12484a7004e005c22184850a02294437082d30c42019431f8daf1b96390c2d785fb0cee1ebc7d885cf1bbe181c2f68a368c7f0b4c12484a7088603140598065096618fc7ea85af1e6a158a31fc63f096609242538027002e110c24285010912294437082d30c4201942fd86771e6a1ebc24b85af1f623f3c7c986070bda1bdc52a4f3588a6173c2f18a1f1eb2292a31fc249094e031405980650ac619e40bc44438492129c06280b30b42110c9538f348887019489b4249849216846d78f6709623da2124c2d3094e019c032805b049214b42218f691c8a3f4485b84b303b216bc89992ef02e6424482e803d01b24b2c3ee8883100e05544788009002254e4252444385a6092429684a7004e005c24284ef14a218840338065096212bca978daf1c26372c8e3817303b216bc6f980e10cae110c33f879900b6173c54d8a4b28b62932221c1731be601946e585af03b2009c00b848509de471c0338e130a5a) (ReplayFast.packedGroup 6 0x1f8c40388cf242e20b447881270406169c2c686550c4e09c42f341f38cca105c05780d90166019c0328017032a06740cb81f321963fa4784901f0396026415f82b5248a0b5484d90eb251a088417a92b6856b01947f480672196441471481bd257e1f7489f8843078650e487541f3815e06740ca841701b202cc033806500b6005c25b84bb1b6a0ad47e68fbb1d4e3f747f6809b0132142415f82a11fce3f1c714807b0a3e06f43ee87e5119e21440f98316856b06540578417096e12ec6da819d05be02cc0338017056a42cc76a90c3219e026c04c82a10a1242ac864807b0a3e0dac6de83c3210642fc178891286d70a8414f82e0856b072c05780f5032a105c25b84bb1b6a067406c803b00b6389477a8f0d05423bac71481bd11da4afc3ee87df06d60d9c7808807078623c47708079056a36e4467857309a61a242224f2d804e005c3088f258b3e1212712c0c10046064c16f8665082e02bc08a80b300ca005c04d80991c4a491416a8179097612dc7968f330a120a84792909f21da01ec7934f33897612dc150914a9e5b148c28f8f250a1217fc8a44f258542455a712cf251c5202cc00b809b0182008c0c98611039612dc06c85090bfe4c2487f91490f5e23b432b8523257e0d9471291392abe24c2792ce290166005c04d80c10046064c30881cb01b2129c28a86e10f5e3c9471285230a86147c8aa866914d13c9603c807b21d20f0c95f913c9c530bbc17d82f521fa0f0c86f4e258396036401d805b245536d60cb819501b202cc033806500b6005c75a900920263e5c80c90230136072c284901d054201ec28f900f19e306f4177922885bf199420b80af094e02cc0338065002e1e9c3d68cf10cfe36d47148195032e3c9425b8e251d6a402480c809b0132142416c82df203a4034802807b0a3e3e5c793c2f512253c967848db3203d38a63328cf10caa105c05780d9007601947148fe91e0b072c78e4e29882e02bc67886650f5a1e9c33f8db50caa036401d84a700ca12dc71292cb0fc620b410181cb03923e5a712c027002e18fc6d985ff1e0a465c7974db58cca1eb43d38cf10cfe1884057819d07ae175c2e785e31286251c4b0856911631dac45885b299e3199420b80af01b200ec71a8e291b6a02140ce8cf11c4a378c80f92cb1e471f74732c813289125366f1894c9b6b199471a8e29082e02bc06c803b00ca4b2c3ee87e3102620b47328db51fd2407c790c197289136d620b80af01b200ec96587dd102601946f1942101b200ec0598017039636d478e4e658cca38d47148417015e03646788eb51e12072c6f182029c53105c06c80671b6633c40e58e291e123b5425d8f0d05423bac1dd82ef257e3c0271ac0af022a090a714c0af033a36cc67881cb082e036401d80671c4a378c86583bd077643ac89f82f5257d38960e580d91e3933c605780651fd23a9c6f18cf09b6702cc00b81b11b6533c60ce83d7129919960328cf1039607240e68f971fb20eec67881cb00ca073c7f58ce70cca50f2678c4a7018a02cc67885629c3300ec93c4db7a4ee06f2678c417015e036401d8db719e1383e3388da89b6f49e44154cf18caa105c05780d900ce0194101819d19e23b5475a8ea71b6e0eec1de8f0126a63b826dbc0c1032a008c0578cf11d6a064c306819d197e36a2678c197032a03040598023002e026c30b8db719e2064c05980170136141430b8e0f0e96199c3014e0f8166005c04d86171b5133c66788da89bc7195c401496d833a25b26dec0b3002e0b5c04c4db980f208a43e24d99808225b606980889053009c00b86151ead105e20b8e6712da390405784a7018a030405980270046005c2eb81771b7220a4331860d0c2e18647348193090a139404d8de31cb639946cc804925e136e60578e4112da105c0bb8e671bf203840328dcf0396195407a80671c32016c3348e690a4636e4101882b101623cc9b383651b7936e64b680651b9e072c20b8e670caa019c70c8e41015e02cc00b8195033a366404d809909de36e471a82d51c520e849a98dbdaabe393a6dcc0e105de016c49a87ce905302bc4b686551bf2105c73380e11052329c3d7482980ca373c0e580f500ce38646dc8203105620a4405881526ce393c1dd92f91bc536e60ce8d991b6f02cc00b8db5832a36ce1ea809889830674993441792da390426086710cee178c73580671c3201946e78db30dda29dc1d093b3082e26fa6d9c0671c3201946e78ca70742270c3d7841786d2105c72744c18dca150472084c1111e24243c8879f152d25b625380c50166158c4b64dad8d5a36ae3aa85a492db399c72081771bf20b4e169865714d10b4e4018a68815f129c06280b305a6158c05743598d7e0bbc06f9391094a00340099508815f0d64057896d1c8238fc2548e4492db02bc1ac896c9b4f37dc6fe84a91bf1365e6cb8e5b1cce12d47354d9793ca398c2548e7492d712a470e442b9b3a12a46cb43579c6612a471c42d386b202bc1698357085637e40b88db4885710ac6d981711bed1ce61508df0885710ac33c81751b4d10ae254896b02e237f21abc2d306b202bc7208e3f1be612a433c8e4485a710ac1ac80af05a6129c0e78357194236bc7208e3f0a5a12a421d8e450ce21ce46d58d951b523d1c0dc83df1e6136ae3f780c50166016c03a80d3008a1fec17d82f50abe)) (q (ReplayFast.packedGroup 6 0x19c70980c10166163409381950bae087420f85cd070e38f41b489b293a7092425380af00ca372c07a84551c8a03e429084a91c7e05340ec85af075e38bc6de8809242e38d4a978ca1004e005c24284870b1a167c35584271c0e011c09381950bae46324dccdbd1012485c12480f908aa39142548e3f015e01946e580f5094e01d400091c71b2a13bc22243af80ca372c0338e13004e005c17780e3110e0ebc8e384ef0909053671a824901f2115472284af00ce0194723866b029a09c45368de313720e1c1f289d29bc709c453680651b96019c709836913a536f671a824901f2115472284af015e01946e580f500ce384c9b386731c8e19ac0a6827114da274e7b68a70900b011c14e8e06882f010403a80f5039625b406987ed0fd2202c3e388cf04de05421c7c0c501664bda124c0f9094e031405984b10966105c06880d90492556c8998efd20c2143c33c855c8493105c06c80db01a203e425884ad094e092487a90f11dce0e3c8264249882e036406880f9095a129c06280b3100a157c2b189d30a1e09224e9c6791d79201625380f90962555c20b80d11df219ec05780651fa203d406c910300ce42dc6ab803b018602cc14e909104421ffc213832b012e0b7497e918c8fff02cc0138017090e02742228697057e201441a82468cf7009c00b85131e49105e057803b259603e425984b1015e00ec25380c5018602cc033806500b600943ef87eb082e556c85d8fd5226638d433c80f50aba13bc280850f225e3bf421f808b1b720afc15e90e6882f1f7440387df01f212c4057806700ca105c71a84551fa242dc07a9367222219ec3ff866b0ce644c23ffc0af01f212c40328fd101ea129c37092170fd600ec013801713a612142c6859f0ffe049a4e9c4ef0a0e142477c80890fff06548c68423299d19ee05780f9096201947e880f500ce42dc3ef92170fba00ec253805b004e005c896807b087e51dc6dc909121ca4bbc355858d0b3e121c09381951b7a145a22ac4551c6919ce0ec84578b5e054a20bc7dd100e03e425884ad015e019488d8fcb01ea105c33c8f8520b216bc478441781f212b4258943d223503e625380c50166105c07c84570ce654f433d4673882e115c07c84a7018a02cc3399129097619ee95391248ce702bc22b841701f200ec253836b224a037478d8457082e02bc0328fcd01ea129c07c836b224a03743ff866b224e07642918de30cf619cc6a980b3002e204c3d783bb07ae0f5480980992892066c77a47ff882e115c25380af01f201947e6836b224a037407a80672166016c4e9912703b2148c6f187ff21e60bbc0de87dd119e01e403b90e30786404a3ffc457082e02bc0328fcd01ea129c01d80f906d6449406e89d3224e07642918de3018202cc20f821d032a38640a985a71c4a16343ff4e25804e005c24486ff0bcd386620b8457094e02bc01d80f900ca3f341b5912501ba03d4404919f242e1f8c093928d0b1a4bbc8474de380ca3f3403390b300b60e1c88782fb06d2249491849d388ae129c07c80651f9a0dac89286e500ce42cc3108271100629b46f189d307ca0da41c389b893a743cc0f8910f083e274c209926d0f21378e22b84a701f2019c06280c1062a0a8c97785cd28f111160598027002e026c242819508890e3e37080c50166005c1c7850f280136d616580868ccb0bbc06d8f8888af05dc07c4455894e0dae06280b3254d0b7e16f84b70972456216fd1470976452a07cc417015e03e482d82df20a2115433282dd06d6115c67f84a7018a02cc25d90751c1e1572332c0b3002e02741b5c36b08af0a8483c445580ca3e9c07a8067207e00ec253805b004e005c760807501a2115c33287ed011213bc14d9031251a08843ef87c5242e1154093906b0b1a1212332cec101a2386222bcec101a201947d38067207e00ec75a845720ca15ce0eb897a88af0f0c8248457058e0a6c818445780ce40fc11482f501a24a1415842df815e019407c8fa701ea019c81f905b082e06f417787dd1086201c9b3906505be115c7608eb5078650ec8244457815e105c07c905b05be0654033903f037a1f9442882ef01b602cc00b8099057e0c621b5c4bb097241d4287906a85bf01947d380f5022a019c81f81bd0fba201c9b390650fbe20c490b87eb01b600ec25381270b1a0b7c83a836b20d612e422c845720f20224760829f206251dc03d892b0a0a41ca1b5c027002e1214277850f01123b0216fc067207e036c25380b3004e005c2a084b70976408483c92ef090a122481884ef0d2e088404482471d820afc1608513013241241e181f387ae06fa07cc0af082e00ec253806700ca036433281f306d60b7c05480ab039607347e68fbb1fd23f1c25b84bb09a606f47ee8fed0fba1f7c3f3879f2446485c45085730b1a049c00780f904ea52442eb8a6c8ae7009c00b848509de153216fc417015e036401d84a700ce01942b9912521963fa488280f505be06f22b9c417015e036401d84d31e3911162c6812686d707cc20b80d9015e00ec032836b09a611147828fcc888b0dac2698417097607cc05780d900763c1422244d38caa378a222c06505423fb21b5c1f30cca105c057912500ca3fa40e580f501b200ec25392cb05bf3c743ee87df0caa201c90b88f1024e169c2c683b70bcd0ad60e580f501b200ec02d87dd0fbe) (q (ReplayFast.packedGroup 6 0x2bc059805b002e274c25484d31c9a289c1018195032e02646f082bf0786389c114884985622124a3e4a27839603d402d896b00f201dc71383c31bc1274e0bb8da7081a1f4c17780df1b2e1e7c0e580f5094e016c72f8e5308760124a76896b0fe636e471686cb0406195421346cb832e53aa213c0f5110e233c2d387fd084d16ee07c82250fa617ac1ab82ef029a05dc6d380df0396365c05780f500b601d4020819d12d6080c100865509a6102c2068e5f1ca610ec1b988cf082e1ff422c812686e732ac06280c3018214bc2968e771ce6501c94586cf0d960dcc32885bb0eb525ae41588271016233c249c49302a517ae112814d01f217ac1508d968fa7019c4b58e168bd70a842f58227894e031405985630ce219dc11345eb995e12ac65242b5818602cc1d8832a844f030c05984250f5e0f541954225829a05dc07c80af094e12b425982b5044a089c1c790710bd60a8482745eb80ce0e3c81e80f5018a02cc0de87dd100e19cc985906e844f089415a80f9096612b4057803b029a05dc2538067044e411481e8eb9053e1ffc068902709de0a847c79038844f089407c80af0076053407a8227096605dc02d82a11d8e03444e9829b2069089e11282b5029a05dc07c80af044e17ac06880db1d7517ae25387ff09de05dc07a80c501661f4c0de87dd100e19cc2f5930b1d891ffe06280b3004e005c797855c8bd706f43ef87eb007617ac04547d3896600ec07a805b1d76415c4e9829f205517ae07a81bd0fba201c9b387df0fd612cc01d805b13a60224161819b0bd60a7c80090690786412a2f5d02d20520f0c7fd4227844a03e425984ad015e00ec0a6817701ea016c8388ebf01a2274c14f902e844b0ad407c84b3095a02bc0a684a7018a02cc02d82250fa6158c0e580d9007603d401380170caa199c2eb87ff0bd6121427784c1044e19cc78b82a11ddd17ae0e580f50bd6202c4158203033a3c1c1508ee88fff03641c792af0bd719cc80b9152844b036415a80f9096612b4057803b01ea129c03385fb0cce175c2e785e3044a089c339838f218d089e06c92ae844b199c32a81cb015e03d407c8067044a3b4c863819d244219ca112c6670caa072c05780f501f2129c033805b004e005c24284ef0a0211143ff92ef09823b5c76d8ec90a4e10fc2d7867314962024408879111261f14446890309aa089c11288f90bd61da447b47ff81ea3b7486d896d26fe19ca222c07500f63b5a213cdbd024d0ad607c80af007605340bb8427144e036415a87ff259612c42568067218a00ec07a84a7018a03043ee87df100e21ec90b867311e2111486a85a7091e124c27785090c96434c2f484d48fff036425684b10076016c3e98de30ffe4b2c6df87ff00b61f4c25384b1007603d43ee87df100e485c4788445091e14241509109211601eca3b47ff81b212cc25884ad007603d4253805b22a2428c96582210fba1f7c3ff88070a1223c48af848f00f61f126f1c05b0fa612c4259829f053644323e9c1cb01b203d40de82ef0fba4944403922311e2125c249938e856b12c425987d3056a0a7c78a42b5896612c403382b5053e435a15ac24101b200ec25382b48fa7036425984b1007603d4033805b0fa6378c86b89d321451f4e06c84b1018a0304766928d0fba201c33988f10fa63c4a6f1c79f01b2129c01d80f5033a4b2c3ee87df100e485c47881270b4e36f62c685e6856b4b2c0ce80750396036401d80f500b61f743ef87e3056a201c90b882d05de0bec479812504020d9c98b49d380ea274a513c4a7095a12c4259803b01ea019c02d9021208241fc5138ec300ea034414f903313a708844e9928d091e50fa513ca27053e40ca513c067208200ec02d82210ffe1424150907d20a601ec21f943f0379274e110807501a24a343ee8807244651dc0a98491015209da22ac7910ad61f5a213c4b1095a05dc25380c50182009c01184270c1a185c41486190cc6064c272906d229e406c8a685af0bda4c1a213c5d70caa129c25684b1096605dc213845513a60a848a849d3894e12c425980b300ce005c15090d720fe274c0ca819d1e2a4ffc04c829b22be0b54851807b0a4e3c9c87749d38396036401d8f1c9373287c24b8a26900b263c24b899c88ab00ec0598067004e005c829910d220242b406c81cb09124bbc34b908b251a088478e87df032a06744188eed2532091a213c3b101b6195425984b1007605dc07a806725961f744038673084e435c83f8d7d22c24d9c0e58f1d0cd21ebc8a1819707764092213c5d702ee0a7c06d803b25961f74911880701ea129c03384550dc2109a22ac4b1095a4314836909905de1152213c0f501b600ec96587dd100e19cc3ef87eb2446195425884a700ce009c00b848509de109ca7f90d503963c744b68669032e3b643d78db32015109e06d84b105de4d9c402842706ca23b49a69032900b12c4833909708ab23c4110849704ed109e06180c108110ebe2c5875a84930e844e1414d81f202bc25380650492372c07a84551c8a12a4290952f1c7e05340ec85af075e38bc40289d309de26e412484a7015e01946e580f508aa391407c8521095238fc0a681d90b5e0ebc7178dbd1012485c3f58e352a5e019c7098ca1018602cc02d8de325de381c11087c5087e390c2838509084e365406b93390115378e0328dcb01ea) (ReplayFast.packedGroup 6 0x16c4978a4b0e72054a213c0f9015e053411283570856089c257852102ee03d402d84270b4e17342e98663039603842698153126229b439cc80b1536221c41582ef040e1b2e3ea87908cc7129c29080f5018a030c02d8dfb23a201ec21f92ef1bd6011c1108015111a51d425292891c05109e07c80af029a08941ab842b044e14840bb80f5084e37ec8e8807b0926200c2a381d90b5e221c1778738892705340bb822501f203140608a3b0b5e19446ff442781f202bc0a6822506ae10ac169822782ee03d4253806700b6009c00b866300ea01041138e6d1c3a37f4293843f03960674069841709de12142c685d70bba049c21387fd100e1f0413788f2844f198c25386e108a605dc3ff84ef044e010407a8067092637b470d80d312da149c21f88010fda1fa4405881310f619ccaa584d489270214253805b082e37c46fd946d05de149c21f849303b21b2a249c05b082e0104042807501ea48c424983690fd636e46fa80891bde0f0ca884417808201d407a81cb01a6105c4b6466382ee03d425380c50182019c02d8663071e1ffc6cd8d8d1b1e13bc03d8527087e072c4968d9301be0bbc3e984930b4e16bc4498d9f09aa24ce33385e90c9524b625386e1044d198e253817701ea019c7368e1d1bfa3674293843f0396198c71c892d02a6204444684a50d7e0a8473a492d8b4e16bc73995450cf61b84495c66912561eba331c4a70cf6072c736852700f6019c70e86e101ea016c06f82ef0fa625ac91885a70b5e0d941b48e731ca6551432a955f0406065c3d783bb1bcd18fe6d987ae885710ac49644c18a8a29a2215c4a706ae10ac112814d02ee02bc07a80f900ce016c27785090c7e24cc33184c11c3a37f40e5819d01a6366420bc7ed0fd6202c2498153015a123c20b44c1815e0104112814d02ee035c15091d10396134c2604663844a053433180f8926701d4331cd9d095e0a846d0463f86ae1424253842b044a05340bb80f9004e005c31f80751b3a363425784d31b4224c42eb85cf091224bc24b86f7126518fe1ab85090a0e13bc253842b044a05340bb80f9015e045406080230cc637f46f88d8d0a42474407189d303b207446ff8ddb0bfe18fc0e2819293a701040338ded05de016c55582cb13a5198e1ab850909de129c2158225029a05dc05780f501f20304033805b0046072c2dd8d9d1b1e364c29080e109a60bbc3e9896b0b5e080c6cf81952a2217ae2ff81928b77072c11280af01ea03e4033805b008206740698d9909821fac26984931c3a0bbc71c442b8a021ffa1abc225029a02bc07c85eb06ae198c215943c8a0717142f3442b82ee10ac2dd80f50caa199c513843b0092140c4964d8b8ebe383a281c1cb09de141428180a30a5a13046cf450380ce016c2818e11082e364a281c1cb01ea019c06f84c11b1e140c6cf4a278396019c70b8e331cc20bbc06f85af0a5a221a496c0c5004e139a2ddc0f5094e02cc0338017192e37b46f882ef0b7617ec3338dff03b214b42d7888728da1414a0045bb818a02cc2dd46cb9bfe199c2fd466381f208941ab842b0bd605340bb80af01ea019c02d86630d96149c21f892d1c2e37dc7198e4d05de072c06f92d8925b03d4033805b009212ac4968ded1c0237d49b388090f8a08844e9c29f1bd524b6255804901ea019c02d892d1c62384471d936710121f14110829f1c0924b60e584ab009203d408a84a7018a0304059806700b6037c4968e211c2a1e7c20682f10fa625ac2d385af040e080470f8655033a15742f3864b1b1e14449f9492d81be072c07a805b05de492c91887c706d2088472b829f1c111b2e253806700b637ec70d8e371ca2072c06f82ef081a25ac10386550bf5198e07c822506ae10ac2f5814d02ee02bc07a806700b6198c6fd8e1b1cba38dc0e5843b0092037c1778493102a36e471583c31e423792331c14d01f208941ab85eb015e149c33186cb12571eac3d380b3002e0f54a7846cb8f5a10ac0bb80f5094e031405980670a32157433385d70d96385c7198e6105de16bc6fb87d38396037c44346cb8f5a14641dd81152a2206ec4a18459127d198e07c814d044a0d5c21585eb02ee02bc29380f500ce50f43338e0f195a325c64d8c9f0a0707642d780df05de221a215c42b06e601ec25380c50166140c2828ca90b77383c2b1450386e6129c06280b30aba24ac2eb8e0f125a1164652442b86e601dc03d8075094e03140598c8f1b16366c2818da90ac50dce03b807500f20dcc6c583bd1b210dce03b807b0166005c6d994010a0a37921abc22501f20dcc1ab807500ee10ac6d98de7095237821abc0f9044a1f4c2f5835705de05340bb8da701be072c6cb80af01ea016c4b584930cc605340bb82251b4e17ac07c835701be072c29084d30b76081a331c05b1cbe10ec02487c50442382a249c80909261fca1b9c0f9044a1f4c2f5835705de05340bb8da701be072c05780f500b6198c1b984d3040e25ac1d8892686e71f4c17781771b4e037c07a837326ce0da41fac80f10da0fd21b9ce5f009210ec6cb81771b4e1f4c72983b1039603d402d892712d6081c10086550d960dcc7168db90fe5198e11285eb01f20d5c6cb814d02ee369c205840d0b7614842968cab1ca639cc1b986690cc61eba2ddc2250bd603e41ab814d02ee369c20685bb08561f4c17780df0396))))) (q (q (q (ReplayFast.packedGroup 6 0x38c18d4d9b81ba513a6ccc1d92701364e29793689b230bec8ca491781ba245a2a6c76b0a99130e2a084c29b1f010c78c49e5896627926c6c1d529dd3626297947299e31b9ca304ce581ae4c6a668c30528d1321e0f194788bef15c42fb4bd181ae4cfa54dc0e1121d241e06f890691ff149c47f48fb85f223ea47cc06311f123d601c88f4900b184c40247fd8c1e1ff2212c51f08490b4e0f482d2947707a42f5496d808225b22b7c61f0add289e1ec9412941f0fac8ef49d383de4a2a4dcc613141d25ae1d393e291e7017c47948e981a223a23e7c3390f9d25361ef94ae926304dca16409d900224ac04e492d89d2139c22693c69257007400f8897857a032c27348298d8618fa402c1890c0d200e0c486050eb20f32400c0b701720af401984e68fff14f418680cc8ffb062421e47db867e0e223e7c3d3078d1f0e3fa8001001a515a3a2d37504f11cf63ab86de8e73036c31f47338eb20e32398d21b00d51b8619c83d3079119ee21d84a08ce30b0493a46638a764b9231fd3750f8517ee29e81ef0c9d16ee11494e48b6f014c0a445ad863a09aa2d4c59f18ea1c5c5ff459f8e261c445fb454d8ad216da269c7750ed61dc464344c389620b7a260c3cd05a246a2249c121283112465ea945d17a1123e40681548887088417d8274887b15ec302442b8d2a00d2213c76724121eca212c43d09e213521c7c40907a20f321b9c23723710b4e29c85ff0c9d08b60f58408837b08bc146414d8e62032c399411f8e36152a07cd283030102be3619500802b019400a814d01f2047c05781bd02ee370a0dec4a7018a02cc2b184b100ca05dc7d440af823e019400a814d01f202bc253806705a600ec25884b3045a13bc0de85fb1f7a3fd475582a112da36dc7e441bd845a129c06280b30ac613bc06c84b30962019406280c100ce016c2138fbd1fea14241508ff11f9201ec293843f05de06f43ee887b119e13540e785e90c9e3fca116c4a701b212cc258803b00ca03140598067004e005c2ae84271f7a3fd424386970d560a847d98fc904424a343ef87eb106208b412393031d550d6630f81c485a70054032811f287a0b4c6e9422d833a36d208fc015029a03e405784a7023e08b425683591c1e01943708ce486b3199c33c806506b20dcc0e481cd039e3e641dd8fda86e701947d581d503b63e441dd8fa286b312cc256803b0cce19e403284a700ce016c1ac8fa51f3a3eb47d5838f054214b474e8f9f00ea0344177922a86b312cc2568667094e019c032805b01b20d64a3883731fc23ee47f18ea50a5a0a846d98fc51f2a0bbc0de807724510dce032806700b60e3c2808eaf1d3e3ab475482a10a5a01ec6788ea086b3036401d8655033a3c72116c11f0cce19e4032801501f202bc2538c931b8637542618e0f06b20dcc1168d8886b314b403280b3002e0e3ca008db31b9a13bc2828dc10876374407b81970bda135444b817e845b019400a811f01f2053433c86671baa130c2968dc30ce21954057804101a606742158dd7045a0afc992422d802a01940338dc701f21afc2968c93029a030c059822d1b8a55546e48425065508b600a806500ce371c07c86bf0a5a053402d829b1b920d6417795090b5a16a43fb922f066a08b43a2882d0fb20814206836e885701940338dc700b60a846e482ef0fe61fac6da829f1b89047e03280150856374c0a680f9084e02bca9284a70caa0194013801702ee175c2e78dc3090a4bbc2778dc5023e0a846e4411f80ca019c6e38221008e1484177848f2446047c221448f81c24bd2221c05b244609dc35b8497137224bc3e083ab02362012215c4a701f200542138065029a02bc0618067004e005c012803b096212cc7fa8fbd02ee3ea406c85d709124bbc34b8fb304424a343ef8831048e0afc1508fc905820af47e1442780ca368c25684b11fbd105e30d85a486af1d2c3a385c484df06a404d42278ad61642112c7db0f65047e2488276802b02bc07a814d01f2129c0338027002e05dc11283570dc210ac113801500ea021402080d7023e09bc3d288290b3e3cb424292ef2a9a13bc30f9511129a02246f68dfb1bd61fa421f947684df02bc07c814d02ee08942158357044e005408f80d7010a01d42908541094e0a8420b85d7098216ec6f8826f03b2274a20bc027002e145c242426f815e03e40a6822506ae10ac11385d70b9a1cf4249411f895e019c02d91d11c4239c427a8416802b03e4057814d044a0d5c2158227095e14842a0817700ce00542218ded1c36363c71084d300f6047c1508e10823f019c0bb8ded039603d408f8153110e202c1788cd11056385410181970786377208fc4a70cf6019c37080c50182169c2d78e1f1256194200ac0af01f2053411283570856089c253817701ea016c21385d7002a37ec8e8866300f610fc97782a1092e37ac6f8804704420bbc9b04015894e0d5c0138017084e175c24284ef015e03e40a682250856089c2a088290a2e178c2e78655095e148437080f50e7216bc00a811f00f601dc7378de50cd218fa08fc0e10396148402d87ce802b03e405780f5029a08941ab842b044e148425784270b9e178c2538027002e175c2428739091e03840e5865500b602942a68811105e23cc101826f002a047c08e83ab1315153607c80e109de195429088a10a991ce607081cb0caa) (ReplayFast.packedGroup 6 0x32c0648033006211342278447057a40743d6861d1ea1406e359901b0d593fd630d847b1fea13b4226844f203b169435986ad022a406e12086e51e6b3cd41a94ff588f6186c299851b09ba02e476e87610106406c2d28115009a3fd4a788099026206aca3f8034a03711ec30d85330a363b7404187550d66013c12791689ebb0cbc23d93d70d5a09043728f5c9da72fcc38d8b0a92e31d9c0fe878f1206243440e8879273a105416789711da50a261448405070d308e3128c228fb70e943ed501987d6497a80bc7830d2a1d6a617c6310c4a30ba792c61b01063c9401a84470a3606ac2d2500f879a0f2418582bca01b0cbc92e500b8a8a1962804c1151e8138d60fe8e34a00b18c46155001a4d61e3a7fdc691049e1aba7fac74f0eca4f5c3c782411cdd3fce3c0875a9da707f43b3878f1206242c486881d119a21e46ed939d0cb619848eb811d0a4618bc06b8ed29fe30cfc20283c69fdb037caaa4b698e262da27f4c625117a246c9e18fe7a3fa05ec9e74fe38eba0cfc3bf875a9c5338a415e47d58faa1e32581c71516053f868d992689fbf0faca9a4f91862a3e427eec61f23fd3d1e7a3878a9c531a447144fd988ba16427eac05709113f1e48e8fc58e421dbc3d94fc3865e23dc8fb4f89850e3e227dec0cb00660af27ddc7470e921b627a8c1931ea20f2a7dcd4990b313ece31487b29f631dfc1cf83889f5b125c375878f1212236c3624fa983e24e927d3c32f0eee1f42716c6850e4238b27d2c6b50d5e11fc9e24afd95fa3e9438c8c109f4b1c5457ecafd0e222bfa7d1c1fd0829398646688b7115a1dc42b486291cc13e561eb861109be062440186050eaa1d648d483c90d660c2c28482bd03823e5401294449f3b1d5c8d44f97867e1e0c1c64f8584821aba75fc5691d7e474a565c68d0f063e12550caa10e223e5a550caa115953e661228f4f9e9e45aa7cbc71915492a8638a8aa09f2b023410781c096a70dcc58441a5810a0692584c39b0fb52b7e38a8b0895bb2b7456f871916a53e460f884149f1f0e8c3d04add8e221c5456e4afb865e0d32401c61307ae200a56dc44d29cd24b6389871515f524ae1e88e30912f1c543898ada813b225c495809d06e6020c49683d70312070406580c909c6466c30281c3238608ec3a8816902e208441c684089f1b14ec0664f8b87a20cfc1fe83c89f131e0c3ed4f87822a3b02600cb170e36300244bc02f0062225a59ccadf0e362ce27c0c1211d813dee1978f7a91b31c4c3888be091af235c46c885d115a3e041a84f85850e1b7a760d49b1d813ad61f58eb49f073df462e871717e53e063a185969efb1c4c3888bf09ef709041a64f798e9e1ab27bac589032218127b9c08505d13dbe8f585969ed718a48f14f6388be46ba7b0c7810db13d7e19f94349ebb49849344f578dca3db27aac25b05c13d460c993309e9f0cbc9304f4d889a04448cd84ec9e932a3c3888a789e8f240c45d91629e8714cc2b14e1d87b638727a0ce6f0f1d3cfe09880349e7b06140e14f379ce2219271dcc8b18a638ec61d4f35a3f21e42799c4ed0a66146a797c12d25cd3c9e06484088acb196c2b2878a984718a46114f258c3611f49de4f218ece4e5278ecbd90e222f4a70bce1719113c6600a8a009e2f00544ff49c7802a271a78ac3eb28b13c4e45d93c89db3025c1f18ed90f2131263908c489e1b1c446264f098e2231f2783c4730add155e2ab80cc9e0b0f8c04b8de29dbb009c76e47b98eba1ee2780c58300693bbe93e878e9dc315ac7704eed8ee60fac3da4eeb84120332774c2870db93b863c78903114e22ec2c99393022a05ec0e14edd818a13b276dc44f09d93b6630f89031216229c46693b69daf1a143b4956c847b08f411886ae9dab1d9c9cc8e6c9da70fb45554ecda3aa1ed237ac4730de93b260fd92ac9d8f0e2c762c1e51d8704240c94ec18f1e36ce4818857114e36ca75fd4970b253aee22986b29d7303b42b14eb590b2474a757c9050f213a86379868d1d413ab60fe81a49d571bfc6f34ea9a78239b252ac6f314a93a9e3cf8df29bc70c8c6f14ea5880e0e2a750c77b0db13a7e56a812118353a763908bd69cef1c846324e738e42305a738c72116b139be53e89029cdb15aca604e39824238e2730c5910b6612a432c4e5f8b0a1d6a72bc56b1cae4e4a72ed4c11caf47342c84e5187ca3db271dc6311ed938e60fe91d32852105271bc0e3255938d620a926d0f19386e2b48e1a9c2b15a470a4e33a40a1662718c75d282138b624b86c49c571a14390870e9c5308c43594e27824247d2712c45d235d3886456890b24d1387619182e89c37048470a4e198dee1aba70bc71118f538563b592069c231c446194e0b88ea146a704d4dd23e936966d2916a9c0b11fc701c2670d6537f656b8121183d37ee0ee80cc9beb11fc28d4df18d7e109a6f7c25b0d6537b61ce83869bd700544c24de784b61ad26f2c25b0d5d378e12d82e89bc304846d8cdb10b31279e00a89e69bbb04846ed91cf0b31376e0fe819e9baf1bec36e4dd39b8a2ec26e8c103029137360fe8bb29b9336fc56a4dc58e222e9a6e1c1dd0439370619282e89b7f1c445664dbd99360da46494db98e22317a6dbc711182536d65ac872116c136ce8f585929b532d543888b5c9b4f03749804da380ae4d926d0c0dd2469367e03a94f29b3b)) (q (ReplayFast.packedGroup 6 0x3f763c8890110be2db4770c32f0eda0db25a5c3c11e7e0ffc2c58a510dca060c0c4807f0c3e1d7c35982410e021bdc1278b452096160c3ad87651fba1144282861f07ae377479f8423038a04541f284cf0312187c04683d720ae2d7459e8b5f1e6e3b845a550579e6a40727eec61f1fba145426e80cc94a306140c1818900fe1a44347919b14a2412a829c7570d22403a60ec3d707920f2c01083451f792c0e5818c1ca07b019c1555029835606a40bc458b87ae162c0c4808d1f2a3aa430f8651205240f2754c0bb1d5140f629a84df0a293e567ca8804a05714e4328458b811a162c814c4730bcd008603f8021209d08f611e8fbc9feb41141e34fbda0ae412a79fc7bf1bb93c4e03f802b201d3b76127904a9cbb03b47ee4b4581662d124cace5d20d2146a2c5cddd011a26543df8f3f0c3e3ccc2c586f504223ef43c38f132056019476e851507620f5c0bc84cb03561ab43ab900e9e7f1a3c8164f138c3e3ccc2c5807d012640ac8254e5d8c3e0f5c28c85150352158c06591c297031d9c3b6876917012d160628edd0ac614524cbc691049e1aca2c5c3d70eaa1d642c586b3030a46a24cac08d0bcd1ff64cb899520950236814808c842b377457c409da4e6188c789408d813a18741eb808d0af652543fe81890b4a18843048ea90262050c0a285390ca2172c2df902b15f2403c2709045135224544d3408d842a023457c4b3f967e2d2c3118b44967f18a43128b3e811b18746ee8e5d1fea46dc28c8143011a17642b18799018a40f4356421595f2407430e90530af216942e48ddd0f7e085479f86ad0dca4f5c04e81450dee419a10ad20b042a146428d8f3320d313742b14f3f8c3a15e42d28143207a008479f5067853a0a7c21783e516ba419679b8b60a0c32d4c5a64f3f8c3a15e42d2814302621a443478f3f23360304528c64f14a1415e06182bca0a72be46ee87bf0c3a0f5c09c82110b4a0d640df875527ae1ab47de942f053e05e27dec39d1f79413e1e483cb01024112826c07f01020f2a825c3d7208a00d40c2900ea09302e43255045868a0d1c01a503f80fe01f40e1503d8c3a1a3c79f807d1e6540e609c85a49e673ccc28c50358a6613b2819c0e90ac540c618082bca05b1c04356409d963602742bd861d031218243fe8539206216941eb94951d5219442df902b022a172c80e900f065a40b248ad00f0eae138435680350dca030c93491c312020f9448a503188f640be22384e6a05b1d9c92e502b8ebe0d14348875a813b027458dcc8b0e2a2c6a04ec09d205311ec57cd4d90e261c5457c502780be490215dc54517b1027680f809d203a0aec812cc530e2a2c1a15dc61d0ebe0f5c3d78ff5028625e431282baa03b3224600c715163124b64968c00857709c479f9402813b407c04e861d07ae1d7c3c487af0f7e407415d94d920471c4c5f742bb8c3a0aec28c4f5d8e2a2b9252bc1f1085d0aee049807d14ae0aec79f8f5d16e5407630e83d70c4a1d9c3c789031202215c45d91710f6e0f9475a85f102f60f243ac875720393ad62b387431d69407e5a98c689f3b549c3da4b0987fa2c2279fc61d0eaa1a443478f3f0b4938a63568f9d0d690aee03e861d1f16509c0d58e290b4a0aec8b44ff58b4a1e64a054fbd9f16509c1fe81a91c520c042174af58e2a1c4c57a409d87ae020c04e853905a6193c754c0c703de470a6eec75f22fd027604e87fd1f7a377472e94d49bbb3ef458d8fbd013a1ff430e83d70ebe2c649268ddd15ca3aa4a6a4fbd8e2a027272ec61d07ae1d7c23d8e5d0f5e1e643564f258c52109a75ad1ed0b493776a138ddd09d23ef42754ea99eba39763aa8ff49bbb11ec76e8f8b284e061471480b701960aec276844d089e3c943568c818996158a5a9c71516192a360bd85f48fb70ff4a13878516a50a2637c94b4813b38eca6c809d0fb6114c14484cf0a0e31a460d8c8b1cba3a7c56a8a8d191232040fe8ddd1ed605eca078c3a951b1e24546409d8fb6111c2298289099e02747ca8c691cbb306c6458c530ad6397204ec4eb0c2602744014a8d95aa3e0464447dba9b231a454687db0512184460d8c8b1cda32244958ad51d3e2ec40fe8eb517063daca638c3a9cdb306c74f8ec0990324ac5d84a8d8fb60a242678c691916306c74f8ea918a51f6e3ed89718c26200c7ca809c8fb70a244b894d918d20f5c3af861f0f5e306c3ed87bb19111f6e64587bf14aa0f5c2678c53176231fc3128e6d0ede22fc48e87b7141e0f945c1833f0efe0f1c1b987da92e30a2463484cf1836314c76a8c8a85130a242ee8c88851338ec64087fd0c1e15ec302817b1eea536404184e118d2183c2bd847b0b4a13bc6458ad512e204f4546847b006a05d43488f5d151a2e0c5d89427027a05ac7148289006932066408e3b203e11ec810c44709d5407e6348c53099e32246458a550bb2172c3128c7f17b230ec3b784970ae2458c2d9901b916a22f2640cc811c753d4663a86ed17b138ee63a8719162932067a88e3b09d213ac0648031089a113c22383d10d661ab412086e50dee407430e819323520cb493092690f1a1da46404e3b8c3611ec1e88e3b0b4a045480d8ff58c3611ec2d28edd0eae1a44227900f09da040c06485331e4a064a71dc47b07a21d543ac857d0af21ab427686e5019638a41e383e51c753d467fa84e909d6) (q (ReplayFast.packedGroup 6 0x426e5c0878aa13315ac2b48c26a12f1ef49ee508b860a1022841ce7706b541f61f5840e8ab3117c2ac46418c8226e2837cb19048a2d7a807c7711f2a1eca402c405080e2012789c7710c6215c4a2a87b2977302e4329480587ae3c4c0468189201e46fc01280cd09be190c402455988ba2ee22a9c5590aa60332832c709169941861f58a92a0a71894901504b89920a9a349c7810eb610ae349842aa07b1a54825501ba02e00d27f3d1c522e215c431885b50f6e052ca984fc38c623cfa7dec46b0b493e5693285b49eb315ac79fc903120222ec8b88fe70be13c8692f8f2112353aa6a5489009cef093412e80349cbb1e0c1438e3b8d261b7a63bc78520792c46588871518ed38a69378548962b1c643888b1498d721ec3f44b178e321c4458b484985da21225a6c76d1f852d16a4b85968aa315c42a885f095bf2b7c62e4b0387ca2a4e3b885710c6251543db4a6d81260d62532ce7718dd29460bd81be92ab50743db428987660a22046c08d125b38ec38a8711161d24564aa865a8ffb18943148c268f37283c8ea8afa8aaf11741134551a03616d226ec5390c9510762a88556842b188c32d408d811a13720a0c0b90ca102360468189028210747ca821502832be4046818907ae0ce48d4919d201e00943fe8ddd02821e6c80e47fd87ae02340c490530f12107419c91a9201e00943fe8af8912f45d43c747fd87ae0ce41b0811502821acc37284531eb11bf63b5939a842b085459c458381921572228c01513f1023657c8ddd011a1e2420e833922ee1efa11ec58308a102360468215047a1ff45a68c6b14ca1bf40a08af88ffb08f4046821515f211cc6ee87db112e107454987fc912f1eec48a423d811a085444b892d0fb608f420e8a6d0ffb1c040a0423d9bba11cc1eb86fd0f7638a4356807f0d221a3c11e87fc925b2bd444bc897125a107419c9176925b17940464897811a085444b84731bba1f6c3df891587ae1bf471486ad0d6a01fc0c281830d1e29445818fbd167e09c244bc92d042a225c1eb8339075a4e9a1a2c25f0d610236046841d067245dc1a248bf8b061d6a1ccc4cf0a290d160468f3f15f105061eb83391cba06140a08f1316061ab4357846d2305023637f8215117e0d1430f87db291e2d14236823d20c2023421183450c3e523c5a28453204a15ac2c888a523962c6c3128b5304e205ec48a423d847a0f5c19c87cf079a079c0c28fbd233a3e941cc80251d513ef612a8fbd23050d1610a83449f7b54dc754c3d706723c4c01a8fbd018610243e74141828209a41b04971a79646ba45fc2150f7637741a2d1dd167108561a4841d068a1eec10a458b80a2070a1a2c41d011a0f5c837858b0c2606244b886211d5209c448a88bf1f8e1d643048083068922fe0c483d720c9162e837858b117d407e1db87a0917f22fc57c4c1da97a1ab245fd07d20de407c841808d0fb622fc60e5083a0fa41bc80f808d07ae0cfc72e88bf82f622fa5a2c7db0c3e2d1458186aca0ff0a4436f507da0de407c83e841c8b172be420e877b0d1a187c3ed86f50d5a523c2c5507da0fe2be404687db183a05ec2118b1b204a18945a9926720f930761eb8e29122a11b460e507f95f20f5c19f8e5d02f61f6c789808d08462c6c812862516a609c445e8b0311521ab422982269f8f0f34a0483c8917f108c58d90250e2a2d4c3128b13117e3f1a83ecb83141e2ec283ac6ff298941ce0bb928ea0cb0cfc72e4345a0a60d148324c1d8182030c2048c1ca0df1bfc20e4f959f2a188413886ff122b187c1eb8e2908e611fca478914a0db0c041e350698a72139a833c459235d25c60c4861312e2181a832d3fd27be18221a2ce5d1c520d141a394bca0af1e0436f504b85021b7a81ec3a1240140a611890309fbb0e749ea4f458eda48141134edda3661e3a59cc89716713b4e00e80330909397682991a90d5d37d63af868d2865107620e8af896a715aca464af595ea3b4a5a5c2610d692c0e348868f2095162e236858a922b0f5c82986ad0d5e11b48d5904a8faf11b4359458b8dee545476e86ae89bb0234211cc1b0e2a2c0220ec3d70fae414c20e84732059107679f87d7237a187c2c58ddd07ae523c20e89b90b02537c32386210c12158c2708995183a0ffc21180cd0382142480e8023004a245478c441d8c3e3cfca4787d71f16377404683d70fb6107437286f716061374229846d183a108c0df8115203a2e047a2878a89bb187ca4787db083a46f41eb90530d662d148d4829f053a1d6482284dd042210ba26ec3ff0802033426e845096072c0c80e441d87ae414c6ee86ad0d5e11b48d48c1d208a1074210903c96071b9437b8b02932b187c0498df48faf187c79f858b00fe06240c287db14a21f5c35786ad08da11cc127919b209613b403280b30ac6145c1d890288fb7187c00f809308fe3cca3ebc6e503123cfc2c5808d14a21f5c4ca84530dee1f6c80e8b0317021e2c48188a7044e4092581cb031636306c73984270c4a302a581cb53181926560c4807f0c3e1acc380829f053a093c5a2842f209606a472e89948faf162c52886e51e7e377404683e5083a10845a5845308da11cc35586f7054609b43eb8b5d20ca40723ebc3fd07820f0c1f28189160640745c0878b1202217c3eb8ee10ad62dca581cb0300fe279c825823f04da3f723ebc7d70f21) (ReplayFast.packedGroup 6 0x29a44b78e7b218e28ac52382018f121e1c35b840b0eca1e3c2b489031202242c4539171238a233473091f5235e47f46f485b30cb2196c090843b039a14bc1004e7b9cf628ca100c0e10402489c24f4e7b8ea24f347c08962933b26745264ded80ce01946f64e699cd21b0c73d50db8242474a490d3cd1241435607f80f50b25433600a85db13d13fe653492fd002a4c6c7fc8a710c42109c4b787650ea24f344a390c726160cbc4c2925ca18f019c03292ee9ff325bc534916f1206229c97e8015263618a45388621084e1d449e68963218e47d47fc50c782423fe62ed8a329e5b176c4cec065146647d408a812102f208444b149858242176c50f497f8ad216ca3e0c9031202242c45388cd235e196c01f80d900d61f743e083350d0e1f42213c96f14d24bf44c780c5018219444d48629084e019c86680651fd6480c8938369073a25fa213ca6925fa263c4d48629018a0304328896f0f12019c032899d1c3e3efc4c290db084e14bc03380651f7e387c4c78deb25ea132c264839d21aa431c3c380dd0d6e4dda4c2c98f0b561e2437284b3130a263c4d486290bb63cb44c5499d8eca019c6f8899d0f0625fc8a885ab1ff21b9436e92538e3e08927fcc0651ff21bec6f54df18d8637c28a8d20306d23aa48b74f7780ca0da47e9496fa5fa29a44b789a7131e09c431489a892c3019408a812102f208444b04a5b81b20804929806a943b4a2c70f496fa5fa4c744b78a4b145e15a4534893708161d9406280c100ce016c01180170ca22a7c98b8f7714b6179c2538f2d0996132450e87b70f660bfc6dd88c91196229c45d88b523ea2d4ca6085b50b66048c0e8852722a2387c86a80dd241928762b480651232247445388bb119a16448fa8b532982196432d8115024205ec27881f112c228740bc83dd0c3e41ca8a8c7650f6e1ecc1b486c313861e0c5434f7794d24c744b78a9f25fa4c5c06280c10ca2292c5178569126e102c3b2875100b6008c00b85e71e5a132495f87b70f6636ec8a888c89b770bfc32c865b0a4a03840e687f7119e20b43ee8201032a04840a48dbb25163dda95fc91922a3229c8fa8121279a2582796cf2d1232247445388cd0b224afc32c4f2d8eca019c03287b70f660f9438f86dd1bda1e1a4b7d2fd04e21eec3cb85e514e21d1c534931b12de533a6cbc4ad22a125be3a787470f5a3cb430894230d5a365c4b782df098627948a84a7194d229c43148625146d4c7697e8a69002a27fc13885d9263727a43148a0093ff00542ed89fea62f2a7c3148a4aa61726cc31489c4a61318944f5530782421662981c5d11e2d4c062e889aea5fb00542e889f8a5ef1e0c1ca9518a5eb019c85985af21714bc61208f34a5df0ff46f652e79c261b0c72052d98c1e1eba966cdab0d654afe229854109994af618694812a094ade1ef8337072e0d723e6c2210f9a110a6f1c3db1bc536862908da09b3b0bcc6ce50d7812e435a875c3e121d542b630990ac9cbb1bec72e4d8f81aa363a867c613219d4ace1e99194a463017c91851db8392476a957c1cd26f54a6602f9566a4871b0c92180aea51f072c8ba528b896e00fc0355285907a1f8c965800504ed4a0e6d084b1233e23c4008800328ad0c9e193831f019949f61ef9414a4f31ab47fd94bca4df0154242526781da495a932c30728c9498664487131809493603e80830a31490603f80830c1148d61c58291072148a629485ed2aa14886881912ea41305641c652078ea21d4c089520588f61ab2010c3d700fe020405d80bd265e00820add045006a04a40c2858502b54806347846f0d5947fe35a86af0d1e121213fc691049e09fc1a0823ea3ef1d5c3a7838aa3db09fc11f51eb902a1f7a8f1c6d70eb508661ee821926f147762b58596a3ab187409c903e985f1a4412986ae830f061c09481c2985330bc6148c46a3a3192429f4c39806a0614827415b82b6044a45fc785117d134e2698c38a39b189479f4b5b866e50d2573c71315cd2cd65ad86eb1669471e32785c4a38711bc2be85a497231c6c38a8b909cbf1e0472f50dd80fe02041e65085a1ba52948425177810645da8dec1ef079146e629a8650a3671d4436f50cf830e433a8d4c5812995160e05a858299cb0114672519586720d728bbc447006945d607a815290b321641a64bb9816a2ee28b0d02b0c11457e3b993e0a2af16bcaa7515589c21452869c6130b12061c86990690c11434e30990d30c0a139c0c3919aa2a70614089816d037d453e3c191030eb5453618186daa29300ec0355147871a450e086875aa27b12bc25d8e40a25f1e1472f510d86760cf401a51038682440a2e1c051256516f62e185bd0eb544260ad8178a2070d0c01a51018a6a157244bc767112d08963b38224a1ef0184966505fa172391c87b8fd311da417a87fc5450cc130a63148c28a1fb530c1b0833b006929c65388a5d0c462932878c7850b0a0d0c3ad50ef8f0a4802876c0971e5543ae09b836292374fac2f347c380c61f0a431c863123543a608281070eb5439e0f186509dd7083c77550df838205cc0e150d78c3e1462869c6130c05433e2c4860498731da461c50cb87c6025c12d82e6a1930ffc99650c58ece1dac61f50c38ece1db45c350bf8dce2d62856c1890c1142ae05b80b50811428e12082a29b4f13c46d3509f8dd2320a7f3c7711fcd)))) (q (q (ReplayFast.packedGroup 6 0x497c112912721720f9438f8df1070e26f46eb89ae893329a48b789010ed60314060865100ce019402d849909364c2c49289c5135a08949018fd3224e42e432f82ff0a5e0fbc2d58df12ade484a24dca6922de24048b8890310ae1dac0338065065e08044f08afb24ba090408a817903e2272c777420180ce18a4100925e8933019c032952a88bf090437282a884e30924013898f04e2045422f8a4d00ce47a4481885716124d42138c0270492263c138845f949a273c8f4890d10f200544f4892f14d20314060865100ce019402d85db143e3e04760811b0246117c24c862f0c5a126c2088897081e07fc179888724964924928806b1b8e36246e7449b80ce01941f2951f13d512668f4890122e2019c0328a0f240626cc1f283910eb2248222fca4d14d247a448588cd125e016c5388a370cb60894901865f0cb23b540e682ff0a4a4b12138c0270492263c00a89e9125e293453480c50182194402d8023002e102c22f85db04e2287c51b91e9044a480c481890b114e233411384531b75117e00a89e9149a0314060865114e209c63b385db143e117c138806700ca159c3aa87590dbe12641ce838c893329044d9878f169a240c34188a7281a28fa22fc7670dca1e2c48188a704e2159c2c98985128e0cc6309821107ba548a138cec1130a2482124c24908be292a124c0c5018219440138a6900ce01941248175066209c44d384992a56270a24cc175022a1df454f849b2832231c1b492f4866329a449c931684930314060865114d21ecc00a82490f0e09c2124c01502ee030c060806700ca016c54f9317126e269c78b87710bb628bc19888c70762072c4ef81ff0d8209241b283eb0f3654a4204923d05de450424c8e548d83277c03386c11c3e3d4c1b2803b00d6046ca4248c78ad21dc403380650b6a403c6ea8fbf1fd622cc29786c301b2229c9bb91ae866337fc79d904320ee3eac01d811b06611ece06280c10ca229a4032817903e2117c98b89a709361df64ff8a2e89372a7c3b8893700ce019402d85690cb6232446588c7114e22d48b891af23ea16d42d9925f009225842ba83e513be0cc41c386c088bf29a449c8270866316ac3b886290cb6232446388a722e255bc8d7925f08764c4c9b342019eee42e2013c93b0b4e0804013845f0efa09c449b8a690eca016c54f8331127e28bc2f38569094e16cc45988b7116a229c48e88cb235e1edc3d9865b0cb213ec1f683ef0a4a0de60ff92ac8663009c3be82711e2e176c49d877d04e2009c100845f018a169c060865106621b043c18a8709360d9403380651f7e2a7c4d3893714d228bc1bc83e507da0fbc1c3817702ea410c7a981ff023648c21bcd41f283243040f8811506f205e2360ca9f0186030403389c30812543a198c0c51276169c06086510efa09c40138a9f0402117c4d3893714d21d940618065127e28bc19889c308120faca94879b1caa3f6ca0f923d05de12662908912866315a449b876500b60d943c18a8709321b0c36087b3201e246448e88a711ee23348fa90d50662196c09194a2927f009c3be827113fd24ee013877d04e224fa3bec02714d224ec49f877d127124fe9818a4a927724ec0138a690b4e4c5a49dca690b4e24e600a87878bca4c6a22fca6913be09c43be845e804f0804013878714d23fe422fc9cf0c522782013c0270f0e29a400a8a711cf6174498440279272009c30786130c221d943c78903114e117c7c08a2a88bf00543a78943127624fc2e88947235e114c22f902d12a1009e53480150f0e18843a8802703fa26d449085d1133926d653487870c52009c0fe89630ea218849e64027804e1e1a4ced3cd127524869e68946804f1d94534878f121a21e420a890b119a1984071805b08220bc40ed85230ea21884481881d1242180c00a80c5004e4ab427784e692434e7c49049398f0e37ac4d48a690c5217444c7478784021d9406280c10f1e24048b8899d0b4e1e1c3c186511272275c4f08fc513b124e61b287650f1e243443c806700ca24e4208840f03e20c5482f8379218239544768fda9273019c03283e5124f0e841c34787818a26742d380c10ca229a43b2878f1216233449391e5002a1d4c3a88787135e271449c85db136215a41eb93cd1e7e26d23c3c9270f0e29a43b2878f121623344ce890122e2240c4538015141e28042ed8a33235e196422985410df6133232fc90d10f2242c46681ff0cbe290e07184148aeb03d42ba85b484e709cc36347878f1226742d3878693970c5415149278402276a3e0c9271202471448188a700ce016c2ed89cb23ea15a48d7811b0b6a16cc21d83690f82387a4cec201133a290c78c8ff98ba2271a78cc99d0402290c3b2878f120245c400a9301141e39ee2e88a0094871d943c7890122e2273c4d98a0f149926763c18785133a29041128721148527ae4e783eb136526763c28a4c92df0f5c1e444278a5e088492142019cf64bf47fc842714d225bc3b289eb218e08043c78903114e0ec406280c10ca2019c0328fd321720da4901899c840327144d88201136527ae86685db018a03043288a690f121d9403380651e3200543c78225240627ac481890112160bfc1f285710dfa22ec8e288cd1bda4e148b185b50b6619643c389af0d6e0da448b8e1e9cf739ec4fcc0150bb627e273dc0c525fa03043288ff9084e) (q (ReplayFast.packedGroup 6 0x148439788ef0e591cbe17980e30d820c6435d84af11be1c6437746c18d7612bc17980e30a42213c425885324922244450943109461cbc360854f087210fc31484ef1d2641a474b4d939d120bcc07184b110523a146c9932585223a2a6c9ce89264a3a6425882f30a42038c741803d00d61f743f388911142364c38986c0a64b0bcc07184b110523a1498ec2991d154c6e0b78e8a943b1b0c21d852f09491b3e367938292e728744b95317837a0ab294ac3d525294c4e64f840d19454c4688193e6a617187c28a5309887650c2981cd851ae21b0c696530181a2522a97ac04d02913d86028875f0ec23d82974c05502913d862238f60927313c449c52d98ebe1d8400e92e8a5a307448cf8819105a054c9a7817e9b2308846c84d73a5a21af435f8d72a5a334bc35d8d24a58b430425784bb194d4afe44392992557004424e5295a346079c1e351e18ad647842f7528b8ae216ca93bc4b10952398a7f9c01d006612222bcc5791fe540fe0a2903ea4cb0f5c932526b850e0aaa932d487011940fe1f0861d207d49561cb93daa4a7097c4a852458106020403f83cb079e1eb43ac8608a487186c23d924c923f247c507523d810601f428b523980fa02043d382e6a44f1d4c3ab86d885bf1b9425982dea443523c239924ca43f0cfc86e5213810201fc19f91a295971b9456540bd817a02c41954a7b94f6020403f86e512f237943ab91a28e7b1d4c39e520d8332080a8fec3db274147c6040807f07aa0f2a8e4c667231146f6040807f07a64fda8dac8f925a236328a8c25721d536ae30d847b1b564f5a8a0c139284943561ea90cd05723fd2866c0350322413a321c4df0c86180a701c4811c050cce348825327ad045e1998117069d431e3af87490e8e1d7438282970dc5430665790511af942fe93b88e8a0ef12c4688505f8ebe1d741438704a0ab1b8c3825051896235c2821d0bf16a940b60b6838a91a7234caa187410d493ff62ff91929ff3037406d8d469fd74b0c36d4fdb844208ac1a64279844209e2426c76d109a2bea7dfd2d70c59275e28280e913ad3eae17e82ef1a993e7e1108f9585de09da7c7ccaf1eff0a7c6504f77a5ae01ba7b0c50909153d4e28793869e7f1a0c7d34f3b83ae45d2797c0dd25153b0e7618fc69e5b1d743b08c1e9e331d7c3b08c130dce305a78bc121157d3b563d4874b017e49043254e7b8ec20f8c9ad45fd889a17f42764e698df63d8272ac6fb0551388606d928c9c3f488401a4e198a7a49926ffc77f1f1d37c60f491bc840b195c1024de980ba036c17687f68cdb1034178866c9bab00cc0158025003a0f5c7fa49d993b24a326e7c57b067e06447974dc78ec24b626ddc6251bd136263b5862323692d6e3b88f950f6d021e0ce804101a6021c38d896c9613183430c819294bb46bc2b491c8946714f49554a1d94ba28745194a878c3a1692538c395268d298e040830d24cd29760ce8a3294830bec13d4a3f8d7e0bec92a48298a5e20a251bc0d100d5247e48f94ba94673af40cb8eb2943b066c7fe449580c6125446749ff81f6054a4f5c3dd038127a629c85ff29f127860e58a5a93bf17a40c949d9a52a0c5a4ebc5330abd273e178921e93971afc31f49c7887e149c24f49c5816a03242af49b5821a059a4d7c533205d26b692282d5047d26a634686f30d5d26769c8849f130b00344b1c013247d1cb638a872c92c314c4292865892a31a3470c437180be01841b8493f827e0d8a49dc0db2a6601aa49cc51f0a9524de02b826a875b0eb412f893706b61e9c9a486ae926f1d5c35749238756248a1aed10d006a04ac1ae492f87a60d82492c5691c42164a491c25f1ff64614357835f089601540958034924314e427248c78ec62d6a419c3d91065220614483b30dfe456c8b282a487270e4c8f8483387264d1a3e0c05722ed1ece28294048f0f545c8f4477d80ca413c08480348e7317b4803473185de1ce2385c2b7011906de0ee807f01da48e20dac1b703691b06071854a8d370174906465f807603dc0cb80d902fe47ac035462f81020c24066462d8a4e10fc24e457581ee07240bf44f3821228ea24cc1d9262110f682a90510b5e3e7a138c60f0879092606d806a840349ac8b74123824629a406280c10ca2092413889a922de24048b8925f0c52089417f8deb1246242c46691c51206229c3b5806700b6176c4c5856923ea46bc80086590b6a16cc2ba81cb01c21484925923124a2454450e412384e2092406280c10ca2009c5348201024612640ba817707424c2c27989c4893329a41d08015261627144d789bd044a1c7c24c44f3a4a6005403380650c5208942798fbf2086387c24d8f5289e701943618e6920ee3fac7bf849b81b223cc01d87308247009c1248271040229a48b7890122e2005406280c10ca2048c314925f2032089438f876b0762271c3e08a630933019c6eb4123804e09241388201002a28040ba85db02ee048c51942c98e160b2434d8832824729a48b7890310ae2bec45391f50242258c09191af0ad2242c4668901238a22ec00a876b13ea29c452e85b32002196437e916308764be45a684f3102e1a6c4408462840329a48b7890122e2240c4538015018a0304328849909360804316449b893229a48b78903114e005406280c10ca2126c316cf2d1401126e8b7890122e2005403380650c52) (ReplayFast.packedGroup 6 0x1f2435d8e9887730a4c741415388ae19cc0a98e970b4e1944335866727b603c2086cd8709664a42052c0a5021a3a6c1799400870b0e140ab410d814a0bac079802f077214dc29e853b1d2a3a4474b8e9309820a341b29351021a39f42d78499070b4684316410d805e029417584c1051a32cc084810d070a0e0474692bd281913061dc8e910a763a4c21f853d1d2e14dc74a80a5015a03cc018801b004600a465986b70da23a64257849f110a20548228d8d079e044473f43b980520bac01180a50062006c659904507721cd41e7c6d523c50ee601882eb01e6115c08685890222161473e84ed1cfe3a4c39d86b71d2246d43298e96814f53d41b983ce814b0bac74282fd1d361cdc74282fd1d3614ec7498e91087e14f474b802305ea3a1c1778e8905f63a3405380a501e600c400d8029208a0f0c1dc8e7f1b1a205c2608e8304421f1c01e8d86a54b0bf474d84570a6e4a9233ac1cf0ce9504e13b9411a4461f7494653b785fa16bc36193b6a6ff017c030937f1cf9503617b8e86a807075c02f88fd0fba002446782fb05e2500474253f78d6e23ac74853c9807a4d361478e82a533149417f924aa4af0c1c92b52759082488c44687dd093e001c0375247a5321272640d2150b7528fe450854891fb03746c344579d2249d474288fd1cfa07ac74682fb08ae3a540ef8e8101c2361c25885210c7e1b0c74d80c9018e4a224cec4a9265123f622b8e950a4249d474281c711fa3a04070899d0b5e3a5c0f781e91d1a39fca2082fb06d201dc918499d88ae3a5447e8e810a4203849418d8691fb115c74a852124ea3a140ee81e303c2361c73f8e971d1a03742d788fc88af361c748899d1d1a079c73f807703c23a0406c81ef1d2e07ac73e944108ae3a6493a8e85038e14b42d7867321ee467c74487e3251a491a4cec4571d324f244ce8e7d03be3a0406c84571d32071c06480b5081a28fc1038655190128fe4ce8e7d03be3a0406c81e51cfe01dc0f68e9724ea3a1417d8061038e209ca0588ce933b49d4742836905f6115c74c8a3f27ee3a0406c8f1f269a2672923c29d1d0528fe407921524ea3a141b484571d32071c4bd844301b62676741829d1d11115e93a8e852806115c06c8e8103be39f40f18e9703c23a3474883690d7e12cc2d78a3f0026491a22bd40324ea3a140e38e910d7e12cc4ce82fb1d1a115c90d9290a807028ca018e97281714b47485403a4ea3a140e381ed03de39f44bd8e8ca4eb49d4a0053eb81b6361a93ac0c71d160a446c38e8328161f9442894111d1a4fac73e81df1d0219c493a8e87057e53829f5d41128063a5ca06880727d63a040ee94410ce63a42a08d40d100e3a4422bc1c703d6079c0f78e7d2882115c74b540d8fba361ca05d40b1d320a5c1498e891c423a0aa05d40101b64a442598e90a7ef077c0ee93f71cf9500e0f781e32805502614c8e84a80b16bc25152a789964a9aa01d3eb1d0150069ed8e88a7fb4c7474c53eba7b64faa9fbd2251cfd4fae06393e39d124f866c38e8d081a0bc406c93251d06276415f82c129c23a1a9efd28d1d054f6e14a8e8aa47f48fc78dc8cf000a3c6a9d3c0dd0d351b5e17c8e9b05da3a2436b93a6837b12cc05680a105d6019c53d843f27b61adc8b2828d037a3a1c0178e8305da00f4744806b0fba220c24e85a727ba39f42d793a723323a5a9eec1eb02cd4f6e0508a91007a4e823a2c4b30d7e1d129e7c151039605dc74053cb852e3a229e4ce89278f0a84745427d83ae017c1b493c72496493c41d800f04f94f1e004800b2a194f16187932d1d094f061758303060a3a14746822906d24ede13e880d29d14e9673e83811d191b5e6c38e910da23a64067803d096601ac3ee87e50dae2144744934f85da4d3a36bc0ef1d2a4e940758e8101de3a5406780b9016a201c441803d0d6e01e46598e910962366c475935b0b4e00443f1882d276e02a417b82f91d1a3a6c36a86d7228639f42d781511d2e0d944e9865108164ef632a8206a2870e040b3810b22854ede02e8913119e39f40e481cd1cfe3a341c0942ea433486403553a781de3a549d28e9101d63a046c381cb00f201740778e95019e12c494185af26be3a5c3ee9251119e4e3c17c8e8d263e3a6a9d2c5211d21106e20d89d2a6f70bb416082b0a6c3169c2d79360a693073c740937b1b0d44be1878cb3005e043c9a4875b225e1e041465349805e0c3c36a9349051919d62918674a7433a2c1488e8291172224445919f242a054c0078276a73712c43338e94a733073417888cea71f01e417b924a84f7486413d52a585de0bd474492a51d0d4e1629b86670ca1214e4298274a7074a7ca1b53819d160dec73e537f87023a129bdd3511d12038c01e806b0fba220c6c98e9b0a7a14ec74b8e930c5a16bc9bcc16d1cf94da6a288d8726a24d9601e935aa6c3059c73e535b81ba01aa9a9c0e30a9d4d462588d86a69f0b0418c45fd8a7217f29a4c3771d15427603c909ca67f3a1c99cc3c31cfd4cc60e381cf03963a5c73e85350cce1704328532f84f648bc91180011e354cb68348d86a64f1b0c29792491076127c00980aea0d3038c17e84b1105126be74788ef8a0226ba471c2c111c522462808e8e90a7488c964472fa522361a10bd31f1d1a074c0eb8e7f1cfa13cc10b82d28e5b4c6c73e46c185e6038c36083190d76))) (q (ReplayFast.packedGroup 6 0x43c98d8e7d014a03cc0118029005e115c659865309ca043474d83cf102a14f414680cd06ca493c0eb8e8d225e06445dc410d821a361c74893db1b2513966c38e91263639f42d3810d09323a5c32981531cfe0294079802f09ca1b640e58e810cd6064432447c38a7a321a39dc5391ff9139674884b109323a5c0a98e7f0062115c03d80011d2601ac29c85ff09ca1f9c32584ef114219542a446d980be48c43fd928706ca2234003828d0d6e23aa086c4991d2e194c0a98e7f1d224c6c73e805f014a00c4011802908ae3a5497085351d02072c6c386d90b4e199c32585e90bfe3a4c03d843f0fe6233c94388930fba00fc01e84d5021a3a3c74184ef1b463a6236cc4991d2e054c73f8e91263639f405280f3110e1f0c03d84ad1d263a3c2ff864c8ca7008c0148457019e23f406685351d29126639d8e8509324faca00449982a639fc24c83c31d0e01e432944c1814a130224cc73b1d0a3a44011802908ae222c24c80cf11fa4fac74a8e8924ae0c0c74d86d90d760a5c74c44999d1a21a474880f3263639f4445849910222234405873b1d0a07642d781531cfe043c02f80a5005e493c9c7800d1d0e129418486b7102a0a3474d93e70f62293a434c88b1d2203cc98d8e7d09322044446873b1d0a07642d780a5052a21a4744849d27d60034927488b8e763a1498d8e7d03b23a442d780a506ca4f6c7448e8b27d60a444348d871d0600f403587e7257a1a6c44686b7220d21a614c8e990966361a39dc8691d023a4439d8e9b0d864c6c73e80a5111603646c3488b83b216bc11448698e763a6c4998e891d224c6c73e80f311160c147468369254621a424c488b9d221cec74d86c3263639f40ec85af02a639fc052802311f623f474a81b71d26222c47c473b92663a2498d8e7d03b23a442d780a501e60c1c39d8887102b054c73f803110292616361822892674fac47dd31b1cfa076474885af02a639fc052803104521b0c74d8653102b01ec749853b032213b2329d31b1cfa02940ec8e910b5e1306079888684534e444c284a482a73a4498d8e7d00be029403b81d102a63a148ab8e891e364fac35b82291d2e16bc29687fb111a194a114c9331d1a00a48ab8e8911f6008c22b93eb240e03341148e9b02a63a1498d817b1d2239f4018801b09821484a288d871d0223b41b292a91b31130601491571d1223ec011845727d6481c066931b1cfa074403b817b00be0294079803100361fcc40a90450302044c2f484c09267455c74481531d0a4c6c73e83691265455e1148e9b02a63a1498d8e7d03a201dc74880a501e6008c0148457060e1cec90380cd01de3a542908e8b22ae48c474b836506d2106c746520784523a6c98d8e7d03a201dc748805f014a147429d853d0a6e1fec7498e971d2a223494d4f1b84523a6c98d8e7d03a201dc748805f014a3a249f592070ff6223478d853b0a7a14dc7498e971d2a4a6e21f85af26a2127278dc45704523a6c74488fb0052008c78d52079d1223ec1148e9b004600a422b851d1e3753f40664d99a08a0e3a4b1d31f1d2d24ce47d93eb02a63a149f18e91263639f4011802908ae147429080cd28a2361c78f8e8091f74fac1148e9b02a63a1498d8e7d03a23a4405280f30062032c189830d1d1a3a1c1b4896327c6060429385e909da3a4a114c1531d0a4c6c73e81d11d220294361852f1e3608a474493eb1b320da4a0a8e8c84533c6c0658e9102a63a14361931b1cfa0744079845706020c147438e8d04524f041b493b70b4e23ec6cc8e97107223f440a8e951266060278dce9102a63a14361931b1cfa03cc011802908ae3c6c06788fd019a3a5429a85331d2e46d47494f1b9d2214bc0a98e85263639f40e8807700be02943fc9215015e3c6c6c34d999d2214bc98d8e7d03a2029403b81531d0a1b0c91746d99d224c6c73e80f3004600a422b80cf11fa033474a85350a663a5c6cc8e9282a73a4498d8e7d01e6008c014802f08ae054c36c80cf11fa4fac74a8e8906064b0c92b92e3051a14cc74d8e9706ca0a5c7498e990d76366236cc17b02a61b6498d8e7d03a201dc74880a5240e3a6c74582991d32361c35d929aa40f01dc98d8e7d03a2029402f817b02a61b643fb919f01e600bc188828d06ca054236cce912636008c014802f08ae1474297852d1d363a5c188828d019a0d0c0898589098316145dc415382f64c6c0a9931d0db1054e2608e9502f6481c18793fd263639f40e88e9101e6008c01484570da214dc74c80cd021a1f74403815289830a1c9ed8e8902f6481c18793fd0d6e4c6c73e81d100ee3a4402f80a50a4213043fc87fb1d36214444686d11d3212bca02831b1d2e102c4e953fda6364fac39d8e89052e1b62903d20727f94f8e98d8e7d00ee074407980a52461481e0bd8e912636008c01484570dca1b6418892070a3a14840668e9528a203bc9f18e80a40f4c6c0bd86e50db20c4439d86b7263639f40e880771d22029494d8d868db3481c91386d90eaa044aa0ac30506163a2474393eb21394cae98d8e7d004600a422b932b01de3a3496183691d0950361e18e86a57b02948b28e8700f21a6a8f1c06b000a09d26c6d3db1d09258e40b883b045222161b482748f934d444148d868e77008c0148457019e23f406685371d291b560b68e808ca7258c25244c18a5e361c6c984b1052e) (q (ReplayFast.packedGroup 6 0x85c260427d844200f49ad8247106a1f9210bcd8d042e1afc74842179b0e085c03280671cfa12647428e91096609f43e489bd06d23a34745829b1d06088401e806b0fba220c911864d04ee3a6c056841b280a3a5a3e4c2171b0e3a4425980671d0a12641b287c91d060a6c745427d9b0e085c74884b300ce3a1403284990dca1cf413e83650f060e3414d8e830f9309e401e921884fb3a2c10b87c900ce1b9436e8d871d2212cc0328e7d08363a5c296827d28091f266c380671d0a019424c8e7d0ae63a3210bcd8d0f923a6c53d8d8708ae0bf43f980cd042e3a4429787f48fe70bf46c3851d0fe63a443fac4b30c7d1fce24c8d868f9329ec6c3845701f20c1c74a80cd11fa12ec29d8e910e5f3a4c958888d0fce1cba3e1c2f324951b667488e8505de018c47e851d014a115c9968e9b0a7614f47498e9700f610fc9a886d30ff2233c92592150fba492424e936106ca21a2369c1cf03b24de474046cd862a3a6c29e8e97043e018c47e851d045e08dc7418e8705824d24424465383b2076c9d2464da446220c0578013286117ee01e82f327d620a40358e850fba019c421845705e60acc4148e870c5e3a122ddce9909823a2474585bb05323a1414f8d871d0602dc29b92890bf5192e331807b1d2517ee11082ef27d6504a2ddce8b1d32502474c84c11d123a2c14f8d871d060bbc2728e810a6e132c2b186671d2e502c0b78e7d1e3e244c746852b80f201dc99f44e581da14dc95344c1a78e3a6224cc0d91d020c160bb8e8a84fb12cc444888d233e1f9c339800300dd085e6c380d91d024fac74488fd1d2a033c065830706060c0474d8e851d0e1af45648841111a3a4410b843f08763a4c74785010cf213142ae4219908609f410c8e8684fb14ac9e5808100f64fac13e916507024dfc73e88cf03a24ce213ec30f00ce220c03d845719661adc36686d31d22018c21f84a5119e127c2d391431cfa23e40e58e971d024d449708e9484331c349e582b30771085e259943082af073ca37410d881a081a07cc0ef24ad028e7408d87014602ac056810d00ce03e47428e891d16055c746841b06ca48720abc0a30156019c0a9c97b1d0904360a98457021a0c1c97141538106055a07cc0a30156029422b80671d0a3a444768f1f0a4e00541b28e8d1d264a444e987e30816054c41694411cfe081c32a80f8821b3a046c38e89042e3a1410c8d87021a4f8210cce811b0e199c10c82d302ad086622b944101f239fa10bc0a3015602b422b88ed1e3e0d9474689d30816085ca208e7f01f21954103931f105a1adc94240f98156147432885fb0b4e17a407c88f0842f02940a981579d26149c748415385a6086451d410d86220c4c7428f1f1d1902960188e9102a639fc052851d0a5a149c36c8e96814b054c73f931b1cfa029407980230052115c24c8e970982055c13e8e9b102a14f4066810d1d2a51449768e810fa63a22086c15709323a5c13e8e9b102a194c260931b1cfa0294079810d1d02072c443410d82ae126474b86531d224d446c3810d111a1f9c948410d9d22043474293510052008c13e8e9b09323a5c70c8e891b0e1cc435b931b1cfa029402f84c102ae194c40a87f508ae14f4066862d042e3a4a13ec15709323a5c01181531cfe09f474492ed1d2a3a440868e850ca602943e4427d9d22043474286c309323a5c0ab865309824c6c73e80a5004600a411481cb1d024b846c390691d29055e260810d1d0a3a4498d8e7d014a13940ab85bb1d361b0c13e8e8d060a0c2c7448e87278a2b2474a8841111a51d450e8e930c9a3a3a0abc0cb0982043474284991d2e3a4498d8e7d01e6027c47e93eb1d2a3a2499583070602055c74d8e87101e1b0c64045bb89820434742931b1cfa02940798313061a3a3474381d706d24b6a272c4c1021a3a1424c8e9702a639fc98d8e7d014a03cc2ff8e9300f613942dd8e9b06263a340eb92ba8b7713940a98e7f09323a5c2ff8e930bd213040868e851d224c6c73e80a50d8609f4a3d8e8d0e1a0c2c74344e58196130424c8e97263639f4079809f11fa4fac74a8e8926560c1c18081571d363a1c404889309c913060868e8509323a5c74884570b4e130447e93eb0ca63a5474480cb0cce4cac18383010c963a6c74386c30b763ffc27244c19d224c6c73e85a7021a3a1424c8e9702a639fc0798023005213040e5814f1d0219ac3e18d870e763a6c74986c3087e1fcc9708e9511d622248cf93cf1d151fce0658c868983130498d8e7d0fe63a34748805f014a492c92887fb021a3a140a98e7f014a4274a0647fb892e1cba3f9ce91263639f40868e8500be02941b487f31d362054925925110761fec24b8869a3c6361a3fdc0a5021a48bc74247f3821a3a1474880a50d8648bc260c4991d2e054c73f803100f63a4c29c84c08db33a4c260c5ff09d9043624c8e97021a0c2474383111d3601e405283031d124fac98d8e7d00be0c3c74681d70ff6226427288cf104e032c079845709823a04206888703ae169c9de864a89cb054c73f8e910bd217fc47f8e92898304341848e8700f202941818e8927d64c6c73e805f061e3a340eb87fb11320c4474d80cb09323a5c0a98e7f1d2213042d3866b0e76464c74985e911fd130608683031d124fac98d8e7d061e3a340eb83091d0e01e4260410d89323a5c0a98e7f0222) (ReplayFast.packedGroup 6 0x3c417982ed1d363a1c74885bb22ca06f435b8e9326ee26ba051d31b1cfa361c1828009000e033c0518e8901e20bcc17682f11d363a1c7468e910b7612cc94883c30fba4b0473f40a380e23a14004931b1cfa001c0518e870dae4d32051c0a31d1a01c4742931b1cfa361c00380cf078639fc9e492968147001c0778e9500e23a1498d8e7d1b0e002405680a9019e4f2496587dd280648da038ce8b00120bec74682fd1d36001c05992a51d2a0bbc7448d87060a3a0406780711d064a343f388a105423a6425d80a308362a6c74b40a380120bbc74482a11d32361c00380cf00e23a0c94687dd244602b41b287451d2101c600482ef05363a22004c0091d224c6c73e80070a4214bc2968e9528a23a6c0518e9680170ce44974009814a002c3ee8843263639f40e88e7f0012054c742852b00e23a241e18e872742088c9bd40a58012054c742852b00e23a2498d8e7d000e033c6c3805d245600dc001803f007a48c47478e8306ca02920a9c007019e054c744821908161f8400380cf1b0e4b2c0058001042d08660a98e8900124c6c73e80071b0e14ac10b81d103b2072c73f8e971d02514400587dd24463a448348e9b13a60d94908940c8017001c98d8e7d03963a04a2880cf0016361a10bc1531d124c6c73e8007019e361c02e88cf249648ac87b87dd107600149488277092e3a420a9c0090a5601c698d8e7d000e03ac74081cb01de3a540678d8700ba233c3ee800ba52212c47484009a63639f400380cf1b0e3a340eb81532802001c0678d87263639f474681d702a601c498d8e7d1d1a075c6c3805d000e033c00488cf0fba002c7478217006e00f474180a5845e001c05b80b31b0e029414686b722ee3a4c1498e9124663a6210bd31b1cfa3a340eb8d8700ba001c06780092455002e6c3803f042d0026746931b1cfa000400580091d06085c3ee9223110a4c947424217800e033c9658d8680134c6c73e8e8d000e002474082171d0a0da422192230fba086210bc0071d1a01c40048e8128a2361c03c8e87001a000406791651d160a6474c84bb00d61f7444193f68013361c03b8e7f00f63a4c0048001263639f40eb8007019e02942068069251a06543ee87e31476219c403882d1d2e23c4103862907ed01c698d8e7d1d1a075c00380cf0166361c052836500e23a1410b807900f600247438e93046e08a474787c106ea3a0a1bec66b0e750dd60a8921b251908a610b800900020d9498d8e7d03ae001c0678d8704523a240778e95096e52140354229842e00241b2931b1cfa075c003822928a23a041fa815084530d9498d8e7d246e361c3ee8f2e842f0d9498d8e7d03ae001c0678d8700ba233c3ee8229042e3cbc7474229800e033c6c3805d1d2a51440778e81255e3a2210bd31b1cfa075c6c3805d000e033c46787dd016602c40528cb30a824f6c0788e8b06ea0df410b8e8304334da47484217845e4e0a038d31b1cfa3a340eb8007019e25ec6c340079d22001c055931b0709001e10c8e8500e23a541148d87042e0bbc00393eb0c7e129c9988e8102da39f40ec918b1d2d001e10c8e8500e23a54114821705de361c9f580a508ae0e1400385a702ce0d9499742298d860ee2003c38500ca08a4293852d1d26001c74b422980e23a5410b82191d0a0bbc9f58229130a0ee635f85bb1d35001e0388e950a6a361c22b923b000e129c256939b11221572003c0711d2a085c10c8e8505de361c9f588291d3616ec18686bf1d0e2b244209223111a1f74250800704910e160388e95042e086474282ef1b0e4fac73e8e8b070a1adc1dc8e9b0b761fd42968e9702ee028a1dccd87042e08647428e7d00e23a5417793eb105214bc4c284a70b5e472474b4385842e086474282ef1b0e4fac02e83851d361b0c2978a85247d0e1673e80711d2a085c10c8e8505de361c2dd85370d7e12cc5428731246648b47498e97014619bc3318e871592488c3ee937d1d1e1314280855c80e3085c10c8e8505de361c9f5845720d21b6425885211d3618fc35b83851d0e020418680cd00ca39f41dc864b00e10ee60eb85f91d190e1610c8e851b0e085c177852127d612c431f86b720d23a6c36c83851d1a0c4c1dc85f91cfa4d0403f8e7f03921b522fcc1d912c513062fc81928773086474280790a42361c258821705de4fac038c05d00e10e1610c8e8500f214846c384b1042e0bbc9f5805d00e2075c3964219842e0c546c3821906223a6c1c28e951b263a421c2c21906123a1c1888e9b042e4fac6c3931d1d324c947418845269e1c344278e9324a223bc9be8e8e8433019c22b83851d2a48ec7498e91070a3a5403382171b0e115c10c8e970a6a18bc0668e8714f63a642dd8e9b0e1a130425383b8898329ec2dd8e9b1d3214d410b8d870ac64e6c1dcc5fb077108661c28e95042e361c10c84b31d3216ec74d86d305e64fac6c3805d271a1f7414993de8433149c03d83851d2a019c10b93eb1b0e130474c85bb1d360bcc10c869b007a0ee210ccd8703b63a3410c92c88983085c6c3845714f6033429b8e9b0d760bcc3699232870b019c10b8d8708ae4c7474c8a7b097603342608e910d823a6c366853d0a760a3474b8e9306ca194c9c085af070a18b4001888d0fce1262260ce991d221adc6c384bb042e4fac3608e9b0a761cba10bc2171d111266258935a842f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39de2bd916c9ceb0f143ad4d978b9a048a513c3b1144e1b4c8de909f067a365c73c8e7693671dac3b689b29b2f289c3ac8e8d0b51130e2618e751b2e456274cc29320a9130e2618e991cd5454609f83a9213d36b623d861b1b593d461a18fb29bf713d44744b479ea232225a0c07f1bf52cfe59f8b41168d451e3d187ab086d3b2e1608ecaa2874c1c0908350801b4afc00692469d6f01d403d8eb6a04f01dc813512f87aa0f1a5b8c76b16e116968b485a49c3f22fc70f51078b12441a885c2130c321b02883c58700694416a688ad4a1fb078410e50eb8a4a153a870c5b725d21aca3e1c76f0f8537fe37f8dfea1a7317c619862918f9400e5c58ab503fa2f322bac57523d640aa7d7d10b0b5e44127cdd0031f5e07247cd500383a2072c80150ad80d628dc01d8006a13f0f7ca564a6594ca31a284ec53b09cd123e0eb8369091e22123ffc0810ffd423606d805d05e614bc915500581b654cc9be4b51816a03242b14b4196a218c45a04c63a00a318a5e2c6250c462f12843c761266541a61e883c6a07345ac8b98eec831b0634323c647281d06ee09481ba9c6f149471b446788ce2f2a815c03b01b24b2a7ffc4ad1ffd406e03c82ed2495405e0778562935f26bc6464fffa65200fc7bb4ffd9d264b1c3164b17812e3cca588cb1716213f0e2b8862325a53ef6a4b949c9f6705841d093e69f63534c60d4fad8c42246a7c6c68d0d653d5634086b285c701f41714f53882249b49344f4d8e262cea796c031003e052278fc16302253c6e04a918e8497092c12c80349e3346b49744875882221cc43a8857120a4ee2786c0d90ae530763ab834318393c267848c8a85f72dec3888b8285ef0bec17b90a69b9b31b46e68ad686a3525c1a84f01959a2d546098f8118f53bc60bd93d29dcb042c9ee4ed58c52402a5b8c76d0ece2dc2769cf0d18a531666148c589d9f02fc8224eab825a04f401a4dd78392375a1fcc1db07f11b1e3b786c682130d0c084465f8392197a754c1ef2709221617d88849d4b072c0aa4e9b8ee23eca74cc4af24ed15e63b085789bd301e46f44e9781b64a4273fc02f1cfd3a563aa91b29d27149caa84e9189764d92747c0ef12c52676290899c84ef0f7c13b4e8d8c363ef2321c60d0c853a2e1d591509d133c647964e3b81763b5251bc039146d1e063c08e3a8f6714cc3d94e878a764aa22bac1970ae90086016802089a71e2426947cd83661f323f0c1a70fc10eb637f83ac9d0b03a47a94c3987ae30e2741c343228d3a063b58fac9cff006c8694e7d81b62a42010c01900412f2e308915489a71d9c2694bc78682405a300c6011e992efe5df8bcb0c522f1a718d31705553866072938684df039413744dd8bfe13726f3c05323cd375e069920c93ff07444ff4da3911a1f9c96544c180be075c3fc448780a2111c284848687f30bfc1fc41af83d2040c0d784c09b33106421087ae861b0c349d1475189564c22399c7510e65364eaa391249b1b185c2aa84730a29361e93691e88bdf19642f78541099e4c2a678c47b1d5532ce314901928364792640c61f07ba38c263cc28b047d31c615c83cc8e5b1c043964a519d521e2a2f8c56b293a17c408a8a50989711cc624c7011bcd2ee638088c696971d7c8be4aa38c2e4ec2520c24f0d6128761ed83231ea926f647f9165078d067e090819e935f320c3908c88930b1844270846d0a3125ee03a805d01a255624b1c5370ac524ce41d884f15451b1e34287210d8d24be37f915a922b0a8c47fc30f0519185630a87b891fb0ff419f93d491f714842a546db846e1b6a47cc329086d23ce265855a91df148494148ed8396080a463c4730d69224604282c32109222e01780331da63e94244486980aa4c8a433c7bd299d212617d93a6902b12b440a48458a52512a421c4990a4254ea41ac1c1009a06fa40ad3730c59041e0838f00901f4b9498683c6901b0cdc463901a8ff71c5c3898c788feb4eec13286b28fe7040c0c947e1820607740c947cd81ca1f26026809a88af09943d6845727f60d823e1c62512291d166148c708147028c3a286ed0dd631ca3a2d09f18f51cee37d82ac8e630eac87546b1a7761ac2227c44f09d51cbe6278c49189504261fe8f8b02120e6c1c5472da4f23fec9dd94bd16951b660ae833f1d491b5e1ef910d06c11b5623e84168da70f649f7439387b220cc02983928d9b0cdc1cb813b06bd1b061f181be8cdb0a1c6eb4653866e0e5c877464d87be4fc2325c3df04ae29c2317c08300ce0c447c645fb810614e4a3140a981523bc476782c11dc917e63118c3e8b7731143fe8c568b4731943128c848a570f4421944dd83d21372250c7bd07ba4f42248c7bb22b63ec414b843088af11bc24085a321f904be1ef833d025e4fc21c2c33f0709110e8f4841b8ae23f0a1f0c3e127550e161eb838487ef037c90743f58c3a40e21dcc4530f0d0e2612093d6870b4f348568df120550c160f7865084ef098c0a38360846f1d5c3a783888453096c4a842238a46076c46742198626519a10bc0df0f8506f60ce866c82a703d41b487cc81e30da4479880d148102a605490e1058e4232054c2cb0586421a052c0e12685028e2488cf117b501c602891768013538c003c00900e23a140038e8d05e25002003c0711d0a4f6c051836500e23a146c38305001202b400380cf1d12) (ReplayFast.packedGroup 6 0x109a1c8cec5072117d645c85f4944f04fc5134a91863a0c94066467d816e19f2546c0dd15212a2612089f895072bec8e98241022a27e6a128f9108790dd61f183748b4b0ca44fc4015802a16923ffc0150ffd29de00a8b4094d300548834a63802a387a526c0151bcd092e00a824a949700547554a47802a3b3a520c0151839115e00a84568d63005435846d7802a1b5a3fac0150fe917ee00a85fa911700544454107802a041a215c01508551a4e00a8692901b00544064a2f802a48ea038c01500e11f0600a87c081f3005407c4219802a0862515c0152621287e00a90d4942f00548a74a05802a4332500c015277527e600a92de93cf005453149db802a3fd2193c015064d270e00a9266836f00540db4923802a248a1aec01506b91cb600a872c937f005461c415b802a056a4d9c0151dd526c600a9176934f005486449a1802a44322a9c0150aa5263e00a9102883b005420e498b802a41124bac015209d257600a8fa492b30054a5e4947802a5192498c01519a124a600a938a90b300549704803802a46623eac01525c5094600a82508e6f00548c140cd802a033201ac0150069156600a916889430ce41d5927c88c30854465876b2729117e2b487750d06228a228c015012e50942b790d7036e070a213c3e3012e435c0e184cf151910861ed8323213e05cc21b441997a61c645794375812e0b9a1b5c71117b1095e073832a84870eac8ce420187ae54820ddcbbd0ab22f52091c3d727d9031600a908281870ec421740c1802a2902059c03f01b25502033c1850375019600a8803279a0ae4883402781b60dd200ad1550029009621d8460802f10ec213401580ca4bf400a8257004e0a7400b8067126228aa00bc257002a0a7403292fd152e1b9400b8903114e009c012811500cf1b4c0914065802a1b9454b92fd1252005c42c81150bc2175c4f38903114e009200bd2690f161dac5264015952e005422885d1004e0ea42ed80670552019408a801725ee03040598902818326cc3c74017802e02cc4819269299a2a22059c8a7145600968fa8a46802f009400b4065804e0ea41ec9194804b1b9c541402387520f643de821b0865005e12f8a76802b009c01282011252005c3de885904363cc4a6484a10c420f9400a40179b2e08044948257004e019401180170bce02cc6f6845f0182107c20c842102f254840a44015802a1f52059c9e701663b044d040b394d224a406280c300ce1cdc36e8b810485009601282010165009612b802700ce005c01283dd040224a41b583230552362c135436b84ae031480b42018bc20802059c36b12520314059806502f23cc42b149438c2e425a12bc943004e019c1d482a3004e0ea412b49439342250c013806700ca4bbc4df4943952e1db43c7890310ae0cbc1a68241004e019c49ac3b1054524c609f812284af095c12f8e7892530ec40134859804e019410d81788fab480c5004243802a009c08a824303e2084480089290c4237ac3ea93d881830314060864f22ad0f860a283e10eb22a1a3eac0652af1123631285f088bf019c032874d0e8e0e3212bc02700ce0c8c12b44138ad2228a15ac60f27e5016e1eb8a04804f009c1d0845100b6176c515405b937e019c42c805b062a0ad4209845f054e1c044d08a771f321c5c4ba8a17087b0f8c2464413804e0eac12089a1056a3d3c4df42b5804e0edc54b42018ba2048a02dc0270756009c1db8a97004e26fc49888590bc205dc53485690ef2276c8b789031202242c48688a7238a233443c85910826114c15a84cd0dca0a84380843d0b66080432c81ff0a4245bc48188a70ef200544ed805b126a29dc3ea8f6307ce4ab215ac02722de240c42b817702ea26fc06280b300ce132c2b09425056a0a9c1208afb1341104e1f481f7082524c62e88a4690b324c44ed8859137e45ac48688790bc229a47d1895c887b0194310843d0cae3ebc7e44931804e0eac18a89bf10b2019c49882a704823d3c4d049318e0226847c0895890b3009c1db8858813f027c0354859804e0eac8ac89a688bf0eac013425784ae0a8a013c85913b6251c4988a6913f24bf450f876b22de242c4668027128607f47d091e4804f01940138179026e048a013c1f102e6009c959898a804f287c8b7890d10f2019c1a48415004e0c5422f89b121463d3a4a3c85908a245542ed8a2e90b311442f0915510b245b44d3917322aa29a44ed8859128e1144032918d2ac617440bc841114960454704494780ce01941f2838713860fac54f485990b229a4498c5e108a121664ed916d08a2019442c81f103fa17440bc8947022a385242cc06500ce21641c383e50caa45b422889db0ba2263c49895190eca3e84800498fa75e263a42cc65522da114442c8f930ba2263c4d991b31f4245ce09b92b29f43276c0338065231a3e8482d903b1be655747774f9390b2276c8b6845103e207f42e8894780ca263c4a3813702f12166032916f0ad2240c4538593022a44dc2b4916f1206229c2c991af0092045448588cd0b4e19548b680c1016601948d9866122e63cbc3ef921702f208740ca8bd1024a03d407b8ea303523e4a22fc06700ca0e1c1c683e5065a216422f93aca36726cc8005193839e080a8b9c0651b9616bc720516d88a245662e883490bc2048a8abc06700ca1ccc9f451558bca11422c5c0550b15)) (q (ReplayFast.packedGroup 6 0x31f46198c1316f629e453a892d057e1cac5d383eb20722cd4901472b9e3a0f6c191872b17aa317a39ec32f0eda45ac7c08f4f24ba24345668241022a21e44fc859e8d3b1cf434e8999125a0afc0338789168e2dec53c8a7522d624048b88bc1174e40e45078b358e4e45ac4868879207214c478a907d039e0fda569c45917ed26664cc873d8e7a31f24ccc92d057e169c34e8ad3166a47a44818901121a215c8b8885f10f22e9c50790390a623c5483e81cf01be0bcc18c884f10162e344cd8999241d2e368e9917522bd2cd60338b7a95a7019c37283b106462d545bd8c1323d224047c0885f159a084421783e51dc209b41554acba33e45d2538c17302ea10ca532c0b90655290602780530389255601a8a01117d0dde1568377054d248e23d81f5912e1bac0fa4897a9ae31fa43acb330dd62d62357cc4915f107d65208bd880cf019c2ed81f48d2715fc12741f58d2607d43758bdd17b21c845e18067072e175c5e641f594ca019c0fa8c7f0d5e11eca6b46af94ca07d473c825b1c291a4e2e6806783ea019c53288750dd6225c34981f500ce11e423985a314f61b9412f86ae8d2707d40338a6510ea1bac44b8c490d26019c5ae86b18e2a2b82349ca7b0dca097c349925502561ac244bca7b0dca248c599487594f61b944918b588d5f4954357812b14010ee630c889680cf299403381f50dca21d41dc8c170dd62eec5388fb087730ee464286eb0bc22f721dcc9550bc20ee2538c4730aaa13321dcc6eb17860ee45ec4a418e262eda1dcc1f50dca1c541dc8af292ab30dc0fa86e51c2a0ee612d83b90d69225e3de91ba90eb29940338897181e308460d8e7310e9225e53281f5112e321464586eb17ba2c6c3898c4b180d225e1d0806714ca43140fa8a7b0dca29c45658a4115f21cb40ac88971bca0f948fb4897912e30ec4aa8c68912f1c8444b4a41874243140fa8a7b0dca231c2398ffb14821cb412086ad02b21d543a79235071a0a0c266841d03ce40240894acb8dd62f345e18bd90e420e5a538c067218a07d43728c7f186e31943148e150e26096c5fe86b5118e114c5eb8971095e2972532cacb03e924c6143951290eb0e5c604478184be29c22d1cdeb16750e567c08ad080cf17440fa806704b61e0470a86eb031b2f6438a8af280cf17440fa8067072a49540958d9680cf0e840b081f50dca1abc8fb83e50f02173c34787570d6a3fec3c2875f14f624c4216803500ce06343758bcd17ba414c5e4418d990a31442d1920280cf07d437286af0eae31dc14183a102c247dc1f287810b9e1d7c53d861129be0634a6380cd0c42480c1568b3501d6039c6cc910900ce2e3408a8ad310ea1bac801493187ca1b9435a875f0f1229ec02a847f055a05e40f88931083e361c3df820114ca2f743758c8494cb47a444b92031216299431288cd179243fc5f747818ebe1b9434682870f0243c474a424f84c2093c01a4e9594f61b944a88ffb04c200d273cc6e50d69387e34786910265385663f87151625382605b80cb0ac137b6346949e92c74dac4b14c1987420ab21c3c15d070d0e563728ffb14f60e5419b825f230a1abc1af868f026649ba491c33712452b4e60c8f8115a537ae3898b5c9bcf11b43564d9794f61b944aec6b508da2572633c62318cd362e31491e4975f29ec372920108f636b4356869114952e365d786eb1719361e05c80c904392d6e31891e08e3f1c7c02d49558c5215a45ad941912aa04540a591368c1b18343d74c638c523b72621cc631885050605a814099a31d842bd875a98734fd448c4c1d88a646ba587c7fb17f511d620284070199051e2758475012a3cca099c147026520363b386251db91cf63768bdc8e5747a4730890a8e5307bc06642258ba2028a0fac1f50dda3c742e882248e3f3ea44fa469d8dda3c72112c1f50dce08943c480a3186e1b9c8b78903114e1a742ed8c16844b07d437682251e391b6e19f83fd1d8e3e2a34ec69d235d1b363888c3a844b1e0c14383a10dfa29ec72e86e50d9a0aa20fac1f50b9e1e2411286da826704cc01a422598660a1c1128acd03ea29ec3728e950e3e2d5470d85d7182514ae1fe852a8e3f1e0c14383a10dfa1d8c349880c8dfb0d0c9044225844a1e2436dc0a30bc207d2321d4250b5108961438c330f0607d41d085e117a645bc4818901114e190c62685d7044a304c8338bf68c8731f419f8fe6844b0a1c0fa8a7b0dca3a5432183d700b63e5c0c48405237e4d020facc5f0f12089405181f50db6174461946db867e1b6c4b78c7d07ca3c8236dc17b03121bf46264225850e1b941d0822518661cf4877422587420a1c3728c7d0f0618a411292030e3e0f9436d4131826200d2366c24b125907d60fa8c5e83f70ff41cd8f8883eb2b343c48c39014631cc60e864b0ed231f45668b0f0e36129c53a8a7919a21b340fa81fb044a3b743958729255933463669000983b2b3461c8789183a028a61cc3a11f120f941fe8ba718fa361c8eb4c1d8bb60d6a1a8c56902420d442c946cd8ba2434a349c25d0d990e5e314822486b72b346098f8116a909461ef8337256e0e5c128835a849b0e9c95981078672469c126825d0ec6041c095869297ab0ec445c4bc186720e9c93e44518c3e11425ded1d316b92d065df86250c622f0254fc3e3152f025c30f81c091731ef4a5044278c3e) (q (ReplayFast.packedGroup 6 0x1d5c19d89590d6517be08a81371b4a2c9c8fa8b28828b371409c85ef067a11ec6d5814504821baa2f7c1330eda1e2c48588cd120622ec09c833d08f636ac1fa8145056a09042b38f4f16562ca431185ee96d31c445b44dc188da2f2a6dac241022a36aa2bcc68d0af12f06535939f12bd2bde2b789b121d9210e21d884295cf2c2c87f8af695031c5457343f7941e40e45e08f1520fa1c9439381cf150a2a041fb4dad98422f0460b4345868a3bb45b04aeb8e2a2baa6cbc4ad1c9115368b282a286cf15a43b6836686070c0c14643678d0a3b5c24b86c906ce1532139c6850e4609ca0a1c2b92a0d04c630e86b3259a265c34781430261318e9eb92431c3e36aa13bc3df29861fd4359875704ed062e014818a849b46f41264c4381c643aa445c02b11150816070820491df0364477493f87b224fa0a2d03f0289048e3098122984700c473f4c1d8d1e379a499c0771d6d0dfe1bf8ee48afb15f4746449185de24ca1cfc39f0921212601e884882a701840a94b9381f64b4257ec2f31c6d272e25989ca908712c44214815807e2052448c3151121222e00e888a944f037c9cc40a5839e029250fc4bb20a128169228a0493b3036c4ec482985fa20a2102c1cf04091df6826877c88af253422b47f5929a1fd24fcd1f1143d24fe1d3893f144d276e4538c1c88e3128423848c7811e370239ec285063a0a9202cc09100b11b4e02a848a88e3494c49640c587562684062442788a6109a032c61313ea048c0f880910cb6188403243e198ea2e9c609873d16a909a61eb81c48267019c13482fb00ce09a45c181330e261c545b58c4b15c909a613483e1125a3a2c6d4892d0b52025c3b6878f1e9e40344868241022a21e470e89f91ba50f8609982690eda1b941f088c704823d3c8b343e1826629ec39680310bb6276c7d88e7f0f1e114c48188a70ba22bf21aec32315f109a613486d2818b0d7401780c484d31b9453d813304d211c21afc7a705c10cf63898b9284d3097c19e83ab06be04ac396425598fa1b9c6424145828a0f84543826904a92f063909038868b36d45ae433d8eae0cec19e895906892ed616d942a95e336dc60d41a58f1e3bbc4818315103a069417446d395de11c212ec25d02761b4a577c4a11259248e5f7871318a517561148af888e304cc23889230baa11dc37284cc93b71abc09945d5924604cc37285d513b6459c46349db8baa168a0d0c17b03411756491813313b6312c2ea4adda35e2afa4edc06713b636947d881212209276e5b587131705248e09985db124526662b48abe8bab019c4ed455580ce2dec3738b7e88e3155409985d50dca231c238806715ba36b408a89991b4a459a56ec5550266175437288c708e2019c8b389db9cda1a7e34f8715154d1a7e21187150242369457245d588e22be22e4caf116d915564968471826615542ea84708aab04cc2aa85c88d330f6c1918bd48b9311c409985c90bab31247428de28b9317242ed81328b9317242e881328b931504033835b16e217245a78b4318c62d822e4c0670d3d11c609989db0baa04cc56e8c4b13b62b742a08067026617245b884710c3636a46e980670f1e240c4858857119a3ad457787110d322d345c14aef98be55dc5664add95ba276e0998aef13b52bf684c859095e33e045574aef9896248a56ec1330b522a8623b8c4893b704cc2d484c5189125d65f58713187515562aa85a89247019c3c48da91e021a7e34f87111e9e2e0a43ac2ef12751f3e6118c428dc31b843e781830e1603322bac5ed0ae91cee07d91b483170f54018801b13b625d415b818b0199098e131813b00151bb65508afd1f022b72375cf4f16591a7638a871916f107d61d8873a82671e2453d86e50d3a07d405186eb15de1db45da8c2f1bca46143ab868f08a6193408a81331c662eea375c69d0f12028c0fa806714f61b943758b7f15e230bc6f291850eae1a3c229864d22d6045409989031e72305a0fac69d0dca07d43768f1d10ea096c49186b491470f8c8a94875831a1bb634e86eb0dda31cc0fa86e515e2096c35a847b112d07d634e86e5176a228c78e88751776096c35a84531b2e2ad45e0831506462e2c34e8f1d04b61b9435a84531b2e2ad4577876d1dde36940f88115284a07d25e0c3e31781365e577832f1b2d228e5da869d0dca1bb43758c7316b230bc12d8de50d6a1a0434784531145365e0908fb89147019c5bf832f0eda305c53d839511461e3c2b4856b120630dc62888a70c26166408a815b0122048a5e0c43d05d202448ff4bb5831a2bc6375869d1c292bbe0338b66872b0e5460b469d978208a434e8f1c84ab09542ac47378afe1cda4f2c9e515de1c4c57849e58e2a1c6c5da469d8d3a175c4f24bc195f21b9434e892d0d1a48124f2c9e504521b944f2869d0d1a481457c473184be1cc249fc25f127d2796376806716f6317c49689e5174e45ac48688791206215c15f8a7514f212845aa8afb23a6090408a8b47159a2e364fc85a8968f45ac4868879121623343b691d703fa0f9c1f48eef0cc2151c2a1920e93cb1a74376832300ce2dec3b6915116aa1e3c48188571ef60ec437282ac85bf0b7c4f28e5b096a399a42dd13d1c8a12cc892469d8d3a08a442d82410d3a019c8b38b359e9e26667ae8b8290b737b434e472b8242216a34ec69d00ce1e2478e8b470dda) (ReplayFast.packedGroup 6 0x31a43b681330f1a240c42b813712162334453826316ba2134120836f068a30945228064868b15a41b391ae84c71db4099878d1206229c1314137822a04dc5de433d84ee002c7d8876d02661e3448588cd120245c409c85db067a0f8c8ea813312ea31a415d80651b12314a19ecbf3180640645f4427780162ec20a2cdab08f60ccc08cc2670029002e0a281a104ee002c08c85cd0e2a1a7c57042778232173c005808c828b24b4005c00b07aa0cf413b81330232051419e85cd06c21db43c6890122e20f9c2d3839504520d121cac76d0f1a243443c890110be45c4481885723a6436c08d895f15b20fac83e8f531dda457c393839487cf169c55e876d0f1a243443c890110be45c44818857145a308459e83eb20fa3d4c776915f0e4e045c1cac7250fa50dbe2b58f4506cf2d342298f5486c3002c08c833d0b9e0f5430f93b30f121efa1acd49d044e0454213433d86b2128419e876d02661e3448188571b7e436c6d44359823217346db433d8016051474581330eda1e3448688791206215c5418da8828b2bac005814507aa371413bc94d034a04ec09587f508da03120d2c26506c206943ab87d6834b09944a683610dae1d5c702414595d6046409985cd028a04640058133034a025c1ea821306b204542e68b990c821db43c68903114e52745cf41a58f12002c6e2861f07aa06063df93b2801704642e78af9067a45ac48188a70eda0f541b3836f0b3e099413b8713072a06040fe81a5022a002a0c0c18117bd0e560c08ab686df0d9c1fa85cd02310d9e7458f4d026604641b385cd22d6240c45389010f1221341208fb10e260dbc34686b308a6089c1008bee86df1e2444b86851f4e08042b58bee86cf04642e6833d22d6240c42b813311b21c4c3888f7d166e0cbc42691d3008e045408d8711141a2844509819522d6242c4668903117624043b6806517da15ac3e886890d161c243e39393102e476c0be42018ebe1efc1004277827e09da08cc11904872bbc0d0c25f048506068de800b022a04ec0958599025f280475d4119825e1ac41b78119025e06841148133167a17841ca412f83020dbc08c81a1025e04cc426824107ce178421189511f020d9a1f3c3e71f02178411483678eda1e3448091c51212236c55f8ab506ce2b421f3c2291b59060608c812f0302065432a876d02661e344868879120245c44cf8b4313462d8481c8a0f0e4a1c9c78a907d0c760f8606f930e872b1db43c68901238a242446d8b4316660d9c5ac41818232084c0c0812f072a1db4099878d1206215c8e98115121a21e454186171176229c38a83d713ea2c1458385f10c622c6a1cac18103421db409781330f1a240c42b890d10f22a0c211418186de04bc0998af90eda1e344868879120245c415f82290e260fdc6034119834204bc09983e10bde0e5435884ef057e1db43c6890b119a240c453881d133e2ab45a78b43167a268c0fe91e523ea46bc9d68eef0cc21184291862b009204641f380e30fee2aac40c818127390e562f783e103420dbc09781330d3e1db43c68903120220745e082bf0eda217c19783710452312c1ca86851f4e1a4c7c089988d272af46078b47177517be1f081a1026617bc0468b4f16862cf42b48ed88bdf0f843b6812f02661e3448688791206215c541808c87c306841f083f59e9a1c4c7d88f8115750f861f08f4c8343175c0d0836f0eda04bc099878d12162334481881d1e9a186c23d83f5155a2d3c5a191e50c462d242bd82b5022a0fa21facf4d08f6490c09c83f51b5615f434943e9a3ca3bc46ed41a18bae1db409781330f1a240c42b91d3022a0dbc42682411b560fa4099884d0eda1e34481885723a6011c480885f065e0dc448688791216233440e87150e2625d455d8bf5029e479471a91d703fa1884313862307ce19845f780e304e22aac0d043e98eda04cc3c6890310ae474c08a836f109a09046d583e18eda04cc3c6890310ae474c08a890b119a22ec3898af912ea2fd450d806517de15c4832916286df0fa41b7871107c21bb21f4cda90eda04bc099878d121a21e44818857109a474c1208115171a24b21b7c5d7125a36a43b6812f02661e34481890110be0cbc1b882bf103a17bc2ed8f1d1b720eac6df414f87d2053c1b745ef8eda1e344818857121a21e4541859e87574e7c5a3412f95d604bc5ce426384ca098c00581150256166422987f4825f374c097876d02661e2c48185ef114e2e648fa8115075517be09f85ee8c9b11ec15a45ef84ee1c54540896708af11ec631857d0e6e105a13bc457129a099413b864d238612044d043ab8756427a097c12f026637140a28b310eda1e2c481885723a62bec08a82411b560cf22cac3e513f10516598876d0f1a240c42b8ab321b62e62097cdc50e6204bc6e28133028a17842ca8aeb0426509419e45958eda1e2c48091c51212236c48188a710ae045409a812923a62ca44c18b250ad228042ca845306ce1ab437b8b2e828b175c5cc412f828a04cc6e2812f0bde2e540468b9b0eda1e2c5c48901238a242446d836704522e8a2f7c133028a2e6419e8b9d0ad23b64575412f9b8a04cc3b681450f1624042f78b95173615a43898b8f0dea2e8c3428fa7165a04dc097808c8bdf3714099876d028a1e2c48588cd1206229c19e85ef011a3c1c9da9424825f2534132812f0c9a)))) (q (q (ReplayFast.packedGroup 6 0x6ee1c981ba893300f424c43afa53e0eba1e6c3cd0b761fca2f7c0c7057a16ea2e4c3c7081216ee1e381e70799167e077935920da0caa1e9c76307a6383a2cecfe51fde12b46ec44c38f7e421a250cffb0605124656f8719161911c66c38eb888c33d0c28c445b82ce05e222bc0cb1e4d10b66108e7318350fde01e8a8c87bf496c26643a787ee0ab21c9c393074e3052181c2ad06060aa21ecca1512d10e9e22c845d17f10e4e22d845d17c9095612a8c8c86c7185c3dc433d9c1e04fa19bc0cb14c90b7e06380b50655097e9388c4e84bb1324155424da2c2181209cc71918f5041e614874518b2188c62040c595a6304a011c0c50b9e008a062c0230ba6031432580c507b21e0449640c5820e46f4126825d07b203141ef83a707b20d8c230833d06421c1409c424d849a008a083c0230ba6041c0118785066e0e4c2ad83d90ec61e04325825f0e0a24fc21682de84bf008c1438652820f041c2e98022820f0d740834139a94e0aa419d828c820f156c1d3893f020e097c4b58f1d09061c1409c425f874e118412f87051c620aac187845688c30e9ca5382a3067623fc22bc173085d041e49f855b074e041c4b5842b890604fc78e4107a37a041c01144198856106425684b7227d10ae89d8e4d096244e2213c0310911108630e861f0905106672784a91ca5008e49f802287ef1b4415143ab8756384a1a2c34517b10fd630d851887d34e9c34d80d11df10f9e1f386bd0d7e44aa1f3d0b30d7642f216fc2df08310eb606e9290875742cc25890b68753015424442658a1a120a09ec0d101b23af209dd1131fa60da485c402382760e9c09e802307be20cc8d382a9067611c447f413d8bce0eb4577413b874e0f6409e91bd04ba031409d869904ca0cf457c426587560ea209ec40b0692099412f83ab02790ea61a48265081604f2132c3a907b20f7ca5393470676099423882ad05520c84146433d88da546a132c33d07560f9c4a1826515f10f9e3c485e687bf097c57743ab8f1211c438242d185a240a21cacb41177e2f145e74007807600e4003420781b2081a16fc2df09850e2648a8430827304e41c484bb096a38fa1c4ce49096e447a0d2c85b03490dc690588f9013104fe6c9813f29ee39121b7d135225a1c348724367844212447ca41a59c9244cc2589128834306840d243618ee238b21a2ce9d17b90cf609d85e30e2231ec6008265875209948ce413b8276179a13bc5451809098e08a91d8840318a456c41a5985a31bc31885ba83431ff42fc85ba827f54f42548e3e827b2d745d88c8902770eb41d487bb084224b209cd1331c8a12e488d41379d4e3802095c613276504666d5924308f6186c8e18f33009e00541998099017203a427691b680cb50d42158a168017002c5c1813900ca04f409b800b02663d741ef94db034a2dc4095813b0f1a1fd44818453114e2db48d78b6e80cb002c09e8065155e2db45b78e1b1645019608c8065027a002c10981331eba509408a8b6d170e24945b7413d8bae046209cc5cf023104b69218dab27ae04b409e8a008233002c0998065023204dc7ae813f07be069408a812b02761fd422987911206229c2cc8b6c8233002c5bb81a100162c8c099800b00ca04645b285c90f22243443c890310ae2db409c8b228343002c7ae41399db23b043a1811515120d3208cc00b00ca04dc921847b0c3604cc38a813916422b8c1998119022a04b409e8f3514020e2209cc00b026e3d74099800b0f22242c4668903103a0194921847b0b9a186c19981390342046408a812d027a08045008b1d25e24f5a08cc119259908063b592430c360454096813d0b3a28049eb82411e822aa40fe83e908c22c7a0d0c00b16c904e623d861b0272435c2b791c3056a40d209bc00b05f50196a6d800b826e068409b806500161db40998b5d065e0804131884d0f1a47ec1208903022a36ac42b842321b62b52100c00b16ba0194100813704c62ec43b681330f1a243443c890110be45c448188bb065e47ec08a884d048236ac30c821324ca0f5c4fa81bf14da05ec0c28a010d66409458d842308a615ac9c983eb1dda457c83e878722f6046c03d841105e61f4a131c06515f1080610081a1026d04fe921813f08ad08060058065026e2d743b681330f1a0cbc8fd81151206215c57d8241011a080448588cd04c61c6c16682771b562b5486d8e35181909de0998af51c6a2ae2131cb0b154a3e040fe8aff1b56176c57389e484032ba45588f81172e36ac5c84137925a0196250813700ca002c3b6813316ba0cbc10082631d3e47ea131c32f0eda04cc8fd8db51e9d08060058b5d065e01943b68133176247ec74f85db15aa175c5ae8133065e1db43c6890110be0dc4481881d057e3c741d58c68826f12843b681330f1a240c42b800b16ba08042eb813300162d743b6878d1206215c09b82018402436c7d842018016019456a413784ee002c03285db17fe2b54634876d02661e3448588cd03fa43fc5ec406580161db409982770f1a240c486885710f204dc0328a8316ba50940bb92b280cb09dc3b681330f1a240c032800b10ae04dc8858655121a21e44809171032a2a2c5478c8b03120fac7768a0f20fa314c208853101be0bcc31b930e80cb3a2c2d48065001604cc3c48b5d109a0904131836f0402314a131c5cd1f6101962d4833d0016) (q (ReplayFast.packedGroup 6 0x403c45988b5114e232c8d7865b0cb2258427d8378891b174c249848d125e2e2a246c4931bfe2f742f18bcd1786497c48e88cd123222ec45386290f4a1e9c2ee8bbb283e50648f281f1022a2ad424681bf03122f22249cb6712ba2f7418a84931716090c59988630ba62f0c2f186291799218e5ee83eb065e0edc431879b04da090437f82a48927090c1db87bb0ba60f4421888b9086e0f945e68211092617745dd495d831a096c4ae47878ef61e1a4aecb6712ba0edc4d48345029a0c8c87d495d84862ccc5ee877317160fac7ef8f9d048226a41a248638ee60db443191de92b3090c599494d914e215c234494384ce27e249fc26704a600d249ac0072595236629688d89263018c03d852724950a2e5d38acd03fa317a0a1cbc70516050a492ce431c8e17b46ef47cf820e183412fc25f0f9e30d240cc819095612e46fc49158462090c13548fb8f7a2d2a47cc0d52035236606d82ef1395228e28f84f11221225e25488fa90b7201c44185af0a5a4aac3394835807e01ac79780d9208120ce2e8942e84bf1f3c12f4819a0d612cc6fb44278036109a3fec0b726691fd602e80631c811f5e298852f224d1f4e0eb869a80b32ee402c47d19b5601623e6c02f003609aa3e1d0b30a5a42e23c3c6f30f410b9e15c82e68c9f14e432747818bce1efc73d476d985e00d4133895c8e8b1d5470185588db7378c04a875f0f0a0424500833f23521b6a0c0c5d311fa0f543a2861f03011d162e98c6d0ba623f411483d50f7e26bc9d986110b0b323462a8c831b9a1f0a1a1c3430b091cde09680908a571384295472d8efe1bcc49846eda1d24382336c46d08fe263a295c587179618448dc860288c311842ad439f867e0ff41e8839e88a30c8c588416582ca28aa1efc33f07fa40b4295402d84861e0c01686ed08a21bec190903d0cda24dc1ef449397862ccc5ee849315691c9661c8e9a8e13111c34a47018a8a25c237ed4fd267509de636827717b5062e23a818a8ddb1bec93546c1832e49ca032c7610af601947af8bc7149501963b0857b0daa0cfc03246af9ce22d722c2c5851e3d092e15c8dd4805b1e0c14386fd1cba092c2284019803200b4244924c8d471a5c6e942e381020b8a34cd29d25211a5624483a914d9024e30f80931c151a26306800a8ceb392436b8efc8bab18a434440c386461754061461981c6036c722460d890208442408565162a025c30f89eb0c1a0f0c19194be8c1b2c54061c323018517561e194be8b4704d453645658d2e16a2240c00b0266120434b8f088a9b1a5c6e48f81183512063888243162a49a448188570d2e2d7456a848105f6436c60d876718d2173419183b1187618a4790856507ca295a240c699162907d61d8832307b60b840fa854c88f32ab45a48b3d169e52745a9819727f111de1f2846f867e3eca234c12106a61a8c7b74451850e39521cec0910b510e460ad8b5484e71ddc139435d87c61142015c01d00550b9e34a839c816701740594147803e051a11ac2430469054e02381528183038433a402b8056030211bc1d1204d071638b8c0682b71c5c59d4131a72e4fe2095c3dd2a4102462ea80598c1a016457c83e3012211dc8ea813081232be402c8c490c1a1bb457c921300b21cb4017847908d2114c099815b03890166048860d06ba1bb402c82e701190166048813300b2134c3c8890b119a242446d8709046d01663c4809106ba04cc3c88903114e183401087bf04862be41f1812b0b463ec476081150e4a114c35986910d1e01640ad40918bae0242173c33f004204c4240846f0e4e1a4415c91ec838b07143c8411387ae0cfc0c2812902b245e408941c59206229c1c8409186ba18340108af90c321bb410982e70d661a4434781c5012204a401a42e78b9e134c099878d1206229c2298390846f2fac6038bff176e38b45fe40918d6a0f5c048883505ce0ba41e182a1046d07161eb86c1038a06140488a008c1b183438084770d5d1c06380835d026618343af8737180e225c57c87890f7e1e4448091710e8a183c9d8474597fe1c845fa8dbb17dd1cde38081330f22242c466860d0b9a1c26389870912ea2f6476a8c688e63292c15a47018bae183612181331f62168c37b910487233ec48d7897486bb0e44376835d0e020e6c156439186ba0e4211bc6b30d6a0a5c11b45ef82f205842f3439d868231e21c8c391073a1cc457c439d87221bb457c83db05d20ff41cd8435085e38643e692cc87230e443c485e70dda0cfc1fe8fdc87231bb41ce87370dda1d7c35a86b30eae1d3c34887bd07a20ff408485ef0c1a0e4414c84308e6f1bb439b839d87ba0e7239bc7bd0dda1cdc57c439d873a22e22f7c33f07a2219c7c585ef16111cde1cd83db05d2386421b42bb857631a2398ce7b247204c423784810e4e0ae450e4727931618742ac80350b42228a392cfb1044e248a384c71319151bde090949b1b661e2a37ac121168a436a376c00b15f2287411486eb8646459449a46d7a17e4c6235ec1e901991a7e26485e68d27305c60484971775140e0b7850287230e44a7a468b8f5e071410987be8c1b1ef430646898ed62942329c0b52091193694a81928c9710fca298e92809f013c5da464197c61c6c580463b95ca1c6c5b541198c9a046231bc61f162d17e62a991968be32b6c28c4393862a3dca04cc01d0131) (ReplayFast.packedGroup 6 0x3bc85480cf0302149c3e190b50cce0e1c2d385c11f6e27fc1699006870f199c75484dd215e401c206934483031f744418075144e42bc0c085a71d5242e41a1c85b04fb05ac7db4181893a4ca43168439216242d4280909c82cb0f0c853415fa16614bc07790a905e6384c0748ed1007201d4067815f250e03b481d81cf2172199c0a0415f81da40ec0af81cf039642e40b1c5c11f6d057e859852f01de42a41798e1301d23b4401c8075019e4a1a084ccd70f5d00a612d8090804f0f5412d80270d6a1d7c3d785130c222d2c0148de50e9e13bc15f815f203e04220afc13300160e8433a4109845204a44d7838680530f6c1918164804f096c11480290e9e1a4401383db1bc60c8ca498108804f096c09682290dfe009c01486a70d221d3c3ab8755189604a43af869707aa4ec45a588c70c22179c0af83a10301057e0a689af07aa0afc4de815f02c6370c1a191c708ae09f21c3c58518d909f62d385c523120e1c13e8e23208e43647e088ef21a10e1e7069037214242944778fb484fb08841c3848f0b3a376413e8ff6870f10648a2827d1cb10d0e0f485c482c70f54a7a8fc703de17120afc15f1d85009e12d83d5292600a4348874f0452009c6f1832302130254500810907620e22013c75f070e0f543d7825b2926231c5a580290d4e1d5c62581290452002c28382e105d202542888a011ea2002c0b180f306ca053423a8d8707860d0c0ba8027027e0d12013cfd71f36392c84a802721f5141e150829721dd0e1e12d812d18961bfc3af8aa30bcd0e0e031807b0c9500a63af825b0d6600a41ea8164843b37f45af41658f5e144c174402984b61acc23693d71c0a1bfc12181290ebe0c8c18e82a1064a141c3b68029017e03240b2821d0d3e0f543d7850d131616f40bc853f0b7e1bb20b2c75f0bf20b748be40298eda0a5c150825b04864f5c094822909de0afc0b28a910052524c87087ad247a488403e807f0cf222cc4b9895682cb08a412d86b308da0e0c3b6829705420c8c9eb8e050dfe13bc15f875f070e1a7c1ea87af0a26059400588b31905059605d8164870f1d7c8be82dd07061db414b82a106461bfc11484ef057e22cc641838700150e0e3b682970542096c359832327ae1bfc6258229057e1d7c1c185ef0016320c27782bf07aa1ebc28988b28bdf07bc0f081eb07ca0a5c15083150dca1ccc48d84ef0c2e19fc28788b319061b2c5d643838706096c54883d529250e0e3b68507052e0a8412d86b308da38143af8a47070617bc1c6878507aa4ec45a586110a1a47422f7c32308ad0e0e283829705420c8c37f84571c0a096c359846d0646291c06480bf064a0c749eb8c4b048604a43af83831d0643848cd89ad0bf208742f7476d84520532283c75f04b61acc28393b08253432c3c08129284a0f8c54b810300fe1d7c3b6893f08da435c1e28ada8edb04a4a1283e3152e040c03f88b90fb628043b648b987c604a40c48a968f03432c1f18129152e01fca1281030e9e381412d876d8d6611b40c3c2b9006904a6094899502e6096c1f1861f012e070c1ba82b9030a2bda094c8b9030e025c30f83e304b61bfca498128830f22e40c382130c3e083c04b83e302e2070c30f9221012e096c6258375087a11841e182a108fe30bc4df41878426187c91088b9041e3c1404b876d030e248421e82971896118433690ef0f011db6109861f2442025c1f181298eda04a479e49219e0a002c109861f244222e4104809709de0afc0c38375087a0a5c1148c8313ce22ce4598e4b0dae3bfa459d2e70dae22ca0c3c0970c3e0f8c355893f030e18da45cc46d0d1e37ba459cef50d863b421c9c1fd10f2209420a83931d59024e20e809315ed218e20e90ec908b036498747298d56120a38fc5ff12411c6e01c80d1108a31ac04445b58a6a1ca22cdc59b0911004e29786c324ea02bc00980051eee127a249c079266d123606c927b2525110e5c2860d16f50f7e2f48648831b06341bc813317b50e5e166841486631d7c4aa418d97ba3c740c68b8b07be2ad43af83b906620f7c55a825b01190cc61bc8bdb01220f7c55a861f09de1d7c0c68b8b24d224048b8890911b6240c47288a70ece219c5e683310d021a345eb834517b202343628dbb072e0dd47fe83e1855e1c3a198c3df156a0de45ed809127ae1acc5dd84530b32089c08a8331179106361bc8bdb07be2ad44fe848d1e3a0f841f283eb16ce0cfc1eb805b078e25bc0c28183088602440c682b705721f6c2a98af688870f7c55a83e507d62d9c19f896f030a016c5e483d7078e1d7c1bc8bdb13fa08c40c682671402298c2218bc287c30f7c246865506f22f6c934890d10f227ec4fb88651eda3d4c20782f30a62073c1f0448d86f2102c3df8bcd17b649a448688791206215c1ef8ab51e3a090c599848d09260d341a98743065a04541eb871f239a2f22249c37917b60f7c55a82411bba0242246c40b06f2002c5ed43df92b20de45ed83df073a2edc38b871b17a6096c57943df86f22f6c2468bbb0dee0de45ed848d00ce0f7c5b3448d86f22f6c099819506d62f4c1bc8bdb0232045479a83ef848204b21efcbbb02420de46d28bda86f33c741db84930efe0de45c587bb07bd0de624985e3179a2f742e98bc30c521dc424683e50efe0edc4fd89f707da0fbc19f838b029617745dd85690b6a))) (q (ReplayFast.packedGroup 6 0x20b4103420580020f148538079078242bc17b810f2172076c7098087216e043c85c8523083200e49d3417f82fe043c16c417f82fe3b4408782d72171064e2d790b2830313f47148ce482ff021c85b810f2172148c0008419019e039c0728e13215240ec02e865702fe0604857842f081a0bc410288270b3a088c2f089d48303073c1bf85a70c7a2314417820282ff021c85b810f2172039481d8657019e3edc476882b24a217e2087c0010832021c85b80cf0a9e08d481d848f047642c47098835007e1f743ef87e310261fac416810f200e06046728a5b04063b4432a80e70ca642a42f4840d02fe42bc07d838883030d04768823b030242c2087c23b2162106404382351c2620d43ee887b0bde000485b80b5021e064c51d864a868308ec8588419010e08d470988350fba21ec2f7903b000242dc05a81990682401c85a810f032617a421245ef832a08ec8588087216e384c5e881811da108ee11d8e12891f07340e590af07130dfc7db4341833a0e2212ec65f200d08ee11a903b04ba3edc0e5805d0002021c85b80cf2166148424780e7215217bc928901b214e08ec1a0807b00ee42d4803810f00e10d060008235207642cc24780e72152017412e8fb70396021c85b8521019e17bc928901b214e0d041df90ae868308d481d90b3091e039c8548087216e148402e8a270fba17e212ec05d046a40ec2a780010832021c85b80cf016a0dfc0858167215e0d040b58f4b007601ac85987dd0a42123c0738071215242d403d8a26846b08d485880b1017202dc12e4235816202e405b8947215202d44948ed11c2600043a987590832021c85b80cf1a3e13f433f900717a24c040cd82bf05963d2c840810500a6293411a84390d2e1c0a33fc0b5016e02e44948ed1010e42dc27e80b1128e42a4709854f0bfa23a43f4887b0cd6194c26e864b8bd2192a2fec0010eae1d4c3ac8d1f058617f2325c4252169153e04390b70a9e148485945fd9cea429a2fcce130bdf1064949454f8b4e000404390b70a9e17048598fb71c2636848cf89ff0782401a2dec195048605222a7d0af016202e405b854f2076251c85482f10b7a3b44709803900ea106406785c10fa63eda2a7ce13010e153c85b45bd810e42dc0728e132076153e2de90b28a0f021c27f90b687130e247a544638fe6401a1b5c36b08c500062a78ed1010e42dc85985211c26141c000854f1da2021c85b84fd216202c405c80b72166123c81d825d928e106412e818c891f3b447098039010e42dc2908419019e02942de87ed1056225444f85bf2162123c2a48dd709de13d42f5d00713d242d2247c087216e195432985e909fe033c05a896d01123a4c24745bf8a4213f42a5454f88320394709903b2526021c85b80012166384c072903b0b7a039c85485210832033c05c87e50fce2144450854f0caa241c18290ae8b7b169c2e088ef1f6d16761f2840d144e10bc4e441819c2642cc20c80cf007e167403587dd0fce49444508087216e220c4ce85a701ca40ec07390a90a42018c20c80cf1a3e24e42a790b50caa137480380770392289c10b901b215e42f40c090a68b3b039c15545858a4a152a000c00105b30b6485945078832021c85b80cf288e28da16cc0b5016e02e404390b72172195c81d89291da2161485a82d9016a02dc05c8087216e195c81d89291da203ac8548507016a02dc05c8087216e195c81d89291da2384c20c93008b0b021c85b8657207603ac85480b5016e02e44948ed11c26148c20c843f09ea16146fd87ed0fd2492443d862d0c4613522c2c0b70a0d12662c28894800342e400082d71da10b6604390b7017213bc27e82d885af384c04390b70a46106406780a5113e13fc2a440a588321612000d0b300c642e420c8087216e039c07290a92076000485a807b014a42f417980c0814b42d47098087216e42e420c82d7014a42c216bc523007e369a052d0b501ca40ec0e780e72152384c04390b7017202dc05290a705da4a2448b40a580a2039c04390b7014a126416b92ff1229126670984992101029604390b70a46106406787e71142153a000c0e72152021c85b85230832033c00087dd0fce220c45080a50a92310c21c84ef213a42f2000c0e72152021c85b8523083200049a942d9a05e42c2052c419010e42dc07390a9188642f470988eb0d6e53f2000c0e52076384c04390b70832033c44f92490002039c8548e13010e42dc05c82f305da42f485380a509ce200421c82d911d61adc40740a59c26021c85b8509014916169288a36814b3cbc858400180ba227c44d9251014a00040354507857e0b2c16190812746429a247cf4b071242d220cc087075506061df85fd0d9e53f20afc087216e02e427784f5205e42d2043c0e91da2384c98c815f217a03b481d80e91da203bc85480cf0fba1f7c92887eb03020e1c0438f4b0832129c709805d007201d485994b90f8612cc2d08055144e23e485d90af214e123c840883f03320f0c803448f8e521aac2778915057e022a20cce130072199c85994b90966015485d88f309de363c0459081057e0b0c3558915214d0e260ca8199200e040c2f5418182be42f4076903b01d23b441c3808703023d2a043c7df0fd6021a1c3c1cf039a072c85c90af1f6e17047544181a1661f8c41687dd100e057c85e8e1300ba03b481d80e91da2) (q (ReplayFast.packedGroup 6 0x202c51b83ab004a199c85c816b1f6e42cc07d86728117065401281a7200e022c0b48fb6811719e47328e130fba0eac51b4045808a013e0688e12808b00940b58fb708a6065432a8e1317a242dc33c903b11da20ac92894b9146d009604584a7009e0414858817f004a065407e84ef0a0a3b440228e13020728dc068933c81fb013c087817e804b05fc0278001004a14143e440259c26022c02784cb1da2013c0bf85330002009408190070ac2022c2538a370fbe1fac0688105216201142778089033203f2012c0250552090c2db417f82d6013c04584cb1f6e42d408290b11c2642cc2938fff2166017c2d385af02fe42e20c0c53514f6017c00080d9039601b43ee8813119e0bac06681e92892401a0bfc04f011642cc29381052162384c01f90bb00f6129c0bf87dd1106271c35b83e71d5242bc0b9903b144e4dc4854417f80de384a082c04f098a022a080c0e1007228dc3ef87e30fd620b4044944d1bae13bc2f5405581c21a62027d0b302e640ec0b58fb70396384c02e90b701c2022c2e884a70a4223bc2d790b90202015426490bb14f60414803807702be1fb4925817f2152013c7688039033213fc044417f8002085c17890bd100642ba027c08b0202132485d85e505520b6c027847302fb04cc588415fa572384a082d0bb1c26017404584a709ba07a485a92b914f61484000889f12620bac066853d217a161424982f309de13d485390a928d63b42080c16b1f6e05cc81d90b71c2623bc2d790b90a42038404585d1094e000485884cd007e3cbc21d93770dca1f743ef87e724a2201c45085bf1da2040480381ab035e137428a87c8820323bc2d585b103960174070807701f648943e283350d0e23dc43e886125320db207fc00109de13f43e48ed0811703f40008e1301b2022c858803f01fe174c0b58fb7020242cca5c843b00d62f0c3ef85af10fe42e488084ef06d5040608080011c26036404590b1216e05f479787e7114204143e484ef112e42ca082d0b1216e3cbc3f388a101b23b442df90b28203022c8588101216e05f40c641018002384c06c815f200e041408087dd10f646242ad87b3217242d485984ef2451040604590b11c2600fc080806a820b022c8588e13007e0654082415f811642c4709803f032a06ac082ced1020a02243f69251020228da082c00109de13dc2c187fd145e42d207fc08b21620094709803f02e640ec06c816b1f6e179c2d38115020201ac3ee87df100e21fc75288f1002203fc78e86970e06119427785930ab622b485b890b22d609da080d4b9011700040bf918902be0404236817f0a1a1404012810502d63edc0008e130bce022c859805508a6045468f90b90b5e2f0c25990bb0d561bcc3cc87970d4e1ebc2b18537233642f42168181075e08fc1de860683031d64196833b0c063ee459f4101a166057c0bf8501216a10fc2878ed10a1a13bc012810502d63edc70985e70116015468f83a9020242e42d78bc3096642ec3cc87970f5e4a7c1aa8149032a06b438d9006820304040bfc025020a0eac1bc85e682bf009408285e70ab60eac1bc4105a166169c709810502e605ac81d8fb711de156c85b41058b4e42cc7098105216e05ac7db80a501fb05cc81d40a59c26143c7688501216a02942598527087e034422284ef02be129498c81cb0fba1254403887b11e2055426b80fd01fe1ddc342872310f9057e70980d10072368a082c5a7216605cc81d88ef04f904060009188811704047db8103200e022c2d389ff10121fac01291ad09de42cc0b9903b1c26036447790b70a1e4d74768408b804a109c04590b31a3e179c709810521d21a9c35482a8820b1e5c85d84b3068a053485e408b820a009468f868d1cbe43a43bd85e6804b022c85b815f011642dc2d090b102fa1634709803f004a3cba0bec4b71c25057e2d084fb2161022e04585db0ab5043e00085330ac1039629a8560816b0b2c36b40a59f7e28da045c4ef02e640ec2c685a11c2642c4a5c80d9007e01ac012d0b30fbe21fc012408782da3eda000c0a51da2384c07390a9021e42e4045903b010e42dc20c80cf016a000485340b580ba073c291901b24a24a4a000c0a51da2384c02e80e72152043c85c808b2076073c04390b70cae148c00087570ea61d640678d1f1cea0efc80390af00ee10344e740a5821e42e4045903b010e42dc32b85230832033c2838549113a1fac05280890072384a052c0a51e96022c81d80e5016a06540cc8462814b021c85b810f2172022c81d86570a4610640678041033a0604858815f1c520222045c10f217202e405a80b7125203ac76890a902fe3d2c0528817011617f480381d5033603dc0be408b814a1fb405a80b7017224a47688e130072039404390b7019e4d8c6fd808b216242d427794f8814b02d405b80b912523b440528e1282ff039408790b90fc2401c0ea8001016a02dc05c89291da201d4709803901d642a404390b7021e42e4291841907d20bc417690af077e429a072c5e902fe081480380e51da206640cd903b1e9603ac10380530545081e00085e902fe081480380e51da2066c7a58105021e09c42de40e5821e00042f4820504e2401c0bf819501ca40ec0cb8f4b020a0ce497a4205810e42dc08790b90a4600041e090af078a076c85382051da2039c0728e13215240ec6f48657081a) (ReplayFast.packedGroup 6 0x14a40e780251e96000402e803b01b201ac3ee87e3110621ec0ab882d05d6080c0668537217a42cc21f862d138e188c39184da8133003c0128f4b1f6e384c01d80d900d61f7442d90b280e3003c00690b5004a3d2c2f6865f1c25013e0128f4b032a06747428ed0801f013c00783aa80db241c513884a801f42e4007805580024722027d0b9001e0632020c0251e960674020400fa166003485a80251e96129c02785e1001e169c2e0862d02c63eda027c4a7001a42d4859843f0a4e018c0128f4b0002131426490b71c2642ec070803b00d629ec0af87dd102e220c24f83e7100642bc0e6938f214e1ffc0f4810e801f003485a90b30a4e018c03d80251e960004858800f0a6a132c70990bb01b24ddc0368a7b07ce1f741c388cf05d603340f481ed200e3edc0cb8180801f42c400690b5216e384c79787dd10f60f7c212400d801a3b44027903b004a3d2c0ce8041001e42c402480ff09de384ca5c8102801b42cc027903b00e2141485b84ef001e42c4006900700ee072405280ab00aa026c041800105d603340f790af05ee0bc485482d501320af2055c025009e0034038850b03e50296254852100c60384956400d80aa026c0388505216e003c85884a90a42013c81d80e10a16020c0008d1f03d2033417580a503621ebc33484dd0b4e17047db81cb0019029604d8001010601540f480cd05d617fc0388505216e003c85884a90a42013c81d80e109e63edc0e592cf001901560388505216e003c85884a90a42013c81d80e109de42e432b854900aa384a04dc0710a0a42dc00790b109521484027903b01c213bc0128f4b0a72137c85c809b039e195c1018549032a065c44d900710b63b147db4071809e40ec00790b100e242dc07080a50a7202aa052c071216e013c81d800f216200947a580d7014a169c2e090b31f6e1484254932902c7468494740a5a166384c03890b7001e42c406b804f207600947a58f2f0fba204c052865509ba043e97c9006814b01c485b800f21623cbc3f1882d0a42018c06b804f2076038404180251e96000405280cd05d6043c80385ff09d1043e03b81c9032e211206bc04f207601c485b80e1001e42c4055d0b91c2612dc02a890e8137003c858882b24a2026a038c04f01fe40ea027c001009e3b4403885330a0a043a038d0b700e242ca043c5e909d901c6043852100e202ac00790b11c263cbc3ee880724a2037402e80010ce642e433584dd0bf6401c175807703a2492a055c0251e9603d40434071801e42c403887dd01373cbc70940718b4e003c8588883133a42ca027c04f010a384c0688e130b4e003c85880251e9642cca5c90ad0fba220c403932901561f0c8ba8162809f003ca5c8025001e3d2c02790070336384c8588049020613bc0b4404f80ea00947a5816d1f6e03d41be90b903b201c40db82eb21661f0c2d7804f110d01c60b68fb706fa42e40128f4b01ea003c85890b7216612a429080118ce616bc408888d2651003e0128f4b001e3b4400890b300e242dc02080d7033a066c81d90071c260eac85687dd02da3edc42d837d217101c629984c50359003e223850900a2003c03885db091501c600784c900021424a418c2f00e206bc02880010a12026c29c90cf204106be284902e834f14ec93f400f80a20004284809b2906111c2428e7b001e42dc29986770ab9003e00085092906014404d8447090a121c34b858d004a3d2c709803b032a42cc15f80830962037403587df242e20c409380f3001e24fc1239080833319bc2b0417f804a3d2c0ef81e504ba40ea080c0d11e15010670990b7004a3d2c02083ab09fe040a008c4470b4e020c000807502fe129c26284c92166384c3fa90b72176037451b852102be1f7444f8883093a128c00883e7033214ec7db85c12172040481d81a725d505fe0bf90b70a6606b628080ff25e640ea0bfce1301ae05fc8598521004a3d2c02084470b4e01ac3ee87e71106228424e801103323edc2e090b9020206b481d4101804a3d2c0ce8657020106b62d38447216605fc06b80251e96010403587e7114214843ee8883093a00440cc8086834f08641758223215d06666d0919f0a4227fc339900721721c7c277854a82ff15041d54169804a3d2c803819b1c2600048588bd1216e14cc087c6790ac104160128f4b251e20243f584f912d903fe7098533004a3d2c00080d901fe1f8c4168105032a0674768809b003e139a082c5330002158432a86670406073c85c40ff804a40ac7a540fd81be4b7207dc4af031902960128f4b03da078c0f48fb72076401c0cb88ec808b3cbc94e88a2804b00947098655216603f405290b70756148406e80fb2162168402284ef0a92057c44f404581f642c406e8045004a1954000938724de3b442238a37216a1f9c27a8a3e814b03f48598025008a19e4333903b217203fc85885a102d63edc2d780a507a63c6207fc0250cf240ec33390b91c26036485984ad007e01ac1a187dc81fb178401240fb808a009432a80ff1e5e4a744884045808a3b440dc802501fa011476881b3207606ac80381c9032a009432a90b701c2080c415808ba4a2384c1d59292808b00940ca8655008a42c4709808b207603ec85b83ab0203034451b81010fc642e4416919281f703ec80381ad004a03f668f8e0e81f7022c81d8e13004a19546eb882b24a2))))) (q (q (q (ReplayFast.packedGroup 6 0x184c307894483ff0f443dd892b1b8e18440ff8a2d00ee01d409093a9103e22a42cc91f50bca030e2e980c3140d07fe4d5898d1312174c2f289910336261a0f9c5dd1459079604b84610add078e077846083bf240c42b81dd86a606620dcc1b90069075670b9261025240720e8cccd0f5d06e611982310c9a46aa0dbc0b7250106ce374818c835f1b0410a40ff903203fa0d6cfbd23a503f60e680fc835311242cd419b88b21c0202cc95100b105169218144805700bc0154199809e2d7a026c04d06e1065e01e9286829f1de40a74193a37a1b820c3c393115d056e1da815a8303019c3c8417f848204544a887d0804f096c013809082d3019c9344165873647f20afc323143a096c4404033914e22ec019415b8f7652220abc32305c60f6c20582bf073e3e2ca1381fb07fa0e6c15b814d086210d42178e1d0f7a06a40ee815711fa057c1ce813309a602543c681631206312c20e8c191176056c0b2846713f105960bd824302ca13241cc4165885a4e4c397871116ba3e045604163873623f42f3415f829a0afc4d7815ba12a43ec88a82f113b2392a0abc14d0bb6055c1ce855b04ee26bc89a4157825a1c14156409f813e023c26f8474828b186c0a241438742356a087c4cb0e09041665781039ae212b46b340ffa0f241c42568e0081cb38743df40d7934e11d400540c388b22f0a055c02f2061029634786b281431ebc3a683c6813f0f549c4875918e229a204cc3d505d20d7c04a818680e319144dc405583fe290c3304029825200a2027cb5d0132013c09987911216233448188bb114e01c47a6805508f22d8204cc13300e22d2404c800b067e1ac41ea8b6124d2106c2e78b42813336a43af83d10f7a45f47a640719b52022c0388090811704cc5ae86111b5213bc3af804f167a267c4d189a501022ab40458867169e2d8493489010e2a45c4570809b164602945a18099031e191a04cd4df07a21d7c30888670132028404f940f019a0c9c310808f23be0ba41f28942814b49a448588cd120245c492f86291e4a4f9473083f107e63f844b08ec881430f4415b83ff07950266308875f299e219c0c88099056e0c7c1ff835f20d224fc3ab846d09c208f4295409983220f443af861110ce026404f89f9127e36641e182e0813f18442368dc109c214ac4c2841d26da40ca04dc75f0c22219c19f8f8b284e0ff40c8818f057202644fc833108da14aa04cc267012a3872045cda916ba18443af8789134a002c35893b10f7e2d84045818f080e540a045c3d5067e022c89782b9056e154c6e08a0508fe3c6a045c33f02662d74308875f07ca10147b68f370aa618843468df51b823dd47028a69127e050a040c75f025202341dc800b067e201402d407184b62ce2027c04f167201c45aa804f005101c60ad804f9b5201542eb811916ba013c5a78133134a1dac3c5890b0e2a2334570833300e22d245b086290cb215046e08a4a80e31dac0998d891e8e150426791b680c715046e0405596ba36a409486b0809f17345a1404987b6084430f809701860702019c56b06b1007e019801f04d501068218b5e804b036c159803d254100469738e4a801f185c1ce400d816e0c1c7f54001801e40ec0b68fb72166003485a80251e96384c01d8001002201c43164011800200947a58e13007601047db80f5001a42d4859843f0a4e018c007903b00f6129c1d584b32176139485e80552172076433993151012204410f8893111a135c25294b70e46221c06d80d121523b4416a90308003004470980411f6e42cc007903b0b4e16bc85c8001094e462c1d54001804a3d2c01d800d216a42cc2938001216e0374a23806a800342cc007903b001a42d43f880010bd2143c74984991da100460128f4b1c2600ec0208fb701ea003485a90b30a4e003c81d90b12972004402490b90b4e013c85b87f10bd23a4c44a925100dd013e00690b51e5e03743f388a112710006007903b0cd600040724041804a3d2c7db80f5001a42d48598527001e40ec00084ef008242dc02790b12972004485c853503310126024932900e32224446919f0fce027c8ba404f9f6e010485b84ef001e40ec2629354808313bc00690b5001e40ec27a84f11da242c40288e1904de0654803804101ba384a020c541004a3d2c70983ab00763c8c035400f8002003c0e7804f216e010407086571da201c4858808109de4e1c0ca8203011620aa040c0810117013c0454081809e003c85b865701c2003485a889f232101c600690b5001e013c85b8657008a384a027c04f216652e403880251e96013c8588049001e073c00690b5013224c4928806b1c2501fe63584d480e3384c05080251e96013c8588049001a42d400785290102129c03587dd21664ddc42d8fb7099601c403f90bb215229ec07c83e68103013ca5c818c80ff003485a81e50e7205fa038c00105e20bb417990af214e42f404092fa809f01fc7db80251e96003c0c9928f101620ac027809b014223b432a8071094e003485a81051da2143c2ad409b801e01fc7db8193004a3d2c07a800d216a14a40e7807b110e026606c8e1280ff003485a800f0a52073c03d80251e96384c01d80d90132401c0f2928700fe000417580cd0a6e42f417f82f902ca42ba04cce13004a3d2c00690b50aea003a038c04f00e2401c03f809903ca384c00690b5001e) (ReplayFast.packedGroup 6 0xe84344429b9a320a6c6ad42d999420b5e6ab82b38962354a102c11506b9053e1f5886110e624648d8814f081e283c77682fd01be18e4102417f909a05fc51240d581aa0b2c18b427d8266090c37b804e84e3090c027405380a62ce2137cfa710aa2bea0d6cac7035a311a03ad08500ea3b2c773426ba04a089c21142638df6415a12ecacd009e1bdc6094253a53e17c211ec2410479092e306823d87223d3c11e423f82660e74120884d047b2da45bc423b8482090c11a42398e2a2b5211ac789166a0662119c32f1f7107860f0908a817702ec05f86508463060484d4223825a179a10fceed141e14c41f5832f10f221743ec840f08222bec8d880df039e064a0d6c1210359086654391c30e4d085e071852302750826a4a8730840f1d1412982e680db1d243af90548013002403641978012065a059c00901650816004930e8407002484641ff80123fb20f9c0090981078e00488488383002451341bb8012085a0a9c00902a5069600492868183002406041a380122bf20cdc0090d35064e0049554830b002487b4183801254220b8c0090f9505a600487f682b7002446741478012492a09dc0090ff104d600487c682630024917412b8012493a091c009241d030e0048912813f156c24182770376446a04dd11f1b2e44a2049c28d22ca08e41c7408b8e56436a03dcac300f33e04605407784b6016203ad08511220b1c84440738266385a029cf4f0c7500c629a86bc801300243888a8e80132a3c004813300623abc473403180620024029840b001601cc542878300ee01ec53c8a9d0d1a05a448188bb067e37d403a8a59272617dc5168579149101d6004858101023344524895f145a090c70d808a80e701ec03c8e2b1539014e02980090f2204cc004406384860662029c9dd1e92090c48188bb10ae207402989a31382024c004807700ea2bec8e98241022a02440948dab12be4ea451640538ebe01cc03b807b067e509c7c583fd13462a3c38a89770572014c120826700c6257c1dc8189137e29ac52c868f117e048c2f9406380ee01d49d48353145a04540a2803080a70f44004807300ee01ec04888fb14d62a7404d812a8037096c0ab400980122774029801b12ed014e12189a3018629ac0298a99273e207c8e0806306a604840f9406380a64e7c411887703fa0e5a00dc0630186006c0298131013e303a098ca53153201dc03d80752726230441293a90346098c5a7406380a6002400d8a9900ee01ec03a806314be278c0fe85f50ad615c451a85cb149d018e121801b00ee01ec031939f1036472c095d3c314b1018e00d8a99001201dc03d8075130227449e188c1104a018a00dc01b1539014e029895e813f177454c4063a75217744e6401b803604aa018c7131431006e00489dd153218441ea87b9003616242c38130803704d40318a990c220f543ae93b1001201cc03b8075005e006c0188347032228146f88fc7013e1e747594063826a188454c861107aa1ee4029895f14d62a3c5e0813103fa209438888d114f2018c32e4135953218441ea87b91eea180c27081319532014c039807b00f22a3c5e088210e22238453c8e2b127e056a029ca990012178c029808c82472a743148a48812725dc38a8a8e80a7048c09881350276024c32780528127060c1048a9e80a704c409a83e30c3e014c54f81c300ee01d40b88eb280a704d43ae917f026201d403c805307861e7476f4053849606140988123026a04ec094861f00a602dc065870b03260dd4a5f87c10b5a051c0f24053830a04c409181350eba45fc039809300a6174c1db80750f323bec0d2839480a701cc0c280930276187c3ae917f0a0214cc1ae81e3087a52fc02983c50c6e3b6c3008adb1fc61dec3c987951c6104ee039807b00ea01e47958ee312660adc0c183c324b6218c7818f11230e3c3c3d88a9c826b04c403d8075026a04ec098807500f604d403c8ee312660f0c7818a9d13ba0fac4e0413b87463bda09ac123089e13ac22685d31fc6048c09d8a9c824704c41f1807300ee01d403c86130312048c49981c11d620ae415b819b184626cc09a84e32335066e30983e30312070426f89b282b726a4542413b93ba01dc52c89c120c22922098c097025728643898a8e80130024061c5e31531002609581ff1532090c06189930bba288c2f289ed0ba628e41da87bb0eba01d403c8a5f0c92066c3148e611412247492f83e507a20e7c8bf8431086629c44db894b02da04ec09080091eb5030e2ee85e5076a174c3dd875d00ee01ec03a82031182209410281311442395c9d480c322fe2522098c3b50f76174c2ee820307a222ec464807702b628d40988a9282b7188c2b887bb0ba617942ee820311820f4441288bd116a22a403b807b00ea395c9d48453040e2a148f9893d14062c0c0ad42078eba29540c68fd920ce254c8bf8a10840b080c45e88b5115226444c3898d0ae2188c7ec89ef13361e1c542420380ee01ec9c99163144107fe0958a6f14a629cc1cf89bb03fe174c51e41ff8ee601dc03d85710c6217dc45e88a9116a17942ee85b313e2303c24b91af1c4a2a142298a5514c104ae03b807515321d743dd824303fe2d3c2e985e50bba28f44f88c0f125604ac308894f14164ea48e7906683ff090c3dd875d03fe24ac0958611040625944a085d30bca25240cd893c8407)) (q (ReplayFast.packedGroup 6 0xa4c000800d1a7a036c6ae875f0e921d1c3ae8e991aa6129c4144017801a005c1558ca11aa612b4265818c802f14dc1498311002e00fc00c8734807f275c2f087b2802f0c441178293001a005c01f830d1a7a32846ad8cbb1a660b0c1769004807f00343d58e8705c9005e00b828d00331adc6ad800d1a7a32846a98d55007e39f200bc4530f5214643af875d050e356c65d8d5509ee4692006c01700861b94006875f0e921d1c3ae804c802f005c00c4043802e01ba00cc2951941005e02182a11aa6010c150800d031a12c46ab800d031a12b402182a10032005c86380f9138a13bc36b80459aa2143c65d4043803200340c6875f0ec200b424184ef0086430428786d71985010e3af8761001a120c2778019031a12ec2598d6d0a1e1b5c65f402d808a040a00cc00d031a1d7c3b08763057e006400f8fd5053a027a00cc2bf0032010c01640a1807e00f46874043801a063402192d5218d010e02185c3013f0414022c0a1095612cc6524043998632fc2598c8e805b00b4006818d195635b42598d7d0542355a016c00d031a4b1400680428033006415f8045013e1b94006818d005a02866b184b9194d027e0228d71008a0a846a9404586020214006818d0f521d7c3b08045096612b4258809f1aca120c28b84470912007415e409f8602005c00687ab0f4603bc04f82a10656431c07c8e8f041a1004219409f805a359a022c04500df050c6574045801a063425586e5194a00b6180800d0ec2222c15e4019801a063400c802d09660112026c6df0145011664e82c7193100b601682c71a760a84699402d9a320a8468540199a220b1c69a4017801a1d843af87a900320f6405f800d0ec21d7c3d4801914f602c40c687ab2926157c14e90c0801b00343d5874d21b900360168297002e01bc01684a7001a1eac3d1875d0ec2027c15084330bc20284026869f0996328467d80011aa2354c6ab80131aba4c7c29d8d591aaa195c02240a1801a01bc01682a10bc20a74253875d0ec21a7c050409f8df600b200bc02d053a0a5c150806f094e00343ae87610bc21a7c265809f0142005c67d80011942342c6a78d531aae073429081e2802f003467d80011942342c6a88d531aae088421d80170a423ffc0598d5d01e6274c0b38d590b5e338a050c7a90e8e1d343d587a306ca498c1c68cfb000232846858d511aa605ac06c822105a210ec0e882f5016634cc07b83c319dd027e3a3874d0142498c04f81ed03d200046858cef1a9e364467140a1894e07ac050409f817a3562037c09f005a129c15086fb052e0a7465080011a16088401e806f0fba488c0ce8d4f110a05b4671419d83c20d947e7814d05fa357204fc21b04161d1c20f8429005a129c00687a90e9a1d2c6a78ca1052e0a7493180011a16088401e806f0fba488c4428ce3285e0934324809f1ab1050e1508ca0820f1ea43d587a3195e34146618d5b11ea05d40ce8108805b00b4083800b0266050a083c75f0eba385a073c75f125902f63af874d0f561d741e4818f020e1a2412f40a183de079c3d4874b0c0a1d743b08763194233ec6718d5919de355c06c92930cae1f743f18b4f181e201c5c9922513fe065470d81ac805b129c3d587a3076200b42d2820b0866100c2f0804c805b17841d88d5b0ebe1d74050802d00ce320c6a986bb029a3572050c0c906520c8c190800d0f521d2c05080bd145e1f5430181a11ab102f665084a71aae0eb43f388a10fba03740648d53099a02f401792d902ce13bc671858510b6357429e8d58817b1d7c3b1893706050286064800d0f521d243a3874b0d6e1b7c7dd828f01f214f43178603013e32b46c08d6f1a2e35ec1fb8d74809b0ec419483230642102c00687a90f561e8c3a585a5038e082c21983052682079c0bc8605013e340c6568cf3091a4c840ca804d1981027e3af875d0f9d00360068295052e356c6508d53096617440c6400d844a1d243a38263031a003405f80c905361b7c15082d8801b00343a687ab013e43742d2409f8e920894131818d001a0ec42e78b5105b100363a687ab013e167c00682a11aae089400686fb0087063415082b31941003604f82df017a089435b85a70e920284006832b01ce415c14a828f1aae328465d8d0b1aa6010c6cd400d8e921d1c065800c81430b7c05e87490e8e03bc07c914d0655027e04f82e3014207bc0f5835681430c74204409f813e08943a4874705420a5436f409f844a0b8c18e82bf0f521d243a3874d0f561e8c3a5800b0792028416a8cbb0b9e328404f8e6924b220cc2e2409f8ebe1d743b0809f09de1b5a175c4ef12d90b8e112874d050e31da14dc7490e8e03e43714257829a26bc6ae4225844a1d743af82a1053a1c142d38d0b194200f426584c91aa6355c4218d50844b1d7c3ae825708a2173c3ae875f044a1d743b08257062a1d7c3b18d5b0536304c5ab8c6117520e845be8e39159e1d740ea429b9ab632bc14d875d0ec2095c18a8763183e06648378c6d17661c5c38c8c050dae0e846618b85012e38e456b42db82de33a2168c22126964d7a12bc75f0ec604cc0a68d8505b60b441808d1905c60b9c34483651ab61c5c3888b5d048a0a541cd8d2d195e0bf47e788390fd623a466182d504ad0b9e63a872118f90b8e3af8c730e2231fa16dc133029a36140998d3b0e0e1d7c63a81331ab6) (q (ReplayFast.packedGroup 6 0x1a40378d1119fe34946b5852903fd01be06d852d00de33740c98cde80df14b42d781851a4e1cec6754069801a350c6708ced0e763512026c18d001a1d7c3b08d4b1a3200b4241850f09de02d4661404b802e0064009804d0096005c009800d0ebe1d7405b80cb06260c2c1878563054e199c3828d171a9234ac6c18d390d6e0d9c4718cc10e1a275c6ba404d802600341bb905f07420a8a025c045001a1d7c3ae804b009a360468b8d490e0a0a6435b8d2b1f3e488c3ee8e20809b07bc1d88408809700348a38d5903de102200cc045002e004c6578c970032199c6568031039e1d7c3ae8caf0e0a1adc0098c99001a327c64d836703fe323c29489d71951006664b875f0eba1c1435b8c99001a327c3b085e70b4e006464981cb00620a8c64d81751f3e3244565883c803300340b78161228e0a8c187822c802f006465784cb002e01160b6804a802f006465784cb00263264651800d193e005c35b8c97039a010c64d836703fe323c28e80e913ae158c65486670a5232b2021ccaf00630a646504019802e1adc00687490e8e006402184a7098a132c36f8d711f76359c6a583110876036c9af87dd0fca220c428849f138e14b46bb8d81010621640188d048087010c00c8013001a0ab40bb800d1a9635841788d05081a0b344ec40438032005c35b801300860114025804d0caa199c0bc829900de01a406d8e210fba1f8c911882d1f3e34ac67b8d2103b60432034c00d1a7e33e468e80f119c10136025875d0ec2156c2f384ef02f2169c14c806f009a46241ab404d807a003406780e925961f743ef880724461fac0268d3f1e763382026cf9f1b1e32e2025c75d0ec2462c33c83570bcd01160b9800d031a05d41d38045095a354a022c00d0096350c0228d62809700340258d3f19f23534670852f05fe030a025c05d1c421f740228d5f19fa35a429781c0808b1d7c3b087630906109c28792e9032a38843ef87eb007a20fc65e80691969010e0c68019007a005c009800d02de05b41d380431aa612b46af8d411ad233f40e6820280871eac00680130ebe1d84241850f05d224b200cc013001a1d7c3b08d091a32343426582f1031a34442568d0f090614042878d13196e149c00c8cdd02da25ec0e68cf48033003468482f103ae25ea00bc0130032010c6578d19007a358433c8d051ae2005c02240198032004c026855b1c12129c9b788f300950136009800d0ebe1eac3ae80e705d2143c026818d0e0a0412026c019029a004c25384cb009700346578d4b1a3235846c08d8501b600f417881db0a62066a00cc74d0f56437429a86210026003400c801f0086359c6578d4b1a32358406d82f1009603b48c5866f0ac2129c277806b0fba1f7c928888310f61fac6c78cc30f6635dc6b88931102a271c74981d703a61dd42a8404b808632bc0098d191ac2006400f80451a0900c60068d4b1ac21034178874d0f5619c406a8d3b19860c240748031079101160e6800d1a960bc406d8d71005a01ac0cd87e50a5e149c4288d851aee19c43318d3a80871d7c3ae810e803f0284652804b193100663af875d0032131c3824019802600346578d4b1a3235846b880db007a005c8c588590cde129c704806b09de143c3ef8cc30fd6363a00bccaf007a00346a582f10f521d7c3d587a30ec234140e680170a4e35dc7b084470a02330c36981bd0211005e657800d1a96036c0d24013802e0a443a3829f0e921b7c3ae8013190605346b993028027005c00982910e8e0a7c3a480570dbe010c229800d0ebe1d843b18133029a35c46bb8caf1a9634b46c28fab0a4e10fc06d86c3085a18fc253823109063f5448184ef0a1e007c4538cc3057e089c03f88e880271d7c3a4874700261b940518019008a1b7c2aa40458026006405182410eba1b943af87490e8e1d8c36f8f4f0081006600b83a10146006402680130dca0114253875f0e921d1c3ae876302de05dc36f80411d120484058809f1b7902c63ae8b8481470a4400b4019802e0a4400b816f0026011400c86e5094e003468e8d231936337c6908e970fba220c0588d2510b61d44695931f1a5d006602680130dca01143a4874701461b7c0068ce105de324c01d84a70eba339c35f935719060064115949081631d243a386de8147004c37287490e8e1b7c0268013008a129c00b82410ebe1d743b180411d120e840bb85d10bc2028c6418c370d1209547908c5a81471afc35c8ca71ac633fc2c7826f0935013600b8291009a01ba04fc00d013e338467c8f0d1a39027e06d8e970fc620b407e8cdb0ae633da037c00d02ea05bc6488ccb1992333c3328cc6809b005c2e38017009a0a4402284a7001a01bc98f817519a6332c6648cd901b620a2037c01700260a44006817519a6332c66488d919a9013600980170dca027a009c045094e005c3d487ab0f460134037817502120b6c6b8809f00260a446964013801a352c06d91490fba216c6c0880701ea004c9b38d85263e358204fc7490e8e41fa037c29f002d013600b829f195d011600b818d053e027a021c75f0ec2111c280848a802f005c6508d5100860a4c6ad8d53096613140c64043802e3544650800d0ebe1d843b182ab098e1ca47ea84ef008a007c01fc2bf0dad0066177827b0491005e00b800d1a7a32846ae80191ab64df43ee88830ea2354a00ccca1002e) (ReplayFast.packedGroup 6 0x4a443f2885106320c6c3af8005007a214c3cd945e808300347fc8d2919ee0ec4020803b02ea3322020c06b0fca1f9c42888a1120e2a6c6908d2b0742274c69782f30a4a310c6ce81f7033500b60bb802c80631d743af8138805b1d743b18199001a004c0048ff9003e063400c80170ebe0a8c15582410dca1bec00082ef25221f743f2922310a20c64012c139109a09d411891f91fb500260048c9102ea3282004c00902ee3282004c02d022a007c0098cab002e326c030801905de325c0608cad001232942788ca901c606343d487ab0ba2178465384dd0a4232540df81c9004a1c640914009803e004c65580171936018400c82ef192e0304656800d00120aac1d083b102de324c0e581a31962274c651931306d22d92004c01f192e063437d8ca7003e004c65580171936018400c82ef018232b40168ca501c6148444b8009113e328c993931f196100b60168f7f0ebe1d740398cae805b005c00f818d001a412a00fc019002e004c006875f0e8e1d743b084a7003e32ac64d80e305de00b4652848309de00c415382a319321c1411086b71f2a0d9c41c8841107648546478893111a3d84653806d1952148421f89311d2612943198cad146605bc65181f3192500c600f80131956329c2578f8e805b004c00f8cab0952329a00fc013005a129c6b684b31afa007c14f8d56803f1d7c3ae80131afa1c1435b80171a5200347fc8019003e3452016c01709623494258802d143e0a7c6a9402d8032129c00b8013001a1d7c3ae82a70e0a01fc35b800d1ff2007ea088f9e8033004c0068d47193e006400f800d02ea34f200fc00d19961d743b08763005a0874009800d1a8e327c00b8d1d1ff2003469e81950076007c3ef92170fba488c40387a90f5605bc670857301ea34fc092812702ee41cc67c83c3093627849478d312a6a103c2b482f515920b247d38870805b00c4009800d1a8e327c00b8d1d1ff2007c3f1882d0fba201c01681950082003469e91e902de05dc4808ce119f245c42b988ed24be4a3a020c75f0d1231f2018c00d074234f2016c00d1a7a0e8424080258ebe1d743b087630332304c0908acc803f4a4400680198962350a00bc01900261d7c3ae8763002e007c6be8041026600b4012824518f5009600680130032005c00f8d7d004a0a443d5804300620b82012c013002e355a00fc2991aad005e00c801f004a005c01882bf05321d7c3ae817d001a352c68c82c11a75005e0128019002e00c61d09164802f009414c801f001a004c3d582e1008643040128299001a00643d5801f05c2010c018801680871d740998b18806300346a58d1900d205346c24025801a007c00c801700263fe4156875f0eba1c1425386e5001a34f46858025059a4d7c3f388a1007a003469e875f127602b417982f10a9621943fd40258ebe1d743828d0b001a34f4253935f0fce228401e875f0eba1d8c0cc8c7b048a24ec05687170a95007e00c82910526356c099875d04ad005e00b82911941005e00c8031195e04cc3ae875f001a327c0098cab18f62a543b1804101c61eac1568c99002e41bc12282e905c23d848b28ca906ee0dec28f8ca319260bc40eb812280330064021801300de00340098025003e006435b87ab1afa35c4860804d1ab60a440254069807a0bcc166893a804b003400980691ff20a0400f80190d6e1d7c3b1806f1afa35c4860804d0a4224dc9ba8d19007a09243ee87df110620c44e38d771ec20dcc69d80a9004a1c44123406f8df60a64037407fa0ee3452037c2d7031901a600c8042809b4304266818c80970ba468c8f61007a09246bb92d72561007e00c8013001a352c6a38c9f1a8612c437d818c8033007c0068019052234f200fc00d0032327c0098d4709761adc6848e910fca0a1c461804a80331adc00c8013003e0a1c022c4a7008a012e37886890ddd011643787e71d2d00b668a82911aad007e0c684b3097635b200cc013195600640c684af194d0066143875d0ec6004c655819901c61adc136875f094e006486186890dde2dec63e88df0f1e213c480890d22e2217c10f8ee105e20c6a00cc4a7001a1d7c3d5875d0ec61bc463d88dd110632841488c99002e41bc1748ca71ec2271c654401799321a84652401380261d743af80728027004c00680170032129c26284cb003e359c6578d4b1ae209243ee8883005a169c33d93290d6e14b42978d81263e3612016c019094e132c6578013098a007c0068d4b1a3209243ee888301b635c400b802d0cce3aa471d8d85105234b418788590b6a03a408382cb198500b62658d71098a359c21d84a71b0214b424e85af19d205bc6ad40198032063400b8013001a1d7c3ae8761008a1c141bb82a711fe222c0164045809a012c3108019008a004c00686b700d201bc6858cfb1a7a357401e80d9039e0bcc3eb81a480df0114006829902de01bc6848cf91a9a347467085311f56030a037c05d01b601bc67a8d1b1a0e073c29881bb256a060a037c06f0a6214a46978d7906ce275c662406f81b601bc67b8cdb03b2064a037c0db039e064c6978cdf05e6030a034c00d1a96346468282ad1b0a05bc1798531018633a2026c04b002e0064009800d0a6e4c341d3804d0a6e4c3431087470eba1d843a586d10a060e840b78537261a1adc1898045001a1d343d58bd5081217241e181c71d0e)))) (q (q (ReplayFast.packedGroup 6 0x3420d8c7c808b31ec0c0890122e2317c2e68c33067e15ec0368053041211f40228f08816b02f419f80b50182129c0618c0f0452305c34285e5183e04cc0c08769120624244808c21085a239446d917110ca3c943628dbb07ca1c4c7fe83e1225d030e2ef8229016a305c19f8c1f026606044818c21085a239443283e51f6244bc6c682af099e38aa060c0bd016a0f540c680c10452305c34280c3183e04cc610842d10ca3a041f2846f1811030e1b194d2818302d400d80c10452053421683a50ba61a4c89540c1981e0f5460f818104522404610842d0f7e3ec48b88dbb277e003205ac25b016a173455085dd031a1cdc09685d7074230f464182770ab652c205ecc75183602f405fc2b904fd02f605f814519e204541218c8903320fbc05e40bf816a17341ea80bf0bb2185463f8c3b031a125c5ff855b05760e8c89240bf8b9a30ec9098c890486066404881810482099c481890b1176233405e8115017e2b542eb8c69035e00343078dcf238600d205fc7450c3a086205ece6f030102d6909833f040e37d2032c71100ca02d42ee8c1a816b1c441ea806506c631a41cf86a30d2e0cfc3c1858d0bca0634121845d16ba02d456a861f012e52fc21e8005056e09047ea82051b6102d66f08121260e09040c340658e221a5c90983d5067e1e0c70b81811206215c0328c1b016a187c04b843d000a090404b861f04a2077408a80b7a84a084405140658d2e484c70b81810e220f5419f85cd18763c2420d800d1b9e019205ac71115aa06044818697129a090c6d440b383020102058d11d223217b48084005800a094a056c005067902a600289f28147001434540a1800a219a04fc00510d1020e00283ce80ff00148c0407b800a06d203cc005264501ce00291a880df0014874406d800a2f1a035c005276101a60028e0e80a70014a1a404f800a1eba026c0050eb5012e23a846e808f096c02040438046011c02181190b9a1e241218041048204545b88baf03be1e2a023c02300820904121825b00a5010e011802915f2008c0208241048604a411a4041804602440208129011a001400580910c3e219a020c0230e6e06341218023026625440208789046224048b8890911b6240c42b842d1702066460d8c17157a30845148b6d0d0a0d84363811715f6474c08e8b4d0d8a3024110844102e2173c2bb8dbb181d0106011895102660244277824317021e2c48488db120623943c481990dee2b545578ad115b2256c197884d144a1a1413987210d8e3b5c023811b0d8a08842b6856b026a0e0c423871505621c3a018c6110019008e011800a804b00141dc4023925a008c012839d0482092a012c02300820094306835a804b18340188c5f09de0104012818d009a012c021800c80970134306802500960bea026c60d18f9012e2bd91e9120245c4481885723a604542be85cd0daa012c0228c3080973844022c59524bd010e8f4890b119a24048b889031176215c3b382bf0c1a1e2431293f9101a36ec3db80e10a860bfc0e68acd088629d48e9815b035e1c742e68e10808301243068b0f026600c42ad818d0c1a49a448588cd18be2fdc805854521a6173424180c50762446a018c7bd004a0064306823e805b1ef400c4025804618345aa40178fd60baa009c13f031900360068c4d0026005c58381291245005e15f90248027004c00b8c548027178c009401f88ba063200bcac3002e09f460540178bae004e6228ac3003e00941218b49002e2e7c00983eb18ad004e0fe841110e6215c86d8012803f007c5b94025802e007c0058c54803f409400f8c55004a17940c64025803e3154012872d1da5009600f8c550746129c15f8017173e311456181fd0efe315c6288c53029a1c84831867d1b0e11c436c8929226a3bfc2a286d71c95007e56187890486409400b87bf07aa06647c08c531816421c8114017802e409200cc0051545005e00b80190f7a0ff40b24019988a007c00c8c52803f007c32a81a08033005c00c8c55030224048b88c571f8a07ec628401f80323154121804f0b9a006403d8c5480330e7c00bc017003231542408c4c8033005c62a801916e62b0c099817f00f100661218b48802f090c5a485d30026309c5b9808b1585004e2ee8c0a801b1c44629400983563cb2002c00d002600247fc805d003e063400c80170ebe1d743b18199005a00c415182ab04821b9437d8d57000233ec17780c1252200143ee887524460092018c0190026005c00f8009005a0104177800d1ff201741d092910fca49444288319009601146808907009a010c018404d9a020afc17781cf028e14c46bf82cd1a2a0c341628d36808b00640098017003e0024016804105de00347fc92910fca214418c87e7114201140268523023d01361d0800d1ff20bbc94887e510a20c64025800d1ff20bbc94887e510a20c6418d875f123e517a018c00d1ff20bbc94887e510a200c418c4045801a004c0048ff90032005c00f802d00820bbc94887e510a20c641d0805d0182241c022804b8ebe1a72022c00d002600247fc8019002e007c016804105de4a443f28851063200c4021c75d0ec60664006801300123fe400c8017003e00b402082ef25221f94428831906360e840c6875f0086090412282a71eae31f2021c75d0ec606643af879b109a31f43738044800b1d743b1819905de) (q (ReplayFast.packedGroup 6 0x120a040c68d0f06009a03fc1211ed501de1f58873029e1042039c79f20b501c607f818c8017002c10e406d8016320a034c00b1bf9019e0058dcc80cb002c4d74059801630f202ac00b1765014e0058ad68097002c636404980163232023c00b170901160058c1e8087002c644404180164072016c00b24c1008e0058e168033002c0ea4015a85e0dfc9ee81eb01560e3a007c46d0149002e00580230086006400a800b0e6e003a00ac00f001611ec4cb81811206215c12187890482098400a811503b9006657c800b00460064021402985ce31ca013c33f0099008e2ed800a801f003c496800b003316340168044801f0154005c00f0f12002c014825b004e011c04892390742006436d85cf0f7d0066007800b008204cc13886f700523b0455f800f001608a4269825b00ee009c0598903114e0104138818d008e0e843d387890ad246bc2298def0d0223dc2f3806906964244254908e80170104007805907c6002c0c0890300da045400c861f012e00cc0e180218312003200cc0410016060448188a7005a00842e88019235e30ca00cc04900160064010804100da045401183a102f200b47c1814b0b1e1744033804b09f617545f3404b803200847c185d10032002c0c0890b119a00b48698658809300b463e4023801600842e880190302242c46681f10046060448588cd005a1c4c27d866118b9008e0168bfb00a62fc2010c01900b21e2401180210bcd008e02080590016006403681150302003c016833f13ea00347c1804b161d006602c800b0302240c42b800f04e2084c00c8353022a190a00cc05900161784109800f00320e842f0821300ce0d943c484830046416488f8e3f0e0a036401e92cb0d6e0a1c3ee8001244609e2011c5e1031a00b4062400b8016008c02c800f048600b4024823d03e901660998243005a0972020c00f0082011c01680b4808300b4609400f826601040c0890300b20904211885704e2003c1a98121011a01c202ccb1b125a003c3c4805900ca1acc3aa875700e60e849ea83e51f5a3db2039c92d0122016400787890445019649680590122003c3c48223125a024400780590846114c22a800d0c22060448188a70b22159c920866d08fe2c6c3c480731402246c3108e511ea10106496823b0081003e007800b00ca2be2007cb1b026649a44818857084609c40078241069a0d4c3a18121163604cc9348903114e108c2f083a1031a01c42c883d708a602b2007cb1b026649a448188a7084624b41388091001e1bdc4bc807107ae020410985a304d6044c097407184722a9a020c059008101b67608270808f01dc02340658c2e028202dcadd157901562ed804280a74f945f3404b920a0f8c016862508363fa47ac804b0b9a2f9c2688c30809730442688be0805b159402582710d12060448188a710ae1a5c01687111b9211a460d402d809600b458a83d504e2187c04b87890e22306c7c380a2805b012c02a8689162a1e24016816280972c5434482710302240c033804b08a6234c1208157162a1a2490983d500ce060448182710096114c469824100a60ba4047846b210e02640c5850f0a121e2403287bf029a19a429f4053862a2c5402a86892426019c0c0890304e2012c22988d30482014c38885cd0d2e372461d81570ed61a8c2eb8e3518d1014e30d806d0879012e30d8b1507aa0154344805300e2025c025405384e21a240c08903162a014c21e94bf04820adc1028a7c80a7186c58a83d50d12484c13881811206014c1208a7d022a15f415a84171e6615fc04a81b880a72c541ea8689067e484c02a80670d2e1e2417482e1012a0ae42ac80151496063402981750e0a026a025c06b067e0f54909878900e2025404782d5234616ec02d8e770a2a105c02583cc80e30fd428d853300d2405a036c3d506ea0ae4036856f00d203bc0f2406d88d601b202dc33f284e3fc42dd85530f7d005630d924d0029015638880550bb615341384055962a1e2430f83e3012e02dc58a82710d12060448180970f12045453e824100fe1784072404b979627e426f80d6804300842e880228043015401082130b9a303c0c08903114e01c400685d1031a155c02d40218422083c010804a80b7084c02a81f1042206044868879174211dc208405583e2084c2e6821100b6060448688791216233403383650cc2554c2918055017a29fc5d584150822038c06040bd83e2060448588cd00ce554c31080bc80ab060448588cd03e2019caa9862100aa02f69fc94c7001901561088067030207c4aa98719121623343308523121a21e41b280bd12fa2bb420a80550822030617881db02d221ac1fd40bd8b9a084c03381f12aa618843c480bd0b02174448d40bd8302240c00680330389016e5cc8c0f00ce554c0c0890b119a1984486887906ca104420a82f103b6016c518821710da0fea02dc181121a21e420883e5121623349fc805b001900661f180190cee43b4384856e80db11f43934045817a02d460985cd1866176c0c685d718be16a40228c730d0a125c060800d0c463f0c2b89305116222d463d88cb073e01b410a40c18b9a30cc2ed818d008a31cc24b86850b52175c2bd8385018231ec1738e80818331cc2e6839f00da053417390d320f645746c390e6808b16a42eb85dd008901b60f89141051501162e68c3307aa0cfc63d8181008a) (ReplayFast.packedGroup 6 0xc2005c00f001641d43a786ff002a00ac00e81f10ba60124040806700b602145628b77065e3e141a840858c52196c46489db0d59016e00790750e9e1bfc34b80490056019c55f8b6f065e016c22980988017003c2e9800b00d31b34619400b803a00540f8802b00ce15a400586290cb6232445391af1c4e007c566400b8092020403680670016317c5bb8c650b263cfc452401d801e00742e9804900da019c5c38c8518fa30fc1978777003e1a0c209401d801e012401580670dfe41d43a7808508a62b640548b86802b003c2e9801508a6007400f805b805601240338085159a2dec0458c32803b003c02a801508a61eeca0b8b010e3202146094015801e015400a87bb282e108a00ac00f0156174c036802b002a0074a59876500b62b4455f806915b1016e00780ab002a0074a5987650ba60124036806722860cbc5c38b7f00d22dba00ec00f0092019c37286ff003a04848a188d70e820cbc3528b7a803b003c2e9805500da00ac02d8ad0802b003c05587bb282e174c02a806d0056090c00e80150dfe20dc02dc05b114a471455f85690eea029410085b2802b090400a401d8482025400ac01500390256007806702423ee43a19307115e217486d88a50f76505c024806d0dfe02545bd401d809201b40158179003a0c0a055c00f0f76505c05686ff009201b401580ab003a0c0c12080b108a60212058c02b01022b1402a8c0f0092019c8a1832f16ed02b60408490815705e400ac00f00921eeca0b94b30ea6174ca1783d107920ffc00a843681530cbc04ccf85228501261cf800e8017002c015806700aa303c0908ac4805f01947b4400d8092003200ec24300aa00740178148812b09145898f3f15c900ae108802a81271dbc3b88c36811f1bfc007402b811e021c040855b001e0f743dd84370056021c14e802c8057003c04380550512024c37f892f0606222c0154093810e023c040855b00aa10aa047cc81001d021e2f2800e80db0a240074067801e0a241218055167a01b4229806704862d54042c00f20ea1bfc7bc406d848602040368b4e8103178c007406d80da01fe1218b6080db018c121806d0e4a2d0a036c2430d5d019e00785e5001e090c1da85e3169e015459e801f00da1be40078243076a178c5a78055167a007c0318b430ad2164445588db111e23540338b590eea02943418a5d01aa035c36286c90d4a189c31580c5007a0bf40d2406d801e01541218b3d00c62d0c3dd94b50f422d845ac876500d318a40724067801e090c37281b3296a2d62032cdaf01823d9a031c5d3001d016602c80b7016603ec72d405980b2398c0678e6a80b302f4060914a809301240584057a312004a016c02d1c8201160168045225101562ee800e80a7003c3bd86f32a2501365a8847108b5012649280c30091010637c800e804702949454019818e47ba007c0230082003c02080190452096c3758a1c8097024c49280c10093449c80985ed2245011e02186ab00ae1dfc02387570bba01e2023c33f00861aac02b877f03520132021c3a50bc61dfc8ad85dd0086392489480c3005a447c2ad84ef0a1e3bf401f90f9008e424c02490f9008e424c155825b0cea0a0c9d194aa80930cfc054403f8ab613bc80b80ef019600fa023cefd059619d2021c3a5008600b472083a5008b02dc89240438bc60e948ad855b09de010c72080ab222e143c77a8047019602e4022803f807e0caa023c55b0156445c2878ef509de405c022d0f3059e1b5a021c5e30ab613bc1d285d316a246e405680b51c7e391c28785011b2a390c0218047186e01142d78e931b9622640b5816d0fde36bc4b68df2808f1aec35f8e4b00020c449b74045986e18c4633404392c63ba2016c02d016a03ec722402d81b6392200dc0ed1ec900661cf801b0045003e011806301ea0114023833f003200b4029806900aa012407b9503225e0adc021846f00b2003c033807f0095003e2b4800f115e164a007c02d0c2e05ec00c805307aa487c1a4882510ba4ea40ee80850482023c28c800f0192021c04c4043aa0605ec1a480bf07aa487c1b280430032114c236847f006a1df46e880f30222025404091dd00da053403288a5115e1dbc7948f711e2645c441281d707da18d40cf81f9025503de0248055003201a4029802d008a011c1ea921f07ca101c20280f7081e104418a80670c2e023c23980f90b9e016207cc45307ca15a43b885971bc22294120917105c20ba43db83c327fe1884318800c811f154c30b918f0a2a023c26780cd0136173c5ad805881ef01241a4887310e2215c453917103ba0d3c7b782410e7e114c3da8f8d00c903d61ea802d0bae130a023c01900d20154024804704520fac3b991d300ca3b32072c0a514b9001630f8097057247c41eb8a9f14820f1400289be8127039489640218042024c00640f1a242030c89540ed9b5e030c7b3400b8bc6002a012c01f08bd002e2eb80250486002a073c42104d1039689885ed2029038e85584570ac5036e060913281af12fc0c640d5897a0632067c4a9031903162a3818c818712b40c640c18962063205ec4b7031902de25d818c816b12cc0c640b3896a0632056c4ab031902ae25c818c814b125c0c6400d8c0e0032051c60900190286305800c8137137c0064099831e003204ac1910019024e309800c81230c3c049408d8d2a))) (q (ReplayFast.packedGroup 6 0x277a008c51d0fae158c0748efe8007021c0098001010e008c060816d02d60014021808f00aa02a40268065002e005477a4001800a02a402a808700020f7c0a080732312008c00885390086390402b8e43011e120c2778e93112a226440587ef000605ac0b68daf1be625b46ca801580a20cfc03c4003810e0014021808f00aa120c27780450152000c057952b00f60a4c14b8d951c0e363c7174003800a0d946e592251bbe021c02a848309de090c6f9817901c2072c1d48f2d02a206540d5800301123652008c087000a05048c48023017600640668c87060a05740f4800506ca392c6f98e3d1b96377c29280e105fe08da000c14d002a001404380431c8e392c0478293053a38bc00f800500020bbc7258e470a620d940b68df301be073c0088130802b00140438365002a010c7038e471c96011414b85310002018411082fd04ea20ec010816d1be6073c0a380e101a6008c6ca855b036e144403e82dd009d008600280a92a5500567258015000a0d9472382a31c5e14c4179801f02da0e046f98e3d01be073c3fa840d027621b41fc401f80aa021c6e5801f009238fa00fc1d900be0bcc298800506ca120c72085af02aa202c6cf81471b2a143c30c4015800a021c04780428017012c050400581020094010800500c605ac0b6942f00160f8c0df861f0b51002e0028063285e05ac0438021002a008c00580b7021653d200ac00502d6018c02a8087004a090c00a802d003e00d40198b4f185a2b145bb85690de900d61218b6115b20484032403380aa005403180050296090c01980351e2e2d0a01ac7710ad218a4a8e4033800a05ac032402d8172317a012c02104b600ca010c0810042023c496402180c6021c0108025006a405c0164025800a059c08589b5004a0aac02980830155014e00281670556042ca178091014d009604380050486015401081670f9a109c02c8023036e01f4156402196a200b2002c08700b600140478081004a0264058868d00a61e9414280670ab62d4460e9221015600841274067800a023c0164025800a023c016800500b6096c0478081036e009202dc0050067023c4a884a0804b01f4718402180de270c0bc400580c601a4040803300b600140318093010e090c0108b4f18ca2ddc197802518bd0086010862900ce029452e897f003e22dc5bd891d2031019e63985690486007c8d788a5115e2d640358b7e804300840368629014a01c40454021812a0214010806680e3007c52e406ba2e23cfc10f405b80aa2bc2019c03300c630fa019c055170e308403f832f010e00cc0128c7c8067001464240218ad2090c341801f235e01c47d388a4800b021c2d48055015a00142a0892d0132010403587a70f4a15bc87684531fe6109c22384cf0f822bdc046873d118e162c53b817b0136395c5784005815a020404c804100d61e94a47805b0f4e008c5a881b7016e24b404b807702f6018c8dc8005064a3a3c0f28a2f244e008404f809d01ce30240f8866100662322002c099008210f4a5f8259000a02640b989c306ba489c03c407d81de01f205cc0bd011502b602d8063015a02e405ecacd16f630cc6598c7c8173372403182fb1e121c446598c3a80ef025c86f405b8102021c02a8c0f16ee018c1218b4f0172303c0908c6f065e299c02d8c5f185a007c9fa80768173090c5a780b9003e08cc5bb40b996ea3afc61540b5a256012488b40738032501a026c6e5016a030403940478c4618c4637400b80160132007c047001d02de00580e2807f002c01f407380e6003a05ac137001d010e021800e8167002c23840b18f0e003a057c00b1b0d02b60058dd281573a8400740a98efe003a04cc77b001d02560058ba28117002c5d3408580162e8203ec00b065501c60058b3080db002c5d6406b8f42003a033c00b16c5016e0058ba4808b1e64007403d986a1894615403580160cda00ac0151579009e1db800e8047003c2f2800f004600d401385dd0486391415587990dfe004c3948ff3126e13bc15f806b0dae144c77c4023804e0a740114035804e3914015c2930089009e007800b004e09b415486f92122391401e82a3006a44b411085e30bba4494009843f00b641740b6817301d600ac7e88f6921fa054c888405b9c8a449406c92cb0fba488c0578066806b4244013822104da00d4011805b0545019e0a6913480b7003c00591250bba1bfc7228013090e120c77c84ef0dae4c6415f87dd0dfa488c0579134806b003c37c82a5034e1b72013c001001e42442ee8e4500461e5c14b86f90dfe43d471087dd0fbe21ec3f591250026109c2418ff309de363c77c807d00a2121c01a81a9225a10e4225852709ae009c0a6916506dd0126014801f085900ae0078e45032a008c3cc86ff090613bc03d81011df1008e0228e44802f003c06c803b0dfe4b2c24180170fbd007600780710dca1e7c03981370186416200ac015003a0204610800b181e2e646598b6c803b003c2f18c21001e303c00a85e5001e002c19f86290ee22e640fe83a30efe169c6c5941f11960f9445a838b1f12052c34985b8802b018c604400b801e0ecc00785e5001e007402a80810016303c00a81f10ba61eec6048c211826507c38c83e523fa2c0200ec00f010201540058c0f002a07c42e9806d20ea057c3b28c09182e3084314865b0c82232c49588b50046) (q (ReplayFast.packedGroup 4 0x149402a848309de03047e680dd06ca4b2c94b87dd202621ec169912309b21c44014400b80461494002808701823f3406e805506ca449c0ec800f00164a5c0d2901305f20f0c871400b884e3fcc01180c1048600dc01d8039091206a44d880651dea0024005400f8046149406e808701820014493910f00560bfc0cb908e801b021c00940078006001404380010086023c02280a90ab606dc5a891b926de001c0788011001e275c288800d009e0cfc1dd838a80231f5c2ad84ef00ba00fc01c80d126321f743ef9251100e1fac0448195016600740088fcd224e43cc0ec81ba802300141b280c3223a3f2c2d78ea4801f3bcc0618ef4800f021c2ad80551fe6143c28080071d463bd40028b5123723bec0ec8365002216bcaa48894800f021c2ad850f09de06dc002803f0dae003c15f82bd00e9000e00280870002010c047804500aa05740b5816d0006156c0db91b909de4dbc00a850f0a02099409e8007126a013c3ee87df10f61fac00b8011007e1b5c044800f00ea0ef44b940118ab613bc0088efb1dee10fc74984d7008e1c4401e40179ece416c00b8ef4802b000c0028087036e4dbc2ad84ef02ba46e40b6816b02b20004021808f008a015400e801b20561f743ef887b0fd625b405a84ef01863bcc4eb8511223200340278e930362) (ReplayFast.packedGroup 2 0x138081000a000404380410085000603180870002001c01180c1000605348954003800a021c0008043011e01540018007001a109c2418ff300460304121800b07be00c40078037007600e424481a9136200bc77a80090145003e0008005010e010c0478003000e003400583df0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38854 : (runProg 6 (evenMask 217) (s38854,get4 s38854 0) p38854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,Z7305,(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z4510 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u93 Z1582 93),(R Z5748 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2339,(R Z6791 u68 68),Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3635,(R Z7491 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z4697 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1758,(R (R Z5865 u117 117) u127 127),Z1758,Z1758⟩,⟨Z2507,Z6886,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z415 65),Z3858,Z7707,(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,Z6330,Z1951,Z1951⟩,⟨(R u84 Z2708 84),(R Z7002 u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z625 u29 29),Z4263,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1384,(R Z5502 u127 127),Z1384,Z1384⟩,⟨(R u121 Z2121 121),Z6702,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z7156 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7380 u99 99),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4555,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1641,Z1641⟩,⟨Z2401,(R Z6816 u68 68),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z305 7),Z3696,(R Z7551 u99 99),(R u7 Z305 7)⟩,⟨(R u84 Z1014 84),Z4931,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1789,(R (R Z5990 u28 28) u68 68),Z1789,Z1789⟩,⟨Z2576,Z6906,Z2576,Z2576⟩⟩,⟨⟨Z459,Z3899,(R Z7747 u28 28),Z459⟩,⟨(R u84 Z1213 84),Z5320,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1984 7),Z6414,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z7045,Z2836,Z2836⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4302 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5632,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2177 108),(R Z6729 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3119,(R Z7192 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7418,(R u1 Z40 1)⟩,⟨Z864,Z4602,Z864,Z864⟩,⟨(R u1 Z1674 1),(R Z5816 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2428,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2428,Z2428⟩⟩,⟨⟨(R u71 Z327 71),Z3741,Z7602,(R u71 Z327 71)⟩,⟨Z1077,(R Z5032 u117 117),Z1077,Z1077⟩,⟨(R Z1843 u44 44),Z6090,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2629,(R Z6939 u99 99),Z2629,Z2629⟩⟩,⟨⟨Z483,Z4079,(R Z7779 u99 99),Z483⟩,⟨(R u121 Z1276 121),Z5383,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7084,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z702,(R (R Z4359 u56 56) u120 120),Z702,Z702⟩,⟨(R u93 Z1485 93),Z5673,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2222 108),(R Z6748 u68 68),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3317,Z7226,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,(R Z7451 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4651,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z5841,Z1734,Z1734⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6860 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3799,Z7641,(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R (R Z5205 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1902,Z6190,Z1902,Z1902⟩,⟨(R Z2664 u99 99),(R Z6975 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u76 Z529 76),Z4114,Z7846,(R u76 Z529 76)⟩,⟨Z1339,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1339,Z1339⟩,⟨(R Z2080 u120 120),Z6594,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7122,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4466 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1545 126),Z5711,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6771 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R Z7325 u99 99),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z4523,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1604 u127 127),(R (R Z5758 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2346 u125 125),(R Z6797 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z269,Z3647,(R Z7512 u28 28),Z269⟩,⟨Z954,(R Z4706 u127 127),Z954,Z954⟩,⟨Z1762,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1762,Z1762⟩,⟨(R u57 Z2524 57),Z6890,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3862,Z7718,(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨(R u54 Z2725 54),(R Z7017 u99 99),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u93 Z635 93),Z4271,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1389,Z5591,Z1389,Z1389⟩,⟨(R u121 Z2128 121),(R Z6714 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7164,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,Z7399,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z4577 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,Z5794,Z1649,Z1649⟩,⟨Z2407,(R (R Z6822 u68 68) u99 99),Z2407,Z2407⟩⟩,⟨⟨(R u7 Z314 7),Z3710,(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4937,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1819,(R Z6006 u68 68),Z1819,Z1819⟩,⟨Z2596,Z6911,Z2596,Z2596⟩⟩,⟨⟨(R u76 Z467 76),Z3927,(R (R Z7752 u28 28) u99 99),(R u76 Z467 76)⟩,⟨(R u84 Z1225 84),Z5343,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),Z6430,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z7052,Z2842,Z2842⟩⟩,⟨⟨Z680,(R Z4310 u127 127),Z680,Z680⟩,⟨(R u76 Z1432 76),Z5641,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2200,(R Z6734 u68 68),Z2200,Z2200⟩,⟨(R u126 Z3205 126),Z7197,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z7427 u99 99),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R Z4611 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),Z5823,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u127 127),(R (R Z6846 u28 28) u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3759,(R Z7612 u99 99),(R u71 Z331 71)⟩,⟨(R u54 Z1083 54),Z5042,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u108 Z1858 108),Z6118,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2637,Z6946,Z2637,Z2637⟩⟩,⟨⟨Z491,Z4087,(R Z7800 u99 99),Z491⟩,⟨Z1288,(R (R Z5394 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2052,Z6522,Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z7096,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4423,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5684 u56 56) u120 120),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u108 Z2270 108),(R Z6753 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3322,Z7243,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3609,Z7459,(R (R Z162 u12 12) u20 20)⟩,⟨Z910,(R (R Z4662 u56 56) u120 120),Z910,Z910⟩,⟨Z1741,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1741,Z1741⟩,⟨(R u108 Z2486 108),(R (R Z6866 u68 68) u99 99),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z364 71),Z3806,(R Z7667 u99 99),(R u71 Z364 71)⟩,⟨(R Z1128 u118 118),(R Z5243 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1921 u117 117),Z6226,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2669,Z6984,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z573 76),Z4212,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z6626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z7132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4478,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1559,(R Z5721 u117 117),Z1559,Z1559⟩,⟨Z2295,(R Z6777 u68 68),Z2295,Z2295⟩,⟨Z3372,(R Z7273 u99 99),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R Z7354 u28 28),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z4531,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5775 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6807 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z290,Z3661,(R Z7526 u28 28),Z290⟩,⟨(R u84 Z998 84),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1768,(R Z5958 u68 68),Z1768,Z1768⟩,⟨(R u121 Z2542 121),(R Z6894 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3868,(R Z7736 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5301,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,(R Z6374 u99 99),Z1965,Z1965⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7026,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4279,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1393,(R Z5604 u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6719 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7173,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z7404 u99 99),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4585 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,(R Z5803 u117 117),Z1654,Z1654⟩,⟨Z2413,(R Z6830 u68 68),Z2413,Z2413⟩⟩,⟨⟨(R u71 Z318 71),Z3716,(R Z7589 u28 28),(R u71 Z318 71)⟩,⟨(R Z1044 u29 29),(R Z4987 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1825,(R Z6026 u68 68),Z1825,Z1825⟩,⟨Z2610,Z6920,Z2610,Z2610⟩⟩,⟨⟨Z473,Z3947,(R Z7760 u28 28),Z473⟩,⟨(R u57 Z1244 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1997 7),Z6450,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7065,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z686,Z4330,Z686,Z686⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2209,(R Z6739 u68 68),Z2209,Z2209⟩,⟨Z3231,(R Z7208 u99 99),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R Z7437 u99 99),(R u65 Z68 65)⟩,⟨Z895,Z4622,Z895,Z895⟩,⟨(R Z1706 u99 99),(R (R Z5829 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2452 u127 127),(R Z6850 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3764,(R Z7617 u99 99),(R u7 Z335 7)⟩,⟨Z1103,(R (R Z5048 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1879,Z6138,Z1879,Z1879⟩,⟨Z2646,(R Z6961 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R Z514 u12 12),Z4098,Z7810,(R Z514 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5402 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2057,(R Z6538 u28 28),Z2057,Z2057⟩,⟨(R u121 Z2956 121),Z7102,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4439,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5693,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6758 u68 68),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3327,(R Z7252 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3614,Z7466,(R (R Z166 u12 12) u20 20)⟩,⟨Z932,(R Z4670 u127 127),Z932,Z932⟩,⟨Z1749,(R Z5852 u127 127),Z1749,Z1749⟩,⟨(R u108 Z2491 108),(R Z6872 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z386 u68 68),Z3823,(R Z7689 u28 28),(R Z386 u68 68)⟩,⟨(R u7 Z1137 7),(R Z5254 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z6266 u99 99),Z1925,Z1925⟩,⟨(R (R Z2691 u20 20) u56 56),Z6990,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4237 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R Z5480 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2095 57),(R Z6646 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z7144,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z758,Z4487,Z758,Z758⟩,⟨Z1571,Z5732,Z1571,Z1571⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6782 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7278,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R Z7370 u99 99),(R u65 Z20 65)⟩,⟨Z800,(R (R Z4543 u56 56) u120 120),Z800,Z800⟩,⟨Z1634,(R Z5782 u127 127),Z1634,Z1634⟩,⟨(R u126 Z2390 126),(R (R Z6811 u68 68) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z294,Z3670,Z7541,Z294⟩,⟨(R u84 Z1005 84),(R (R Z4723 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1779,(R Z5974 u68 68),Z1779,Z1779⟩,⟨(R u54 Z2561 54),Z6899,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z447,Z3882,(R Z7742 u28 28),Z447⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5310 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1975 u118 118),Z6394,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7038,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z654,Z4289,Z654,Z654⟩,⟨Z1424,(R (R Z5614 u56 56) u120 120),Z1424,Z1424⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6724 u68 68) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3114 108),Z7185,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7412,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4591,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5810 u127 127),Z1659,Z1659⟩,⟨Z2418,(R Z6834 u68 68),Z2418,Z2418⟩⟩,⟨⟨(R u71 Z322 71),Z3733,(R Z7594 u28 28),(R u71 Z322 71)⟩,⟨(R u93 Z1054 93),(R Z5008 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨Z2617,Z6933,Z2617,Z2617⟩⟩,⟨⟨(R u76 Z479 76),Z4062,(R Z7769 u99 99),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5369 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u71 Z2018 71),Z6482,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7077,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z695,Z4342,Z695,Z695⟩,⟨(R u93 Z1475 93),Z5661,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2214 u44 44),(R Z6743 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3302 126),Z7219,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3566,(R Z7445 u28 28),(R Z87 u68 68)⟩,⟨(R u84 Z902 84),(R (R Z4639 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,(R Z5837 u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6855 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3783,Z7626,(R u7 Z339 7)⟩,⟨Z1110,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1110,Z1110⟩,⟨Z1895,Z6166,Z1895,Z1895⟩,⟨(R Z2660 u99 99),Z6966,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4106 u117 117),(R Z7825 u99 99),(R u76 Z522 76)⟩,⟨Z1331,(R (R Z5409 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2071,(R Z6558 u28 28),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7113,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4454 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2282 108),(R Z6763 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3339,(R Z7258 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3619,(R Z7472 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z4683 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1754,(R (R Z5859 u117 117) u127 127),Z1754,Z1754⟩,⟨(R u108 Z2498 108),(R Z6881 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u1 Z395 1),Z3839,(R Z7695 u28 28),(R u1 Z395 1)⟩,⟨(R u7 Z1145 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1934 54),Z6306,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u84 Z2701 84),(R Z6996 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4244 u56 56) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1374,(R Z5495 u117 117),Z1374,Z1374⟩,⟨(R u121 Z2112 121),Z6670,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z7150,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z772,(R (R Z4502 u56 56) u120 120),Z772,Z772⟩,⟨Z1578,Z5741,Z1578,Z1578⟩,⟨Z2325,(R (R Z6786 u68 68) u99 99),Z2325,Z2325⟩,⟨Z3388,Z7290,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7306,(R u1 Z5 1)⟩,⟨(R Z780 u12 12),(R Z4511 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1585,(R (R Z5749 u117 117) u127 127),Z1585,Z1585⟩,⟨(R Z2342 u125 125),(R Z6792 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3642,(R Z7494 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z4698 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1759,(R (R Z5866 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3859,Z7709,(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1952,Z6338,Z1952,Z1952⟩,⟨(R u84 Z2712 84),Z7003,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u93 Z628 93),Z4264,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1386,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1386,Z1386⟩,⟨(R u121 Z2123 121),Z6706,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z7158,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7381 u99 99),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1642,Z5790,Z1642,Z1642⟩,⟨Z2402,(R Z6817 u68 68),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z306 7),Z3703,Z7559,(R u7 Z306 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4932,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1790,(R Z5994 u68 68),Z1790,Z1790⟩,⟨(R u54 Z2579 54),(R Z6907 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z460,Z3911,(R (R Z7748 u28 28) u99 99),Z460⟩,⟨(R u84 Z1219 84),(R (R Z5324 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),Z6418,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,(R Z7046 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4303 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),Z5633,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2180,(R Z6731 u68 68),Z2180,Z2180⟩,⟨(R u126 Z3200 126),Z7193,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7420,(R u1 Z41 1)⟩,⟨Z873,(R Z4606 u117 117),Z873,Z873⟩,⟨(R u1 Z1675 1),Z5817,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2429,(R (R Z6842 u28 28) u68 68),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z328 71),Z3756,(R Z7605 u99 99),(R u71 Z328 71)⟩,⟨Z1079,(R (R Z5033 u56 56) u120 120),Z1079,Z1079⟩,⟨(R Z1844 u44 44),Z6094,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2632,Z6941,Z2632,Z2632⟩⟩,⟨⟨Z484,Z4082,Z7789,Z484⟩,⟨(R u121 Z1277 121),(R (R Z5387 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2035,(R Z6506 u99 99),Z2035,Z2035⟩,⟨(R u57 Z2947 57),(R Z7088 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z703,Z4362,Z703,Z703⟩,⟨(R u93 Z1487 93),(R (R Z5677 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2225 108),(R Z6749 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3318,Z7233,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3575,(R Z7452 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4654,Z907,Z907⟩,⟨Z1735,(R Z5842 u127 127),Z1735,Z1735⟩,⟨(R u108 Z2481 108),(R Z6861 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z344 7),Z3800,(R (R Z7645 u28 28) u99 99),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),Z5215,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1908,(R Z6194 u28 28),Z1908,Z1908⟩,⟨(R Z2665 u99 99),Z6976,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z535,(R Z4118 u127 127),Z535,Z535⟩,⟨Z1340,Z5436,Z1340,Z1340⟩,⟨(R Z2081 u120 120),(R Z6602 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7123,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4467 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1546 126),(R (R Z5714 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6772 u68 68) u99 99),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3355,Z7270,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,Z7327,(R u1 Z13 1)⟩,⟨(R u76 Z790 76),Z4527,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1606,(R (R Z5765 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2347 u125 125),(R Z6801 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z270,Z3649,Z7517,Z270⟩,⟨Z958,(R (R (R Z4709 u56 56) u117 117) u120 120),Z958,Z958⟩,⟨Z1763,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1763,Z1763⟩,⟨(R u57 Z2525 57),(R Z6891 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3863,Z7724,(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5294 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1959,(R Z6362 u28 28),Z1959,Z1959⟩,⟨(R u54 Z2726 54),(R Z7019 u99 99),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u93 Z637 93),Z4274,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1390,(R (R Z5595 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2131,(R Z6715 u68 68),Z2131,Z2131⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7165,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,Z7400,(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z4578 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1650,Z5796,Z1650,Z1650⟩,⟨Z2408,(R Z6823 u68 68),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z315 7),Z3712,(R Z7581 u99 99),(R u7 Z315 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z4947,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1821,(R Z6010 u68 68),Z1821,Z1821⟩,⟨Z2602,Z6912,Z2602,Z2602⟩⟩,⟨⟨(R u76 Z469 76),Z3931,(R (R Z7753 u28 28) u99 99),(R u76 Z469 76)⟩,⟨(R Z1232 u120 120),Z5344,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1993 7),Z6438,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,(R Z7058 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z683,(R Z4311 u127 127),Z683,Z683⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5642 u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2204,(R Z6735 u68 68),Z2204,Z2204⟩,⟨(R u126 Z3206 126),Z7199,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,Z7432,(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4614,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R Z5824 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,(R (R Z6847 u28 28) u68 68),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3760,(R Z7613 u99 99),(R u71 Z332 71)⟩,⟨Z1088,(R Z5043 u117 117),Z1088,Z1088⟩,⟨(R u108 Z1861 108),Z6126,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2640,(R Z6949 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z493,Z4091,(R Z7801 u99 99),Z493⟩,⟨Z1296,(R Z5396 u127 127),Z1296,Z1296⟩,⟨(R Z2053 u56 56),Z6526,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2952 121),(R Z7097 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4430,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5686 u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u108 Z2271 108),(R (R Z6754 u28 28) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3610,(R Z7461 u99 99),(R Z163 u12 12)⟩,⟨Z915,(R (R Z4663 u56 56) u120 120),Z915,Z915⟩,⟨Z1743,(R Z5848 u117 117),Z1743,Z1743⟩,⟨(R u108 Z2487 108),(R (R Z6867 u68 68) u99 99),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z368 71),Z3810,(R Z7668 u99 99),(R u71 Z368 71)⟩,⟨Z1129,(R (R Z5244 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z1922 u117 117),Z6242,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2674,(R Z6985 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4214,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1361,(R (R Z5461 u56 56) u120 120),Z1361,Z1361⟩,⟨(R u57 Z2089 57),(R Z6630 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z7138 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4482,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,(R (R Z5722 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2306,(R Z6779 u68 68),Z2306,Z2306⟩,⟨Z3373,(R Z7275 u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R (R Z7355 u28 28) u99 99),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z4532,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5776 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),(R (R Z6808 u28 28) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z291,Z3663,(R Z7529 u28 28),Z291⟩,⟨(R u84 Z1000 84),(R Z4714 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1770,(R Z5962 u68 68),Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z436,Z3875,(R Z7738 u28 28),Z436⟩,⟨(R u71 Z1175 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7028,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z647,Z4283,Z647,Z647⟩,⟨Z1421,(R (R Z5605 u56 56) u120 120),Z1421,Z1421⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6720 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3102,(R Z7178 u28 28),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7406,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4586 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,(R (R Z5804 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2414,(R Z6831 u68 68),Z2414,Z2414⟩⟩,⟨⟨(R u71 Z319 71),Z3718,(R (R Z7590 u28 28) u99 99),(R u71 Z319 71)⟩,⟨Z1046,(R (R Z4988 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R Z2611 u118 118),(R Z6922 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z476,Z3955,(R Z7761 u28 28),Z476⟩,⟨(R u57 Z1245 57),(R (R Z5360 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2007 71),(R Z6454 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7066,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z689,Z4334,Z689,Z689⟩,⟨(R u84 Z1438 84),(R (R Z5650 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2210 u44 44),(R Z6740 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7210,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3551,Z7439,(R u65 Z69 65)⟩,⟨Z897,Z4623,Z897,Z897⟩,⟨Z1712,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1712,Z1712⟩,⟨(R Z2453 u127 127),(R Z6851 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3776,Z7618,(R u7 Z336 7)⟩,⟨Z1104,(R Z5050 u127 127),Z1104,Z1104⟩,⟨Z1883,(R Z6142 u99 99),Z1883,Z1883⟩,⟨Z2648,Z6963,Z2648,Z2648⟩⟩,⟨⟨(R Z515 u12 12),Z4099,Z7815,(R Z515 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5404 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2058,(R (R Z6542 u28 28) u99 99),Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z7104,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4442,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5695 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6759 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z194,Z3615,(R Z7468 u99 99),Z194⟩,⟨Z935,(R Z4671 u127 127),Z935,Z935⟩,⟨Z1750,(R (R Z5854 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u108 Z2493 108),(R Z6875 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z387,Z3830,(R (R Z7690 u28 28) u99 99),Z387⟩,⟨(R u7 Z1139 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1927 54),Z6282,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2694,(R Z6993 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4240 u117 117),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1368,(R (R Z5485 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u57 Z2097 57),(R Z6650 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3031 57),(R Z7145 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z761,Z4490,Z761,Z761⟩,⟨Z1572,(R Z5734 u117 117),Z1572,Z1572⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6783 u28 28) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7372,(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R (R Z4544 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1637,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1637,Z1637⟩,⟨(R u126 Z2391 126),(R Z6812 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z295,Z3689,(R Z7547 u99 99),Z295⟩,⟨(R u84 Z1007 84),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,(R Z5978 u68 68),Z1782,Z1782⟩,⟨(R u54 Z2567 54),Z6900,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z450,Z3883,(R Z7743 u28 28),Z450⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z1976 u118 118),Z6398,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7039,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z657,Z4291,Z657,Z657⟩,⟨(R u84 Z1425 84),Z5618,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2164 108),(R Z6725 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3115,Z7187,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7413 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4594,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,(R Z6837 u68 68),Z2420,Z2420⟩⟩,⟨⟨(R u71 Z324 71),Z3735,(R Z7595 u28 28),(R u71 Z324 71)⟩,⟨(R u93 Z1060 93),(R (R Z5009 u56 56) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1837,(R Z6062 u28 28),Z1837,Z1837⟩,⟨Z2619,Z6935,Z2619,Z2619⟩⟩,⟨⟨(R u76 Z480 76),Z4074,Z7771,(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),(R (R Z5370 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),Z6486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7079,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z699,Z4343,Z699,Z699⟩,⟨(R u93 Z1476 93),(R (R Z5669 u56 56) u120 120),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u108 Z2216 108),(R Z6745 u68 68),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3303 126),(R Z7220 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z88,Z3569,(R (R Z7446 u28 28) u99 99),Z88⟩,⟨(R u84 Z903 84),Z4642,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,Z5838,Z1724,Z1724⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6856 u68 68) u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z3789,Z7630,(R u7 Z340 7)⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨Z1897,Z6174,Z1897,Z1897⟩,⟨Z2661,Z6968,Z2661,Z2661⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4109 u56 56) u120 120),(R Z7830 u99 99),(R u76 Z523 76)⟩,⟨Z1336,(R Z5411 u127 127),Z1336,Z1336⟩,⟨(R Z2077 u120 120),(R Z6562 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7115,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4458 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R (R Z5705 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6764 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3620,(R Z7473 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4684 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1755,(R (R Z5860 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u108 Z2499 108),(R Z6882 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R Z7696 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1936 54),(R Z6310 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u84 Z2702 84),(R Z6998 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1375,(R (R Z5496 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u121 Z2115 121),Z6678,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7152 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z773,(R (R Z4503 u56 56) u120 120),Z773,Z773⟩,⟨(R Z1579 u29 29),(R Z5742 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2330,(R Z6787 u68 68),Z2330,Z2330⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R Z7313 u99 99),(R u1 Z6 1)⟩,⟨Z782,Z4514,Z782,Z782⟩,⟨(R u93 Z1590 93),(R (R Z5750 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2344 u125 125),(R Z6795 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z247,Z3644,(R Z7502 u28 28),Z247⟩,⟨(R u84 Z950 84),(R (R Z4699 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1760,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3860,(R Z7713 u99 99),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R Z5282 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,Z6342,Z1954,Z1954⟩,⟨(R Z2713 u120 120),(R Z7009 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u93 Z631 93),Z4266,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1387,(R (R Z5506 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u121 Z2125 121),Z6710,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z7160,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,Z7390,(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z4566,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1643,(R Z5792 u117 117),Z1643,Z1643⟩,⟨Z2404,(R (R Z6819 u28 28) u68 68),Z2404,Z2404⟩⟩,⟨⟨(R u7 Z309 7),Z3707,Z7560,(R u7 Z309 7)⟩,⟨(R u84 Z1018 84),(R Z4933 u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1791,(R Z5998 u68 68),Z1791,Z1791⟩,⟨(R Z2584 u58 58),Z6909,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z461 u12 12),Z3915,(R (R Z7749 u28 28) u99 99),(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),Z5340,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),(R Z6422 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2839,Z7048,Z2839,Z2839⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4304 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u76 Z1430 76),(R (R Z5635 u56 56) u120 120),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2187,(R Z6732 u68 68),Z2187,Z2187⟩,⟨(R u126 Z3202 126),Z7194,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7421,(R u1 Z42 1)⟩,⟨Z882,(R Z4608 u117 117),Z882,Z882⟩,⟨Z1680,(R (R Z5820 u56 56) u120 120),Z1680,Z1680⟩,⟨Z2438,(R (R Z6843 u28 28) u68 68),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z329 71),Z3757,Z7607,(R u71 Z329 71)⟩,⟨(R u54 Z1080 54),(R (R Z5039 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z1855 108),Z6098,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2634,Z6943,Z2634,Z2634⟩⟩,⟨⟨Z485,Z4083,Z7790,Z485⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5389 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2041,Z6510,Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7090,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z704,(R Z4366 u127 127),Z704,Z704⟩,⟨(R u93 Z1490 93),(R Z5679 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2241 u99 99),(R Z6750 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3319,Z7240,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R Z7454 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z4658 u117 117),Z908,Z908⟩,⟨Z1736,(R (R Z5844 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2482,(R (R Z6863 u68 68) u99 99),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z362 71),Z3803,(R Z7647 u28 28),(R u71 Z362 71)⟩,⟨(R Z1126 u118 118),(R (R Z5219 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1919,Z6202,Z1919,Z1919⟩,⟨Z2666,Z6980,Z2666,Z2666⟩⟩,⟨⟨Z538,(R Z4119 u127 127),Z538,Z538⟩,⟨Z1341,(R (R Z5440 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2082 u120 120),Z6610,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3018,(R Z7129 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),Z4470,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6773 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3357,Z7271,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R Z7336 u99 99),(R u1 Z14 1)⟩,⟨Z794,Z4529,Z794,Z794⟩,⟨Z1614,(R Z5770 u117 117),Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z6805 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z288,Z3651,Z7520,Z288⟩,⟨Z969,(R (R (R Z4710 u56 56) u117 117) u120 120),Z969,Z969⟩,⟨Z1764,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3864,Z7725,(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,Z6366,Z1961,Z1961⟩,⟨Z2735,(R Z7020 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z638,Z4275,Z638,Z638⟩,⟨Z1391,(R Z5597 u127 127),Z1391,Z1391⟩,⟨Z2136,(R Z6716 u68 68),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7166,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,Z7402,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R Z4579 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1652,(R (R Z5799 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2409,(R Z6824 u68 68),Z2409,Z2409⟩⟩,⟨⟨(R u7 Z316 7),Z3713,Z7583,(R u7 Z316 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R (R Z4949 u56 56) u120 120),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1822,(R Z6018 u68 68),Z1822,Z1822⟩,⟨(R Z2607 u118 118),Z6914,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u76 Z470 76),Z3935,(R Z7754 u28 28),(R u76 Z470 76)⟩,⟨Z1235,Z5345,Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z6442,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),(R Z7061 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z684,Z4318,Z684,Z684⟩,⟨(R u84 Z1435 84),(R (R Z5644 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2206,(R Z6737 u68 68),Z2206,Z2206⟩,⟨(R u126 Z3209 126),Z7200,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R Z7434 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z4618 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2450 u127 127),(R Z6848 u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3762,(R Z7615 u99 99),(R u71 Z333 71)⟩,⟨(R u54 Z1089 54),(R (R Z5044 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6130 u28 28),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2643,Z6954,Z2643,Z2643⟩⟩,⟨⟨Z509,Z4094,Z7803,Z509⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5399 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z6530,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2953 121),Z7099,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4431,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5690 u56 56) u120 120),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6756 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3325,(R (R Z7250 u28 28) u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3611,Z7463,(R Z164 u20 20)⟩,⟨Z917,Z4666,Z917,Z917⟩,⟨Z1744,(R (R Z5850 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2488,(R Z6869 u68 68),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z369 71),Z3818,(R Z7671 u99 99),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R Z5246 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1923 u117 117),Z6250,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2680,Z6987,Z2680,Z2680⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4218,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1363 u28 28),(R (R Z5470 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2091 57),(R Z6634 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z7140,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4483,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1562,Z5726,Z1562,Z1562⟩,⟨Z2310,(R Z6780 u68 68),Z2310,Z2310⟩,⟨Z3375,(R Z7276 u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R Z7357 u28 28),(R u1 Z18 1)⟩,⟨Z798,(R Z4540 u117 117),Z798,Z798⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5777,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6809 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z292,Z3665,(R Z7530 u28 28),Z292⟩,⟨(R u84 Z1001 84),(R (R Z4721 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,(R Z5966 u68 68),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6896,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z440,Z3880,(R Z7740 u28 28),Z440⟩,⟨Z1182,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1182,Z1182⟩,⟨(R Z1971 u118 118),Z6382,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7029,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z652,Z4286,Z652,Z652⟩,⟨(R u84 Z1422 84),Z5610,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6721 u28 28) u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3104,Z7180,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7409,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4587 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R Z5806 u127 127),Z1657,Z1657⟩,⟨Z2415,(R (R Z6832 u68 68) u99 99),Z2415,Z2415⟩⟩,⟨⟨(R u71 Z320 71),Z3719,(R Z7591 u28 28),(R u71 Z320 71)⟩,⟨(R Z1049 u29 29),(R (R Z4999 u56 56) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1830,Z6042,Z1830,Z1830⟩,⟨(R Z2612 u118 118),(R Z6925 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z3963 u56 56) u120 120),(R Z7762 u28 28),(R u76 Z477 76)⟩,⟨(R u57 Z1250 57),(R Z5362 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2012 71),(R Z6466 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7072 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z692,Z4338,Z692,Z692⟩,⟨(R u76 Z1439 76),(R Z5659 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2212 u44 44),(R (R Z6741 u68 68) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7214,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,Z7441,(R u65 Z70 65)⟩,⟨Z899,Z4630,Z899,Z899⟩,⟨Z1713,(R (R Z5835 u56 56) u120 120),Z1713,Z1713⟩,⟨Z2454,(R Z6853 u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3780,Z7624,(R u7 Z337 7)⟩,⟨Z1105,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨Z1893,Z6158,Z1893,Z1893⟩,⟨Z2652,(R Z6964 u99 99),Z2652,Z2652⟩⟩,⟨⟨(R Z518 u12 12),Z4102,(R Z7820 u99 99),(R Z518 u12 12)⟩,⟨Z1320,(R (R Z5405 u56 56) u120 120),Z1320,Z1320⟩,⟨Z2067,(R Z6546 u28 28),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z7105,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5696,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u108 Z2279 108),(R Z6761 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3616,(R Z7469 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z4681 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1751,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1751,Z1751⟩,⟨Z2495,(R Z6876 u68 68),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z389 1),Z3833,(R Z7692 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z6294,Z1928,Z1928⟩,⟨Z2695,(R (R Z6994 u28 28) u99 99),Z2695,Z2695⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4242 u56 56) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨(R u57 Z2099 57),Z6662,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z7147,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z762,Z4494,Z762,Z762⟩,⟨(R Z1574 u29 29),(R (R Z5735 u56 56) u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6784 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z7285,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7377 u99 99),(R u65 Z22 65)⟩,⟨Z808,Z4546,Z808,Z808⟩,⟨Z1639,(R Z5784 u117 117),Z1639,Z1639⟩,⟨(R u126 Z2393 126),(R Z6813 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z296,Z3690,(R Z7549 u99 99),Z296⟩,⟨(R u84 Z1009 84),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1787,(R Z5982 u68 68),Z1787,Z1787⟩,⟨(R u54 Z2572 54),Z6902,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z457,Z3885,(R Z7745 u28 28),Z457⟩,⟨(R u84 Z1209 84),Z5318,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R (R u54 Z2795 54) u56 56),Z7040,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨Z663,Z4294,Z663,Z663⟩,⟨(R u76 Z1426 76),(R (R Z5622 u56 56) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2166 108),(R Z6726 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3116 108),Z7189,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7415,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4595,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R (R Z5814 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R (R Z6839 u28 28) u68 68),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z325 71),Z3737,(R Z7596 u28 28),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),(R (R Z5018 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1839 u44 44),Z6066,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2620,(R Z6936 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u76 Z481 76),Z4075,(R Z7776 u99 99),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),(R (R Z5379 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2023 71),(R Z6494 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7080,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z700,Z4350,Z700,Z700⟩,⟨(R u93 Z1481 93),Z5670,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u108 Z2219 108),(R Z6746 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3306 126),Z7222,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R Z7448 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R Z4646 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,(R Z5839 u117 117),Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6857 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3793,(R Z7633 u28 28),(R u7 Z341 7)⟩,⟨Z1116,Z5202,Z1116,Z1116⟩,⟨Z1898,Z6178,Z1898,Z1898⟩,⟨(R Z2662 u99 99),Z6969,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4110 u56 56) u120 120),(R Z7831 u99 99),(R u76 Z525 76)⟩,⟨Z1337,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1337,Z1337⟩,⟨Z2078,(R Z6566 u28 28),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7120,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4459 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6766 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3351,(R Z7265 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3627,Z7474,(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,Z4686,Z943,Z943⟩,⟨Z1756,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1756,Z1756⟩,⟨Z2500,Z6884,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z401 1),Z3841,(R Z7698 u99 99),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z6318,Z1937,Z1937⟩,⟨Z2706,(R Z6999 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R Z620 u29 29),(R Z4249 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1376,Z5497,Z1376,Z1376⟩,⟨(R u121 Z2117 121),Z6682,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R Z7153 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z774,(R (R Z4504 u56 56) u120 120),Z774,Z774⟩,⟨(R u93 Z1580 93),(R (R Z5744 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2332,(R Z6788 u68 68),Z2332,Z2332⟩,⟨Z3412,(R Z7297 u28 28),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R Z7322 u28 28),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),Z4519,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u93 Z1591 93),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2345 u125 125),(R (R Z6796 u28 28) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z268,Z3645,Z7510,Z268⟩,⟨(R u84 Z952 84),Z4702,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1761,(R Z5868 u127 127),Z1761,Z1761⟩,⟨(R u57 Z2522 57),Z6889,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R Z7715 u99 99),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,⟨(R u54 Z2723 54),Z7014,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z632,Z4267,Z632,Z632⟩,⟨Z1388,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1388,Z1388⟩,⟨(R u121 Z2126 121),(R Z6713 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u127 127),Z7161,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,Z7398,(R u65 Z27 65)⟩,⟨(R u1 Z821 1),Z4570,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1646,(R (R Z5793 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2406,(R Z6821 u68 68),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z312 7),Z3708,(R Z7568 u28 28),(R u7 Z312 7)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z4934 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1818,(R (R Z6002 u68 68) u99 99),Z1818,Z1818⟩,⟨Z2589,(R Z6910 u99 99),Z2589,Z2589⟩⟩,⟨⟨(R Z462 u12 12),Z3923,(R (R Z7751 u28 28) u99 99),(R Z462 u12 12)⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨(R u7 Z1990 7),Z6426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2840,Z7051,Z2840,Z2840⟩⟩,⟨⟨Z679,Z4306,Z679,Z679⟩,⟨(R u84 Z1431 84),(R (R Z5640 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2189,(R Z6733 u68 68),Z2189,Z2189⟩,⟨(R u126 Z3203 126),(R Z7195 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7422,(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R (R Z4610 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,(R (R Z6845 u28 28) u68 68),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z330 71),Z3758,Z7609,(R u71 Z330 71)⟩,⟨Z1082,Z5040,Z1082,Z1082⟩,⟨Z1856,Z6102,Z1856,Z1856⟩,⟨Z2635,Z6944,Z2635,Z2635⟩⟩,⟨⟨Z486,Z4086,(R Z7798 u99 99),Z486⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5390,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2048,Z6514,Z2048,Z2048⟩,⟨(R u121 Z2949 121),Z7092,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z705,Z4422,Z705,Z705⟩,⟨(R (R u93 Z1495 93) u125 125),Z5680,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u108 Z2269 108),(R Z6751 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3321,(R Z7241 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,Z7456,(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R Z4661 u56 56) u120 120),Z909,Z909⟩,⟨Z1739,(R Z5846 u127 127),Z1739,Z1739⟩,⟨(R u108 Z2485 108),(R (R Z6864 u68 68) u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z363 71),Z3805,(R Z7650 u28 28),(R u71 Z363 71)⟩,⟨(R Z1127 u118 118),Z5236,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1920 u117 117),(R Z6206 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2668,(R Z6982 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z545,Z4204,Z545,Z545⟩,⟨Z1355,(R (R Z5451 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R (R Z7130 u28 28) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4474,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1558,Z5719,Z1558,Z1558⟩,⟨(R u108 Z2289 108),(R Z6774 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3359,(R Z7272 u99 99),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R Z7346 u99 99),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4530,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5771 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6806 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z289,Z3656,(R (R Z7524 u28 28) u99 99),Z289⟩,⟨(R u84 Z997 84),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1767,(R Z5954 u68 68),Z1767,Z1767⟩,⟨(R u121 Z2541 121),Z6893,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3866,(R (R Z7734 u28 28) u99 99),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨(R Z2745 u61 61),Z7024,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u93 Z641 93),Z4278,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1392,Z5601,Z1392,Z1392⟩,⟨Z2145,(R Z6718 u68 68),Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7170,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,Z7403,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4582,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,Z5800,Z1653,Z1653⟩,⟨Z2411,(R (R Z6829 u28 28) u68 68),Z2411,Z2411⟩⟩,⟨⟨(R u7 Z317 7),Z3715,(R Z7588 u28 28),(R u7 Z317 7)⟩,⟨Z1023,(R (R Z4963 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1824,(R Z6022 u68 68),Z1824,Z1824⟩,⟨(R Z2608 u118 118),Z6915,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z472,Z3939,(R Z7757 u28 28),Z472⟩,⟨(R u57 Z1239 57),Z5347,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),Z6446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u56 56),Z7063,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z685,Z4322,Z685,Z685⟩,⟨(R u76 Z1436 76),(R Z5646 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2207,(R (R Z6738 u28 28) u68 68),Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7201,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,Z7436,(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R Z4619 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5827 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2451 u127 127),(R (R Z6849 u68 68) u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z334,Z3763,(R Z7616 u99 99),Z334⟩,⟨(R u54 Z1092 54),Z5045,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨Z2644,Z6957,Z2644,Z2644⟩⟩,⟨⟨Z512,Z4095,Z7809,Z512⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5400 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2055 u56 56),(R Z6534 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7100 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5692 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6757 u68 68) u99 99),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3326,(R Z7251 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3613,Z7465,(R (R Z165 u12 12) u20 20)⟩,⟨Z928,Z4667,Z928,Z928⟩,⟨Z1746,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1746,Z1746⟩,⟨Z2489,(R Z6871 u68 68),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z370 71),Z3821,Z7680,(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5247,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z6254 u28 28),Z1924,Z1924⟩,⟨(R (R Z2689 u20 20) u56 56),Z6989,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4230,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1364 u28 28),(R (R Z5478 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2093 57),(R Z6642 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3029 57),Z7143,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4486,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1563,(R (R Z5729 u56 56) u120 120),Z1563,Z1563⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6781 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,(R Z7277 u99 99),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R Z7359 u28 28),(R u65 Z19 65)⟩,⟨Z799,(R (R Z4542 u56 56) u120 120),Z799,Z799⟩,⟨Z1633,(R (R Z5780 u56 56) u120 120),Z1633,Z1633⟩,⟨(R u126 Z2388 126),(R Z6810 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z293,Z3666,Z7534,Z293⟩,⟨(R u84 Z1003 84),(R (R Z4722 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1773,(R Z5970 u68 68),Z1773,Z1773⟩,⟨Z2560,Z6898,Z2560,Z2560⟩⟩,⟨⟨Z446,Z3881,(R (R Z7741 u28 28) u99 99),Z446⟩,⟨(R Z1203 u20 20),(R Z5308 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1974 u118 118),Z6390,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7034,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z653,Z4288,Z653,Z653⟩,⟨(R u76 Z1423 76),(R Z5613 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6723 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u108 Z3105 108),(R Z7181 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7410,Z35⟩,⟨(R u65 Z849 65),Z4590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,(R (R Z5808 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2417,(R Z6833 u68 68),Z2417,Z2417⟩⟩,⟨⟨(R u71 Z321 71),Z3722,(R Z7592 u28 28),(R u71 Z321 71)⟩,⟨(R u93 Z1051 93),Z5002,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨Z2613,Z6926,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z478 76),Z3967,(R Z7766 u28 28),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),Z5367,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),Z6474,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7075 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z693,Z4339,Z693,Z693⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5660 u56 56) u120 120),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2213 u44 44),(R Z6742 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7217 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7442,(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z4638 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1714,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1714,Z1714⟩,⟨Z2463,(R Z6854 u68 68),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z338 7),Z3782,Z7625,(R u7 Z338 7)⟩,⟨Z1108,(R (R Z5054 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1894,Z6162,Z1894,Z1894⟩,⟨Z2657,Z6965,Z2657,Z2657⟩⟩,⟨⟨Z519,Z4104,(R Z7821 u99 99),Z519⟩,⟨Z1326,Z5406,Z1326,Z1326⟩,⟨Z2069,(R Z6550 u28 28),Z2069,Z2069⟩,⟨(R u121 Z2962 121),(R Z7111 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4450,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5699 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6762 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3337,(R Z7256 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3618,(R Z7471 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4682 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1752,(R Z5858 u117 117),Z1752,Z1752⟩,⟨(R u108 Z2497 108),(R Z6877 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R Z7694 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z5264 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z6298,Z1931,Z1931⟩,⟨(R u84 Z2696 84),(R Z6995 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4243 u56 56) u120 120),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1372,(R (R Z5491 u56 56) u120 120),Z1372,Z1372⟩,⟨Z2105,Z6666,Z2105,Z2105⟩,⟨(R u57 Z3033 57),Z7149,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z768,(R (R Z4501 u56 56) u120 120),Z768,Z768⟩,⟨(R Z1577 u29 29),(R (R Z5740 u56 56) u120 120),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2321 u61 61),(R Z6785 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7286,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7378 u99 99),(R u65 Z23 65)⟩,⟨Z811,Z4554,Z811,Z811⟩,⟨Z1640,(R (R Z5786 u56 56) u120 120),Z1640,Z1640⟩,⟨(R u126 Z2394 126),(R Z6815 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3691,(R Z7550 u99 99),(R u7 Z304 7)⟩,⟨(R u84 Z1011 84),(R Z4730 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1788,(R Z5986 u68 68),Z1788,Z1788⟩,⟨(R u54 Z2573 54),Z6904,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z458,Z3886,(R Z7746 u28 28),Z458⟩,⟨Z1210,Z5319,Z1210,Z1210⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z7042,Z2825,Z2825⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4301 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1427,(R (R Z5629 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u108 Z2173 108),(R Z6728 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3117 108),Z7191,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7416 u99 99),(R u1 Z39 1)⟩,⟨Z859,Z4598,Z859,Z859⟩,⟨(R u1 Z1672 1),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,(R (R Z6840 u28 28) u68 68),Z2426,Z2426⟩⟩,⟨⟨(R u71 Z326 71),Z3739,(R Z7598 u99 99),(R u71 Z326 71)⟩,⟨Z1076,(R (R Z5026 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z1842 u44 44),(R Z6074 u99 99),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2623,Z6938,Z2623,Z2623⟩⟩,⟨⟨(R u76 Z482 76),Z4078,(R Z7777 u99 99),(R u76 Z482 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5382,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2024 u99 99),Z6498,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2941 57),Z7082,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z701,(R (R Z4358 u56 56) u120 120),Z701,Z701⟩,⟨(R u93 Z1484 93),Z5672,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2221 108),(R Z6747 u68 68),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7224,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R Z7450 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z4647 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R (R Z5840 u56 56) u120 120),Z1729,Z1729⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6858 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3795,(R Z7636 u99 99),(R u7 Z342 7)⟩,⟨Z1119,(R Z5204 u117 117),Z1119,Z1119⟩,⟨Z1899,Z6182,Z1899,Z1899⟩,⟨(R Z2663 u99 99),(R Z6972 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4111 u56 56) u120 120),Z7835,(R u76 Z526 76)⟩,⟨Z1338,(R (R Z5415 u56 56) u120 120),Z1338,Z1338⟩,⟨(R Z2079 u120 120),Z6570,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7121 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4462,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),Z5710,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2285 108),(R (R Z6769 u28 28) u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3633,Z7481,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),(R Z4689 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1757,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1757,Z1757⟩,⟨Z2504,Z6885,Z2504,Z2504⟩⟩,⟨⟨(R u1 Z402 1),Z3854,(R Z7705 u99 99),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1940 54),(R Z6322 u99 99),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u84 Z2707 84),(R Z7000 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z621,Z4254,Z621,Z621⟩,⟨Z1379,(R (R Z5500 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u121 Z2119 121),Z6686,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z7155 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z778,Z4506,Z778,Z778⟩,⟨(R u93 Z1581 93),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2336,(R Z6790 u68 68),Z2336,Z2336⟩,⟨Z3413,(R Z7300 u99 99),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38854 ok38854)
