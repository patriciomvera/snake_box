import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33495 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864790093561856052) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 7896125292435443646508) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9371927890719907987540) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859795) (lf 891813891221798932) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 105561169854475) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8265060178308352278580) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 16443228222) (lf 121509793800333) (lf 121509793800333)) (node (lf 3260681) (lf 93468823470106) (lf 3260681) (lf 3260681))) (node (node (lf 3556941843) (lf 1144037459715145824) (lf 3556941843) (lf 3556941843)) (node (lf 450611) (lf 963870382661222454) (lf 450611) (lf 450611)) (node (lf 9003002017000365523092) (lf 7674755336560062316552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408193) (lf 7674755351953225105444) (lf 3408193) (lf 3408193))) (node (node (lf 828746454143238280) (lf 9371864807339775852568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 963882476215304264) (lf 4362592303) (lf 4362592303)) (node (lf 140752589553824) (lf 107761535320076) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473785) (lf 1071971072872398928) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 1008905279020367883) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 963864884968865836) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1008923972329013334) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986667575) (lf 7305604289999667413014) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 9060532296) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 963869284357554228) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 5903624711100845686792) (lf 7449862223) (lf 7449862223)) (node (lf 3277079) (lf 111061009776666) (lf 3277079) (lf 3277079))) (node (node (lf 954846693886673028) (lf 6715389545532692463640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973625493) (lf 1144014369366786102) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 7305577262904345001996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3342667) (lf 7453376409769309945894) (lf 3342667) (lf 3342667))) (node (node (lf 156132798840844) (lf 1008889886260592664) (lf 156132798840844) (lf 156132798840844)) (node (lf 864796144030826654) (lf 117654589980744) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780423) (lf 8781325800401094754324) (lf 65428391780423) (lf 65428391780423)) (node (lf 9060679691) (lf 13154107460) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 11074117765) (lf 100064618414134) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1144008871808794668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477220814650114056) (lf 123152148234336) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2089087) (lf 104463671476246) (lf 2089087) (lf 2089087))) (node (node (lf 2214731785) (lf 116555078336523) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1144013269855305780) (lf 11879702699) (lf 11879702699)) (node (lf 15101206733) (lf 84671522357256) (lf 15101206733) (lf 15101206733)) (node (lf 3227943) (lf 882806692772347936) (lf 3227943) (lf 3227943))) (node (node (lf 118207768879251) (lf 8264952076524132401176) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 918839883945574464) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 7674539165976971395084) (lf 14832853197) (lf 14832853197)) (node (lf 3211615) (lf 8781559999676346351658) (lf 3211615) (lf 3211615))) (node (node (lf 12819112095) (lf 810742497772208172) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 139646433280072) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438291535) (lf 7231844334202947633172) (lf 69826438291535) (lf 69826438291535)) (lf 1008889888475185176))) (node (node (node (lf 40133852209157) (lf 1144014370239397942) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515685) (lf 8265006135112823734324) (lf 1515685) (lf 1515685)) (node (lf 1679437) (lf 16442884116) (lf 1679437) (lf 1679437)) (node (lf 2105569) (lf 7010483408616565243930) (lf 2105569) (lf 2105569))) (node (node (lf 1543675923) (lf 119855827959898) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 100063611781174) (lf 1450159) (lf 1450159)) (node (lf 14698602707) (lf 891813890416492552) (lf 14698602707) (lf 14698602707)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565))) (node (node (lf 18143619751945) (lf 864774698184474648) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 8265123235300205346880) (lf 106115288703129) (lf 106115288703129)) (node (lf 105784551419033653416149022) (lf 828755799320117260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162479) (lf 130853695766576) (lf 3162479) (lf 3162479))) (node (node (lf 53330676293657) (lf 8043645201829859950636) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 9371954907919625748556) (lf 13356277955) (lf 13356277955)) (node (lf 2105521) (lf 7453232284685629177876) (lf 2105521) (lf 2105521)) (lf 918828887084204039)))) (node (node (node (node (lf 1106053) (lf 98965375221812) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 918828888829296684) (lf 3422871587) (lf 3422871587)) (node (lf 116561924366530) (lf 9371954912317672259668) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007253) (lf 7453367392674450538516) (lf 2007253) (lf 2007253))) (node (node (lf 95117487743109) (lf 112159246352456) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020251149) (lf 9371864822732938641460) (lf 3020251149) (lf 3020251149)) (node (lf 990904631520952460) (lf 16443375696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195149) (lf 855785094605422618) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 9060679780) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 981884781036519478) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 9127575560) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 11006623780) (lf 3547567) (lf 3547567))) (node (node (lf 221203) (lf 954846691940007960) (lf 221203) (lf 221203)) (node (lf 69823350956087) (lf 112157031759944) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806339) (lf 9396011020) (lf 6778806339) (lf 6778806339)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 98965107032116) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8265123224305089069100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 117655798071382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654554370230) (lf 828750302432985110) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1302663) (lf 139647305891912) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 981883681659109428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198023) (lf 7453151213295266594824) (lf 13893198023) (lf 13893198023)) (node (lf 3490073) (lf 7305649331493499338784) (lf 3490073) (lf 3490073))) (node (node (lf 954862087250813060) (lf 7822194189957278826520) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 963875879145504832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275530) (lf 5682272791614206427148) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391829) (lf 114360350015526) (lf 3391829) (lf 3391829))) (node (node (lf 2214846491) (lf 1143997876692353048) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588483047582) (lf 119853479051336) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219110) (lf 828747003763834900) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 819738698689216519) (lf 130855172161606) (lf 819738698689216519) (lf 819738698689216519)))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 7822239241346715402292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1144037459111116896) (lf 50032947060803) (lf 50032947060803)) (node (lf 1720444884563640414) (lf 107762206408726) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5436088337) (lf 981902375571374166) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 7896071254737473241142) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 7231844327605877866504) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162411) (lf 12349341728) (lf 3162411) (lf 3162411))) (node (node (lf 118208171532435) (lf 9371756720948718764056) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 8043735284817523802176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329612) (lf 828750301761896460) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3342687) (lf 936849889374634032) (lf 3342687) (lf 3342687))) (node (node (lf 855771900802187414) (lf 819749695013699628) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197695649) (lf 9371900864724097204300) (lf 141300197695649) (lf 141300197695649)) (node (lf 2089199) (lf 87970862596116) (lf 2089199) (lf 2089199)) (lf 83571944243224))) (node (node (node (lf 9731907717) (lf 954868679756480519) (lf 9731907717) (lf 9731907717)) (node (lf 1515657) (lf 9371810779537410097204) (lf 1515657) (lf 1515657)) (node (lf 5167996941) (lf 16442900502) (lf 5167996941) (lf 5167996941)) (node (lf 3187075) (lf 7674566195271317061658) (lf 3187075) (lf 3187075))) (node (node (lf 5570224147) (lf 119856096542810) (lf 5570224147) (lf 5570224147)) (node (lf 1450157) (lf 8265060179407863906358) (lf 1450157) (lf 1450157)) (node (lf 14698569875) (lf 101164197330952) (lf 14698569875) (lf 14698569875)) (node (lf 3359031) (lf 7453250307880231714852) (lf 3359031) (lf 3359031))) (node (node (lf 84122774184073) (lf 954846689523990552) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228276251) (lf 9371927879724791709760) (lf 4228276251) (lf 4228276251)) (node (lf 53332689952801) (lf 7305703363693911605260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023))) (node (node (lf 123705863954585) (lf 864785694508711980) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 1144026463994691660) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 7010528441314304147476) (lf 974931) (lf 974931)) (lf 954857688331354156)))) (node (node (node (node (lf 1597573) (lf 954862082686615563) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8043735273822407524396) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 116556286443604) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121147495) (lf 108861583835156) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 117656804573256) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020201997) (lf 954862083760619572) (lf 3020201997) (lf 3020201997)) (node (lf 5436465223) (lf 5682227753418909384712) (lf 5436465223) (lf 5436465223)) (node (lf 3211535) (lf 12349292570) (lf 3211535) (lf 3211535))) (node (node (lf 99516071190675) (lf 9060679782) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 1008906378800791606) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 5903624713299868942348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293511) (lf 96768163708966) (lf 3293511) (lf 3293511))) (node (node (lf 119857371897994) (lf 963853889986805784) (lf 119857371897994) (lf 119857371897994)) (node (lf 96114251527134608588390430) (lf 981901273039798344) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806341) (lf 6124994653782087483412) (lf 6778806341) (lf 6778806341)) (node (lf 3408255) (lf 111063425695806) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630618117) (lf 98964099989515) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 1008900881242652716) (lf 12148121765) (lf 12148121765)) (node (lf 117661100425350) (lf 1008926170144309338) (lf 117661100425350) (lf 117661100425350)) (node (lf 3080313) (lf 90170020102166) (lf 3080313) (lf 3080313))) (node (node (lf 1695903) (lf 963886877550231636) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1008905279423381556) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 7231799291609604079624) (lf 53331750412361) (lf 53331750412361)) (node (lf 3490077) (lf 7305658338692754096160) (lf 3490077) (lf 3490077))) (node (node (lf 47832447000599) (lf 774702705636900888) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 105559961960512) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 6051225687487578062860) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359063) (lf 96768432144426) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 7084360466799689891884) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 123152013983816) (lf 175926223028272) (lf 175926223028272)) (node (lf 15973761226) (lf 7453178241490100633620) (lf 15973761226) (lf 15973761226)) (node (lf 864774700399067160) (lf 15972810846) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 188423) (lf 100064618659894) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 819754094939258932) (lf 12416589991) (lf 12416589991)) (node (lf 13893214411) (lf 139646433427558) (lf 13893214411) (lf 13893214411)) (node (lf 140754603131118) (lf 114359276273686) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 11879456909) (lf 117656804704342) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 864791190858891318) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 87970057289736) (lf 6107619411) (lf 6107619411)) (node (lf 3326251) (lf 7674701306558673305632) (lf 3326251) (lf 3326251))) (node (node (lf 7895918115861830975622) (lf 819738703118647320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 954868682172563520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034719) (lf 7453205258689818394636) (lf 53332690034719) (lf 53332690034719)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 6509830175) (lf 8264961094718503436332) (lf 6509830175) (lf 6509830175)) (node (lf 9445602264933327044768) (lf 963882478497087564) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114718383) (lf 828752501322055700) (lf 17114718383) (lf 17114718383)) (lf 1143997877296545816))) (node (node (node (lf 1138699) (lf 981890277923356679) (lf 1138699) (lf 1138699)) (node (lf 3020251171) (lf 981883680853655604) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082885) (lf 1103490771497566246) (lf 114912724082885) (lf 114912724082885)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 123154362826848) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 9371864823832450269238) (lf 12953460881) (lf 12953460881)) (node (lf 186922681647124) (lf 7674701293364533772296) (lf 186922681647124) (lf 186922681647124)) (node (lf 3359035) (lf 96768029491236) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462601) (lf 83569595187224) (lf 101715094462601) (lf 101715094462601)) (node (lf 172627486654490) (lf 9371954901322555981888) (lf 172627486654490) (lf 172627486654490)) (node (lf 1585320401457250336) (lf 882806691430170636) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473779) (lf 1071964475802632260) (lf 3473779) (lf 3473779))) (node (node (lf 123708011454617) (lf 963864884029227052) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235375299) (lf 963886875201421396) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 7010555462912068419604) (lf 679987) (lf 679987)) (lf 94567060668460)))) (node (node (node (node (lf 1204363) (lf 981883683873701940) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 954857687056285740) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 981902374564741206) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523800663) (lf 9932881940) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 6711476231) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 8043744285419708792884) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 7453115184498247565320) (lf 6375989323) (lf 6375989323)) (node (lf 3326223) (lf 107762474844186) (lf 3326223) (lf 3326223))) (node (node (lf 117108257235077) (lf 139647037456504) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328347742228) (lf 100062404050998) (lf 169328347742228) (lf 169328347742228)) (node (lf 118211594469526) (lf 6493920523659648335884) (lf 118211594469526) (lf 118211594469526)) (node (lf 3162443) (lf 104464745218086) (lf 3162443) (lf 3162443))) (node (node (lf 2214813709) (lf 981868288362102808) (lf 2214813709) (lf 2214813709)) (node (lf 140200686117039) (lf 1144030862041055304) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603336999258325028) (lf 7231799298206673846292) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 83571943604235) (lf 108864805060676) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 10000343173) (lf 1144013269854748683) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 94566053871660) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1144034160576069722) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007261) (lf 7305703369191469744150) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 1008922871206674443) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 98964100382772) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 82472499068936) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227941) (lf 828759099197227040) (lf 3227941) (lf 3227941))) (node (node (lf 84023517546404981246148614) (lf 810731500642664472) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 7896125303430559924288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 7010456379322219577356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391835) (lf 7453376411968333201450) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 7896017206044386557996) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 6845923400) (lf 106115691421881) (lf 106115691421881)) (node (lf 827469) (lf 6272613642368306118676) (lf 827469) (lf 827469)) (lf 954846693215076376))) (node (node (node (lf 1237127) (lf 100064887242806) (lf 1237127) (lf 1237127)) (node (lf 1368201) (lf 7527136372163099492404) (lf 1368201) (lf 1368201)) (node (lf 13893198019) (lf 1103475377126588436) (lf 13893198019) (lf 13893198019)) (node (lf 140204243271870) (lf 6125039693076896153626) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11879587985) (lf 117657073287254) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879504) (lf 954863182198407222) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 91268592222216) (lf 14430150867) (lf 14430150867)) (node (lf 3260721) (lf 108862389141536) (lf 3260721) (lf 3260721))) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 963875880085143616) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701855) (lf 90169349013516) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457381) (lf 891809489551409200) (lf 3457381) (lf 3457381))) (node (node (lf 6509830169) (lf 864785691287486508) (lf 6509830169) (lf 6509830169)) (node (lf 5033730115) (lf 9371927886321861476428) (lf 5033730115) (lf 5033730115)) (node (lf 1958097) (lf 6272640663966070390804) (lf 1958097) (lf 1958097)) (lf 819749699509993516))) (node (node (node (lf 614411) (lf 105562445217856) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 1144013269854912564) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 1103490772168654896) (lf 121509793849485) (lf 121509793849485)) (node (lf 3383707) (lf 6494019610548032061466) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 123153356161031) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 954863184614424630) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 7674728314962298044424) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522875) (lf 7305766427282834440228) (lf 3522875) (lf 3522875))) (node (node (lf 101715631349897) (lf 8043699234030272217112) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685058221) (lf 105561170165824) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 12349177868) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375481) (lf 1071965575314260038) (lf 3375481) (lf 3375481))) (node (node (lf 1008911880453079192) (lf 94564845682732) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 8265123246295321624660) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251)) (lf 1144008871808172043))))) (node (node (node (node (node (lf 286725) (lf 864790088797028363) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1008922871475208276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859763) (lf 936849887495585812) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 105562445381696) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 918833286741590068) (lf 3288703019) (lf 3288703019)) (node (lf 990906280989769924) (lf 16443277380) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3293449) (lf 828759098794573850) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122323) (lf 9060532324) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 963870383869182006) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653250196) (lf 111059801817096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3440961) (lf 111061680865316) (lf 3440961) (lf 3440961))) (node (node (lf 828750302635278472) (lf 8043735262827291246616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592287) (lf 981896874993221704) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430625952) (lf 108861046964236) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506553) (lf 1507422) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 1008905281906409524) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 963864885103083564) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 117654590095446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114783959) (lf 7453178242589612261398) (lf 17114783959) (lf 17114783959))) (node (node (lf 1695889) (lf 9060679752) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 9371909858729212428340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 828743704423596040) (lf 14027448523) (lf 14027448523)) (node (lf 3293463) (lf 114359544709146) (lf 3293463) (lf 3293463))) (node (node (lf 954862087250813074) (lf 7084324427007554584600) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996881045) (lf 1144014369366933558) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (node (lf 3178833) (lf 108862791794726) (lf 3178833) (lf 3178833))) (node (node (lf 156132396138508) (lf 1008889887468552216) (lf 156132396138508) (lf 156132396138508)) (node (lf 1144019871287656622) (lf 117655797940296) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61029808136231) (lf 6051225691885624573972) (lf 61029808136231) (lf 61029808136231)) (node (lf 774702708119928856) (lf 130855037943876) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 7084369478396991160372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477224663142137864) (lf 123153356193888) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826975227999) (lf 855766398881218582) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288473609) (lf 116556286296075) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 864791188845625398) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 6051252706886319079432) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260711) (lf 891813892027105312) (lf 3260711) (lf 3260711))) (node (node (lf 100615985504407) (lf 810731502521712664) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 918839885153534016) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 84671790792716) (lf 15101305045) (lf 15101305045)) (node (lf 3244383) (lf 11409276970) (lf 3244383) (lf 3244383))) (node (node (lf 10671579287) (lf 810742498980167724) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 139646433427528) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291503) (lf 7305631310497920057364) (lf 69826438291503) (lf 69826438291503)) (lf 1008889888743620632))) (node (node (node (lf 9739988966106397196292) (lf 105557948628999) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351817) (lf 864790091213045812) (lf 1351817) (lf 1351817)) (node (lf 44535388921925) (lf 134700107284500) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105537) (lf 7231844337501482516506) (lf 2105537) (lf 2105537))) (node (node (lf 1812111379) (lf 119853613269003) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 1144014369366540342) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 909828288926007304) (lf 14430134467) (lf 14430134467)) (node (lf 3473717) (lf 91270471270436) (lf 3473717) (lf 3473717))) (node (node (lf 1261025489527685140) (lf 864774699392434200) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416622745) (lf 981890278594658368) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186910) (lf 7453250294686092181516) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3285391) (lf 882809992917844030) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293649) (lf 8265006130714777223212) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 112158239916108) (lf 13624713411) (lf 13624713411)) (node (lf 1712305) (lf 91269397528596) (lf 1712305) (lf 1712305)) (lf 918828887084204043)))) (node (node (node (node (lf 1138821) (lf 918833285130780679) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 918828890037256236) (lf 6644097059) (lf 6644097059)) (node (lf 954875284410613892) (lf 116555078467668) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007221) (lf 7674728321559367811092) (lf 2007221) (lf 2007221))) (node (node (lf 112711552868493) (lf 116557292929096) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 7896161325630509187124) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 2007134) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3244301) (lf 891813891624452122) (lf 3244301) (lf 3244301))) (node (node (lf 3556941829) (lf 8053882891) (lf 3556941829) (lf 3556941829)) (node (lf 12282388627) (lf 981884781170737206) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 130851011411976) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227973) (lf 130852890460196) (lf 3227973) (lf 3227973))) (node (node (lf 745499) (lf 9371900836136794882072) (lf 745499) (lf 745499)) (node (lf 8523341879) (lf 112158239719496) (lf 8523341879) (lf 8523341879)) (node (lf 6913024067) (lf 130851279847436) (lf 6913024067) (lf 6913024067)) (node (lf 3416479) (lf 107764890763326) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 98962892029963) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 981879283478380588) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393151171) (lf 1144031961552830550) (lf 118211393151171) (lf 118211393151171)) (node (lf 25233924214) (lf 7305631311597431685142) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 112159514984524) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 981883682867068980) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7674512142180183867400) (lf 16040714443) (lf 16040714443)) (node (lf 3375389) (lf 7453223284083444187168) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 8043555118842196099096) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 981890277923422272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275482) (lf 7305586270103599759372) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424597) (lf 11140841510) (lf 3424597) (lf 3424597))) (node (node (lf 2214846487) (lf 83570937610264) (lf 2214846487) (lf 2214846487)) (node (lf 1144019320927797406) (lf 119853613269064) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13208400238163494748198) (lf 7010456383720266088468) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 819738704125280280) (lf 13556760650) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 7231862348606289805445) (lf 1008906378532012039) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 7896026217641687826484) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 8053899364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1720444884563640382) (lf 7674737329858134196246) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5436219409) (lf 1008923973335646294) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8043645207327418089526) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7305631303900850290696) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 101165807943712) (lf 3195179) (lf 3195179))) (node (node (lf 118209782145171) (lf 7084369463003828371480) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 7010483400919983849484) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408225) (lf 12349472816) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 7527091331768779194412) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 8043744298613848326220) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1958095) (lf 8781370836397368541204) (lf 1958095) (lf 1958095)) (lf 83571944390680))) (node (node (node (lf 10268778629) (lf 954868683179196480) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 918833285130944564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 1103492969715548186) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195139) (lf 87971265249306) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1144034160575987719) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 918834386253217846) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 1071957875511640072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3408183) (lf 93469494558756) (lf 3408183) (lf 3408183))) (node (node (lf 101715094462613) (lf 963853888912949272) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228210715) (lf 1008911876358930496) (lf 4228210715) (lf 4228210715)) (node (lf 193520556818512) (lf 7674638245168773726220) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359091) (lf 936856486981271620) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454623) (lf 9371810775139363586092) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 1144026463994839116) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 7231889370199221420052) (lf 974899) (lf 974899)) (lf 981879286095626284)))) (node (node (node (node (lf 1204359) (lf 954862086377865268) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 116561924366468) (lf 1144030862041350228) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121147479) (lf 111060607123476) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 117653516124171) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 954862083894837300) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 5903588682303826657288) (lf 6376005711) (lf 6376005711)) (node (lf 3244303) (lf 104463939911706) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235091) (lf 8053899275) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347856932) (lf 1008906378935009334) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419007622332438) (lf 6051198665889813790732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663))) (node (node (lf 119857170497674) (lf 963853891194765336) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691372719) (lf 1008922871206674504) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806309) (lf 6272568606372032331796) (lf 6778806309) (lf 6778806309)) (node (lf 3441023) (lf 114361960628286) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483200005) (lf 98965375615028) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 1008900882584829996) (lf 11611185285) (lf 11611185285)) (node (lf 117661570228358) (lf 1008926171352268890) (lf 117661570228358) (lf 117661570228358)) (node (lf 2105589) (lf 91269531746326) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 981901276328181844) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1008905280631341108) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 7305586267904576503816) (lf 53331750395977) (lf 53331750395977)) (node (lf 3522845) (lf 91270202834976) (lf 3522845) (lf 3522845))) (node (node (lf 47832446984211) (lf 774702706844860440) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 105561169920064) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120960977617098) (lf 6125012663782550487052) (lf 120960977617098) (lf 120960977617098)) (node (lf 3424599) (lf 909828291207708714) (lf 3424599) (lf 3424599))) (node (node (lf 4228112411) (lf 810742495758942252) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 123152148201544) (lf 175926223028256) (lf 175926223028256)) (node (lf 15973761194) (lf 7674539170375017906196) (lf 15973761194) (lf 15973761194)) (lf 83571943997464))) (node (node (node (lf 319495) (lf 100062403674123) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 819754096281436212) (lf 11879637129) (lf 11879637129)) (node (lf 120410282221763) (lf 16442785800) (lf 120410282221763) (lf 120410282221763)) (node (lf 1153061708850118846) (lf 10067099670) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14026940557) (lf 117657073139798) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 864791192066850870) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 7231862342004387381256) (lf 5839151171) (lf 5839151171)) (node (lf 3178801) (lf 104464342564896) (lf 3178801) (lf 3178801))) (node (node (lf 7896026202252887867526) (lf 9371765728147973521432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 9371900858127027437632) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690001999) (lf 7674566187574735667212) (lf 53332690001999) (lf 53332690001999)) (node (lf 3539297) (lf 107763951239216) (lf 3539297) (lf 3539297))) (node (node (lf 53330676293663) (lf 819749696892747820) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602263833815416992) (lf 9371909871923351961676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114718415) (lf 7010501419716539875348) (lf 17114718415) (lf 17114718415)) (lf 1143997877564981272))) (node (node (node (lf 106507) (lf 981890280943468608) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1008905279020531764) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 16443031590) (lf 121510062301387) (lf 121510062301387)) (node (lf 3449251) (lf 6272640667264605274138) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 123154631262304) (lf 10403111059) (lf 10403111059)) (node (lf 1581233) (lf 8043735279319965663286) (lf 1581233) (lf 1581233)) (node (lf 1531270608053633044) (lf 104462731952136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803))) (node (node (lf 88520954912905) (lf 83570937364504) (lf 88520954912905) (lf 88520954912905)) (node (lf 172626681348122) (lf 105559962189888) (lf 172626681348122) (lf 172626681348122)) (node (lf 193520556703776) (lf 891813890684928012) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506547) (lf 936857586492899398) (lf 3506547) (lf 3506547))) (node (node (lf 123708011454609) (lf 981879282807144492) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 963886875335639124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1666396739890462770) (lf 7231916391796985692180) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94566053412875)))) (node (node (node (node (lf 1335435) (lf 981883680853491723) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 9371900847131911159852) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 9371927891819419615318) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523800631) (lf 6272586621870053474326) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 9060515912) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8265105214304626065460) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7674476113383164837896) (lf 7449731147) (lf 7449731147)) (node (lf 3162391) (lf 7453376403172240179226) (lf 3162391) (lf 3162391))) (node (node (lf 117110136316053) (lf 139646433427467) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 100063612010550) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254360342678) (lf 828743704692031500) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195211) (lf 855775194974240806) (lf 3195211) (lf 3195211))) (node (node (lf 1812111373) (lf 981868289704280088) (lf 1812111373) (lf 1812111373)) (node (lf 140200686117023) (lf 981902372551442504) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808365639) (lf 7305586274501646270484) (lf 61029808365639) (lf 61029808365639)) (node (lf 100064618266635) (lf 8781541999571487998020) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 11074084997) (lf 1144013270727770164) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 1144008871808630828) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 119854821326938) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007229) (lf 96767089967126) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 116554944118791) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1144013269855141940) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 5903651732698609958920) (lf 123709085573325) (lf 123709085573325)) (node (lf 3309861) (lf 7305703374689027883040) (lf 3309861) (lf 3309861))) (node (node (lf 84023517546408279848181766) (lf 7527082313574408159256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503480342) (lf 8043699256020504772672) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410617757850) (lf 7231817308207136849932) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440987) (lf 7674755355251759988778) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 8043591158634331406380) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 8053882952) (lf 106115691421857) (lf 106115691421857)) (node (lf 827437) (lf 6493974571253223391252) (lf 827437) (lf 827437)) (lf 963853892201398296))) (node (node (node (lf 1368199) (lf 1144014369366392839) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 7822284277342989189172) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 1103486372243030036) (lf 14698537163) (lf 14698537163)) (node (lf 2105599) (lf 6272613645666841002010) (lf 2105599) (lf 2105599))) (node (node (lf 14027071633) (lf 1144031962157006934) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430800) (lf 981884780365283382) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698586323) (lf 7453250292487068925960) (lf 14698586323) (lf 14698586323)) (node (lf 3309873) (lf 111061412429856) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768341) (lf 7896071238244798824472) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 963875880219361344) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451415) (lf 7305658327697637818380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359079) (lf 111062486171696) (lf 3359079) (lf 3359079))) (node (node (lf 4362346513) (lf 7527136367765052981292) (lf 4362346513) (lf 4362346513)) (node (lf 5033746499) (lf 1008918473428697164) (lf 5033746499) (lf 5033746499)) (node (lf 1958065) (lf 6494001592850987663380) (lf 1958065) (lf 1958065)) (lf 864785690750451719))) (node (node (node (lf 1155211) (lf 105559961894923) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 7822338320538517733428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 16443113520) (lf 121510062301381) (lf 121510062301381)) (node (lf 3178761) (lf 828755800259641370) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 123154362990688) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 9371900852629469298742) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 107761266884616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162431) (lf 104464611000356) (lf 3162431) (lf 3162431))) (node (node (lf 6789122479188201341064) (lf 8265060162915189489688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565801316524) (lf 1144019866924924992) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709823778976) (lf 101164465766412) (lf 123709823778976) (lf 123709823778976)) (node (lf 3408249) (lf 13557497930) (lf 3408249) (lf 3408249))) (node (node (lf 1008911880453079184) (lf 94566053642284) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 981901273710936148) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023651) (lf 8781442893991406600212) (lf 2023651) (lf 2023651)) (lf 819754097288069172))))) (node (node (node (node (node (lf 286739) (lf 864790093830291508) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1008922871609426004) (lf 117111747289283) (lf 117111747289283)) (node (lf 1728691) (lf 12349243412) (lf 1728691) (lf 1728691))) (node (node (lf 5167751181) (lf 1144019867529101376) (lf 5167751181) (lf 5167751181)) (node (lf 24741897609229) (lf 918833286875807796) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 16443293766) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3326217) (lf 7305703371390492999706) (lf 3326217) (lf 3326217))) (node (node (lf 3556974613) (lf 6845923339) (lf 3556974613) (lf 3556974613)) (node (lf 12148170915) (lf 9371909859828724056118) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 909801897828368392) (lf 1761367) (lf 1761367)) (node (lf 3506497) (lf 909817290991157284) (lf 3506497) (lf 3506497))) (node (node (lf 828750302635262088) (lf 954846690597830680) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523358271) (lf 1008918473160097864) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 111060070252556) (lf 1859683) (lf 1859683)) (node (lf 3539321) (lf 15973417070) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7158066364012550996100) (lf 98962757812231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 963864886311043116) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 117655798054998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114783927) (lf 84672461881366) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302667) (lf 139646433034247) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 8265123228703135580212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448519) (lf 7231790284410349322248) (lf 14027448519) (lf 14027448519)) (node (lf 3326231) (lf 10335535130) (lf 3326231) (lf 3326231))) (node (node (lf 7822230218758660702340) (lf 774702703623634968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 918839882200711232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 81373255860236) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342673) (lf 8781541983078813581350) (lf 3342673) (lf 3342673))) (node (node (lf 156132798791692) (lf 9371954879332323426328) (lf 156132798791692) (lf 156132798791692)) (node (lf 1144019871287656606) (lf 1144031961552699464) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 65427854647335) (lf 6272586620770541846548) (lf 65427854647335) (lf 65427854647335)) (node (lf 810731504870522904) (lf 114362497499206) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 11074183301) (lf 963870384875814966) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 819754093060210740) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1144037459110953056) (lf 1663051) (lf 1663051)) (node (lf 69826975096895) (lf 7305793441184017317910) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5435957257) (lf 116557561659476) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 7527136373262611120182) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 828750301493461000) (lf 14027432081) (lf 14027432081)) (node (lf 3309863) (lf 909828290536620064) (lf 3309863) (lf 3309863))) (node (node (lf 118208171548823) (lf 810731502655930392) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 9371864829330008408128) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 6051252709085342334988) (lf 15101305037) (lf 15101305037)) (node (lf 3277151) (lf 891813893100847152) (lf 3277151) (lf 3277151))) (node (node (lf 12819095707) (lf 9371756731943835041836) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 954875277900152908) (lf 106115557171361) (lf 106115557171361)) (node (lf 1648378493358686254) (lf 7453205263087864905748) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 83571944226840))) (node (node (node (lf 9740205138888510980100) (lf 105562176553024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515697) (lf 864790091347263540) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 1103512760522489876) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248821441) (lf 7305631313796454940698) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 119855828107354) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 7822338321638029361206) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 936849886690279432) (lf 14430134419) (lf 14430134419)) (node (lf 3506485) (lf 828755800930730020) (lf 3506485) (lf 3506485))) (node (node (lf 1261025489527668744) (lf 9371810764144247308312) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953526425) (lf 981890278728876096) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 93467883945996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309935) (lf 936853188446388286) (lf 3309935) (lf 3309935))) (node (node (lf 87046201075363972919787536) (lf 864785693166534700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 1144026463994675276) (lf 14161584323) (lf 14161584323)) (node (lf 140753461969072) (lf 8781397857995132813332) (lf 140753461969072) (lf 140753461969072)) (lf 918828891312324652)))) (node (node (node (node (lf 1204357) (lf 918833285130780683) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 9371864818334892130348) (lf 3422904355) (lf 3422904355)) (node (lf 112163408068740) (lf 116556286427220) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 116557561364552) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703013) (lf 8043735278220454035508) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 16443621486) (lf 1695823) (lf 1695823)) (node (lf 3293453) (lf 909828290133966874) (lf 3293453) (lf 3293453))) (node (node (lf 5704425477) (lf 9329115236) (lf 5704425477) (lf 5704425477)) (node (lf 819754100241744018) (lf 981884782378696758) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641372183) (lf 5534689831825006821388) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211591) (lf 7453250308979743342630) (lf 3211591) (lf 3211591))) (node (node (lf 120407194820755) (lf 8043744270026546003992) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 1144026463994478664) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 5682272796012252938260) (lf 1859779) (lf 1859779)) (node (lf 3359103) (lf 7674737351848366751806) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 98964099989511) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 981879284820557868) (lf 11611185315) (lf 11611185315)) (node (lf 963883583311200390) (lf 1144031961552978006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 25233924214) (lf 87970996813846) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695879) (lf 112157031759883) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 9371927873127721943092) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 81372987424776) (lf 16040714439) (lf 16040714439)) (node (lf 3391773) (lf 90170691190816) (lf 3391773) (lf 3391773))) (node (node (lf 30238247673875) (lf 8264916047727113371672) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 1008911876090298432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224209946) (lf 82472767504396) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490133) (lf 130853024677926) (lf 3490133) (lf 3490133))) (node (node (lf 4228128799) (lf 1143997876692516888) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 119854821228616) (lf 1581121) (lf 1581121)) (node (lf 16040878283) (lf 7231817312605183361044) (lf 16040878283) (lf 16040878283)) (node (lf 819738704393715736) (lf 130855440597066) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1105927) (lf 100062269456395) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 8043600170231632674868) (lf 12416508069) (lf 12416508069)) (node (lf 12175202411205714526218) (lf 139646433280100) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1720444884563509310) (lf 108861718052886) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 9731940489) (lf 117657073123414) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8265006136212335362102) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 7453205256490795139080) (lf 5839167571) (lf 5839167571)) (node (lf 3244331) (lf 1071957877122252832) (lf 3244331) (lf 3244331))) (node (node (lf 118209782210711) (lf 7527091320773662916632) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 954868680830386240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 7231844329804901122060) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440993) (lf 101166881685552) (lf 3440993) (lf 3440993))) (node (node (lf 2214846489) (lf 7822239236948668891180) (lf 2214846489) (lf 2214846489)) (node (lf 9445602264933595545776) (lf 963882477154910284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1958063) (lf 6272631656766815633428) (lf 1958063) (lf 1958063)) (lf 83570936971275))) (node (node (node (lf 10268844169) (lf 963875882433953856) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 954862082686779444) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 16442982432) (lf 5436448781) (lf 5436448781)) (node (lf 3260675) (lf 6272631660065350516762) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 1144034161180262490) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 918834386387435574) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 7231979435594699227144) (lf 1744981) (lf 1744981)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567))) (node (node (lf 88520954929289) (lf 981868287690866712) (lf 88520954929289) (lf 88520954929289)) (node (lf 172627486720042) (lf 1008911876493148224) (lf 172627486720042) (lf 172627486720042)) (node (lf 193520556818464) (lf 96766418878476) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391859) (lf 13154844740) (lf 3391859) (lf 3391859))) (node (node (lf 106113677861009) (lf 918828887084433452) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235342531) (lf 8043744303011894837332) (lf 15235342531) (lf 15235342531)) (node (lf 811091) (lf 7453250299084138692628) (lf 811091) (lf 811091)) (lf 94567328940076)))) (node (node (node (node (lf 1335431) (lf 963869285364187188) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 954857685714108460) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 981902373222563926) (lf 1630279) (lf 1630279)) (node (lf 8121147447) (lf 8781559987581718446100) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828891648401546) (lf 119855827861576) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915728511147) (lf 954862085102796852) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 828739306377019400) (lf 7449747535) (lf 7449747535)) (node (lf 3260687) (lf 855768597904474138) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 9329115238) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856916) (lf 1008906380142968886) (lf 169328347856916) (lf 169328347856916)) (node (lf 135804116066455) (lf 6124985642184786214924) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424585) (lf 12349390886) (lf 3424585) (lf 3424585))) (node (node (lf 981871590588432522) (lf 9371909843336049639448) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 116554944118856) (lf 106115691372703) (lf 106115691372703)) (node (lf 55531981545509) (lf 828744804740546580) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506559) (lf 12751454270) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630814725) (lf 1144013269854748679) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 9371954890327439704108) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 9371954915616207143002) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105565) (lf 7453250300183650320406) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574581133446) (lf 1008922871206674439) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 9371954894725486215220) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 7453160220494521352200) (lf 53331750363153) (lf 53331750363153)) (node (lf 3277089) (lf 828755800662294560) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 9371720692151699734552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 1144019866924679232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960977617050) (lf 6272586616372495335436) (lf 120960977617050) (lf 120960977617050)) (node (lf 3490135) (lf 12349423658) (lf 3490135) (lf 3490135))) (node (node (lf 6375596059) (lf 7527082324569524437036) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 123153356161096) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15973564586) (lf 84672327663636) (lf 15973564586) (lf 15973564586)) (lf 918817896196046872))) (node (node (node (lf 581639) (lf 100064618807350) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 9371765743541136310324) (lf 1450151) (lf 1450151)) (node (lf 13758980291) (lf 1103490769752735756) (lf 13758980291) (lf 13758980291)) (node (lf 140754603131070) (lf 130851950936086) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10805715081) (lf 117656804851798) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9371810780636921724982) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 7453223270889304653832) (lf 6107586627) (lf 6107586627)) (node (lf 3211569) (lf 8781505950983259668512) (lf 3211569) (lf 3211569))) (node (node (lf 7896026205551489900678) (lf 864774696171208728) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 8043744292016778559552) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 87970325725196) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375461) (lf 7453376415266868084784) (lf 3375461) (lf 3375461))) (node (node (lf 2214797329) (lf 819749698234925100) (lf 2214797329) (lf 2214797329)) (node (lf 1597507) (lf 981896875664425036) (lf 1597507) (lf 1597507)) (node (lf 17114718383) (lf 7305649324896429572116) (lf 17114718383) (lf 17114718383)) (lf 810742494416699403))) (node (node (node (lf 221195) (lf 981890281211904064) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 98962757976116) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1103492970789290026) (lf 114912724082829) (lf 114912724082829)) (node (lf 3514795) (lf 7305658335394219212826) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 123154362843232) (lf 12013723795) (lf 12013723795)) (node (lf 1450129) (lf 8265096208204882935862) (lf 1450129) (lf 1450129)) (node (lf 186922681532436) (lf 855758702299824136) (lf 186922681532436) (lf 186922681532436)) (node (lf 3440955) (lf 12349374500) (lf 3440955) (lf 3440955))) (node (node (lf 101715631349909) (lf 1143997876692123672) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559221) (lf 105561170149440) (lf 12953559221) (lf 12953559221)) (node (lf 123709890896033) (lf 909828289194442764) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539315) (lf 13289062470) (lf 3539315) (lf 3539315))) (node (node (lf 864779649745617040) (lf 1008900880974020652) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 963886876543598676) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 7305703368091958116372) (lf 2023669) (lf 2023669)) (lf 94567329103916)))) (node (node (node (node (lf 1597579) (lf 981883684142137396) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 8043744281021662281772) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1008923970986836054) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798679) (lf 828747003898052630) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 6711476235) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 963869283015376948) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 76974940848136) (lf 6375989319) (lf 6375989319)) (node (lf 3211543) (lf 7674737332057157451802) (lf 3211543) (lf 3211543))) (node (node (lf 117110136283269) (lf 139647305891960) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447589) (lf 1144014369366769718) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 7010429357724455305228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244363) (lf 7305793449980110340134) (lf 3244363) (lf 3244363))) (node (node (lf 2214764557) (lf 9371927857734559154200) (lf 2214764557) (lf 2214764557)) (node (lf 140200551833775) (lf 1008923970718318664) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 7453160227091591118868) (lf 61029808365607) (lf 61029808365607)) (node (lf 117656804573195) (lf 111063828348996) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 13221568645) (lf 864791193073483830) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 94566053888044) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 1144034160576086106) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810621) (lf 12349259798) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 116554944118795) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 98964100399156) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 828747002958528520) (lf 14027448525) (lf 14027448525)) (node (lf 3162407) (lf 96767761055776) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 7822230218754297856024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 8265060184905422045248) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 7305604284502109274124) (lf 15101305051) (lf 15101305051)) (node (lf 3490139) (lf 111062083518506) (lf 3490139) (lf 3490139))) (node (node (lf 10805829787) (lf 8264952087519248678956) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 139646433263688) (lf 106115691389089) (lf 106115691389089)) (node (lf 630829) (lf 828750302298767380) (lf 630829) (lf 630829)) (lf 981868290710913048))) (node (node (node (lf 1630343) (lf 1144014369970962486) (lf 1630343) (lf 1630343)) (node (lf 1450149) (lf 7896071253637961613364) (lf 1450149) (lf 1450149)) (node (lf 14698504387) (lf 1103489670777962516) (lf 14698504387) (lf 14698504387)) (node (lf 17249067233) (lf 6493974574551758274586) (lf 17249067233) (lf 17249067233))) (node (node (lf 14027202705) (lf 1008926172627337306) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 1008906378532159542) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 96766150443016) (lf 14295916739) (lf 14295916739)) (node (lf 3375413) (lf 114359947362336) (lf 3375413) (lf 3375413))) (node (node (lf 13745439023113) (lf 8043645190834743672856) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 963875881427320896) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451407) (lf 91268860657676) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424615) (lf 114361021104176) (lf 3424615) (lf 3424615))) (node (node (lf 6509830161) (lf 7822284272944942678060) (lf 6509830161) (lf 6509830161)) (node (lf 5570617411) (lf 1008918473562914892) (lf 5570617411) (lf 5570617411)) (node (lf 16040730801) (lf 7231871355800711905300) (lf 16040730801) (lf 16040730801)) (lf 94562832187399))) (node (node (node (lf 1269899) (lf 105561169854471) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 7896125296833490157620) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 2007224) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211529) (lf 7010528444612839030810) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 123153356161035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 8265105215404137693238) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 7453376393276635529224) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 918817893578801176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 1144019866925072448) (lf 1564735) (lf 1564735)) (node (lf 140752589652128) (lf 7305766414088694906892) (lf 140752589652128) (lf 140752589652128)) (node (lf 3424633) (lf 13960151120) (lf 3424633) (lf 3424633))) (node (node (lf 8265006124671624741008) (lf 1144008871808401452) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042054213) (lf 981901273845153876) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635)) (lf 819754091852234763))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98965106786356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 918828888695078956) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 1008922872817385556) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108019663920054450) (lf 104463537258516) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000834017446539126980612) (lf 1144019867797536832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 918833288083767348) (lf 3020251173) (lf 3020251173)) (node (lf 990906280989769868) (lf 16443326538) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3178765) (lf 96767358402586) (lf 3178765) (lf 3178765))) (node (node (lf 5704458261) (lf 9328967780) (lf 5704458261) (lf 5704458261)) (node (lf 12148170899) (lf 8265123229802647207990) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 114358336749576) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522881) (lf 114360215797796) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 954846690732048408) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 112156897542216) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 114358605185036) (lf 6913040483) (lf 6913040483)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 98962757812235) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 9371909854331165917228) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768226848774) (lf 1144031961552814166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577650871) (lf 693636812295585814) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433739) (lf 139647037456456) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 981883681524891700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730831) (lf 7305577260705321746440) (lf 16040730831) (lf 16040730831)) (node (lf 3408153) (lf 828752502127362080) (lf 3408153) (lf 3408153))) (node (node (lf 954862087049461892) (lf 7527046284777389129752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 954868679756546112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375445) (lf 111061815083046) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 83570937593880) (lf 1302559) (lf 1302559)) (node (lf 1144019871287591070) (lf 1008926169741606984) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13208400242012121219142) (lf 6493947549655459119124) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 810731505138958360) (lf 13288325190) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 13221666949) (lf 981884783385329718) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 7527091336166825705524) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 123153356210272) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438225983) (lf 7674728322658879438870) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 1144030862645379156) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 7822284278442500816950) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 7010483398720960593928) (lf 15101206673) (lf 15101206673)) (node (lf 3326247) (lf 936849888300892192) (lf 3326247) (lf 3326247))) (node (node (lf 118209782161559) (lf 810731503863889944) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 7896161332227578953792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 6272613637970259607564) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 909828291610361904) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 7084369473998944649260) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 954875279242330188) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584176538181550126) (lf 7674566191972782178324) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 83572212662296))) (node (node (node (lf 9740205143286557491204) (lf 105562444988480) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450121) (lf 864790092555223092) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 7453205266386399789082) (lf 3162371) (lf 3162371))) (node (node (lf 3422740499) (lf 119854821228555) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 8043699250522946633782) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 12349145096) (lf 14698569923) (lf 14698569923)) (node (lf 3522869) (lf 7305676355290286866468) (lf 3522869) (lf 3522869))) (node (node (lf 88520954929301) (lf 918817891968155672) (lf 88520954929301) (lf 88520954929301)) (node (lf 864792845495992472) (lf 981890279936835648) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 828759097855049740) (lf 1843297) (lf 1843297)) (node (lf 3342703) (lf 12752191550) (lf 3342703) (lf 3342703))) (node (node (lf 106113677910169) (lf 864785693300752428) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 112158239932492) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 6494019607249497178132) (lf 974947) (lf 974947)) (lf 954857684640038919)))) (node (node (node (node (lf 1335429) (lf 954862086109429812) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 7896161321232462676012) (lf 11476967587) (lf 11476967587)) (node (lf 116561454579844) (lf 1144030862041186388) (lf 116561454579844) (lf 116561454579844)) (node (lf 8523817079) (lf 8781532965983954173972) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 117653516124167) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288702989) (lf 8265096207105371308084) (lf 3288702989) (lf 3288702989)) (node (lf 5436465227) (lf 5460866824533992112136) (lf 5436465227) (lf 5436465227)) (node (lf 3162383) (lf 936849887898239002) (lf 3162383) (lf 3162383))) (node (node (lf 5704687637) (lf 139647305891940) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 9371927874227233570870) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 5682263784414951669772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260743) (lf 7305703377987562766374) (lf 3260743) (lf 3260743))) (node (node (lf 86871821664394) (lf 8265105198911463276568) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 963886874261880904) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 5903633724897170210836) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 108864402407486) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 98965107179572) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 9371927868729675431980) (lf 12148056227) (lf 12148056227)) (node (lf 113263053914246) (lf 1008926170010091610) (lf 113263053914246) (lf 113263053914246)) (node (lf 25233924214) (lf 7305649325995941199894) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 112158239719435) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1008905279289163828) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 828744803935240200) (lf 1712209) (lf 1712209)) (node (lf 3440925) (lf 7010510433512864399392) (lf 3440925) (lf 3440925))) (node (node (lf 30238650343447) (lf 774702705502683160) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 105559827742784) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 5903651734897633214476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3539285) (lf 828759099868315690) (lf 3539285) (lf 3539285))) (node (node (lf 6375612447) (lf 6715425585324827770924) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1144034160575987784) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040681643) (lf 7305604288900155785236) (lf 16040681643) (lf 16040681643)) (node (lf 864774695634010119) (lf 13959413840) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 73735) (lf 100064887078966) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 8264961099116549947444) (lf 1368229) (lf 1368229)) (node (lf 12175256455500821782538) (lf 139646433427556) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1720444884026638398) (lf 111060741341206) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805715085) (lf 117654589980679) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 864791190724673590) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 7674566185375712411656) (lf 6107603027) (lf 6107603027)) (node (lf 3309867) (lf 7305766425083811184672) (lf 3309867) (lf 3309867))) (node (node (lf 6715326495144419672198) (lf 819738701776470040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 954868680964603968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 7305631306099873546252) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490145) (lf 104465416306736) (lf 3490145) (lf 3490145))) (node (node (lf 4362346527) (lf 8043600165833586163756) (lf 4362346527) (lf 4362346527)) (node (lf 9445602264933595480224) (lf 963882477289128012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415)) (lf 83572212826136))) (node (node (node (lf 684626317392527492) (lf 963875882702389312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154485291) (lf 963869282075738164) (lf 3154485291) (lf 3154485291)) (node (lf 5167947789) (lf 16443015204) (lf 5167947789) (lf 5167947789)) (node (lf 3293443) (lf 828752501724708890) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 123152013983751) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 918834387595395126) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 7305766411889671651336) (lf 186922681647172) (lf 186922681647172)) (node (lf 3522871) (lf 7305703376888051138596) (lf 3522871) (lf 3522871))) (node (node (lf 101715631349911) (lf 1008889885857742872) (lf 101715631349911) (lf 101715631349911)) (node (lf 172627486720026) (lf 1008911877701107776) (lf 172627486720026) (lf 172627486720026)) (node (lf 1585320401457250336) (lf 855785093665898508) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424627) (lf 107764488323140) (lf 3424627) (lf 3424627))) (node (node (lf 123705863905425) (lf 954857684640268332) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 811059) (lf 93468420816916) (lf 811059) (lf 811059)) (lf 94564845453323)))) (node (node (node (node (lf 1597575) (lf 963869282075574283) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 954857685848326188) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 981902373356781654) (lf 47833655337027) (lf 47833655337027)) (node (lf 8523800679) (lf 114359142055956) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891447050372) (lf 123154362794056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059301) (lf 9371900851529957670964) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 7231754255613330292744) (lf 5302214727) (lf 5302214727)) (node (lf 3293455) (lf 7305793443383040573466) (lf 3293455) (lf 3293455))) (node (node (lf 99516071190661) (lf 139646433280011) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 9371954895824997842998) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135254360342726) (lf 6272559594774731063308) (lf 135254360342726) (lf 135254360342726)) (node (lf 3457353) (lf 101166210596902) (lf 3457353) (lf 3457353))) (node (node (lf 2214813717) (lf 8265123213309972791320) (lf 2214813717) (lf 2214813717)) (node (lf 140200686117047) (lf 116556286296136) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 7010438369321756573716) (lf 6778560549) (lf 6778560549)) (node (lf 3539327) (lf 130854635290686) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9463472261) (lf 1144013270459334708) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 94564845912108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 119854821310554) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105533) (lf 93468555034646) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 1008922873824018516) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 98962892423220) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 7674521149379438624776) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195173) (lf 7453250305681208459296) (lf 3195173) (lf 3195173))) (node (node (lf 84023517438318590189256710) (lf 7084360455804573614104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 7822338327135587500096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120960977551514) (lf 828747003226963980) (lf 120960977551514) (lf 120960977551514)) (node (lf 3359067) (lf 104465013653546) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 7822230229749414133804) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1144037459110920264) (lf 175926222913568) (lf 175926222913568)) (node (lf 15168258218) (lf 6051252713483388846100) (lf 15168258218) (lf 15168258218)) (lf 954846692946640920))) (node (node (node (lf 1122439) (lf 100063611633675) (lf 1122439) (lf 1122439)) (node (lf 1515687) (lf 864790089333997620) (lf 1515687) (lf 1515687)) (node (lf 14698520779) (lf 16442818572) (lf 14698520779) (lf 14698520779)) (node (lf 140754603065534) (lf 6051252716781923729434) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14026940553) (lf 117655797940235) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 918834384642572342) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 90169080578056) (lf 6107586579) (lf 6107586579)) (node (lf 3244337) (lf 107762877497376) (lf 3244337) (lf 3244337))) (node (node (lf 7896026205551422750854) (lf 7527136356769936703512) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 8265105220901695832128) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701903) (lf 7453223273088327909388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391845) (lf 108863462883376) (lf 3391845) (lf 3391845))) (node (node (lf 4362346521) (lf 9371765739143089799212) (lf 4362346521) (lf 4362346521)) (node (lf 4765294659) (lf 981896877006602316) (lf 4765294659) (lf 4765294659)) (node (lf 2105583) (lf 7453223277486374420500) (lf 2105583) (lf 2105583)) (lf 810742500255236140))) (node (node (node (lf 352267) (lf 105562176782400) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 98964100153396) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1103486374122078256) (lf 112713566560397) (lf 112713566560397)) (node (lf 3547567) (lf 91269800181786) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 123152148201483) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 954863183272247350) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 7453367386077380771848) (lf 117112149942421) (lf 117112149942421)) (node (lf 3506491) (lf 101166076379172) (lf 3506491) (lf 3506491))) (node (node (lf 101715094446217) (lf 7822338305145354944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 1144019866924908608) (lf 12953559213) (lf 12953559213)) (node (lf 141302345375905) (lf 936849886958714892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3252619) (lf 108863999950918) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821472912) (lf 94564711465004) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530236715075) (lf 9371909876321398472788) (lf 55530236715075) (lf 55530236715075)) (node (lf 2007267) (lf 7453277320681902964756) (lf 2007267) (lf 2007267)) (lf 1144008871808172039)))) (node (node (node (node (lf 1335443) (lf 1008905279020367879) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8265105209906579554348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 1008923971121053782) (lf 56630687883331) (lf 56630687883331)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 9328951368) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 963869283149594676) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 5682263782215928414216) (lf 7449731143) (lf 7449731143)) (node (lf 3227927) (lf 108861986488346) (lf 3227927) (lf 3227927))) (node (node (lf 810731505810817156) (lf 6641602569237720039448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 100063612026934) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254360244374) (lf 7231790286609372577804) (lf 135254360244374) (lf 135254360244374)) (node (lf 3293515) (lf 107763280150566) (lf 3293515) (lf 3293515))) (node (node (lf 156132798840852) (lf 1008889886126374936) (lf 156132798840852) (lf 156132798840852)) (node (lf 140200551833759) (lf 117654455763016) (lf 140200551833759) (lf 140200551833759)) (node (lf 56631493189671) (lf 82473304375316) (lf 56631493189671) (lf 56631493189671)) (node (lf 123154362793995) (lf 114362363281476) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 10000375941) (lf 864791193341919286) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1144008871808647212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142154308) (lf 1144034160576233562) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140753864720572) (lf 101165136855062) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5435957261) (lf 116557293076564) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1144013269855158324) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 7453178234893030866952) (lf 15101206735) (lf 15101206735)) (node (lf 3211559) (lf 855785095008075808) (lf 3211559) (lf 3211559))) (node (node (lf 100615582834835) (lf 8043591147639215128600) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 918839883811356736) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853205) (lf 7453178237092054122508) (lf 14832853205) (lf 14832853205)) (node (lf 3539291) (lf 909820589526040618) (lf 3539291) (lf 3539291))) (node (node (lf 10805829783) (lf 810742497637990444) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 8053899336) (lf 141300197744825) (lf 141300197744825)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999)) (lf 981868290979348504))) (node (node (node (lf 1122313) (lf 1144014369366392843) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 8043645206227906461748) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 1103492969312894996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249067201) (lf 828750302701420570) (lf 17249067201) (lf 17249067201))) (node (node (lf 7674638256168252833928) (lf 119856096378970) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 100062269603894) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 882806691161735176) (lf 14295916691) (lf 14295916691)) (node (lf 3391797) (lf 10738188320) (lf 3391797) (lf 3391797))) (node (node (lf 18143619768329) (lf 864774698050256920) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 9371909865326282195008) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 6494019602851450667020) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457383) (lf 11811930160) (lf 3457383) (lf 3457383))) (node (node (lf 6510092321) (lf 7896071249239915102252) (lf 6510092321) (lf 6510092321)) (node (lf 6644359235) (lf 1008918474770874444) (lf 6644359235) (lf 6644359235)) (node (lf 2105553) (lf 7305658332095684329492) (lf 2105553) (lf 2105553)) (lf 94567060275244))) (node (node (node (lf 1400971) (lf 105562176946240) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 8043699249423435006004) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1103496270666399806) (lf 121510062301325) (lf 121510062301325)) (node (lf 3227913) (lf 7453250302382673575962) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 123154631426144) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 963870382527004726) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 108860778528776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375425) (lf 108862657576996) (lf 3375425) (lf 3375425))) (node (node (lf 828750302635278484) (lf 918817894920978456) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592311) (lf 954875276826345544) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214430625952) (lf 104463000387596) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3449251) (lf 114361558089808) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453030032) (lf 7822338316140471222316) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530236715013) (lf 981901275053113428) (lf 55530236715013) (lf 55530236715013)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603)) (lf 819754097556504628))))))
set_option maxRecDepth 524288 in
private def p33495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d431e83cc87970f4431b83caa25f155450e47218dfa1c8287cc23f0d8b001c87c86c4a25b03840ad8134a25706fc05a5129827e03f2893c03d1f9941d614580bd20e901be02b806e8483014c12040998196124c04c46958d2a0262859d0b3010d12de04c84b70d1d449617080b4a24705bc0fa512183ea15f2334c04f0cd141de15a90768e371e2438d42ef85de02d284cc099213204da88fc3310005447612a85e4a237009c04351198cfe1b3288ac48f009e0f6c88a5117809e445621d8424a0ff41fc04c46998d320262889c68f013141ee83d8240a22305d4090476d8f161db42f95089a1121b12851c04f2145443e33f86d6a14700ac031508782be03041578002800b0ebc16d4003809e428c3a386c5047e00140019086a147013c34186a321450e463238390a117001c04c908b0cd51b3e3a386cea21b071c1a4470b8eee1c2a885c0eb06791c4e37e8712a16742cc04c46918d220262884c18b1331441e33f868aa20b13442a5852aa207152c622510185860e9a87fc385076143f63c886f38f161bca844c7470d190a6e03d80d10536422287dc77d0e0543e63a3866ea1ef133c83846758cea1cb287ad0070ad943ce3c887398f161ce281cc69f0d991bc681c86f08efb1dfc3be46978d2e0262394c78b0e5143c617e8314a1df0dbc876c3b1208b411437850eb84960d22874d0590625439e26085e4a1cb18642aa864ca1c70bf418946bd838a0eaa334d0770cd21af2870c2f3079d437e17983cc832301f40e28190a1bb0c041c5836ea1b7033c84b478d8f1e1e3482e50d985fa435e1b786798cf21bc286ac4a7016942be06690aea05b027c052902c867b01640e3833d029d434e0bc83bd01aa07d2867c2fd219d1b2e139809921161b2a364c7870d911b063bb86c08cff1ddc33f50c380a6430a868c0510132426409e46698cd21b4c16d50cf862608641b750cd8f1e1bc2865c3590755432605883aaa18f0c4c862d0590c59427e365909f05b13fc601c8ff0a18700a403150c185fa416e82d862ca17f031c85346898f121a2285ec2b3214d42ae03b8053040e42ac13990bb8d7e42e63c486caa16f014c85550b580f6034c04750b38d1e1e1c34350b1817a0a2c16c50af80f600dc04746938d260262388c6c50e8e1c42856c67105b142ae1038240a1530ef40fa50a781321a3c33490a58da60b62851c063000204d2850c689213f1e2436a509d8102128c05a509ba132026236dc6db01311a7e3bb869ea1331a7c3bb86928db71a547f781348ce319c436d509780f640b234dc7870d354256028802b0182057c849c06320e70264839867aa1230eb416d5083a1061af2847c1b1026942363c386bca1171e24348507fa0fe1a5a844c041011d1b0e075814e8d431a843b186c2a10f04d403190858d36420e3c3867aa1030bcc1e9507f847e41f633886c4a0f71b1404c86710d2d41e603e8190a0ef081c11f507585ae026436990738f0e1a3a816c03f011d3f0e04f80a107551bbe2578482832b01f40ca43a58c1e3f0a1d1c3a5015e0e8a33bc6770ddd086681686f0842f085c10c8606a0e313c4396862f0ceb19d43c1506fa07a41b633c878ca0d707642b6506986de17c42955067828e0d32832c6110c55418e0c5819ea0c31cb417e86750dca0c5282fc0ff02f94176307864ca037406c378505b862a41663bd86df8f161b7a82bc77b0c5d413e305904e8ce71df4339870307611cc639886798cf21de431744b78cd21c8c25b505581b607ea829c4cd09e1414630e841d0a1d413e1818326a09b03fc18a504b8be20c52824c60f0c5d411e1088024a08b19e437f50438e5613c2820c74f0cea1c141d9503f899e14aa81ec61b0c9940ee0f083b2a07319e437f83b2a06f0ecc19b90358dfe1ba63c786e8a0671ca43c5874aa063077c1d9502f89a214aa370c6e1076619cc381502d8f1e1b72815c2fb062940a62a0863ea04f10747d4502582620cda3b7c76f0be5408e26285e4a0431abc395c77f0e551cde39b878f0d551aa633a86a8a03f1c9c80ec78f0e6d406e3c78778a033131c2c150178ce61bb419b50158f1e1cc2809c6af20231dfc37042e385ee0b8c05a500f859209ea806c54108ae120a805c62b201315ac803c77d0efe1d32802c4cd09dd400e0068021081536066c0828b1ea54006107829704f53ff631a863d0a863ff27ffc6350c7a15147fec1f903ee07041e64fd587d23f527fdc0eb023d3fe616c86bd0f0e1b4a37dc7870df53fde32f8ff586ee18fa7f9c0a3016207da217c05d085d3fc602b80d502e601ba7f7c7630d41084610882130c0d146628c84a980ba12a4217442d80ba12a42164fed81aa06fc0b681f49fd703c42754fe98a8a121a7f3c5fb0c02146a7f2cc490c4630827f1c54f0add3f8606a81bf02da07da7efc1671fbb03ac0904fdb8a8a122a7ecc09d03ff02a40fd41f983fe027c0fc4fd7815e07ea7eac0810952117a28fc51f0bfa14622bbc5770aea18fa7e9cfd10a313f2e04083e31f953f462528fcf80ba0f842174fcd80ae035c0374fcb88e2128c22f4fc9894a10b27e3c21504f51d5e3c587569f8b151431f45318aba14c424d86489f8718b432587791f831e3c3c64fbf8c2618ba7dec6150c5d3eee26e84df00493ee6180837f06d93ede10a82c704913ed62a5852989a214a27d9c41d087d) (ReplayFast.packedGroup 6 0x454c3a84c6b818639fc03a82af00a6454c3668e350362057484a46cd877a033c0e091228d93034c23f80908133026406986cc877f0a0c8484321877e18fa04cc6cd019e3c9c134834f18d6026465f83211b62442c711815f19fa09847384321840e0ab40b090c30cf61b248aa40998d9a033c6358f27069e341404c815919fa098478140999aea442c04c815f1c9d02666ba8cfd2122399c13e803f0352014c1568077012e118404c83211e09399e848827d19fa3c04190c3212291375e011840c9aeb45641308dd698d7108473346cd98d63c9c10382690d9a031c6ba8cbf22b636c401f8eda9aeb31ac36681591e4e34148ae803f0082375a366c1591e4e09a42108cbf1cce33f40ba8e710d9a010465a4c6b9e4e09a41a790a91aea31ac65f915b1b62442c711815f0ed233f41978ec51ce1456e10382ad02c2430c67e867b1ce21b24020915a9aeb42a4793834f1a0a35d4006803f00820cf46eb816102be36728aec20722b945660b08e129baf33f40cb8dd69aeb32d46ba50a9869e108473381c12151454e2498f3ea123031c8a94d0588423c9c1a791590142027c06680d31a02031c0d4820700a60ab403b8d050d2e41f4338823f065e42441d051599e4e10848ac8207007e45760638edaa2b732d41395159832e384a682c4931a0945561418272a28705d40fa5141865e0e8288cc281004e44626bac0c322a51b3610382ad04e61b3433f8d7488433c9c21090d381860a0c8a94edb855a023c13e909e9d8b0c840209149012204a414f8547228618fa755c4ad1f9d35d68618e1299fb030c156827f228132a633786dc88433c9c2108ca899c70a0405e9150995332a405e8c9904d235d2654c2071d563b1464c4421884205646548789199932a6210834f1952338c06781c102b242a266ac3a30742188c16886509953033c0ac8cd488430d3c21080bd1952354467e8c98884b0f5c2124cfd817a434c6ba4ca9884232a476d4cd5806e01ba65ac27d011d32a66818ca902f23dea654c037016e01ba210cf27040e33542108ec51aa11d8e075814e8843081c02982ad00ee3aac64c82810ec609cc36686cf0d3e1b0411f832f19521b0c65a81b101ca04dc34b85050842123467e843507aa0f84003803119ed3aae755825f040e35d4762c28122a13aae1038d579aae454266acf2719aa33348aa8eab04be3b128aac207055a09fc84f4cd59e4e455466a5157853e023a66ac0cf22a609f413f8cd50082023a8aad15722a903d600f80f5064e08da8abc27d215d45567939153840e4546156909ea29f1cd43b8514d875a0e828a5c67f00c5024e069847d0125452601f9147823e007c11b5145a15a1a0a8a1c3bf06cd4506102802b223309cc88c8062a27f036c0fb51398a8a07ea1f2c3e707ca181a896c1b50ea1446e0319085211d41d60ba9074a22f1974889c6230ca14366156827f040a427e84f8272a1671d3c2b550ab81b6132284ad07321851e3e3c78150a10f133c1fc84ee869f0d3c79e507b86b207f283ac03f22711e3e3138348869f3e441b58ea0868f0d1c2ff834e8f1709f423080928e231c442124789806e0334037409981960262347c0110d1d1e1e03990748eff01cc859477780a641ea3bac61521b119a615786688ee706ac84a44a987d212a2002c2b100091dbe0d5912c8ed306ac84347678922445a3b2c07322351d8e15a90aa80cb013c0324063809e018a033c04f00cd08fe029823e810f01cc043427380ee09ca212c0550849113603c844c88470154211442980aa10a2213c055084d090e0298242827b014409e413780a204da09cc051027104ee028813a826b014409a444b80f2112a227c079089d1d863bf876e8ebb1dfc3ae47338efe1cca38ac77f0e291bb63bf86ec8d5b1e2c35646b98eee1ae23a8c7872225199e3c386668e331e1c3b047098f0e1c62383c7090e0d1be638486f88dcf1c2437346b38e121aca3a7c7510e9d1cf63a8873c8e6b1d4439a472d8ea21cb2358c7510d611d7e3b4875e8e2f1da438b47598ed21d62337c78f0cdd1d6e3c7875a8dfb1bf43b347498dfa1d22392c6fd0e491d1e3a387648d771d1c35d47458ec61d1235ac7630d6919ae3c4866a8d6f1e2435b45f38eea17ca3b8c7730be51dae3b885f28cdf1dac2f940078cde001a336c66d000d19ae33580068ccf199c003507780a641da847c0e500a2423a869c1c121a5403e03f900ea00301fc8004fc980ba3f2222fc08108bd025e03d8096812701ec04943298c160ca2195c60b0655092602d824884f701fc13d4fc780fe3f1a27ec60909f9053e02c814e82ab01640aa415780b2055a048c07b0121023e03d808e812b01ec04a415380b2054a0a8c05902a1140e304850289ff182427f44fb8c1213ea280c6090a010c9e3058326865b182c19643258c160c920c7c07d031d064e03e819288630174218443380ba10ca885c16b221510b61f4842c9f6f016c7db50d585a2435289ec059037e05bc0a74ca99952066c64c46c3837e01640b386c2a277163401250c38186430a89cc0cf00f6023c0fa913906ee0a8289cc0cf00f6024404781f703ea0a7c3328fc4a26f0f2431f4d57850209fc6ab4723817a014c101828b1ff208fa347c023046d026604c84930ad21a3c3c38723097110d602e8434a26b0dac79e51338b9244c632d865687a3)) (q (ReplayFast.packedGroup 6 0xcda906d1f70316481603d807d240a36d2905c3012413185419b862f0cef19dc3c252078316405e1b790170de9462e305918aa40b39ac0ce8d42a3ef029400c814f02d61b0c8fb52038b76213a8f6c6c3003202940a7816b109247b443a52018a9e14aa8ffc08100fa138429c51fd8c2a0c041bf90369a8306740cb8d40a3f71d843c9491386ee244a8fcc63d07a547de03d807d1d2235e40cc8ec8a3eb17242f251f380f601f48f44dab9b56067469c51f1832e066468e4d55833635528f7c4e10a7547b603d91ed06fe35be6b781991d7d47b603e837f1d1147ae3118654a3d33814748819b1af1479e8428134a3cb051c8f1c4d90a35478636f82910631086e10d821d0c0d477e2a591dd8e721d2c2b651db80ee0ab434b51d980a6080c33351d781ca42628eac54110f5474e03c84990ea1474608b832ca39f185c32551cd838202d28e5cf6d087a3df28e4c4ad0865471e1608293238b083c13d51c3838246ca8e0c1c105860f041d0403b807601ba8dfcc4b237b16ec51e478d8f1a1de28ddc65d0af146de02c91b6a373456c7de50f3a1e614aa8dbc05d0a3d0cee256865086670ccc2f5833a9bcb0abc1598de4a36b1bf436851b385860e828a5d14b0d1546c67888f2d0186126c84c51af80fe0b2405a51ad8186018a8d5c0e101ca343a8d4c701076542660289098a3070124012517b8cba19421ebc3d907ae3d5284dc1ab213604ea8b8c1c505920e828b7d0110e0541be1c5906ea2773f043244917899a245a88cc56d18bf1d3c3ca4917a1ca13c4395879292270b941e9490584620c9247bc11b06c20c9a471c5430c7d23062a184fa915b183c87b487b89c214d2094c0ed031d048e094800d02451fbe356874a88271fbc48944098812004420948538a9e15b2415c53f09b613f23f7c853122e1fbc3bd90488fdf1ce44828853122e01d403c85b9115a1fbc89d854122de23da3f7c6f3120a16ec3f791190e7245c403c918311c645ec8d488c110f618fc3058c5f021e20aa43dc6ad10f546a648286f30b761fbc88c86ad0c1218fc43dc6610cc623dc869887aa307214c48b807500f2425429688c1230623da8d3c4db0a0146961c28370a34717642d851a186c20cb28cfc147233b189c290519b8c4e0d2a8ccc2f30795465e26c84fea32b15542b651938cca15e28c8c2fb07120cda8c7c543231b136427e518b86ea18fa8c4c3030651461e1ba8326a30b1bd480890f0a30718248bf51818c4e051c1a5517f8cc218fa8bdc5b922f545f639586f4a2f7115c45651798a8245de22b8532a2eb1d2c2b551738c4e051c28d517190a6245c307862f0ef61ab407f807500e6068a8b7c8e30a5b153c2965043899e410c39d50818cc642028b6c2c9074d45ae331863ea2d31d2c3a687290efa13c42f4862e90a7196c42951678bd618ba8b2c4db0a65446603a807706f24462177c2df05dd458e0e5857ca2c3174405a515f8c264576317915ba1f60eca8acc4c10af1455608781a2a2a7072c0d051499fa213ea89dc07500f214f42a188e3212a2302429c853225717243285123a19a1aaa88cc82b22170bf41b950d585ca0f32869c07500e642b60ef81a090a7244c312860d10a542a6882909fa12e1cea429c85300ea01dc180867906e5425e3be862ea12b133c29746bd85921af2848c07909361d42841c07b019e02d283fc63d09053a562a085388ed71d7c3b54e278086024270fce1f036241fa70fce271c3e06e474a4e27836e06cc0dd8e26a0ff06d40d98e428e1b1a243864d6b818a02e40618d6a806302f423380310efd41d67ab8d5188723d4a666d075199a02e46a85075818202ec64c4037806e02427d6c01303293d1e0e180f3031d16062c086350af53d060db833102693cfe06182b5040e446279ec4e10a7a14ca79dc0ed1e7306f40c74f33817e00c423580869e1b063c83c80fb0a653c1685686a29e0301d402982bb036641fa04ccf0101313c0e2c7913a9e0309947bd4ee9815e07d276dc6250ca13b161f683eb0c0d3ade01c806e9d1b151424147118e220902114c2290d761a8a73fc4a5085d39c632e8d629ccf080c8519083047d38d618183249c47034484b4ded80b2071c05a4db18c46197432a4d7582d6047a6b1c5d30ca1355e2e485b49a0b01648954cfd8172009c0314ce38166132266dc65f0ca532fe2a3863e98d7048409480ef0649108e1eb8422877f172c05a409981320efc7a3448d838e016486a43bf81320efc799442187ca103a1dfc099077e3a3220fcfad09423eaa1dfcf27077e108204ccf5b01323c9c20f848d018e39fc10382af1a7e0a0484f448d891a434c6354c7585fa0db2246c48d18d706646b1448d891a340a366c54709f9123610380c704be355a20fcf270132107c73f8d3f040e338a20fc4211e79026604c8f5a84871a8412143d5894a13221a7c5df0c7d0266134834f01323c3463a8e7f19b60abc03a80c30d9a37b48858e35036203946358eb707aa098477443d582be014c10190a300561dcc33d867d0cd6123434d908d07aa04dc1208505083e10d479c4c6b838241d2366ce7f0d9a065c75b46cd98d63cec0698e7f018601d4157805300f607043668e3503620574861867b0ea232fc7a084a11e7d32fe24682d1016a017479c849d1e7d31ae0618e7f00ea0abc0298c6b1d6e06a40b090c30cf6) (ReplayFast.packedGroup 6 0x13d290bc05d00ae342421d8fa6a42b017402c843b1c9a057c76c4d0b80ba015c68585a319fd484e02d805900ae3364719815f1d65484602e8059241f136428e520d80ae3422714cd951c52328c02c8057195f056c6574e2980b2365402b8cc49b2b38a40af81611b2938a66de815d1c51482e056809d20521322903c0a9013a07da859d0b30f2936e63838796901f203c6dc520580b60164181834ca29f18748a79050a407016c02c8397068d47f61578776a06f06c40d99036a3df40d41d951ab8c02181410f5149840644de15e82408e3b004400b801d00463eec27f470b8e161c72812c4ad085d3cf632d8d629cfb11dc1f1845e9cf318943294e73856602f4349471f889a17143a3871e827b06c4072813c9cdb01440dc86969cbb033c04743f187e2181a0b3c16702a1396e0f08e1ba2b618c26f8c65d0af213648a485169b5336a437b4de9830e0dba6f3cde7020a043c4c24de79286041c5484dd980b2015c0f8817c9b731edc08787a4901f041c082880e9b531cf429547378a561cdc0d04da589b2363631386069abf19947fa4d4b8c4e146a6a3c5e90bd647f269fc625072e483a69cc4db0a6a3cec4154d2f838246ba694c4570911347631385169a370e241d94d17889201ec03f82e504620a8a689c2310659343e80a85108893112462cc7f50b762432487c3750649221e1458d6090b31bd41b748498a8a351a409c1f107a51ed6040807b003a002c3da47ff8ee21cb427747e98b7a3632224c449010201fc90186150c5e1de47e085bb23e216d44878d390fb316fc32544498fb21ffc3f483010c2a11223f5cdbd1b52066468d47e58a7a47fa224c08100fe18bc3bd84490fca1fac3b685850b6d1fae040807d0996133c74a87ea8fff01c446287eb00fa062c74847d78ef61b7c87847a388921f92038c85900e221d43ec835f0fae0d943d187ed860204143e3c3150dce1e147de47b5881e12223d3c10f20b511262dc87ec888f0ddc89e427185f6041418a425b86ca0d7c08f407186be0d9437580a501360064005811f00e20f1c1de83c503ee096c1388d0f0f7218242a1913684e30064005811f00f6062c1b584471a3a0a046f8425b814a026c0fb83c5077a0f1c00c800b023e01fc03e825b0ffe1eb40828c591b4a062c424853d226d096e00c800b023e01ec03f807d04b6062c6af84471a2e0a2c13844478f7223143df8105103909c64098de91b9a0cc41268dd884b734d470d8e791cfa0cc41458e73049a39b2038c01906ca002c1af811f04fa1bac03d801b00fa221c0388d0f04b634a4697815b0f4e08dc3e382251a6101c61b2835f00e2062c8ff881d03160064005811f04fa01ec00d87bf020a08dc46f822504df36dc0cc8d1280e30064005811f110e09c413786eb014e029403d807106d6352c8f883aa80e30064005811f110e020403d807100fa343c3dc85430a8e096c69f8d291a5e46ac02881ab02b61f0c3da87a703ba042c22388c50f7d111e22384492115096e1408285033a397412d8e569a1f01ec03e8d0f05020a146d3825b1b45365e1c583a49a73213c1c5890e9a6734a469983311a71357e03d807f1abe066c6f34d938ef6363e36f90e29a8f020403d84c1090d221e03f88871a8e06640cd8db89a8f221c03d807f1a2e065c6a34d8d8b7622aa46cc4cf09e12316040807d0a7e3cf2409c8c511b20ef46cb47b990261e9c08787b89027041c082881291b3363468681991b1d23166c9836b1b192186310902490b3216472d818b11d2481429f88c510c20c04040807d021e0c54372872d20a647bc46c52059cb6062c47491ff810201f429b51fd89e247de18a91ed8dce1cba89ec07b00fe0a9279ec4db0a713a2603d807f054d396e72d8e8900f60064005807f00fa0d941af87cf023e20cc0828d0f1b460a146d24e8980f60064005807f00fa0d9412d835f0f9e047c41981051a1e369c1408da49cb71fd403d807f1cb61fd41bb807b00fe096c152486186be20ca375c6eb10b2218430f891490c3218437580a50032055c42c830123da44f44744e5b85ca0a8a6b7c18b1d1124761bc8f3c90c31bac430885906fe220a430c6eb123a197c430491d814a00640ab86eb06fa21641c591eb123921d61bb8d6e90c321641c5891c8dd7029400c88750dd60df40a7886105e618f431a83d102de0f3a443c07b00fe01f469a8e5b033a3692430c6eb23e220fe4438861070a20fa443c37f0716221a8f9c63d1adf01ec03f8d6ea02f0c0430a9016a3db020403e91ee8dd721d437591ed0256482a8f8c08100fe355a8f6c63d00f601fc90187d91adf0b9415246eb90ea1bac6b7883e9e7b08c41534d6f8c7a01ec03f92030fb20a9415382d304420ec438086df21c608c43ff46eb814a029c1d08019029e055c04d808100f647c43758f3d03f647b40b58d6f00fa3a228f6c07b00fa36ae6a58daa8dd747b437551f18c2a0c0489ec12b240d21d6052801902ae47fc09591f7227a2124180887506fa482243ac87523e247cc90251f180f601fc1b58d65033637ba43ac07b10ea36fe703819b1afd352e8f88dbf0336352a43ac07d1d251bae4248615060204ac05380a500f60e8443a837f23fa0cdc8f8836f0de61baa730c1f10af936ae6d58e60a27b00648fb807b00fa483489e91e8a3e7006489e91f2a41f197c32a46778cee))) (q (q (ReplayFast.packedGroup 6 0x37e4000815902be37bc0fa8dc898e310e445b8d1e98cf22dc02d8d1f1bc5000e0968da11a1637dc33f805d00b6000c6ef8c711a3d000e0968da11a1637dc33f805d00b2000c6338d1f1b35000e0968da11a1637dc33f805d000637d463c8d1f9be60d3a001c12d1b42342c6fb867f00ba000c0af8e11190a3b646f9857680070abc68580c3025a06e46d08df70cfe000c88f832f00ba38446428f8f1be618fc417c0ab0152199432e83a88cff02ac054805d00b6016433f8e111eae32147268f2301860abc1a781b91b4e3b640af8769223e0cbc6f58f8e8cff1764056809d0992004c0048439116e0d3c33f8da7063e20bc7048dfb1a3d382624e91b700b601647198f2d1d66143413082b30f3a1dcc7714d1f818610e423091b700b201340008e2d1c9206bc130847d1c6234b40158d1e8003127402681b90a1a1e74000482f88723af4130882e8003030c1578751213219ec00080629bf7056408f4df7825a17648db805d00b601647ba8e3d1e2a3e1428685a311a1342e09691b700ba016402b8cff1972143402b805b19b2176468588d09be718dc6d3857c9bdf199431f83c50af9379602e8de51a2b34547084de580ae32b26d0c2650bc6364602e8d911eea349e21d8f7c993746dc02c805719a2341c65c85690a1a232a096ce19025a4834693843b0872368464d85e304ca3df26f0c2651ed936866d08fa099374834693843b1c3204b43308de119363df46d3858299373864096920d1a4e378421c80ab0152016c02c8de519363b5c7b68e491e3e3544060815f03561da4157911f065e3e2c6f5c3b9074137966d38f829937326c9184de1887245fc45bc8b71905377631391e49ab7030c02e805b1dc2356c015828b22961d926edc26d1f71372e013911a9b8b3e0c1328f5e9b7706dc88f478d8f1a41226d3c1750026002418f811e9b43005c00484f91b3b15142054d9180ae339a6a7c09d0012024268fc2af04060a2c3bf808708361a2c36082409a0300bc3bf4c9b898204b247ac61511e3431481548b7802e0024304840e88cf34042338c9a8b4b3b1c21d8ec2825b349c09688b711e210ec68888f5015a027402d841d0b4a232c7949211099211c42ec8c938bf616c2478c8b71a4e04b402d805719b223d42d2c8fb083a16942d188cb0c56324c3bc913b120122de0968057116e347c65088f119f5347e09688fb1a4e10e445b8d1f0c61344621c843b00b63c7c68885a091e30ff44784d2780ba3e9a691c05d00b63c8a68fc77b0e5213d268cc47d0121345621d8e169a23168c47a420b841608243374ca98c5619bc3bc412d8ace04b2488d18b023d1a4630085fb0a39166e0098009024104b62cd920c81d3077c43f40e7855e0134348869723fa19ac83e85a50b3e039c074823f0cde04b43bc862b0f95166e90b8e650b3520be02d80591e223d4c7b08e3b1de211c424f82bd1eb601e43b947a18576447a36ac2651eb9166e68884390daa48e490b80170012244420e859b11aa16842078c932422246430690b30c9116867cf85d91f45166e24f85bf0f4210e4056809d00b610742d1859b0b4231cc7948f1f0992177c2f1847b08e218fc7888f27063e0acc4178ca90f96481c9094ca980b63c4406180591c6601340ac81751d6606ac84d91b105f603a465483149a2348e436a92170152027402e8fa50bb2178c7d48f571cca344491a8ed89a23017402d8f2301860af402c8e4d015602a40af81ab0ed21f2c88f832f06ca0e847c74d0d86c6049a666c175240d1c5636f83188dab48e490b86d50e2931762a3918c8e2b317473289090ad61d3438a8597087d317602e8d4e8dab485c21c86d50cfe385a36ac017001218242078c5c8cff02b404e84c90bb219fc02d8ddd1c1e168c15e849f08c21b5491b8e088dab016c6ee85e31be6030c70782bd08c202ac00a847308ea0d3c68f80730daa09ec6f58281216e42243b2467f88c2178c238847d08f60d3c6668e130156005403c84970daa09ec33f920702b237e46928f3f1bdd1b56054809d002609f41bb818f03f61b546dd8d190332369a36ac059009a030c15790a705b21b5434487651a2206ac6864ccd8152027402d8059009a004c6ed8d911bc234540618de5092e009c666827d06ee1dfc0c781fb036206ac72c4ccd8156005413d85b48cff0164026867f1b4237ec6e58e151a4e030c157815f035601e424b8027212519fe02c8057009a127c7398ccd1b8a36746fb8d2302be06ac03980270cfd39ce2d182bd093e48da33fc0630cfe39ca91cd217015a027402e805b1e2a3dd47be8439099217647b684611f0a11c424f82bd0b463dec91bc3db0e3d399680486309bab10e47b54d4f84c2375269ecd3d1cca066c6a74d3d833a065c69e523582ea07da919c65b0c7d48c600b8009081948be0af8d9e9c57017402c8e2b02ba370a916c60f0c9148ae22b85b0a453015c02e8cfea44f0ef40fe5225840647f2911d0f50c61475e1c2905c9f5b06c48eb4cbb81523eb2650c0170012103a64fc2650bc9324e311921099231b7c18947d78fae18c2647cc911942323c0cc8c9e99233244649819b197532460ce8197192138a6054809d02b207f471452219ed2338290fc6e121e148762a0918a994f329c21b8ca49c53016402b8e28825b04bc096908a9ed310ec21e8f68a43710ec7bb52198212) (ReplayFast.packedGroup 6 0x1b6c00181ff02ba021c21d843901c2016c2f186891aa23c7c2d090c3055e127c2d1867b0d361c641eb8f410f1a171a344c08703fe18c43c1874f015a027436d84c9000610ec07f8d1908f632848c686890a1a36240ce85708f33072c2b946dba36e021c0ff843b0d1214347d74689800607fc0ae8087087603fc02c805711961eec318817d0f06072c2bdc74f0ae5106e02e8059199907fe001808701fe016402b868903fe05f42bd841b0f9115ee3448057000603fc02c81ff02fa1e64668848f010e06ac02d805719b203841328cdd055e031c84c850d241907fe344848f010e000c02b81ff1a0e10dc2488cfb1a4615ec695879b01c2015c02686db00e601e464e8d0308ee353a3cdc05703623324660457b80ae021c0ff8d07086e33ec3cd8cb700b6336419783310af633ca3cdc48f010e07fc00180e10d12015c68384910f363f62691c05b00ae33641578d229a57015c0658d2384ca33723cdc05b00ae336402683c7077a337467982af01960cc40db86db0f320d6c3cd41ff8d12015c629805b19b2123c0438003015a027469184c903fe198c1de83c519e6481c31f833106b60d842a38843021e1fea0ffc09d0006021c34481ff1a470384054809d00ae004c00485671a1206e424e850d07ae1a943a485610a460654660819b0a4e3274681847501211a2602b848f010e000c054809d02b2056c668868919f610dc68381f501fe481c2ba85031a551a2602b800302b633440ac80a9013a07dc001848f00ae056c6688c53196e1a241e48cb5878a18fa344c057000605640ad8cd1015202740fa448f8006015c247868902ba339a344c0591c79123e02c8e3d00ae021c00180ff00b206048db8f830a1a1eea1ebc1b90a1a04da043c05d1eea01741328f5707ae000c91480c31ab605740438d23055e430c3418671091d19f600b800908e23f2c415840a810f356c0ae80c30052017469190c30cf619f434d868904c2360c00b8009010e1184206408780ba00540438c7104fa0a0465a900f1dcd356e02e80591c99346604e80091a3134360dc8134996b017402c8e2f1df203847a043d787ae48a4001805d1a1a32d2695c1f106be203a686c05d190a099468683bd078a0174054809d0aee07dc0ac90750186017402d80591c9a3c8c7c78d1f855e36ea686c26500ba02ac054805b00b241d47268f2302ba0384861867b0d363d047c78cc91d3e45048474cb59f3210f47d247c58152027489c43d780ba0f5c76187c504ca3aea62ac1b70f411f16001805d0152004c3e2800324520f5c02e80ff1c56016c75890c30d0619c415780c3091f02740048cb487af0f5c00180a900ba004c0cb848f031e3a72247c0130152000c914843d031e123a3dbc541090d123e0cb81610182017404e805b00b201340048d3d1cea3a2c7108e97012206ac23b8e9b04ca01e42478e8521860abc83947318c261cc428743d78152017402c801307ae06ac0d4818f1c410f5e00180ad0152027402e80130f6e13241eb8d0d18aa0d3c2a081951a79315602e819d18a93436056809d0992017423f8c85069d342e23f834e87af02b404e87b709921184914800302c2017402d83d70bc6342c7898f0f04c2356a685c5e302c2030401480ab0152017402c804d00c619ec341869b0ce206746958d690ede001415782db065e45346be43d7815a02743db84c92452000c0b080c10052002423e847500c619ec341867122ae027400483d705d2023a1ebc0c10052017402d804d0bb20f5c6858f211e4a0acc8484d0b8182027400482af196b32d416c43d780ba3d5403c805d00b601647878e391ea23bbc07083d723b11ede91480030152017400987b70f8b063c69e47b782c2017404e8009012211f47cc809d0012024423e854501fe016402b817d0a061edc1fe87c4999f189c1a84ccd8a3e1eea665d1b711a933260548013031d32de00b80090a86367264dccc9199e10dc6654c79886e32da638c28b010d319e330857e905f36640af8dc08f3f15843b9c7490d491b5615790a68cff080c11f412d8cea18c2073c72f0dce0c62030cca31c0210ec7014003800637dc03040038006005c009800901ce15142a1840b025a049c1b1812081cf018400180ad013a132423d80e7025b017402b8cad1c2210e470640e780060184056809d099218d431c863d241632ec23f854708f612bc09691b700b2015c0098009199a166c093836101ce19fc2868cb90872392233fc8cb11622354436916903be15ca073c05d1db2360c0cc8e9e80c3000c096805d002600246c88de500c2333407392291f4a3b6421e92150ad23e643e084f91a19039e0308ccd236e016c02c8c9b08763ca47288edd02be000436a4061802600242c085432221000e09691b700b6016402b8da1000636446f280612452127466e8d071972336406582af0a1a1e741308e6d19ae41f4101823f065e0cc467980e70af720bc2bc40e78152027464d8175244d01866c8806100ba348c02c8fa51eae393424982af04c23bfc0738ccd1db215a43cf877281cf02a404e85790af619948a140619b2246dc02d8059093a10ec7948e511eba09840dc850d01860004783879d02b2018410191fd0832039a001cda1025a01646858df70cfe000c21c88b718ce347c6cf4c67825a000c6d08d0b1bee19fc21c8c67116e46dc054809d18e2)) (q (ReplayFast.packedGroup 6 0x20ac91fc3e3247b011c206523b89b614fc27d4be98c1e18445f45239807e122a912c0c7244948de07f882aa46b077c68d5231808a140279fcf3f0bc9283e2688a0e8ce719cc31652298b7e0b4c2f25009a0124122913c5b914f5485e2668c18a42b0ff4277521385f632a2908c1091a8d482e0ef8eb0a40f275c5138131126947f60838948a2b315148ac51e5a3ee13d28ecc5550c91472e20e91cb0c5d1d6e3ad8778a3971e043af85a68c3f0bec30f866e9ceb2d342dd89dc8e6b1d3c39a872d0c3213342aa8e74a3630894862d0c51f7946b61fe84f4a2eb020c0d2516985e61c628abc4c10afd449617a9124a287450c50c514d895e452e2df85e48083010404b5143844a450617d831287e30fbc1f8513b8396319a89cc4ab016944de0878d46a23f0104048511b8942429a6f2c2d30541351e6a38de49d630e2475851118c262d7a87bc10f1a8e3a12874c4a309561792825d04b09e5431617d90e8a16f0b442f250b38bb2194268ccd190a3d427e3118606a137077c0eb899e9c5f0ddc7175099852a1792742ce850c5d416682c86309aab0204012811f1aa9425e05883a8a00f15b4803862aa123155460a508983be477283ac1d71ec141ce1f184faa0df0d641a3506d9e7615f2800c1df1f8f0dfc8dc4fab8002228a432c00110c93d861c491b89eab062c8854f51838a0e9a7a0c73922e90496010801102493cfe1698c649e5b0ba41544f258c360e243254f218982198474b4f118cbe1942787c10f1dc53be610c8c749ddf151433091589dcf0e14824901b18e93b8e87890592091377e6ef87929dc318042fd85169db7077425b4ebd832e0eca6f2c62f0ef61b7c3948de49d773ed480f90529d6743a43184eb18dc240aa74fc37d20613a763bd86309d37077c0d24bed8a9e15545f64e9785d21792742c7150ef539d6277850f086e15aa739c4e50c0d39962678e652129039e07384f29ccb407c2774e598092103a72ac54f0f19319663283b69c4313347104e49a396339a71cc10721ed38562668e149c6718743b04e3187fa4012717c2e5055138ae09585109c43043c70ac61320e1319684b87028f8f0bec08787c698c7077c8dc4c5b98c6316c3238c649c270bb438c4e1180920aa2707c6f31f7138261ad83469c070e148674e0183b2257a6fdc0e709e937e60ef819e9bef06f40fd4df584660aa26f9c2e7055137c624990a69bd7377c37a4de5a09613c26f1c60f0c2a29526f0c001100d377e3be90488e3f126c38f4dd98c3641ba07ac0eb01e9371627091729b7f032c16d4669818619a2638c02f18e134a62a08d289a73150c69c4da58c1236926ddc65d0af9001606380049b4f198c4894da18a8a1ed20b3c1bf02cd36763118df091ef0dd447b4d91871240f26bec0d301211dbe028876e8ecb02e43b24d6985924002364c03f0d91356e1638fc69aab0f8c2804d51881a13ea6a7c07500ee442a695c2cb016919d633a8fbe9a4704248294d199a3a1b0a688d09f1f69336e3118cda999b03ac0068021081e31742064ccb8c0a0d3265dc1cb0ae132de069809498d3011409349179b7e3a4a47dc5a11aaa39aa46ac54309f9232e30e86130c32314245bca75021e2e52414c10f122d1f2610182bb047d00de06680368f8b00e4075816902411f0629e879d89b614d22b2c60f0ac91e6e1f08fc88e33198c2f246b7874e3b6c1d0467d8b1a11542d8448f805246b2120c6b70d7d07fe021808e807b00f4037410383ee357c0fa40878b0e32a2001c5a3226d0006056809d00b601640018087091e00040ff8029087210ec7198e491ca234641328d2d1c7602e408184c90bb2118472a85a304c238c463890892291040e02c8001010e000c2478e5300b207fc21c8e490876394468c8d2d02060674716410383fe016421c8e49196e31a46f780a9013a07d402c805b03fe38cc21c8e4904c238c410191b7087639441328e3b055e346469680b901fe19f472783db092e01e4014804d02b2430c33d8751020606d44158cbb1c4907fe02c8057197105f634586b90455040e026908d048210740ff879d0cce0d8c081817c8d13151c28045c7899e13ba2b2d06d0c91106e35f823e87af06ac063909883ff22c420e88be82fb205420e88288003000c070848f010e016c0ff843b02ba000479482651eba430c33d869b07ae3eba000c00303fe057404380e101fe016402b800102fa106c2b245a1833a065c6a14565810e10e400180ff1f4219f468c86888837143420d4001810e07fc001815d01c203fc8db80010cfa34642b287bb0a1a1a22000d1b7000607fc0ae80870872016c78f8fa11bc200046a84565800603fc2d08dd9236e072c2b3808703fe0574070867d1a321a240dc849d0a1a0f5c2e3886d0d4a1d2431885650f0a1c1c36dc38507651a2604380030052123c02d8f2b1b123eac6e2807307b6430c33d91d904c23c222e3c50d11a9168604385a10b8e143466545c7810e168447d81ff0006057421d80e1091e03fc02d805900ae1f2c0be81cb0ae21d4c38385c70d123ca41b2887f04ca3d74861867b0d363d041d94689887222dc056809d09920d3c02d87c508f60ef41ad8f1f1f160cc442a45c7815202742e345a1810e07fc21c88b70006057424780ff015a02a404e805900ae1b6c26485a10f8234440be847b069e171e1e281fa8b43) (q (ReplayFast.packedGroup 6 0x155445353878a7e332429a53858de60db29c1c54709f54e0687a9064a6ff004c0048126a40b043c27a4f178c4e0d549024f1380ba016c789850d1e2d4df630185fb06994dee17e866e912f000444b53798a7e18fa9bbc65b1cf14dd6180837f06694dce13682a0a6e30244154536f86f20c0c9b6c357064d1b1610186c50f9136fe1598dbea6d7056c9b5508186ea4202638c0bd18e140de29e887a82cf03ac0b34d9d8a8636720d4c1a9206d4dae0d593169f5b01d47d653698a86160a8fbc65d0a7a15fa691cd2305fa47da9b3c1d720414d9611882a8920b0de4482536389a24d860c5852aa6bf18f42be535d821e43c29adc3790c7d102e023840aa6b3055c9abc307064d4d568319013a02643c29a9c1f326814d4607f88d4a69f197431f534d85fa4d2e082905aa2c3173c8b0534984c20aa29a3c2c3216d4d162e88656a68719744715021899e041c278902120c54d061cd839901694cfe8b786daa67b3814673815d1c7939de2a7903c8f4333047498e770f42389299dc07b0102122299cc4a91cfe120a99bc14b0a354cd60a5834c9ce73b2c7395333827e0d32998c147265f45cc302919aa65b17f42ff80fca657180c2fd834aa64f091410f52cd8c1e4b32987c4a309913c2e77d93271e154bde26d84df03294a0e92492f7186549b69878b7c815b027405684c89b2b189c94148cb919649b2160c5cd05821792657c5cd0b65328e6ca8cc5195e328a992c41d18594c6e2578fb29ee3171c4f04f2f8bd61932772d3251f15221e79788871dc93cc679a8f4b050235e2778cf631ede191c7b84eeb81024c6a6b2cd651e6235b41428ef09acb3bac13f828b1ac93bae6ac82811dd54ca61c2836ea64f191c78453259f42191c7d142c586fe2952160c2c1058a16ca991c2c104f54a2604f9288a6433bd46bc828b1e95070e0e18150a63f070c079814ea63b0fe453f531b87c6009298cc3e321d2117a917d25f1b9248bc656531781c204da92fd25f19720584716525f82b605746684e999dae38340cb8e98960f497c58343ef87de117a98ac34d0692071c0a846e18dc20c4a970c64d207a4b82292c6f30eda14941b7531386fa466a966c8cb25990ebe74383af1cd5464630d9190a62314347d6530f86fe2c8a6c6c3031b1919a66848f431ebe19a4795478f8f1e0d1a986cacb0a9e2b322d2c5a519894ac67b38f830c8e3e1290bd2b1242e2ffa33bc60f0cee412297dc38525f54c2e1f092fea6130e145a85307869a03dc30353058142027c1d34e738c4e39ca981c5b70b9a09ea980c5c714514bfe182830700493b2e1848eca8127010c04952fd946a28bc2a58a269d970c2c012464f8c92193c30b838516f138fe78b8ce91e9a38fc3b48ecaa5f70e2c56952f3869a4bcc1a452f9896615ca97bc5551831263e5f6898ea5eb0af40628e66a1fb0e1432690fd06e14bce16481c7074d240648088ed0a96236a978c62709ca0c2c30352ef89a2156c82852ed828e45cc28f84e3085d4bae32791cf1876153c62350678c4e419a974d0e3152d4b9e0a38346a5cb347431392e38c0a0d22970c617163d4b7e1c2864a97df3d9c7a583af1d91265e1c2836c931f2fbc2ad8bf8931b26344cb855b131d26564ce854b13294b761c58ac6a5b72bec7dc8b52a5b305348ce52d796ce153c5b752d581de03c430352b78c1e4ada969c1c1074d4b4687183851df14b3e6c99048a4db18446154e478c5a41249364e45862213ca658ce47196210ec72252cd8c2e30a21d4c0a1013e0ea2965c22104d54b26122834ca58f282c1128a86a58b0f84218508186be4202961c66523154b0694f8324a57f0e241d852bd899e13345aa52b388024aca95dc24f06994ae6260866505e6179295bc6190c362c0a95acdb90c9543ce30c855b09a243cc32452b387fa2e2a507c4cf141d1fc62dd87f0a563133c2688bf4a55f16ec51652ad8b72280a955c5b914fd4aa62dc8a0ca54f198c17183d2a54b156c50f52a3880a1402950c0c9096d43860e590e0a1bf198c86f4ddf9bbe4392687cd0f0ef14a7e117823500494a761b29080a4ef189c93b5281819642f2909c61524251bbe2a58f410dde4a0294dd1ed09e54a6634a87450ac14a5e30c84d10ab643cc326529585f618843b05119a2321932949c5e90a5544be2a7912e931b153c2aa898ca5230ff42e3528fa07645be8b783148d4f1b7c353528d82621884268854b220a1ccc2885281a50240fa945c54b0ad947de08491f6a153184c85446ef87ea1bba944c0b109914a1e32f8656a50b03dc0a9509f89c6427a941c4e30c0d4a0639d927f8e56171a93ec617174149ee1fc9004a4f31e043af85a8a4ef0d74833527586b64602939c10912e5333e0a38ccea403133c900527185f6185419a526f8d863f4a936c611157d49ae00087b2a4d3131424352678c1e18543088b209e8344142a58f40a4cb4994556854b154549962aa854f153115a67698f930ad23e52931c6150c262b22930c37d0ca9497e2688afca4bb152c7a08fb4a09b132c2f8904ca4b7156c9165259895a10d292bc5550ac941368268500a4ab0a348a052538aaa41aa928c50f0e671ccc39d5059a0b20c62927c54f249b077c2b6524b83b2067a170c2e104d542462a79090a493156c2a78c20a48f12cc2b5524583be3192921c55b1839490629f84db09f6) (ReplayFast.packedGroup 6 0x19b61a9904e8ae30d4c71a450b86ee0bb433183ce88eb01247754427894a145a01ac3d9006a19b2163c07f058e02d21e4c27b043a16c21e1c3c3077618fa1a8c0d3094611d4048801108bd0cc63d38700857717242d942438a7e1e72026c711009a378417d862100023eac9a587b284173c541988f66826b43c48f69052809b03a409a804d24d5019e32d8654809b225c054809d009a1fec69f880103fa078402e80590575013644b8067009a02a404e805d00b2015c10581fd24be090c43f81e1057738b42868ed88487184c860420b80b2015c32f8d3f0caa21541de861324be430209ac0e9112e02a404e81350f961e943d58fbf1a7e1dec3c281fd0f621b7c383857121c6016c02c920d1e56394c76f87691cce0e041d8413581d20134054809d00b23e0c9068e5302be3b7c0fe83c9077a1952074c0e9112e017402d805906a23eac30790490ef23f04213855521ca48347d38f2b1ca6386442182bb0a164e2c07081b702ba04d41058242884f3eac1a880e9102a109c464882b11624e246a344278002017402d805900ae3e9c7958e531a1238642b2878d2716127c21380e1036e05743878fef026d0d4600088a681d30134009800901d220dc351811f11b603fc44b805b00b22464309905b1f7e0be417d878510ba1c1c1ad83511d3e2212351c0e911b6019c7c1433f8172372a074c0130012049c388833f11921eec35188e50152483404e80591f0603a43e58e530262057c42a907b1dbd03a67c184d1112e186407f80e910aa0bec81586dd1f82407433786491f6a16142df88d081d3225c0ba835b01d23b7a351c7bb0c3203fc054805d00b6016400980091f4e3cac729850b1a1e047c0ca81591d4a423c351907d0f1a1f2474247bb903202a4009819503163a9219fc4db270d02ae6dc86da809b01347d5406780ba01647ba850d1c790136033804d10020cfc44b860d015646dc4368555110a189441e862f0ef61ca417d90c520b603fc3dd882b10d51eee802859710ed02ae44b805d00b221cc2a5851f10d9013619f8897236e01342a58710809b013419f88971bc2211405587d10c1a019c02c80570f76211a055c7bd0a96153c0554845867e01343e8860d112e378431787850e0e019c02d805702b207841db82d306ce38a407f92cb1d091f463138625119101366f0804d0a7e000489b888a809b01340ef8896809b0cfc30688970c5e1e1438383b70f061d3c2b980cb009a0ecc15881bb092617f43bd86ad21a614d40c38001096e11b485643df860237a219fc3df112e019c30685fb0c5e1dec3c186df0de61d3c3e88625067e200444285650b7e16cc136856d21e2065c885433f865e183431787850e0e016c02c8057108a0ecc1d881cb05a638fc19f8f1b19ea1da4721484580b601641be835d068d15c63c287070f061d3c0f1857101960eda3e8c8970c1a18bc3c1874f249a0f7c033860d00b2015c400883d0f770bec7ec905f20b50f7e1ef860d112e240431745118b6609b488543df912e019c30687b10c5e1e0c3a7924c81571f4431187ba80cf183444b91b71f56378403383df0156231c42288db11da14443e84845918e02ac8db8067112e3eac42288e11f7e24063c1874f20d514467df87830e9e1de480a877b0dbe13442b6851102b643c2470c7bd0c1a17ec31785650ef616fc39c8fb511a311142d848c780ce0d947c1484580ba016c7958fa727162342421c05b00b23cac1988e528f4f1bcc79d40ab999246dc03380a907be17f429a853f0f4e02ac42183ab06b63932421c62900b6016470447a780260024093880f1c31199e257916887bf3eac44b8de1236e019c1ef860d0c5e1e0c3a785fd0152004c0c785350a7e15b40e5860d0c4a199c17e87a71085199e17d80130012049c02c805720b6240440743df8c1a1894317877b0e72027400483df06ee023c3338845108e21460c591048ccf183431787830e9e15b40548013032a0bec82d866706fa016c02c8197033a34ca333c60d0c5e1dec37986df0b290f7e306862f0f061d3c3bd86f30dbe0f7c1be856d0b2b43c40cb8f3a87bf197c306862f0f061d3c870856c80cf378444b8fab236e0f7c46387110c1a1894317877b0e521b7c284854b00ce2144470938d21c622fc90990050b2a240a099c10f2055019e30686250c5e1dec37986df0a1214342a593910cce353c670938d10860bec09990f121c600cc0334ce180022252333c7290b17043c82940678002056402e8057009a0d947898ce10476019c3b6867b0b16199a9c8c6250c1a4e449c9934d0f554e4e098926aa72321143dd938f85f64d2a79dc2fd06dd231e6f08fab236e232446382fd0c1a4e2482d48c7912e15547d591b7119237847df877b0dbe43c407f810f1056231a726c05900ae004c004818103063cec093853f0a690f7e8db83df1c994e2608780ff105622c2726c89700024e221efd1b707be1c46000889087bf18946f088971f5618342a585531c9a214447082fb1f7e48243bc86e906720f7c266938d117d0f7e15d90150002144c105866f07be1c42726cfab1bc21834726862f0ef21ba480a8513271e0bec19c859f24254e3e30686250c5e1de480a8513083a2102726c05d00b2141c726538d8bfa4e1a9c5c5a30ac9343e3c683311a1e3efa480c36502f5232644b89010aaa153c46453899122))))) (q (q (q (ReplayFast.packedGroup 6 0x509e0eb8e1aa84b18dc31e9144a1d70c0c1ab9066961718443078b0b18793af61bc82311c8530c615182a90c7a16bc2434bfd86ea0c0c2b8835321d60f32585c6111862184430a8b0b0c26305c69f8b651b620df46ce8bfd0bd617a4318877b0f0a1bcc394870706de3af427854238042004408f5421820e041454651398102016c1679138a83f17f4302834aa83b33ec21e8cfe932b19747388995016935d66ba8ec8a837043c83084f4a83315049adc60b26b5505e1c58301026219daa0ac4570b6d504e30185fb06911d4624981bb0ea1473616891cca7934f241c593e8a8230dd4336406588760192a07c05d016a00742174425892210dc212540d86ba0f2aa05c2cd0491324e6498650884710dc211540985660b6aa03c5430a01055e0e3815681b30364682425384a60f2a8dac2d1204a12b400e80b4a30706b41588750818b0f948c14065818a01928c2c2b904e646d42e2478ba30a3cea25cc0cb092a12e43c582d8a80b04a427e4f9f9e7a02d267dd40519f610ec7cf5405886e10e4683540392fa2f545e29367167d50062dc8a88a5d7192c30792eaa7f74fec9ffc92f0b7a25f2954c5bb25514ff65a9902116d14fee2dd85b9124d4fe69fc93daa56b0ba495a475ba0ca1d6c9f153f98b76379a3f5c6d90fd54f4e25493d2a7ef0e145ba53f5870a2d329f8d3eb27e216ec9f94ad195a20dfc59053f3963a0dfc5bb53f18b764fbe1c2838b159d4fb61c28ad0a7d74fac4e3838b13d54fae1c2837f13ad4fa69e4837f12c94f269e48952a5f735d475f526da5f649b29f3cfbd16394f961c58acca7c7161c2d553e196a2043c53353df8b72282a9eed1fd13154f6e9ed8105020e26da9edc929021e247a9ecc14d1a954f5e32d91ea9b7b1b646de53d5819643629e9c4ad0b6e0fb421753d1818e43629c9d39319114f3e0238126a67f4cfc15353cd83d216029e5c57521554f261c2894aa3fb043c8fe4f718b760ff47b853c7924216ec4a753c588ae16d29e1c0d71d6d4f062dd89d8a77f2bec1bf8b52a77b2c141bf8b5ea77716e45c6527d8c3249f29dcc5bb0b7227b29dbd18b02454ed62dd89c89fc7077c8314c5f98be3f8a9d9c4cf020e13c26e5cfbd20363ee248ec07b00fe247247dc8fb1b954ec600c800b023d4cfe005801b267d4ebe331918a9b5f36bc6c853ad918a00640058120a67f0ba411b4e57810201ec2434dcf80f601fc31b82a6849b09341514db7850a0a046e74d4585fa4cfa137c26f1b4534f66a28e57033636da690cd3d1a414eae040807f0b6d4ea630285ff0a2d4e9e17482a2a74b0ddc86a407186b201c284cc6370b92426415d53a3895239fc243430d8046008418653a189ce14ca9cfc2a701a2024295ac37904620a8217fc385256a1b6a080c2ff02020c529cec38506621b6a9cdc6390c66160a883d1070ec94e6606a803aa72f11442d8539590ea11229c9c43b190932463ab8c910bde1662104c20304120c4a4bfc5b912fd4e462dc8a80a71b043c5c9538b88fa389a9c4c5870c3d06de0db9316a70f07c494e53798bee32ba971c0a7074145160f4857ca14709941338180884f451485185f50bf2109c05a4995898e2652965c10f180d4a4e2fa86330ca1497e0878b96a41b25a40828a6ca3f716e45c551458bea17e40df851aa237251c11289a6a1db16e45f350e18b722bba867c5b9150d428e2fa85f900b2017428e49a58b7230924cac1ef0b0526364c689951349423e1af90de9c1f383c380507b86fe3ee41d8905f84da37927fdc60906920d340e393071b4a05427fcc65f06ee0e5c86a4dd7801e375a7ecc0c321453e9e0c590ce9e3703540fb4f1381fe4632739ce7300493a7e27083ee8d2b013c06182ad0d293a563b483971cf20f2c0f691609d1b13648cf4e858c124de2733c54f24591c2e309854b2015100e1ec844d0e16100a472c4d9231a13ec02388e49cc7463c2a18e2d808e13ea69bc38b06020db236cce2d0db234da145c28b017a3fe2726c0ed01e214d2721c3551c6938fe2608e8c9c5b067469b4b7b8bfa4b8a568cb7b07162b42714c4a5086538267dc837f21d937a62a78fc1203a4a4c3244db98a8e140a6d7cdb91a3535362bc80db0af934ee69d819b032e353269dcd3b033a398a690cdaf1a41372e6928db5033237226d7cdc3033236ba69bcd49032e34da36cc19b1cbd1aee48687f5044a20ca0bec02f051605f4638468d8d761a3235ac6b50db135d6673815f1c7934ce332857c9a1f007c08f4cf5803a103209bc0e5026d338610d827a99930714786491986b24662476c21b201d23960758d7491c3063c464c00d1191236e180836e91a301dc03a8d349193008420648c7839619940fec5430af9070e06a81bf03f903ce07981c2916300e47fd4885855a446a43bc55510e7077c0ec895a90db21b45b881d912c921b60ef81d7134921ae25084950ad50ce60288053067121761bb82e5054121563c4826a908f0ddc422c36521bd210e22b8e94907b14f429a483782d620660758152902b062c50147fb828e060a3e8c11b06591f2e061914500c919d633a90048f93012411b47bda5fe009408883268f77180429a47b1a3f619323d5c6050bfe146a3d3c38b16211dae3b585a68f4b43a42e585b08f3b18f427e476983ce1c461ca83ca8ae30dd42b8470f8442438a351c5bf1c25) (ReplayFast.packedGroup 6 0x44840e081cb0246069c7528e931b6a19143238105020e0bfc52d41a78c7a18dc2be91210382048c0c594211c0e0e140de8a5e827b159ca0e850506f20ddc31e8637058a040c2bc857d2242072c0d381bf038247ac3d58fe7131604148ad812327fa36d47038d9f1c320dfc0c5813d0ee6158a4c5c99d03163a4c9f48da520c2262aa5ac4d91181459e809819e858b50741bc83770c7a18dc081857d2242072c0df81c123d61eac7f38a69155a2524810818b152e3a4c6d282c4a2433534890515b89b23f4c4605061a3fa0752680c65523764a046dd47afa6aa2ffa3bfc1d722b514c646c818b0e4e1cb4866878322ce0dba0ead06111b1073608388ac837b06f45b38b51296621f44b1818b099e4ecc81087270e5e07340ea901d219a1acc373852f0a563cec8aa947d09320e342348d00837b183c9a6895d0f5e25640c584cf021e13c4393872f1f82407486686b30dce14bc29585311e76418c8aa947d0abe0e34234802f01761dfa081c63d0c7618dc6a6857d037a040aa59d4b3020e041454a54b39312043c4a354b1a1ba290a667c217199d52be16982a29e5f0e1479793288eb718443ad54ada0363ef2a55c37f11b552a60ef86daa94f44dc5e454a59bd64c42a49caaf03be298a43dc63d10f5512e8099488a7c7043ca25451989c21464299487b89c24f8c43d451989c221ec7a38518a923065c36d4317a3da0c5a819c3f9096615cc8199204a897077c6a253f3a26e303a9f7d3ef27e551166fc912326215076270863d10f614cc7a384a90a3d4f8e3118f470a354e860c38534a71717248895311870a3cea67bccf70a7103e607c8192a60f13442ad850ea5c70e2c8724b058c2a183c5824621a56e188459152e1a50630fa966c11302320092951c54329214a0606d9492872306ec1c8522d83c252828ecc61923b1114e22993a0a39718449f1469580ee1a528b2c5f7288939863328e60a293198ca2544238922108a88ac5472545424e05292e2916305a44584ff986b23fe2109c2130f91070e0b681c2858f016c163476986b61da2846c6412599411e29f91649e7b188c79e48d180e62342731c4d91cc53636069938a8c9f48b43274d2b893a4c42465d05d25c11dde1859306892b125494047678c26472a043c611010d03d600680f48e4b182c6c647138c1e232a1f5c3e107d61402363cb9b175e15545d346bf885a1e6c24346858b6216dc2568d2a8973033c713449f819e0242214c045208d109608f8123008e48ea09bc1b1026d08f60298425085208f484944258e261a1403141d383ce0f2a066c1d3019a35e20e9c2030006423433d82bd005e0194673828b04ce3d2a066c20300061b1c38985a3084a3db406692211ef5033610180030d8e1c4c2d184251eda010ca0e86c10dae1c9435f82bd093e01541ed91150ece339c7a580cd0f12032c6df84b922921ddc0e98ec8a83b168c209522180860f8c23b840ca2933fc40b68e051c7a00cc070866a8ecf168c8a486c70e261d9c1338ce687230afc1c84ccb8bfa332a67dccfb283a3e627b9d2211ee551162fd86032889528e08d918ca9431b6c87dd0fb2091527e09f817aa93b1df483250f5a1ea3efa715c4cb1c56507aa4dc1df1b5d32ee709850b095e32ea430c30110c152660eb86daa92f0df470d549586fe236c0cb91b8a927129c8e654919bba463c26c8ec59d8a2302a47d48b098219840f481ef22c2194489885e50c4a46ca730c5431cc150ce3049432a91b14f42be548b8cc2455e2a29156a83b50747d250d586ee198c86a5489821e067a7f4c409081e010c7f453c58b7e4f12a43c1af035a1e32a41c10f16a51966a4185370a6607142fe86588ba702d42e994859e1a520e31a8c929e1b3c3429b548184620de419682a90d924d6aa3fc4570a6613a40908047007e34a2365c0770d9549be1ae835502453b162bc926f0af91a9e1868ec4826304c4353547d85fa0c5aa3dd40b04d551e60c581d706fe418c89188da8fdf418c3f7928aa8ef062c46d53618ab64d82a3ac39717f940d681a8334a8e70df446d547183da519266dccdb0b6650a61be9428a8df0c043b6546d89c245e2722c7291c8a1db22f3c5850bce1f642d9546ba82a18044215469870a4392a33cf030b6d519617883d2a8c7161c30e85f2a2ef136c8bb54618962155c804545fa6824f5aa2ec66506cd431e30890c69e733ce429d545ba0ba4c2e3c890698de61ce48344cf980ba4c2a67bc5330325119667c846519ed0a060418281110d3ba6007801f02412a4e0508ee8880329d4535840114d9261e0238420928b261c083810f1289261e4c38105152551661b0890e885312742868428a8af0dfc1c58b34a8ab128c22f5453809e0abc8495451813602940fd506f848a419a129c25320dd513e1ae824707264b9aa26c581094a147aa25c3771d0935f601f8d7ca893033ca23c03f01211a9e08281630d4e40aaa22cec50861510e43681f91d9151061c28ac8a87f16f42dc8a2aa3bb153c8ee852a9cfb16dc15384ab1cf950f69418c48a877008c13d82cb0cf950e622b8d56a86f196c2e48457192550d63308fc4a86719844714f2d84663cb2a18c37f285f075c8dc43bf8b9a0efaa16c37925fe0caa344c4070d1146861ba91a08cdb0dd42b880450cd90d5e1818357022e0ca2a15c30306ae4602a14c26d06d9)) (q (ReplayFast.packedGroup 6 0x76483187730d5d04e637a83fd24fd03ee844903e817707048f540b98f561a9401a941d06f202ec1bb80fb017207e440e82dd1cd607640ef8936817304e40e580b882731eaca0e80fb06f202ec1bb80ff06ba3a448f4818b0532297c79a836b1c3503ee0c980fb00421e8205cd41d0f560d7407c814702b202ec05c8505116609f436c819705320a7c70e8e7b1cde038409c8033040a08a2459c7ab06ba507407c837901760ddc72f88b306fa062c70d8a5e9167397c07f8ebf06d63ad414c8dbc81f303e483c81c523012076547810712811a4e54b83850d26069a3d5c6a5006a50741bc80bb06ee02e45278a49149a290c0ef84cf0316477452a86b58c461ad23d0d079016210bc96c479f9d9600942c78da48e37002c67a40bb821e1a941bb8379006a1c6ca0e80b9020a2b1c4ac8b490316051c5a582fd06ba18c43bd86f30e723cec1b9837d04da4f5c99585b70176111429647458e02498481d471b821e1c6a096c12d24291ad631b86b48e371d14a0e863d01fe463405c863703be52843cf8af30e3630023cfc7450316077c17e86311d661dec3c282210d5a1bcc38390ad06e60edc04183d88e8b18f407f918d006a50743a2810f03162fe23a2c10f006a18f407f918d0f3e0df4a5280b915ea302431387448f3f3cec37a87738efa18c23a2c6370ca90cc619883b28e870edc0658df08e37189c35ad2611c351a763138654817350741bb869d06f202e40878a5f03161854317877b0de6236c86e837d27ae29a205cc035283a0ddc34e83790c7a18dc05c46a58c7a3c4a34ac5c921323f2c2d840b981fe0cbc05c8695071646341be93d7277d02e630a862f0f061d3c8c68b4b1692296c429938b01711a7e0c58b628d2b185434a862e8d3b0dfc7de91b90d2b1dec379819711b51a4e547854f15191a06255845e8c8b0dfc2be81cb2371158e0c5939c8a4f062c87886e50d62458c0cf449b80f60a8a246d347074d112e87d83b287b309b4a5743afa3fa4f740828a9685bb062c08142d78042004409342c7829603f20dec0090026015c0de4251a5e2369408f8ecb07c23a32126c18b03cb043ca2541b7895216d20dac18b099e36a446d41a78316516a0bcd41f059a332a01ac035027905de08781d4827b18dc31e857881772da453480b996a6520c0ea4035a83a00d4a129079027a3a4401a835d283a00d4a129079027a069c14e8d4302b20ddc31b8cd51d2602e473581ad017623ec0b5817704a21e8205cc13d006a5074a129079034e0a547408e93056e0a744688d4302b214140ba816f02f23a946da8e250a3e387c66081b700a20b5c05c869f036a3a820dec1270301069ea0e8035284a41e409e81a706ba3a420d3c035283a509483c813d1d0e05642b3850506ee18dc66a8e9305623a440d383af02ea05bc0bc8ea50a3e387c6da8e2519820b5c98b805101863a8434f8079036b126434941a78a0a09f41588159034e39ac0ba816f02f236d47128cc1091e42140db41a7835a069a09ec0350c7a18dc2be81b5027a05bc7a58637006a18f42be813d02de051c3618187053a47a209ec1b5006a18dc31e91451a9a04f40ac85670a0a0de428f82d7037a0b7428f84a5236e02d40058019024e428a0decf5f1eb6079471d41b5806a18dc31e9145236e15f46a68187027a159c1bb863b037a09343d5851f1fce06d425282d71a5e33546ca82c7074e0b3404c42c7a04a445a126c1470dd6123488b83a2836b46dc0ac85050a3e129469782c707b2394c0da8499049a1d1434a856287b314140ac91b70a3e129469782c7283a0de40d881370d4a1d24126818b07b2126c7d8928100160064459881d024e043c70c43d9826e1a7438d8fef03620ab47d68695017a34246c480371b1a11847d083d908950b1e7a18e3703cb06d429341bd806a18f431b857d02b2159ca0e850506ee06f41a8829903ca06cc163913506d63d0c71b85278a4e12643cf81368ac732e40bc8e3c858f14140b7816d1ef60ac40d98ce7009e030c7c180750a4e126494c41e59f2a3e4479b81b50a4e12642b087430e8a1a7c34a813719e63fb472041bd806a18dc31e857d02b2159c28281bd1f2a06d40f28e410a3e04dc16b86a51f221d24126c527093215820f2c16f1ecd06f601a86370c7a45142be8d4d030e056428281bd017a0794998824d0ac60b1c71e456385623eb424c8f82849b18dc0f2863d0afa061c12682c78d8647a2162c22d04660092126c51f05ae3dea0f2c0bd056206cc01a86370c7a45142be8d4d02b2159c282816f02f2147c252824d058a079416382d787d239fa163ce4f1a06315479342c59ca6342468f8f2a849b0b4c163824c83cb01d4293849925323eb40278cb8837b0ac40ac85051b1235e40ba816f02f234946968c9d026e030c7f78fad0d02126425090c31b0a362c89c8d5c834f031c16b86b503c904f601a8637254500d601a918f06f2398c08f80eb0c7a18dc8ad8578820750844c1810f127d00d61bc8123027a507428283770c7a18ec31b827d020615e42be9121016206fc0e081a7058a01d40de8e41122e0144072813706a20a6414f8d8d1fde3e4479b8efb1f16081401a41bd8c760ddc09e81030c6e18f42be9121016206fc13e8379283a069c7f387ab0a3e19040de42c59fce1eac28f86411d2606f69e48d95085d069e31e86370afa) (q (ReplayFast.packedGroup 6 0x48ac300917892130d9447b47f18fe22422638c18b1e8131561b2947082af0dd408d8361209e345c0ab48f780ae01640c041578236468447b860509fe012467c8361060e17fc1ba904f02ad0b2e2d885b7059633820abd0df04c6060428b8156986316e45ef425186160942582c39f27ad09be582826e97f32fe40cd81991b8d2fe669281971aa510062008a9107f22a0a582cd3d033a065c69844d7a4ca135c552498b931635dc0658d66931702f405f8f48930700d41544317a40a043c18b491783164a5a472c0a5074d1476313851d0d22181444148d18c262c12459c5430a05220e6ca8e7290ff01d4695487da59a13fa411c4d11691207630384e789d2139c01248018cba34023d5c4811c4d1e8626385e48f271adc32b4773848a09aa3aec207056a09ca3aac58f04ee16ca386c3791a25108e211870d1e651cbe03a912c89e718f41e883d303da473226bcab50ab62a6a234d24318890ed62a7854b17490cee2c6858f25990b9e6c9862a8433182465f41ff8682502a0f2c5fb0b6503066db8d24805300a4060816100c503367c28ef51efa3dd40668f148293121c0ff8482828305045f185bd147105062dd93de827709dc2c7932680db01b413540f989a2152c8a740b9861644a205bc58f043d00d601a80b9283a05241da80b70c7a03e4603813b01fe0cea09dcc33031608648788b150dca1ac483181d71bba268a07ccc33031618dc087935d04321b743728b15219a1ac43138468816f507405c80f9175a507405c80f9076a02dc087814903be050409d903317ad05061108dfb07fa30da09dc0b701f20ed4087814903be02e4a0e863705d230dc1fe92050e5e1ca4359874b034a15cc04184af034d03e60c583b5016e05240ef81e4816f05240ef80b9283a0ed40a08bff0316087405b40bb8c2e153c32640b7a83a02e44c483770292135c1ae80f9028e0cbc1da80350a0a18dc13e939d0662397c70e8c1307060e0405d81fb027602dc173869b214a3a0a26bc2dd15f105060a480b9283a0ed431e863709ae13cc0a0464fa1c22c6a2d4c5b917ad13ce17e8105043a4a3c1bf8b0c8283077c0a0818b161a46341bf80ff243d050626c81df231a03fca22821916462544311811309f6064c0a0851d0d8639aa26bc149017250741da863d0c4e377426b899b1e2613ca26bc1df0c6e041410e90f11a8a1b7c3a28c3e856f40d41d9421d820a13ca0a4c0b9006a0ddc5b7941d06ee02e45b380b906ee0adc5a884d90c7a13ec05c837716ea0adc5a885b91686136431b818b10fe220ca0e83b507ea101c20284d705d2179425e84c51fa23f2c2da85b1043a09d42fd8025016a052428e44d796f2161c17e887d110216fc2e48b7d0c2e153c3278de90f221e4c3aa86f30eda41a43ae859921ba135c26a85a9044e1b1215bc3b501720de41bb827d03160ada3a9c5870e570ff43ff42b7899e13b443e93e10a62236479d910b0e4e1cbc15b901d0d661b9c295948928fa15342a881dd040a1b2a36cd1ed11b11ad60ec90208d5f077c352c18b05b91a760c594aa8d27062c52f456f82de07e21dac0b906f218dca0e803506ee299c55981df1556062c3498aab15661a7483487010e961e441da856f05a612bc2f285bf0b924bac560469d86fa0e149eb8ac08d270de41bb80350c6e02e4a0e8aab1566153c56086230caa0df453381df2352062c379873906de0dc42f8826d0a5e11146ab45318dea1cac46c44f3a0263f8a10cd02b043252aa234cf3b262237e41be865518910cee8c68c0685bb0dfc37894aa8283188c1f0833b085d02e60a080b90fad0a7e56785b9158909460a3835d2335085e63890a12161069e61885e4828300d4a0e83790172069c5528217151e050439388d8828318f41bc941d006a02e416e81a7042e05045528a8f0316407484a8445053e1dec35681a3010611a42448a8082832a9454784cf03160fd427987270e5e407435990950346111423480831502121c1288141032636d20a0c4e502823f4a128d3cf09ca03ac7e94217806a50741bc81a7154a062c1bb8a6105ba18f431d84d9231a13ec10b82510ef60a7e8328ab084a31bcc46d9173149d085e411889706fa0dfc10b8a4e834f50741bc8377034e297c0ef94a1053d069e16e8035283a0de41bb80b90c6e062c34981df0a62069c52d88d9203e40fa0d3c63706ee0de405c803505ba5074349853103be2014400818b0c7a18ec26c918d022613ec0c981a706fa085c521838b14d2188c128851d11ca3a42128c4d90c4618f427d837d0c6e3aac3294217823213643138e8d04a20f843018ccf2599069e26c863d05ba13ec8c6811906ee0de44028801031618ec0d38a690c461a7428e83e1259a085c3528a431d9649da352c18b0c2a19e446d469d8256051c80b8a428a63077c2a78a690c4619541be853114b613646ee851b028a3352349c18b20c61abc35586b30d621cac86687530e0a23643498a5b0ada153c6ee8a691486188ca3986548d2752a41d9837d06fe1a4c6ee91eb14a91a4e524869d0d250b7601a941d06f20ddc05c863705ba24fc4a089370316077c6fc86b10e0a52a41d9894906fa47aa16ec035283a0de41bb80b90c6e0b745308aa503ae51e48318a4f0d62189c38283b30db60df432a8ab485bb50741bc8377017207641148a5f245a0a7e35a8aac8453) (ReplayFast.packedGroup 6 0x196c89986510bfa17ec312853522e20aea47bc5c90cb644cc32881e504ea1adc9448e96913f2eec597870b8e162ec23a5c5bd13ed1c2e0ef85c90cb644cc328837d0c4a46e456f459181f6096e2e4917b04b644cc2fe8625057645c441e440383ae041490f43618c261334315877b0e5251bc2c89004837b506452241778b722c92086c37913b103ee48180fb113e2e5207dc90311ee1c2c07d8903037a04345c781770b7626ca086c10d176a1ad44b9800106c2196c201844906ea172433e8ca928b20c9c08b81110f7a03a410782ba821b196c201810d276a0c0430a874a995317fc30183051943019c80782ba8e97133c3a5862a821b133c2308bb11a7e062c56f8615021906f638580fb1206196c2608545231606f45d489f314e2089408782fd062e51f41fa86e51fb61ac404181a5192f072ca4541bd81f61c2c481865b0a8a462c26081bd177307c4a4541bd837a225c8104b8f94ea22dc0ea4911977624262dd89fa920703ec38586ef800221d417685c9117e1c647fb84c5097a11cc9a0874d0b6103ee07d8b950dde227e2dd89ee8ddf03ec593870b1722062c5cb889b1726077c4538a6d066242a41be93d7171d03ee44f86ef11ee240c9e0865b0b7627d42e4818b01f6152c328862313e1240e32d8b2f1762062c07d854b27162e7a47bcba90b7627ca377c89f0e16229c3778bad226e29c23f7c62310811bbe32d85c9117e1bbc17485e508e6324a377c63f006a1fbc52b8b2d1652043c0c586ef088a3aea3f7c8f714ee2ed492f8ba303be1fba47bc18b11ee44dc07d854b14dd23de539938d1a8d1d2e3bd87290e961db245fc5c92525229e1bc865b0c16172417485e51a164d92450c5450982196c2e485e50b92196c2bf91330ca218948e1489f9dde1c2a44dc4c10cb6172474b48978396160a36cc4c10a8a46ea0dec925127206f408786d928f922560c593b322fa236a448d46f0e9716442e344038c4a51d2086d0710c5604343bd87290e72171c81f90950a9a100a043c2fd010d1c2e385874b16fd222e1808d3f15ad1d2e5c18b8b170e133c5c4874b15ae222631288418cb644aa407c26d1aad1d2e3088587060232a2385c74b0b722ea42e48bb9177634fc56f861506022e542678807176241942de877b13ee1bcc3b68e130b0a12bc66d870b173d201e00085c9113e196c17991690f4212fc9a091328fe3384c1af94808e9716e43a5474d8bf6019a3a5cb2f17762ee42e4865b20ca1dec37986510bf6189415d8ddb15bd174e1be836e8b3717f46b183ee8a1b0ddc1e944e99fd24032232c54108ae332429b4423972e4acc5dd425b8a7a18042fd85330b5a45ea0dec939044a25c2074c0011e0502b600092c080bb116c2e9405b8002197c17185c900ce0f3c38c85fb245642aa02cc3650795015e2a0845722f214dc274818e809b41042b94017880a4e0a00ac50d0845004e07581508013119464b40018b360bcc7d5825b0026002402c8015023e46dc000804c802b016412d80170b36016c02b8009002a03a402e826b1a5a08dc1bb80ac81d324242cd405984b6005c6c280090026049c2cd805b00b2015c00a81bd04d6203c11b8377236e166c026866518c203a212dc01704b6166c1ba835f0cca0f4c305857684b7166c1ba801704b602b62cd80a90159096e2cd835f1a06005c3f888970b3612bc84081cb0ae61d343be874b0e52419431588a1120622fc2f4921481d315dc1e9409d8a8a4b0a00bc889002e02747d58001a31e166c730854301d2166c02d8057000249ac6f0889104b621041ac920304d6229c3d9c221259d096e309938e81d34b0c2cd409d9112005c2a1859b0cca004c004858303e2244202ec59b0026002412d4017802e36147d54017a36e0274444859b00ba016402b8017001223dc026933d06ea0c9c3d9860519f613f42a3840c8153198c10c409d9f5646dc444859b00b6015c000826b04420274074880724064314420409d8152027402c8057023607dc6ba87b291133eac6c28d5301fe2224000888b1c2a2242444cfab1b0a354c07f937f1a86222c78b8ca11136210430a862b0b721dec4448729201a236444a4d4380ba015c6a14d858b3600041b2835906be49ac42087ed100d354e02c80570302017402c8057267a1ecc6a1cca119f534f630d838b223134c630493429a07166c02d805705ca340a696c59b00b2015c0f881829a3f181446a4cf58a7a45fa451c53f234d219631a85e48fbf0ecc24980cb056206ec85385bd096d166e2cd80011141166e7d5859b0002226a2cdcd1f1a5a1f7c67a835520ca1dec2c386110b36000443285b91111166e45180a9013a016402b859b03ea48ba696c8a30152027402c8057002600240fa811f245d219600088412706132ca3747df8b0e41943bd875707ea16642dd822119ea0d543c287070ef61bcc000886510821f7c1bc907a9a3f49ac451ccf506ba00044518cf51a3e0004420861510ca34ae316877b0de643141bf8fb90ce64f448dc4d1f86c63782689c37d2265340e118826a8417082c71e4cf98cc24d6a67accf90152027467a81f49a0318141934cf580b2016c680834706fa072c4328fab000233d48af88909a03072c7d5800110ca3f1c4204cf980b2015c0c18d7524d533d602c805b199601748cf4ce18b0e49e266ac4cd1951333e2a18578997f)))) (q (q (ReplayFast.packedGroup 6 0x3f043078adb0a9e399c2dd900b0b7e25ac4e44b83871639dc4b7c5bb0ae627cc4b5c4af1c25259e136885c9143522c56b489b8d8e153c2ad8b9c91170e2c866881311b5211616e8813830e090a403c5431abd1fc633288128f8315149ad452783162ea20bbc17728ae2b0a0bbc37f070a2b8a086c06707320e6c2e4865b010e36da02dc10d1776016c484408785ee408a02dc10d1776021c32d805b06ee08648fd410d810e196c02d810d0b7616e40bb8527277201744f94527a2920ddc10c8b8282ef021c08685bb00b605dc9dc85471a7e062c9d789c913661f044fa90a90a4e27c23e0c5c9257105de043810d0b72016c32d83771ff250cc10c8b89170a2b5c0bb86110316222c535877506fa42a49a58e9527ae25aa34acddb192508a62e486231e2105de176865b0b921fc2086c087021a05dc53a822913ee16f45c38d3f286e2b7c5d4818b1c3e149e9eb837d0ee908a6114805b010e05dc53a914906ee2ea40c58d3f15be1dd41be88448453016c32d817714ea04345d88971020a39cc1148ba910f63a120bbc10d1762021c32d805b06ea055c7508e85043225c45d48b871f7a062c3bd878303b21ab43a7857308da0682086c807010f021c5dd865b00b604345da817714ee0bf42dd85b913f62e2c10c9437006a2eb45d184d110a22efc39d85871c6505de0438bbb0b7616e44fd88a7171504360bb808712e62eec2dc8e151715021e32d805b010e2cbc2dd85b90f8227645928035113650dc5948b2d16562144598949d0e75021e086865b00b6259c29388a1010e1c2c9dc40878b7225bc72094370cb6086401a85470b9247c43aa867d1c3a021c5d98bab1e822e82043d065010e1dec3c284cb0de61c1c28086950bf6019c1be90311e76062c5d34e418b721724720853f120539065c281df0cb63ccc5c18e79031639024b7c65b14d650dc10c8a71006a062c72f48a18a4e16e44b3810d00b622844b78e151cde2e2270ac8491c292e262dc8b889cdf0bf4308808720b6132c9a8496f913629aa293c10d00b6196c53a852713ee16f45c3870b86f60862293c70b00b6196c2a18e83175225bc07f852692df016c3048543269e235428186010d29259e0bb865b00b625c473789250b72259c44d8219286e25bc01a896d03be16444b54e6f8b7625c2086c65b00b639bc59785bb021a1f02737ceb51cde3c9c02d8f370b764ee44fa854700ba528c4f989f11e83062c8544f378236196c9ad936f0a7e151c799c5b917062e143578ad69e4f3ad47378bb103be3c9c4fb805b0b7a2e1c2a3805d29462ea40c58e1e9e4f016c08d865b06f23a145d4818b26de0b7456f4eb580b605dc4b88eb51e2f16ec4924eb58cb60de410c8b8e9cdf196c02d854326b6228475a47c18b72086459241778cb605dc59987c114ee100c1be8e6f0b9239e23e0c177177624240bb8bbb0cb6016c9ad854723f505de3e081771e2e3cac52b4f1783ae05640fc8ec906ce3c0e3128ecba92e019a0bbc7c11d9605dc9e08f171e0650dc9dc4f178b7627d49eb837d1cb53c0e0eb85bb13ea27c42c889f282ef3b2c32d805b26b6151c0bb805b0cb64d6c2a3853f1d961f043f781d70b722e145c0859117053b2e0ac87c103f22cbc0eb8ecb15be0d5476447c19e4e016c7818b3314ee075c08287c122cd3c0e78b8f271e0616e444d8a6b1e5704143eb4f2780b6150c32d935b1e2f2284781c05b1b3a05647398eb580b6150c32d935b13ee16f475a4eeb9d9616ec4ec89fb1d7627d2765cb2f17762ec475dc1e11f8d228645093b89d6b22845c3413183b204c2759c18b25193a8669f8ade8f83061c0c587c117593a561b293a49d0f340c27e480190021942741c5430cba136c415906d1079109672684249ce72eec5cf897114ea184c9a64e6f96660dfc5704c9981423f5a233c65703821ada231c0a3016207d2004c00908ce118c2358c989cd7152c8034e5f94e629bc8548a709c9f0dfc0f091ef10c139061be83309c7749048234e3785ee389632f851c9bd33cf46f44e1f97622e7c8548ba88a3b365432b40d181a20252000c0010a392076000881c89cf0004273480180022002441c001110521f6000887c89e70004279433b80020cea3cfc0010f3d10a60008428858b00041624e1d80024b32342c0010d09386600092809c2b0004a474e07800244926fdc00128cd37c6000942c932b00044ca43bf80020efa6f4c00128bd378600091b49bb7000484e40c58002031223ac00108e936f600091cc9b6f00047cf4db580023a526d4c0012681367e00093528f7b00043de4d95800245826c5c0011dd5361600092fe9ac700047654d5580024a7a6a9c0011aa934be0008d2e9a8700048d742ef80020bba696c00121050b8e00082e2816b000405a402580020092681c0011f75336e8fd8bba999309742f24b8f8b72259a47bc10f020e24e244fc58d213d16462a590f481f7043c09a405b81f650dc02d405d8b92115ca1c922b079217ec164806680b7164407d91f100ba227c02d93b9000247c42e483771c264a2485584c901a64a9c1308e2e80b747c402e865b271634fc5dd8b87173e2b7c30983010e9647c42e4837705da384c94484c901a6016c152862b06fa09b49c2877a913f00048f8853d226646ec26393408b23164444f88f72771017600080b3014602c402e49038b92) (ReplayFast.packedGroup 6 0x71c28f4f5b83d615fa7a4c5bb27d52c06309861516013d0e08791e49e83033c1524f37a31e508c46344b18ae612d425890a69e67151c9344f2781a6447a775c4d90a8e005c70e918c9d8b2b3c5888b1d245a253a75acb9514613ac6307864a9d4b318c1504ea1835e42fa5c3ce6f0cb618942a18b8713293a0e96a81209ce7139470f4e6f873a17449bb4e5f8606046c9b64e539a063902190c3b90641390670e88d49c6713649ec4d89898e12fc6f6433f9aea26346c48d091ca60cfc7524e2d870a2982390c0f30e41387e31393369343075c0ef89a09c2b4a2482a4c63a23e0a925dfcce71c0a05847644bb3898a12f405a41fb814602c40fd4b878c4a0e7c32a474b8e962e1a5d5ca3b0b7a2f925d3ca150b7a2f125d0c9e50b7a2cfa5cec4cd26f51f7e31787850e0e1e0c3a781e120d615cc3ef8c64973716f44f24b958b7a2f6a5c9c5bd17992e462dc8bce971314f431f4b8381060a924b7c4a712dd2e064df9137142911a62348c2e95c7008c13d43c9879216d2570c4c9215603741e54adf83e24da2470c8a311c2090a56ec4db0a7e2b6e67b80ed0a712b6611293da95af24940124ac3807214024f9c03f05511ec608e87b09393151c4e484fd09f6101470e49c98a8e13746818e1d080e140a4b7c4c7016925b625f80b492d713047f48e3e924b38b427e49098c1e153c80548c79cc61034a5a48a18b7627aa448c0ed03251f2e1be8e9482cb0ac43e581649053156c8eb480183de36f23d8c11500490bc60f9835905e20f2a3bbc30b26651d2632e88008e4303ac47d46d18eee4c52367c39501690d5e11a83568cef3c9491492be8a4f07cca32452181da0482227c3650fe10cd615990be81cb016c04c8bc317762b8409b80e5176a0cd42908361871639dc2a7818b26150cd604c805b17862eec570813701ca2ed45cb833514ee0e2c1808361175a016c5e1838b172e20a45d184e122f2336a19ac38b06020d845d68663061e0cd4331941923f5039602d8bc3177603942278521975a4524484444f8716062c86e86f70d620ad494b8ba2856b463c07f867681cb2e5c15a8bad01ca29dc18081330dba1b9c86690dd030e40dc5d184cd28c62efa072c66301c90ad6180861b0316133c86e86f5056a1d821b0c61b0a9e133c3d882b58b0e2efa09ec4cf253643c209bc09915c22eec02d8bc3166604dc5da81df29360b742dc85550a9e061c5c58ba323aa2eb209bc09916662b845dd805b178604dc53b82b50c12150c2dc8b8b098204f48bf42b5a4be3ac42dc81cb29162e2a0f2c4c1027904de04c8bbb0cc203962dc85bb17161f044fd409981ca04dc15a81e501310cd62dd93b9243a26ca0f2c66320921dec3bc87830de61d3c1c583a511b6222c2df818b0a4e27cc0ab896d282e2e6c09586cf03b225ba095c4d90a8604aa0dbc1cb0a1504ae762918e81330ad409b861501ca41243bd87790de63f04374838b060237641d29209066a437469b812b030e062c1b081b703ca081c13682390256128430a85bb0b721d748c286d10b0e1c84a37844f0996142404c85350952150428f8b8083cb0c0482487790dd218541c583350ef61bcc69b820721ba062c1d282bd1bb212842df920903720ce43c1874f1f822e9c2dd8b8303ba1b2a0dbc6f31a6e09b486e85bf1762149c9718b9f09c207940db852086c341243bd86f31a6e09b486e818b030e0c043bc86e90c2a0e2c19a8dd9074a128490481b91f82159c44883610a7a14d426585e728dd0d865c885bb06c21d742b087490da1224636f8b950a4e04cc29e92c314e90ad609b80e500b62ef415a86090cc616e42dd8b8d13fa151c7fa4677918e067a15ac05b177a18543318b990c5e1dec2dc86df0e522e340998a79243a2ebc0dec4cf112106c61ba908e80b307c402c413781ca016c5718adf026e06c402d8adb15c506c6072805b15c62b7c09b85430c122b7c2dd8d5f139104de3318ad9026e41244b5877b0b7216ec36f8ad713924d740de413795b2198c824877b0b7216ec36f8ad713924d742a2935b1489039602d817701ca06c415a81370ced1b3e0c3818b04862e9a33bd0490ef61de43c286f311161c1c46d818b165652a45d3413780b605dc33b8137165d19de2a183d78cc2458c22542b580b62ef45c48b35056a0b740c3818b04862eba15ac1cb29164eea0d8c05b15c62b0ca5081cb03be2b7433081fc826f16e47778b2481cb016c0bb88a10c2a1b3c317877b0ef21e1437987290dd21c1c492815917121e341d284a10602437469b867706720cd403a81b101ca081c15a8bab026e3d841d894a9032e0f5c8298b92826f2c9c2dd836104e640e409b4b89966a318c5db492591421854367862f0ef61bcc02d817707462e247b38b9d06ce34dc13692b50b763bac49246cf9142185402d8177174241243c683a50ef61de43c284a10de61ba4383830121ba34dc33b8339066a06c410382b517562ecc7b083b103b6476c2dd86cf04e52ece0c38b2703162cac1b0903716512eae82487850e0e1e341d284a1165e3d841d88ba98506076c3654ba18cc2016c5de8b352372072c2dc915717192e76597907512e12e2659a942f12e9228602d8ae315be2b0ca5081cb03be16e44508adc93e70e2c824877b0de629c496791b118ea08844b389f295b72b7c4b59149276925ae56e90490ef2)) (q (ReplayFast.packedGroup 6 0x225451441b1802a0fb4181866d282215c40d8835f06ea198c84082191fbe31e21f6c3750cc60d7c17983d303624ebc1f686290952329c7ff8c9b079a07047f790131bc219f2653c4c5019e121264dc375227a11221f6c35f002a0dd41f6908090ff31ac008842f10fe146a0d8c2f303610fb61f693a9064d0fb6361851e836300540d883ed0ae2093c87543ed86ea198c1af83d3036207b41e681c1002a4e546f483ab21920b4485585e483630dd4331835f079a0f4c0e081f70136005430581b10ae2504433683030c4e31e47ef814b068213647fd842907da347263cc627257506c600a83750cc60d7c1e683d30382226c1d581b12132188c8f18549275d06c63619357029d06666588d8682c33e4c21e8f8a82bb05740d88439087a3e320aecf8919da10ec7c3415b98f2057464d815b194d057e6908c8f087234ec6928161033236b20aec15d02be0582653cca7195505866e084391b85057e0b0815f1b3210e46cd487f81621d8a314d3af08f63aac2f244378042103a18dccdd1eba10ec7ab401586be00520d8ccef086e33c200ac01502ae0dd40d88ce501aa42020d8c01502ae0dd41d6860b0cc618fc10c908105e606c4a198e851ffa46dc0e08ff32156026c0678235045e45a481086c7049e17248e480210b1a05440ca887f267a0c6c27c860707e633ec31485af076a0cbc3344d0183820eaa1f1d03301020f8c3634cb18876360a63cccb11c9631e267fccdf01c933064c9899b0ab626b2659c933145a27545198eb3144931e663c8cb299730124206490f91360f2a363cd85235d14ee68084fe89e7151c244401586ea182c1af801509e6243c19685ff0c0600e47f8929d1d0513ce1318014813b020422a9012802b0d7c1ba860b09e61b1c17986630c7e42040d891b7038208d41178231227e32e438c85cb0b9a47246968cfb013a2e3c99e812101da03c400c83bf0a4e152429d85af00290276305908105e613cc1af91b7046206c411a822f19720dd40e0913f0e32472467d85c9013a40348da4cb98812103c1f1867d0b1a4c0a279c35f06ea13cc2b89459060a198c77f44f3a102079c1ba866318aa4e1c17981b10c1618fc118822f1fde0d7c1278f2902220c6c0b384f31a2e404c1df80e922d219f43d290aa89e7198c1a6900f0bf63c1c9d587a509e521fe8da8cd91a0e35ac6608cff193a337465c8d09017a0abc43f4d6b88763dd2683cf5d1a0e39447d28ea31f5e0abc6b5887ea36f15c433183750c16243c1e68603038244fc38c82c10b920eaa693cf751a4e339a8dac3b51f053c1e2d985b5010203a277fc2f31ee5011e0238e8299af335c783843b1dfd46c6023840e971f2e3c4b851a783e6365289fc577227d443e239930e9e53413c8d84ec7a34e3b1a66cccd91e4610ec794406381860b6c8878062a3634d640c05055804200440904f3198d60cb244dc0a1015e07da00acf311c7a3e0c6bc8f751efa00547b646c786ea41541818fdc876b226c36383b5176d392e21e84391c953dcea3d83cc9bab309461b855b189d339601d806f023a0cb2293c6650a4d337e7b98cdf1baa33928d7c7b1064d46868d08f6c9ed3264c0ec8c20836b2c6c0da8c3699bf3da421b8cdea19302cc86451a7887a3b027bfd21b1efd3f761928327008a3f728d0cce708723dd2830d0610659462e02d8a78a30f18940335185a62252448785183958e498c315810f0ef61ca45639053159146065638af315f6062c994517d851e0eda0dec729037936ee29e8dbaa1331384311851aa12715146d890932131457e8af8a12a2f7151ca51517789b24e0a8b8c07f00f64cfc15251678972061286dd48b21b63f6a6fcd3a11bf14586268861ea2bf0dfc818515b9c0e17928abd4931f8d453e30a8d2a90474af4411514b9afa0aa2283c7830e9e1e0438b856b0a0e10fa89cc4b5211544d689b8b4c99f314f467c512d84da34da894c10f020a2562892c9cd11b2273a716ce2d1569448632d935a90ab0ba442a51159f6e09aa861c65b0bc942c602d8b98a14b257c2dd8922a147271c2dd8ace90ab0a841548fb710a94286260914aa1370de4a194e01a13638045b54db586b636d27adc53d1eb5427e32e857ea13b19748a250998c461d223d0c6610f4118863098620a12318649834e339c6604aa56fc66515bd3f6e2608fda88a715042294bbd80b62ef2847c4dd222908f624e823c85170abc1454e7d9cfa16ca362c0530d8942262a0947ea10b030ca294db58cc636d2140c2d30501094e1ac8252a10715048bb5075818e460a838d2f7280941b631b93b6884f036c2134241848208aa831c105129d41860238c6aa0ab20640a98307230d41060468f2ca07f0fe493d85c7182937ce0458df2a07704a4121503987fa0fec4bb48e58c0a137c26e8d550651029e05388e4a06b406c1b95033846a011c19650238f623554196482390462d1a809c3631b0a404a810c35f06ea181426f84dd0159407e5ac90531699405e46c8c14a0271ef400f80aca00f18dc1504fef846a045c8d04fed86ee0b942274fe983b215ca7f1caf7226e29427ebc6130c2a2bfa7e9c3a303f207227e8c8d920a6306a234d09108d13eee2dc8af09f6318543088b189f5b003c116937098c70ddc631885c9f57048c6f38e0495a34fb45684b018c222c027cfc69329613d8630285169ebf) (q (ReplayFast.packedGroup 6 0x16ec6cc824b1cb60fb26e1cc431636313c5ba8c370a9e526a6e0cdc10a7616ec2dc85c71405370629d85c71b5b50fc5ea41cd9c0215cc4cf8c45180607346174d9b8b7216ec4ed474b8c5a1dec394874b0a7536662dd8f7113b9219643284829b0f1b1c4b14d859c02310c58d8c4f16ea30942aa8dae9ad735ac5ba4d8388d244bc2dc8a049aff27541c48933146607840264d6f8f2e473a6b5c5bb13d135961808ad49a7716fc65f4d1f8f7a215433a926c99830de41544caf935a258c4cd8cc1031643f264ec9d513d229040eb8dae95bb269c1fe898890ff3b5c76e843d19a10c1e8c684fd1056137c43f8153245d06660cc8c9c8597182c19486050bfe180c182830713fe4eac165802508a201ac56e8e0704d63edc657824881df12a40778d1780461f42684ccab1351341e82a91b08077005401d83a306f24fc47b34cef884233bc2044cf3a0720fec1fe894d28622cda4a6caef129a509c5624cf187160e145624cef881e17ec4ff4ced815e140243fc3a310fd339685793c309153316711826a8f5b33143d68ec099bb25342dc894e996302cc84b4cab8b7624d264dc72927de1ef42dc88d916760e145ec4ba78b1a27fea1d88c6930f2dc41bf8b1690ab21549de491d84c633ea42ac38b288120fe2c3859882bb301c0ae8bff0a9e304a40cccfb02e51fa66048bf724ba30023a5c8d920a650fc5e5453b974e16e42dd89fe890b337c0b9d3b90e9505766038b511826526c57c4097a73e0a8201dc0970e1a00ec4828305090a1fa40ae8891256a08c41748485123a404c6f98905060a1c3400a83a30cfa09d41df824904d605cc0b481c885230a4429d8c0c8fd3025c11882e9256a0aa401b91148a932d346e58af6812f025c3059435002a0e8c2a493ef1ecd152600a81370076025c2a4840907464fc42dd81b11ec51f462c684588f87182c5c447bda77e0e1496e4549823620fa242c23523a10f8e2fd845882bb326c22980190f79025e04b8235045e0f8c01d860b02ba027422c86030bf6163419389870f7a01fc03d85b50bb212120aec015012e08d411783e3074600ec9f887c30812005409b8235045e182c22c93ab0952404c22e8549069e098c0ae47c38b1a1ef43d1c7e90f450cb62dd92a90b72272c50283611405025e19283050c0617fc302803b065a045c08880968a770fe41fe8be285230fec1fe8bc6812f00541d184590a76362c04b93f1052111be2dd8c0285233bec6bf8f8b052211bc2cb8a068a77182c04e82ca87c700ec08d87d1045e0c9c30185ff0c0a182c29d83e305951efe4628c6b20451bae2dd8a408d8f07640eb8b6e8417269c07ac5bb126502be30093ab1a0501a64d181df12c500ee057803b00d21f0c1318f30815f02bc00a80a5013607d41d1820b275a1bac03e8d75279235bc3df40af81ea0054057832d064e08d46c2822f0f860e8c363933d19551b1e19383070d8e054a057c7c320aa46c4057860b10aa15dc00a83a3103235d4655d3c91ecd20663e1905510aa02bc25f8fdd103218142ff842f0a2d215600a81370f86415467d885508c610ba42ac581015d20fe68f83268fa73e4c679843b1f1d1f0e05785430c1645fa3d6c4391d8502be00a81f9015e026c053803b04164eb437581f90f5a20fc97d47ad8f5a1f0c3e983610f7d082e375807b00fa328c9e48daa815f03d4057416182c233ca07ac23110a903be2179025095202cc1e440af81de08d405780f5002a07e41d182631aea0974127820a8d8f00842c68121064e17fc22c83e91ec103d63058fdd01ea18142ff86031b0a054c6558f60815f03bc13180ae87e7175c2d840df9d8e3312057c0ef045e08d4363858d002a07e409b80af08b20f8c22a8097045e163422c83e908aa005409b8021046a340c1f980a105ea09ec06f85d91e0d0fce1d18d7527920fca22cd3030b610fce2c683f302ba116426440af8b1a00840a780af013e02c413d88c70b6e12a426483e319f5082e5f7820b129531ae010853f13cb117467b487fa7922792077c01503f2182c19683250c0a17fc30183a301de31ac8308039059604dc43f8819085a35d49e48f8b19e610e47c7487f90fe145a56ec0af04f616cc12485db04d527964c68f9481df0c9419680ef060a1ec456e8193023a180c2ff8605002a182c165845908aa32c440c8fd31c0e279405085cd19ca16cc6ad826a93cb025c1d1827b13c932c630583250c0a180c2ff82cb1faa0cb4077813719ba027c6584cdd829e483a658c325060a182c30286030bfe0b2c1f18ce50992337a4f2c1f91aca2fbc4ed85b913c932ae1f482ca994f25fc4d34add88ba2b720dac1b51819326e229854123fe009263cd10318712ff661f8b23112a304a471d3ab1105231e22a85b68c530dd47c143e58b722faa1bad283287a4b842a58c2c86bf28b42dd8c3684972484496892b06c224d201dc03b00de00e4196401586be420400a83751fe2098c19641b187f60ff44ff401583620d7c00a83750c5215c412587f10c1650d4313830307ca3f7495d43e5a96a0f94463424b802a18a431381b10cca092c1e08bfc849718a40d8866506be00541ba860b11c61fec31383030ae20dd47ee824b069918a61ba835f03620bcc3f8866507a607ac305913f06ea06c41af866507a607cc0f58c9b002a37a41e690b707550fb649689d11426) (ReplayFast.packedGroup 6 0xe741238348866f08bc27389e51aa90c7e40e824525e6087a18ec34d060f1f1413542b781d200941f885b10b6e175413d4273880a0fc427990b520fd079630986111845078e2739178835752ac1838fb882bb05740d58355025e196c2e480150c16096c2a1917f04960c7c42085fd0bf6140415d85b11bae4c8c98c41ab82ba06a61aa812f0cb6172400a81a90432151c18f84fd0bfa19420d4c65b0b9221042fd82650bca1e9494484c901421e4a0aec01506aa04bc1b18261056e06a43f78b01035607e4700815d1d5a319414681e3125d06ae1398d9a83530adc00a8355025e0d8c02e81ab1c0207940aec1a902b907967e3894f15ee4d9c58441ab80ba06ac3f785bb13c6271c49189e11d66277a0d5c05d0fde2c0431787850b761c1c0d5915f139906ae2dd81ab13a2273c35a8920835718bc3c287070f061d3c3bc86e90b761dec18081e51f8e372c1bf81bd26ea0ce40d5807707da0ec449582af066d0bfe32d9112856f00541aa812f0cb617241b1825b222e092c09b82b728062c04317877b0a761ca481f42b7960218ac3bd8729160209cc41182b70b0e51bc5658ac72766252a15bcb65169e4ecc4b04273863a16e42dd837f1395092e2608c9e83cb0c041bf920883c728c475d89d283c3161ca3741a9969a041c4af415d959e3ef43bd87290fde407a09cc92b11b224a2097c15d002a04e4097803b24da0d8c9e4866119f2426c3e087bd020e326c74e415d802a4fc409cc12f00760d8c305813902ba07841bc8cf9213650d412581e312fe06a4586936715f1078e4d381a9163507860ae81e10dd6313a0f0c15d03c22c6c2dd89d483c3078409c815d025e06a6180861b0ace075c1d982dd1b5e0bfc15b87010e06061c0d4818b09420af437986ed1a6e218410385610e8242e413985bb186e40dc61241e180760d8c105815d827204bc330803b06c6078495a87c104da155c327815d19b9078609c803b06c607840f1895316421dfc83241e3a85e34220f0c13900760d8c0f0815d278d078600a803b06c604bc09c860b03c250c418e93fe83c30794a1a415d83ae112a09cc12f002a05745ba8ad30602078495a8cf9213609b45b38b51026e04e41b641e182ba00546b5415d825e00ec1b1801502ba25945bb8ad5114233e484d8b69112a2d4a0aec015025e19840ae92b50f8209b4679415d802a428c00a803b06c604bc8528deb11b6062ca0b815d030e34dc136831d0b7651ac4f0415d830e2d6481b869e825f00ec00a836302ba08c41bc82e9256a44f4660826d025e49b43188987279209f40f1838506fe0e0c1c0885f10b607843c187850e9e1c1c83587430ae50cde0f084b10fbd078e4c393c90106078c6b28ad51f7a1dec35686f306e6061c9e4886d034a062c0838b6904861ef20f1c08320921dec3c186ad0de61d3c64e808d03b2068492981a5030e0da442a80ff020e0e2c8ea9181211e37c2097c15d256a09b413e803b002a0d8c0f1867918922c5447c8b6f134623f430d8fb90602382437a86f90de61bb43cb870126ea0cdc81e8f2507660af409784a1217d19e60f1815d256a09b400a86790de2372c58b46f1802a057495a826d03c619e413e878d074a4124250877b0f0a1bcc38383b30762031c15982d90da6372c1b8884b0e5d19e65b88acd0c9f183c33c8d3683c700ec0f1815d256a09b400a83631742193c4d68b2303c21bc47dc464f8dfe35fc0f083b30e021bcc69b864e8dff35fc0f083b30e021bfc38286f31f821d3c69b837128d2214c5868b03030e47526bfc9511c1e52a25d0cb7515a62df430d8d370df21e5c73b864b16ce16fc65f87a98b722d0a0f1c15d256a09b41188379007600541b18ba11afe078c2abcdcb1f762c720f1c27d0f1a0e9482485570ef61e14379870707660ec40f081e305660b64369907b06e21ea43974d7f99e62ddc2dc8b4499e741243bd86f3193b34dc14f4ba184da2e845fe886d1c352ff682487850e0e40c25d0cba11aca2b54a56836c97431e341d290490a9e16fc3bd8cbf0de634dc5654987930e0e149f24a059266393c512494d934e2c6c7278c24924f16e4292c5bb1409125e2dd8a32860f09b40c3946a82bb00ec00a836302ba0c1a18ec5bb0b72366ca138926860f05049f883a324ce0c743168779060e125c2dc894d11164aa224bc137081233cc7c5431d9c024fbc76291b917410c1e1968e5084972ff44d6415d802a0e8c01d8363026e03bc183926d02ba092c12b8269237a3e3c78c87d30b4617647cb424ba8da36120aec015007604dc1838dc306c603bc0ae8637074649b48de81f904ca095c134831d10da361c12585bf0bca12bc2dd8d7e849746f430b858724da4bac3c885bb049632744ea8a2d0602149218ececf1d5e331c2d1843b1daa1764768415d802a04dc183926d01de3a0c00a803b1b8649b409b83a302ba0ff47c58e5b08f609a43e9430781de00ec1b180151d460c7418f830708ae07e41d193f11da63bec7c78f9104ca095c436948700f2125c7a78f19074a168c91243079c9618f40fc8269060d3a8e751854101de396e00a803b026e0e8c30593f11cb53a8e00a803b026e0d8c7258e5101de00547a48e838a8e00541d1803b0c16396e134834f0fa5394670093ef1d8a46e45b58b631caa2dda725d267026e07e41d193f10c5e3b4c3bd8e010e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc09c8235045e0c1409b815d002a023c05780fd022a0e7207ec3ed0c9d023e182812104e604e411a81370606057400a80ef1dde03f419190890a423f740fc832f049e098c1a3833f260a023a07ec15d002a182c11a830319de3bbc117904f0c6e18f4131825d049e19e4327832f03f203f42e685d904f633ec245900d076a023c334930517dd03f60fc824f199242d46948721199603f40c88346824304e41178305046a0484057813702ba0c1c053827306060054077840b08420c8c08a94330f7e05cc375891d0b7e4a241b48f068243057409b830502720c1c09080a7846a08bc18180150c16189c471834d069216340a580a71aa90486139815d026e0c1409c8307045e08d418e83370646005413180ef060604847ee847500320d1c1a69305201e17ec22c85b308b617646de8cfb1aea2e3a19bc30502720c1c1398137002a03bc23a815d209e18f48ff822f046a0c741318343066d11d62a490490ef61ca423a4337845e0574827863d046a005419b84e7090a16cc827863d060617ec29a834c890b01048e2900f15261c841a344758a7637040b983f907fa500a210d04f0c7a33b2139c139046a08bc09b815d084209cc18281370272057404ec235045e005412784750646044404e864f08b2029ca094475a09e18f433c864f027e1ddc99683470bf64c140e2900f077e16ca139c137027208d4117815d04e6108608d8411815e0e72205c40d1192362c3e8435786060054a1590eb028e1754123811109ca3d4407e4273827208d41178273063a03bc13183438bb2206218ed003082211d43e84307849e04e2139c13702ba04e411a824f04e63c1c2d985fb0eed09ce09c815d060a08bc8078143a562152209cc305026e0c0c0ae860b2312390c31e814306ae04e43138047023a0454139879f00fe073603d80811e0e176424340478c4e0c0c72191890c163ba418e83070686176477486270c7a073404085ad1106011c91c4343848e16cc2da8561098a376c077814d0d2104e61ab8143026e390c31e8637060605748c48305002a04e408e811507da03bc32780e9048a087c1a183458b5e176c2ec826b215e121a1a1c3270bc6033209cc357028604dc721863d060605748c48305002a182c774830702720c742fd85b30bb2341c6728cc5091504e677483070c7a091c1a185fb027216b42ec81cd8c7a121c83f803f084104e6844871301fe16d42b08445010212bc5d984c11f964f0c0fc862b0ef61e0c394874f0d6e07342dd81391aea071c78585971dc90d0e82a90891fd63ba418384590b66181c2168343068a176468390db091607e48578e231aea2fbc67d895486af04dc0ae918906060d5c205811d022a36943d180e8881704dc1ab86270286390c31b830302ba462418280151dd24154183831d0de21bfc38185d90b96180482a8ee9060e12348cd87c5085e41542058484891b12349e992d88e0716d4a2a85608dff1c9422c85b30b963a7a18ec303069a443418e46f18c7a138412384eb0a6a466a376d189022a04740748e430c7a0c0c00a84db18d61ec4122821f04f21bc21abc13702ba46241ab8115023a0054182814307da03a41818e430c7a1bb401182451ff617f46a846f189d60d1c7a382428ddb04dc0ae918906ae045408e8015060a050c1f680e91c8618f4057802520e61162375c5490aca11a42dd8d828a934aa45d54357828604dc721863d060605748c48305002a3ba482a830708160d5c00680390dd6091c2a485d90b6616d4a2a860109d64cac29acf470a691bae98a826b0bf6176c2d945498ac2496440c435782ba04dc8c4830506ae15222b0c63722390d5e09b8e430c7a05748c481431c9a04820a1c1371c8618f40ae918901fe0c0c18280150c160d5c08d8111063e175438985610cf203a432789ff048a087c13c869f095e2ecc85a84c1028633bc1a384890c560df4222877b0e521adc3c6898f08d246b41da46b79fa21fa234fc69f0b5e103c83f469f8c7a18dc2f28e2319de122a33cc01d081e4cea327c0e913fe00922eac35706060054305942b21d6029c12280e911051586182815d0c16005409b83032312390c31e83570236044418f854981fe1c4c3a543079ab6403c9918307068d0c7e8ff80e9063e17f456d845d08b60094122821f04f213ac1a387c50286381c13544eb9ea214d2182c889026d0ade721863d2312189403391f10b920c0c00a860b06ae046c0888f07056e356c476802320ce240c27541378aae0c14097801523e2196c2e4815d19520ca4192863d026e047408a8f0701d2356c2d883270bc6444c21680cc864f17949e1826a826f1fbc82a8ee901fe240c193813701de341c6728cfb0bc61524135826d28160f8e3a682ba864f196c2e483e3108217942fd932305750c1609791f102ba1584182811b11ca32a43ce83268ac31fbc0974305860a155e09783f1845e196c2e484b1057617ec32843e3908251541f14305825e00548f885c902ba0fc4007801f00460c1478380ad065209b431e80ff120604dc2a4cb010c561dec39485570a92414c80b45578b7636646e5912489e7196c22f913101621ada036c06d01690fc609785c907e20ca408b81111e0e12c6807913287e317fc3018ca087db029405393ab02a24caa1cec79d209d0da68b6878e863b0c0c1a480152312440418e43398c4a) (ReplayFast.packedGroup 6 0x1d0c3c9815f03ed1e4e01d81230cc6023c83c88fa8e8700ec33182f30e860f3c091854927f2179462d85768e8718f469983c502851a96352869e812b1d0c04a478f8a924fec182888b269a2942182c5b90b760c123bfc36503a51d0e3a1875da51245a23a5d2890bc91d0e331853d03d615f204ace3b012914660f683ca88bb499c2a4900b1196249c3d34155848604a4470409585e6198c0af874b012a07dc1e7863d0e850256179875d0a7a057c3a580950eee0f14786845d0a32055471e92b12642481a3bbc66329191d7633190df0a7a18fc2fb8269081216c42548c850132314c3a6c43919051d2e179866306ca01641e887438bca13248748f0c82bf102405182f30cc6023c2f287a101b6035c57083cf06ca18f4836809901de1d0c98f815e8e8748bc9fd4741937a26e485489ba8e5f26bc4e089b9136e0c042c38cd48e4b1c148a490490ef61bcc36f90f12216041488447219b4e43547f980cf1a5d1c369ae89768e0b0c3c6f38ee28e07182440346ff94fe1bc6733914d12111bb642e826d20921dec37985b91a6e291a375c5bf1b2d1b662dd8a0c8d6f303c90889a88d4b41243bd86df0a7616f4541813315d51a7e50a89bf0266274a348c27113a51a364df85bd150519e689b8aba8cd318ac3bd87291b8119666d685bb2559181e2dc853b0b7a44dc4df45ff89ae475a2eac4d910f917366ee841088db11b40d2459b953652a452e45218a422d1a2abd469230a2a3a290c7850e0e1dec37986df0a422fda29ad1630db514868c28a8a8a03171c8029137153113ce54b8f551801139e33081cb05163cfa25cc4f50b8e040a246d48314d107fe0ff8180890b166c2d8447586b2435222cc2f307390fc626c918d124a0fc2208d18f1cc613641f8ce1f023d0fb61ad87f0873b07c4a06417f83e2051c0bf43639f063dd47be8ce708760ed21abc377055212e41e94355a602284a1a6cd3717910d161fa931a868707ac8d3433f83e60efa19cc21b11da4c8c1e54329894e464a192cae714fe1fb44bc402f805e339c115868d0ec90c8e8838cfc863f168c4a2417787463d9c7ba885502ee1074568430795d252ac59e428b83d207bc1df417d82fa3d2a001c2030516000a182c9cb21ba2832181c66517110b762dc85bb13950b2e4e985bd15d509ce2ad8235814e2882118c021003e11642d99455058209ea117cc2d06c22c0a0f0c2771cf906a62ec8cfa825f16342e484f31aad048683b90bb0eb904762538656822f108c7b64115942a284450b8a0f03c104462e4871881fb028416f82c91d4a0a9423f85e481d3077c16e40d190a22b22053c5bb1725027662181df16e9023e0688cb70bc9011e0ef8d13076500ee0d4812f011e00ec1aa8ebd02420d5c0538046811f00ec0d4812f06aa3af4090808f0c1603f40748323286a0274844862881d303f401d8121002a06a40978ebd06060d54047860b1c8618f408a8111022e0c7c33c864f01d2008c122821f0d3e12bc26091b106ea3e8419f85971e11045601d81a9025e03f475e83550242023c84486291a0e436a07ec03b024206a40978355011e413c8c4863d045e08d433c8eef03c618a2056c41d12e500ee118811d022a048401d917b035204bc3138ebd06060d54047860b18b211d201dc1a9025e3af4090854706060d5404780150c1608c408a811d023600ec1f680fd01d211d4011822f048a087c30680ad04da18dc6578345064e178c66781f906ea1b1c76f4231835204bc1aa9189045e08d420841b5a64a2f0a0d4c1210352196c0da823106f2241417494190c060c1c15441b5824206a40da8303067209cc5828f3d056f196c2e491f11766456a139c1a9036a09cc0908303067218942e491f100ce0e7c1658bb31c860adc2b0801306990b2e32d85c923e22ecc6644273836a06a41f89188836b1fbc090805d05960c141398329022e044400a81210352023c30585c91952155c33e8f07064a06d434f84af0b7628945168c7114650ca60d48328867f30dc6128c7118850b2e13981a9023604841f882ca860b1b640904273802a023c19f82730b760c1219fceef024106d661b8c25036a152c62141b596ea0e740da4305868627a20d4c1210c1606a4118837922420ba41548d0b08f212042e488648353048430584850cb606a42a0887b0c7d06a600a808f02420d541b181a9090a424c19f85bb0609121600a836306aa04840478eef00ba09cc2dd8cb28353048477781a8860b275450c89e9126628b41bf8894826f026c037403b8076136c4628c6b022a35543764121826e048401d8ebd060911d6074847488470a4421144759ff6181c12280ae88434fdc6274121826e0c140908904881730948298c0c873b0dfc58d436989561942194c70d1952155c19443498c0216342068500868727545028a32867f2dd47008c370d4a2c6a19bc1c10ca909ce1398b74826f0994130830519820d5409781371afa0cae2e490c2826f0984182837906aa04dc097431d8272258a183c5c90cb617941a885b0860b023c0a04273929a310a12ec5b30b6a163422f4191a0f2071432a413986fe2542047c139011e3af4453812e8273023c75e812f06f208c409c85c90cb60ba48a585e482bb1964a424139811e3af40978379046204de19581218bfe2102047c139060a04dc0ae808f014f093c053408f8242)) (q (ReplayFast.packedGroup 6 0xd641a086f10e4a2a9a1a0c99f155e1fb45884325814e05cc09390490b7a1e0c518874f13ee491c2a78e3b145508561b28caa83ff38bc01b885d05e6369c86a872104d6512410a81fe860b16e40538524836300ec196417f80762a120b9c17302fe06c42dc830506ca029c5f082e506ee049c3318e2f22924a741ab8bd9039651248cb8be91cd62f4a182c0a705ca0ddc4c087ed15e238bc150827386b21c820d8c54902ff198c82487791f821dec3798173024e16ec2dc817f10ba452413681b1060a3a520d8ce2f10ba0bcc331803b014e1c841ac81b10de20c920d8c60f269a25ea0bfc5b905e641243bc8fc1024e029c49387e10fc605fc4f68a0900b203bc6ee8a010aaa43948ec841d20120e3c24a8f5882ff183c1dd4173824e00ec0539401007641243bc85b9065a3f0433182f31502452437f4127824e0d9417981b102fe09cc1a081730a9214ec82480ef0ef61ca4087920509e2414c1fc84cb1a3a2f32139c12706ca0bcc0d88663007609cc2a490490ef61b7c35243419c5e211c6d38037289209ac1a081808363049c0bf85b917d218ac3bd86f30e5206c442e8847067f09b4182c37d18e906c62dd81730a7606c4902427386ee38bc62a830482ff029c01d812706ca05fc5578abb150629d482484b30b7a1e0c4df874f0f32369a0bfc2f3024e05fc3b482f30cc6049c1b280a7007616e41968e2f15022a2442e88471b4e033c1be8d43012239543d290e9001a29fc3008f3882ff0d9401d832d10ba211c6d3814384ea3402093c143024e0d64053803b02fe0cfa0a1c12706b2050c01d8faa828700ec0538e470ef61ab42dc8a81127629ec196810703b245d47174127824e00ec0a18de711ea351c57b4143867e217413685b9294e41243bd86df0de6050a093c03b024d05fe717872110b9049e6f180a70c5a1dec3c186ad0e9e049c55789431506379c0ec846d0ae5049ea0086ed0659029e139857105e60d0c1a6839d072e3984093817f0e2618ac5c0853b0ef61ca4053417f85e60e741c9839706fa1da495482f3074a16fc8b487a10f4625b2093c1f106b205fc3fd8e7300d6049a1a6c2730ae20d0c1dc8f371a7e0d341e7868c869b0d34139857107723cdc1a183cf8e260eee9a693fa877309cc1a183590ae2048c1dc8de7081237fc19f8400877309cc2b8812306860d641a68e0515b23bd21a6c273068615c4196434386b2199443a885d06ee4e946d38527072a34bc1df84bf1c250cfe9fc8d470a750cb62dd85b913690c7e17283771c5e0c167d680371ee5029e05385bd20a6043c541427385e609cc43a885d1c5e0c1411e83430bb2160211ec8750cca08f47094305860a16fc9338fed10ea18ac18f837d0a160c9e0f5833e863f1dec37986df04da00ec1d2879d18ea1e9a182cfed0f120ddc43a82f30076384c3d084bf1afa36340488011085e499c7db86650c561dec36f9433060a0f3c16486bd1b12039474c922f20721e743828942860b15dc6468c6118e60c7c642427380b21724139805885c313f449284fb1192047a166ca9120562bda139c2f30cca47c4088823d8f4212fc6d48656846b136c63540878cc6021a0eec5050c4107262c688c6802f137400b41b9837208f20c7d09d1329057e1768c62821b47c40864153821e14c20a1c70d24220d3457240958a7e10944154059812a16fc02c81430a92057c2b24143812a050c2a483650b7e0bcc1d2837d272a1dfc1e581ed077d050e933862b0ef61bcc3bc803b031e204c3c74059812a050c2df82f30076054c02c837d074a15220a9d2670c561dec39486df0cc607243ce81530aca36b42ad812b046907269fd85b905ba16ec3f689b48287025417986630286016416883ab0bb23d6a0a1c03b24ce18ac3bd87290de61b7c3bc815309b620f40c3878e812b050c04a837d039215243c6815f82be09cc6d6854f14610726933862b0f061d3c3bd86df03920d940a1809506fa0bcc331803b0a92023c2f2878d074a12bc944932103ba055434f41dd894200ec49385b905ba15cc2ac89b514121f8c3f0902b03ba06742e190a71acd07260a1809506fa00ec0e492670c561dec36f854927f61e340af82730d221a32139c9270b72153c501415f8b76057c6d641c98286063c17986630e9605520c7d2670c561dec39486df0076054e0b9853b27f2054c27a414385e6198c0a1844f03e24d7a0a1c143012a0df433192670c56063c3bd86f3039238cc2a483050f1a09cc6d6418f8286063c0e486090a8645aa0e4c03b24ce0cb404c418f82860bcc04a866307760ee4047907907560b3419387ea8287050c0f8877682a7152429d83fd0d49050e29e80950cc6050c0e0857c8287025429e82f30cc61e8c2f287a1097e350c05a93790b660b34190860105c220f47e6800d031d02560a1875d05e6050c3bf80950cc607ac1e583cf0c7a00ec9338099065a38cc33481c9106e11740a946699122064c22ec01f001a232467643058b7216ec40a8304865b4fec315877b0e5214ec33493f92422236498e414385e6198c3c98143012a00ec8b484af0a92499c31587791f821dec36f832d27f611743468dad0d22057e2a78b948287050c0af47a7807650023cec9a9157609c458e41438a8618246f7814282bf0bcc331815f0f270d9402c83cb03da179426480b30e8743a41e4415f812a) (ReplayFast.packedGroup 6 0x294457f8b1d04b60bf458484d1031614bc1b98445101d0d0e2a1838507ad081e18f85bd0452023c7eb862d0f0a1c1c3bc86e90ef61bcc7f1837f1f724dd41d983b1040e076c8a8429f8cf2303a114c059011e0a7c114803b14c623d407f882b16c6062c3ba837d22664fba18fc03b063e0e5c212845b0c4e210418f8343072e023c212845b079e1f5c0828ddd135111760ef94a088b71fbc0478059079e2c7462281df27de46e21cbc08f00b21094a49831f08b60e5c313884088b7023c02c94931f8e2942227cdc5012910961a1805905ba50ca1cec03528650d0e02c808f063e0e741a18607006a45c421283cf226e303c737865b1e7a2c1417780b50552034c8fa4425955e524c70d863106fa1e149eb870729522aea1dccee720be43fa1a1c39d063e0d0c1dc808f063e08749f983cfa0920eee3bd87850dbe1bcc38391848773051c047821d157652840e5944d25d90e7618f85bd077244dc047853b073a2bda1dcc08f14a226fc1cec615006a18b43bd87850de61c1c83d4343811e048c6f38059068607e47008dc886870d0c18f808f073a1c1418386b6873b250c18381d7072f528455d43438246023c6f38059063e0d9c1a183970fde1ada1cbc7ef15750d0e3208385074637f218fc03b00b2023c114831f16d60d0c6ee8a63159e185447880ff10562d8c3f7835786c22dda1a1c059011e298c795895e863f08a43048543063e00d48bf4229807608a218fc059011e2e6a114c059011e08a216ec03506f508a689a8a62843b172488b40a7883a3e62047c03b011e01642dc831f0452029c16e83430a7e087431283570c4a39bc033812f06fa09b463a86f50de61df4380906520622f721abcb3b00ce062c5a0837d1e760d3680d9064843b2d145f08bd903be08742c889811bba2f4a1a1c0a71112016405385b904520d0c5f081df069a2f642c893551e262f4a1a6c5b904522fa417e923720b50d0e4448b4485bb01642dc831f014e29641a18a88811f0c7c11485b900b241243bd87850dbe1bcc383808f05ba0d3431e853f230a2cec0c582e926e6442a1a6d0490f0a1c1c3bd87390de61b7c1a691851dc62cf459d80ff10a2463459c434da46e3b8a16ec2dd14b10c7e1a682290b72029c18f85430c1201641ab839704eb18b43bd87790dbe09d487843978c2645fc183803517a50d5e1bd8d310db10d362dc822920921e14383854300b20a8c824877b0dbe1de43078a591dc609d687180ff0b264dec26588d4845300ec13a82290b72029c02c834d1112529a1a6ca5928020d0e540862503be3b2a13ac2290b72016482487850e0e1dec37986df04ea461416ed4a9150108a62dc80a705ba0c7c330913704522f221a0c05b17190c7e54483078c4a19748954305821e0c642cb904a85bb16e402c827505ba16ec82487850e0e1de47e0877b0de61b7c1c294a1230a475c87f83a503b6073c406880b14fe157485e42dd8a7a41243c287070b72016413a82a38cc214d213acb371e1e2962114c625225505ce1368996825f04bc15d40a780b2029c2dc803b045216ec13a86150c5a1dec3c086df0e2e450415182dd02e6016401d822904ea185447886150c5a1e14383877b0de6011c18381971f8d0b7602c89db168a0ba42e4865b0bca2d042578b250b2e3ecc3f78b388547016401d80a70b7208a413a86150c5a1dec36f91410f0a1c1c3bc86e91f8223c417d85bb0b261db415183891b223c948c892bf23720acc28480c71e0a4daa151c059167a44dc59b8cf11116395459d427580b216ec5748ac51396077c17494a115e2172432d85e515da12bc832823b8af61e0a114ca59148e2a0430a81df0c5a46e43c283890e0e011c544417380b205ca0ffd23b14fd029e02c803b014e16e40b985c904b6445c580803b00b218b43bd87790dbe1bcc0d890e321e2164c07f937b099607fc46a935d292a2b920ffcb3b09a22ce20d8ca59148e1a7453f417395122bc48a78b44814f0164330803b20921dec37985b919e20e942df80a704fa0ba42f2817318ea3cec136818705460a842da85b306a218f43dd417399e241243c287070ef21ba43bd86f30c1e29645238a85257e112c9ba8fb9018e08ec8a840a7a0921e14383877b0de61b7c01d808f865a16ec8c289da80b3016469f8059011e07fc0b980a7036107fe1bb81fe83630bcc7d8803b0c5604443bd8783095e1b7c379868d05961d3c81582fd1d6a15cc0cb85d32265023e0478d3f00b1023e053805902e6023c17281b0824f049c557408f9f6200ec346862b0ef61e0c36f874f024e43c401d8de701fe0bcc32f85c9022220ac04784af251241e42d0857283ff197c62a8365063d05ce0b982e500b2029c0d8c85d1c5e197c2e4811104ea034c944869482bb116c0ae4173860a016417981b11a7e016c2dc85bb05ba282408882290c6243142c384af1402165c2839212824f267c1388b1080b305cc093805900762aec2a4837705ca0a848a48c4d04da30e417e9065031640d202cc12702e6029c0ff8bdb00b245245ea81558a9e40242b284af0d4501660ff8173140e00ec54180a717b641243bd834127f60bcc82487791f82198c0b9812700b21bc43b481551b590d0635681d9020a0c968f081a483ff0c94053834106ca07fa1a0d0490ef23f0442e826d024e452471782f30cc6029c0b9803b0e42))) (q (q (ReplayFast.packedGroup 6 0x1dec37986df0266085447a8f25075e139c9cd4215a30a2c3a099cb4902662b2a0dec7850e0e1de47e0877b0e5206340de929114f2291433b8a56837b1e1438387791f822a5c52d8677149106363c287070ef23f045568a4d0cee297a045c849098219842a2845708024034243804301160a7414c85e528d637ec0c683be828705fc03181430cb61c2c0bf8143286e016c2dd86310ef61ca40de8343218a016c318877b0e5206f42e485970b26484c17f8501141e28420dec9b7252226ea0a1c06302fe06f4236862d0ef61e0c3c286df0e9e1c1c10a8547028616ec51a89eb138a275c3fb87f9248a40c40ef810111ea431417d82b1070e03fc0198593044646343b689fd144e49342b984d30aa644e20a1c17f042a06f423685bb2106018c31687850e0e08a43c1874f0ef205fc1aa88f5218a0bec07f859302850d564e889c7249e273a114c9af136248d44de4215842a16ec50d91371389085603181bd08da18b43c287070f061d3c3bd87390e5216ec10a83d70452277491a8a12845308a489b89b2845308a41c48f7084530ff47b88bfd06a908560bf854108ae085480684870086114c207421580c605fc2ef837b080106f6307861509b9050e337810d89961b32031c03b021a1824031817f0223151c1bb916a821b018c086817f0dde05fc1bb86630802050c08a86150221045689b8afa8223050c316877b226e1bcc36f92e909e608844b3410d80c60ddc0bf81430cc61bbc6f18a55152e18b43bd86f3060206f455690290bf217dc4219415030e09b41b9408790ea13041148e1280c7021c088817f00c604342e485fd0bf616c48b484712705018e0bf8ba70a8e050c1d684dd0c2a0bec2dd934b0c5a431447a87810b2e164c11380ff0e2e0bcc10a918d013228fc2188a27083a1d9c2208f450566018a088c17f02220454a1b810d0c4616ec4dd818b0e8104560a184b8822305fc2248143022212e2043c4950892050c0bf85090c2a14c42dd85250b92021c6f491370c5604543bd4531828605fca1b85bb0a4b44dc50d45098b760d0a26ec5bb13ad12560a1844902fe125430a84b90b92021c6f485bb0e5d12e62dd89c4892b16ec4d74485952e38c455141118982522c08881eb078238da236ceef02fd11761c58e54828700ec0a143d793a227344e7839791b20f5c9004343a26e27320a1c3970686050c0bf866306ee100410c82ed068641243bd86f308ba4314110912d10b9117682487791f821174378913715e9117689b8af2828705fc33183770802086417690490ef23f040a18a8f0de22a320a1c66302fe0ddc10c840105da41243bc8fc10ef61ca43ab864102861bc422dd29114e5050e1bb8aa914e2161c1fe859909720884423929d02862172200d0290bf245e21ebc19710a50e5e2dd8663068605fc82487791f821dec36f860f05e60e5c1eb90c505f604cc81585930eda03fc26591790d9a28443788a1287af198c4e89137139a1bc484189ce872f0bcc33190490ef23f043bd8729135e26f44d986f113760e5c26584db242a26da1cbd0490ef61bcc421818721b90d0e0bf831f909213048b48229864e522a0bfc03b02fd07fe43a8e1321aa369c2e581f31b7905fe2dc817f00b208848628aed00b208840d8c2fd218d05fe2dc817f148e1854316877b0eae01641108a850b0e16641fa877b0de629ac1fe8a7b0362148c0ff417f8b7205fc02c8221148e1854316877b0b7626d41bb87570ef23f043798a850b0e166417682291512044479382a504da0c04689836c84530bb43318a8114d60ff43788a7b229229fa0bfc5b900b208840bf90650b0e0cb43818a7b0ef61d5c2cc83fd14d507960229146811f375c3e4405980b2023c0978b3f03ca2f6c0ef8229063e3c0c5f2433f86fa461a18fc059011e04bc59f81e508ba2f6a114c12f011e016459f81e517b6400457541e58076023c0978a83063e04bc047822917ca22ac19f8d9d170e25f40f2934c867f44dc5e2431f825e023c5418229025e023c5418aeb17ca08745e68e21178a197447a80ff11aa20ac2e4820684530164047812f079e2cfa103c601090904be01d808f063e081c114805906860e5c1eb84010c263884316877b0f0a1bcc383845b08da189402c8e6f1c76019c19f812e88db184c316877b0dbe43c407f8739188a21444158c3888b70a7c0238c028803023c6138c1d0c4a44dc0ef806717e20df471d8331031630521ebc08f07ae116a1cbd04907760e141cb434396b2298c5b586130c561dec3c187290e721d3c2c58851169a2d8c29f834312062dda1a1c555248e2cba114c20704520c7c0478343060e2aec61382fd0c26416c31680ff0ef620ac46a86f30e7230e42658601031614bc1b9844504da16da1a1c08f060e0a7a114c60f040e18b43c28707063e08a41a182a38a860a8a1a1c60f040e18b418f8229011e0eec54e8a91080219d2114c08f00b22d64531830716ee0bf4309905b0c5a388407f877b169a1ce441588d516c6132c9b04207807608a418f82070685116e7df8a9c87af1e1438383d6872f2a746ef8aae868701640478fd70c5a1e143838343072e3f5c31687850e0e1dec37983d7084b525447a43d79576011c55743979622011c58e4343870a112c1dd9492840f081c114831f00b2023c7eb862d0ef61bcc39c8343072e150c3308644872f) (ReplayFast.packedGroup 6 0x244c7c180ef06c60254232812308122efc70291a111ee25a21b1c3b5131a0d8c8d08d75176623240a8406599ce3fcc0fb84331a5a036c7ba8d791efa0d8c013809500ca048c3418e050ce252cc1d78dbf07490b6e7a583ad065e3d9c1e582b11fe60b6c2198f830da619c47ba81bb0df6474c24e83911ef6476c7c285af1e691886037803d1585181e1be90d48c0b313c21089168bbf527c01245a197f239a45fc8d411b65166e6b188828b2352cc1d283ae8687508c38e42119e823a9204bc211012d05e60bc834289cf189c27342c786160b1a2c5c0b5097e319a2bdc46b034915de2a0845719ed04ce08790430265155e11b87c92461152655d810f181d14ee3cb90e48a230bf430c818b09a243cc42885bf0e761cfc3b086f90b0a144229ac10f182114c60878a188a4b016c59a43eb8a823c321b5c5730ad621dc436426fa8460faa060c07b001601fc00d807d0d761fd411b826f1b9a368c060836b0782374a290c24f04aa09d21c3c105126508c607782f3070e199417883bf0936179412384c1068e2deca0992e51e8e054441e82308a13062c555450183163cea279c4f328fa088415482a1010609b40d2912318e913ce36e86e5219a1ac463a81a504da2e0a274d27314ed139e1859334829b0534a0f919c89cb26240ec8c0688cb115c2a091790a6e17f430280f308ca0d2a26ec09f029112eea11908e897328cc0ec8932893702d41df8742892b4234326413b861204ea208c03b0821086e05184510976052205bc309048a084410d80b6891b180430286d0890f0ff453d44858d9a103427f446d899a18743ff4453885a1afc244443f8cc212fc66740978436025a09dc22d027506d60da8c5087bb065c8824045808a08da1ebc55b26c50ee6184906e8757183c88843a780820162163c4e5058d0e7e1cf8bb2809701ac025438783d61c421aacda703da057a0bdd145074d046609f80b91bee05ea025c08d0232101c0254343874e507a191c605110509d603f849a8453115c2744215864635e20f0c26121a906e63a68c8483573d7c1d5417f87360e643318da91b6e17ec3d241779b2a4e5a0a1c54722ee4634775833b045a0782099c18b2401045633183770801043669d83a480c700ec03140d187ea1662031c17f021a050c08a87ef0266018c0bf94371602172432d818d02ed018e031817f286e04543f78b010b92196c0bb862d0ef61ce436f82290a8e034417d90c50b261db4174904d23ea11c464940d181a22b2a0bbcb0100c60bf40bb862d20b61dec3bc86f3292a2c4c583858726f505de5b08b6d16ae062c2c384d10ee21cf42978445192504ce031810d02fe50dc08a87ef160204cc0bb818d8c5a1e14383804682ef297c52186930c2a42a43168a5d0ef64f5c379947282672a945278a610c2a062c316901b2955045632d948b098244cc8e091f4821b05fc031818d02ee04cc08a8547021a06ac0dc81df1f8e077c587859103160cc410a935483732da456a88f5031603fc8548775231a21520d5cb17130e06ac61a410da0921dec3c286df0de61c1c0dc918520921dec307817f0a8e018c13a88f5218a0bec07f8593021a1db213ad0490ef61ce49868acb0f1a214477182159e2621520dcd0490f0a1c1c3bd86df00c6261c17e831303720ec41d981bd818e436477341b9959a2d840d5c18b0ee904ce6f1862d0f0a1c1c3bd86f3042a04cca548aad0d3a2952099caa5130e51dc5274115831a05dc03181b911a218b43bd86f30e5206ac0998115084a09d2099c06311a218b43c28707026606f41aa9030837b23444c382fd0f1a416c087898e8357018c468862d0f061d3c3bd86f309ae08540d5924d156906e6031818d02ee050c1a181bd006a06e40994355a26e1ef2099d0490ef61b7c0318133226e1ef472a8b4a8687018c0bb818d1bc618b43bd86f3042a0d0c55a8aad0d5e29521a1c177031a06ae6f180630c5a1dec37982150ef23f0496f87830e9e1ca404c81ab17fa191c92641bd822a18c447a8785226e520c38387bd206230220dcd0490f0a1c1c3bd86df05fa0c4c11083b883572a949488a8e82ef05fc22b904702fe018c0a1818d28da115c933862d0f0a1c1c3bc86e91f821e0438b877b0e521bcc36f84530a82026421881bd02ee0d9c1748159035606e4257900d090e023420741ab84ea06ac08a427596a612348298b5e837306f40bf8457037209d469d8f2484eb018c13a8e310aad09d657e885517f906e603183a3230623d486282fb0066165c2c98d1f087e110c90992091f223d3c3c6927107ba030c03c81b8837b018c242859b1c621ef45478bfd14b506360bf81bd0286018c3308219006a499c04584c10c5a09d40c642ff8b0e1d9a13ad26704e906363bc8fc10ef61bcc0c682150d3a29544148a4a837b499c0de42298c5a1de43bd806310460bfc8c190c50b2e164c72242159f3e29a20dec22900c605fc33084c10286022c31681bd0f0a1c1c3bc877b0e52151404c821525221ef429084d105fe225c1d942ff969e4e2456342158c5a1e1438387791f821dec37986df00c604cc10a8677226e3002114c06302fe19842608143011618b40de80990cc205fc03184c1028600d4a1a82e90bca16fc316877b0e521bcc36f808b10920e8c11492910f7a0e9463f8c7725b64f5497442298c5a1e1438387791f82)) (q (ReplayFast.packedGroup 6 0x43c487285351bba30a216bc03b157a0bf420f8be71356041487886dd0dca4334358874f05ae061c0c58c3b229230446918c29206e311c0ec85730af6506a16bc5d305ad107e01d8abd237e0ddc20f8c3b0cc60864608853503a9107e08a91be85af067c0d181cb010a142c51e41a980762af2073c499083d033e6f380632965013e936806327dd002601d8661199e3bbc2c0800900b2033c073804f02c206a46928e0d1c2e11ac535913716fd06a62c086611dde002402c8ccf024631a49e681ef00320efa0b0ceef0cc2333c20440e78cc23bbc66784091dde002402c826304c23922027c661199e013c404810f1119013e3308ccf0b02013c536828b11ed013e0878105051625a2004c009044219842bc853d199e3bbc211816101ce2f5c0278bc681cf16e4073416181ce3bbc86740e7957219846678009044215e429e8eef084630dc606804f899e043c07340098bb63bbc3308ccf0812149c2bc863d0b02108c66d81a91dfa002467d80371fe20aa46c085311c1900263308ccf1dde108c2048f5301963bf42bc853d19b6160481284ad1faa002400e82d71f3a017c0278e0d00f252cc0ac93cd03de20047ec940f02c219ec15587508353336c2118409093e06a4812801d05ae382c14594b2893f09a47b540099dde16048128011093e19842bc90250022007429e8eef1faa333c21184090c7a0aa4349800919a64b1c5f146938b020354145806e8a4f19846678eef0812108c7d0449b8b7224ea22cc61119c24192223cbb300b110462dd891e85c7003c68742539db2334421d8edc846f3e04675843b1ef101b6171806c846300946b192c881830bcc0608231072a0e4c1ac823706ee07fc293896c846f0d640608231072a0e4c332849b0a4e131c0f9863d0b050306129803b0036002c00c801d023e0bcc223823710924eac20680590c02501c3dc80c084a708c41be835900763fb40f8825305e6006c005823700ca21248ff80590d7623a47d3883284a707c47f68231072a0e4c332835904a60bcc032858312de0f22129c231072a0bcc0f8835900ca19941c98583098e376a118c23108b20d6401d805100fe006404080a502a24cac2db423186b219949d28253082208c2129c359028e07c41298182882300ec00d83590cca4e940058237003210443dc811f1b42374402c86ba8a6314c44e146919df243c2346c677235102ae05594688cef1ca436f83048ceb19dc33a4683820a07649aa4677973e224c447805b174a49f433b8ba30cf30e14a508ee70b760e943c68673018e06bc442467785fa016c5d2927d16522e8c072862d259e16ec3bd822113e20d64379837721be50a442e4675807629ba09bc00b026d19a67e585788c8b42ac9e58def234118d638386e70df246122d0d0e314f1125e3169049092d162e5998bad178629dc0c58e028a0b2f0c1c28b32892f18445e04491870a295a070c0e11a19123e1c589d4819f033c88f448d855e19fa234c5d70c7d10de21b8469184d083e107803b046d05ce2f781730bcd120e1b2891288e710b471492c50905050e112803b14a503b6621849701da23fc01a854709b2249401d8c5d023e15dc0a140ed80762acc26c938307ea31746218113134611cc58a82710dc61d642468221044a03b4519448d907e311a076cc5d0226136401a89a308e62c5401d8ab304e21b7486680ed2706333428286091fce210c96a8e7d225a3f92239ce7309b2151c492801711fe1e7a232cc5d1c4d10de2348c7887a711cc31f43c19dae3b6421c8cd0876b003421b40a18142338a1c8cc8f0b4210ec6904363816a34140e0941e85e34cf40df8151001a008407b8485081d02f66b98c95087235c2056c26f0861025665e8e8f08763a2a02acd73192a10ec6bb402980aa3c5417880290c4a016c673865b012900a6056805518fa02f4028802885e30cbc3c4826704c635e47a58ef501e70abc39140299e2a014c0fc94431d92521c014942308623dd407987892786099c1318d791efa262c7a5932100e6124436a40f3a84610c409180f305c248f429f91a1236903ce07f917906c500a67648e0500521e240ce8d7880533814764832f19ce00a433d869b0ede03cc71e405584b2339c02a86250cb6016c04ac2f11eea10ec8598f7c80ab02b412c825500a207e4a218ec9290e015407f8123012a0d8e3898f832182135a02acec91e96381402a80f381e6065c74840ad80a202b4312865b06c60bc68e48650815b014417880ad284610c47ba42f18c5220ac17843639eea02b60fc8ec91b0e3da40eb80ad134103ae0758d7486533dfc67442f1a966381216dcffd00c9030e88d8932817b17f424640658c6a47e202ace3d19ce0cbc99e8e05091e03848f340519a7e0154028806506b219941ca839305e60f4c31e90190b15019602a8395072601440f980b506b212fc0ff805100aa0e541c981f30cca0f0424d405586b2466402881eb05e20d6402a806f001a054412c834680ab01440f582f30cca0d649d282f107a201541a3826b02a2007c006823680ab091c05a8329097e45a2028c35900ca01441ca8f1b1d921e246bc83ad05e6369c7c181af1e9603bc7ba8055093a09641318f151dea0abc3c3405186b21e246bc82f31e960f2c05e8fe105b6014471e406586b20eb4673804f0cc60bcc7a580c305b60df41c9839500ca) (q (ReplayFast.packedGroup 6 0x18f401a863726b6118c0b0826f086905861bb81f902ce063c71f84c102c1063e1bb863703f2063c6674295852a30920c7c1670bb2063a14ac605186d063e31b863d26b616c430082e082cf063c2d7829504ee059c040834704ae18dc1bb8a9308c607e431e935b04921e84790836305c10d1e1bb81f908c616bc14c8347052a09ac12592410b5e18dc1bb846303f218f49ad824b07de0b821a3c63d01aa188401e84db1fb60fba0c7c18f06ee18dc31e857903f1063e0b3837703f234e41a893a682cf02041bb86371526118c0fc863d26b600d414b9399045a08cc6818d5304c2059c69c8fcb01e1059e12782211a4e19d402d80e525a6504c1a385b302ce16fc0c7845709fd07be0f784c326d114e626d88a3244214e219bc65d066e427a161cd95016a194c16185e48c37094c7e7887e876b007c00c89c907690f761ee928a86cf00ec1b34581917e48ca078c0f10a0506f61c78f17037a255400a841f00b625d44b9806320921dec96786f3044216020dec9730c36112c02d897520921e1438394a1037a43fa30dc05b12ea00ec967841e8bb7184c31587830e9e465492b8555290e170c2e092a10ad5174e3098d10829b07040a6421b8a8a086a04ac61101290ee61ae83b881fb0b4407e424b8cc2092a2d0c10f031649843c5458b820a492a2c2cbb517862ccc0ef80aa8af72f0c89b8b98871f15ec1878899113a2ef45dd860f0c5a4b3c77187830f0a088407f874f00b222dc31a810508c2151c5978971231a2ee433a8bb124ae377c2aa82bf10d646541c78edb20111606331885d04da31d41be85748af700ec53a457586b24e922a8d13702a1116e559854d155e116c031454d956214d629a8ab31c8e1e1438387791f822ad430b8a61095609f440f88211c5a0e9482e915d076217042e18ea08a6b2acc55785279112018a255c9bd0b762aba22dc45b0b763fe44de445ba722391c3bd87290b7626f43318377022a0864552845b02a10c36186889e8947088402c43698c2618ac3c0875f0e2e1dec3ab8587083a1d9c7d9859923964bd4220425b84b61f9432e83691b7607ac6cf81f3268a02d21b4c53d01620da48fb84a31e190da632e80b10a7a3c3425583690cae17d41e1449b80a22dd20a1c14313a911b643a8050825f1184097444b8076107e4a3894308231044225841f1291112e2938937070a1e34225846d039624fc2a789412916126a236c52708da16fc65f849a8a4f14d4293893e8a6b018c7fc894920921dec394847506fa1e342a7893912824a44381893c8a4f0ddc3318401093511b64a38335126d066e17d846c812b185c30e8c2c80c3015404a819b00c113fe2c584970ef61de436f8fc10b42496c19a8b2a89f719842ba80090bc9050e0a18b1a899f005c56b44c99dd612ea256c0cf1c0912565be81df189111be12c81848063062c92681df215a42542a6855107660edc1c0828f00610e7e737865b0bca0e7c73c441f9112251c031894286db132c8bc4151980e03dc0a84335870a0e9207bcc0701ee2d2c19a888918110cd6a5083850f1a06bc1d290490f0a1c1c1d888b508de128445c833481ef301460386110c5a1dec07b86f30dbe11bc50982fd21c6088442e826d06da0df423a42d783823c6a0a8c063180503de01d8a8e8027004c0a880f709fd09fe2a28058800b001483a86d2847b11ec2648543081106a668c858081e3048c08f80f109f5064e01d8a90831f008446488a308bd05ee47b920c82a7345465640e982a62de40c78b1f06fe00ec55e817b188e077c0748193076505ee0bd91be831f063c1be91bf00762af40a98b7902f6311c0ef83b30662064e380818b0dbe30ec87880ff105614d20c7c18f032606a211ac4db0aed064e0a98b79047a064c87192d10dbe1c0416b8235188d064e0a98b79070a09fc63a86f30e020b5c62386f5202243c418781930a8614d213fc221047a09b413f8a3d061e064c31e8de5047b054c5bc838507621c0436f90f1047a0c3c0c985470a690b5e0a994a916f1064e0a98b79070a2af431a8797032643c46a286dd0dbe077c8668701188e31d487f8235850605ec51e419381fe14d48c68c29092a156c4158c3a82f705ec1be815316f20dfc1c28b1f031f461c628417b82f60b5c608417b832619840a989150a8600ec55e823505a2107c36e90f101fe04144d588d502f617f40c742358cc200ec55e9433006a30a42568c3b09b6054c5bc89150eaa08d47208403135512b60c584d11e761bdc39e852b0a5e156c2228c9318a1064e33082d71822150c0c9935b1579064e20f86dd21e203fc41588d51876137c0c581931d25107e8668f3b030e062c1218c3a85af00ec55e810f26ba1b7437290cd0e5a3cec0c3818b187640dc8298c28847b107c5f34153895a30ec16b8b1f0602062c2938c11099e054c628861b0716437437a86f70df21d8439e87970b0a425422287d90b61054e0a991bf05da172411e41538a4e30442568c3b031646fc16b8b1f188e1ad41b089ab18a200ec32f8abd02a61f2c79d4527895a30ec8df8c4b06ee0b5c58f8703188e0d84628865f043243b2256d1bf18960454876449f86b2244a24cc5bf0ccd107e2dc8c4a85af107c5f382d70b7a28f216bc03b157a0bf420f891506ee0bb416b835b1b6a0fb41aa90d518a2311c136837d06da1bd437c90110f2e) (ReplayFast.packedGroup 6 0x132c268854311ae07f4719812b1a9a45cc0fa40898df214ea040c07500e645540d18107083d0186030808106ee1c0c46180890dee0ddc040866500ea01cc03b8d4f06e20dcc418837d0602182c42b830306a638d4a088891079a0a6c1498d3481130204332807500f201cc358873d22aa425441887c311cd020604d807900ea020447380891186425439f86b300e64552059cd4f0135022647e808111ce035c48d865f0c1201d403c8077016614bc7da84cb11ae188c0448655032223b474040b381661f340ab80b71061035e04088fd01661f340ab883111ce01d403c852d016f1cfc37c8d4e816700ec47e808111ce1a0c41840a58b7222ba040c081013700ec41840818102018603087f2810301ec8a488c280f701d403991550d5643346a740618b76242a028c03b14b500f682487830e9e15549238779202a495c3c682bf2122174c977801b882e1c7a00cc7af1529004e812815a80170bcc00580c1003212fc26084c7002643546d38d2f02bd00669ca86630bca0c9c032857e8027002c06080e502b21304263801304c6449c75b80591166045a009c2f3001603bc2ec84bf0982004c135808f2341004e06082591f6e16cc12e85f70b1e502c1e586451a721022005c01302b200f4052866318fa3fd405980ef05e602dc04d805100fa006c005801900f6020409b80af00c102de1c9890e80a300f40ac80a50cc631f47fa805107e202ca030c3c919ee1764030840e813702943318c7d1fea0374059401382b200f4052866318fa3fd405980dd007a0564009809b00a204dc5df409b8026056401e80a50cc631f47fa80b30c4e136419c80b70aae0164344809b039a193a04dc14b09ce0964651401382b200f4052866318fa3fd405980ef05e63fcc44d80130c4e13640a680b703ee34b42ab809b01b601642f28689211e3ccc2d6859a802705640288137002502ce09193f91c09029669f82f30cc618f431c806507a20df40e081f7227e026c2f280510b7e011409185911c09011606284d901de347201ec15905e6029401e806507a20b6c06d832b1f8500f60ac80e5014a0bcc01e8c7d0cc63fd407780b3272a13f4170804505c603ac26740b382b2136494291a109ee4cf201ec2d7016600f401c40b381ae03541958fc30795029609184ac8027056402882f1014a004c99e404581ca0f0c179866321be435431d82e328460114135824901660b3c44d842f0ac2439c91e864481bb4ec41f8805081b30e4c3674049a1e2107a021d0f108b500fe7778037818a00fc01b86c3061600fc01b8ff101fe1fbc06294b51c2a07e408d81752476010c0318e49071d010e6e183e51862010c2a792d7161a482c5554043a1c21ea406c8dae806f010c01b803505d24d22021c043007e48f41f3923f09f200d430483f30c7d010e764803f018a52d417580430092027406cc5b9012f2d0c0ef8bde809348ec08d80c5006a182402c830922e2098c70e8183234214543534043871e018c5da81df166500fe8c780370fde03148cb882b1192010c0ca80970a3e012401f4097a32e232441584d9018a00dc8c78043032a13f43f7814f012e07ec0248ee101be03940fd80a302e20e4488784a70b61012665881fb07c21034024805924da36aa04bd197119213640628037231e20ac021814f032a375c38d84fd012e05c42b780d907c2103417783b481b300d40728391047a03749a44097a32e232426c80c5006e463c021814f1bae1c6c06f8e151932070c06c83b5012e121206fd197119220ac0ca87ea808702c401f8145263e06fc1b387ea807f3f3c28f4037806e03140219449288e35f404f816b007e1d8c18694b505d6037c072430da47a35d41f08d27037900fe021816b1afa00dc062803f247a025e1f08d2701c900fe0628043023605aca2480370306044c6be803f00f600d426c8609061a145c04b86a700490c3628a8cfe82d71fbc0629447075235f4a24803702d652d4072887f04c20164936809d0ad230c20b5c0c506ce05ac185d23d07c2147a021c03700f61fbc062830d06ce465c18583471bae363402183a9004a0f8407287d304c20164936430da31e00dc3f780c5061a459c8cb430d806e07e418682eb01ca037c3d680d307a90c360fc803700f623246eb8d8d0086389c012809f07520f840a78ca3037a4f243e942eb80d2018c70040898c1200d47fb91f31bd20bac18680891be90c3630480c5068600ec1864343806a18247fb91f31bd2197c10c8e85061200941a182eb07de0aa4069832a87df0bac04f82610cbe244c89f832a876b00d40088e110ba90d0e01083470ba90c2e232919684230bb41088da68613008c2c7827707dd047e01a803b22e103166ee803b018a0c2c184811f061200fc1a1430986120ed4021919687df16cc34085b6876b0c241a1c0351e590c2606286032756377406283090616009401d84d906860f8468e40c5876a36942c6858f0076189c01a8609232e0fbc0a580c51d1200940218f2c818b45c406243ef9fce36921dac627007636942c7858d076a0ba401a84d90c1244f470e83ee881f2eb40de8a770d062ed21f7d13d284610a44f9811e876b136470f40698d8e01a216bc3d105ae01920eed2b703ba30b201cc503007203c21b1c6e50e9e3fa21a8c40f00860aa21a3c3b5119109be01d8a9e831f043c528416786ee))))) (q (q (q (ReplayFast.packedGroup 6 0xbf487880cf0c12151c1908105133207460c5837304da0f8a0aec03b05e6002c69f803b083e0bf403280631f6226640c5862b05ce43043bd82211bce1ab437980590c120dcc1b785471fee0df449783cb050a454a032c0650b923c42032c5fd0bea17ec8bc805904b6172489982bb02ba471c6b4832b22d642ac1308064839b0a1c1b941c39fe634b40f08e2e837f317c05d41b18c3a2e720d6d0e308b506861e985e4805f3bd478a8203005d06562b2845b0a9e0cd452f40318c621e1438387830e9e1dec39c87290dbe1ab406192e921c6116c53488350062171a0a2c6b11bf1032661180c9132203a4318877b0dbe00ec54f810521e1032607486310ef600ec54f867717e62e440a280e90c621e1438387830e9e09f40648b5b119e065460f81df206249342b983b70376124c06582b1026d06560a288d30cc213040c8cf2102af0a2c9b44145944616ec61140c9984603a40a28bf30076032454f414584de16ec511837700c63fe41728c2b0c621dec37985bb14463b8c96780ff0b7208845e782a10a8e09b4154910b030e062c29c8c16819344dc0744051969a01442938b5080a3032411080508193055c0a88b53019215545a3854f16922d44a36805881932d445a78b530c2e055c0a888690076296c0c88b471bbe495c7df90f52016170c2e0877b019206b436f814520fa438c1c5867f164e2d3420e875a8323064401d8a5b16a22d4c0ab815120921e343bd878306fa1b7c3a7856d0f7a072c878835d25ce03fc237419196a22d4c0ab815112b22404824405196a218c43bd86df21c601420abcb4f16a200ec52d81b116a22d340318b4d0076296c11182271cea2c9c1748b4f16a218442c38869065e18c43bd87810dbe1d7c2dc8b3709823c8419585bf16a60e9422c85a702020e3420c81568307196c859417587321744943415782ae106a030c0610bb50016030800482e3018433c416b80c242120b2c0610d890586030908a82bf0184736415b80c212da0abc0610cd505360308698828b018434b400780c2001a09cc06121a104de03090a682570d64005410980b600ec24b877b0dbe04ac084815902f643c2084d433021204ac113822500b6125c3c287070f061aa4060813704fe056401d80590b9a02b409c8161291504e64ec810503ae509c0b283b68257016c01d812b00b629e40ac8144821304e4084805b025716ec095410982b2016c01d810914f2051653685b914d613040a288ad14e2022c22b8d170451051601d817a8213056401d810920921dec0bd87148213016c5cc810920b104de11081370b76016c095813980b6364c24b412b807629e44d98703025504de110803b018205640bd805b092e1dec38a8a790257295c2489426825327644fe94a913e9046e2038d02822f313c1b08c42820f0fec2434089811231d207ac73310a103ae01d92aa81bf44dc5fd40dd942216ec5fd40d78b762a9a061cbaf187e30f403080d7065e00ec55686310f021d7c3bd86df01ba23ac89b81011802377460d8c39083a0bfc06191cb057a0ffc1fb820921f1035e06b8c3881bb30fc01d899d1e562ab2061c15901ba2c3c0618c01187e16ec51780c518360da461e40dd865e035e0318c3e818713b401d8c01155a043c6a38c3e8137221c14082851dd9020604081d31c49020617b851880f3313c12d8c4280ef329c03c89a300ee258c331803b083e0204061837708021bbc10c899b135a04cc4c44081934e01dc4b18663010218242a38ff501e9020601d841f05fa06f44c48add062d01e603b8963194e269c04380f480ef329c03c89ad0b92026c01d841f05fa01dc4cd818b01020b4c877409b86fa4ddc09c408180ee266c0c5865b0076107c1d687cf073e439c18e8069066101e603b899b0076107c1d683850316380c9ce878b252e030c03494b3073a264a03bc9a712fe01dca1b89ac80ef082c01d841f075a01e4a598d4500ee01a203cc03b083e18d43cb83ad00ee268c0349469108a264c062895080ef022c653407586ce517465a407383a215642b6406180c201cc3bd807880e7037401d86f300e601d403b91a529560dc441c833f0ff901ce030807300f34194209407381361dec03c803b0de601cc8a481070de6018406b806280e71bcc35680730102353c408408180c2018c37986ad00ea01dc06e80810b760dc41ad86070fa903763798d4e80e701d4039882722aa22f203cc77b007603743bd86f3007603ac11086df022e34fc08380df286601e208bc06100c621348a0882681d71bcc03080dd020e018c33180ea820f353c41340eb80c2037c10c805881bf1bcc1bb80d78b76035a06ec7390de6353c06e407980c21dec3798d4f08b61de480a87390d5a01d403c807300ee20e4307852d103606841b983710396076417c837d083e142c1ad92750faa205c2de8555101a38ac8bc40dd80ea01e440890951035035e03a807300ee353c3ea866d06a615c4a08820f1ac239ec8168128813700ec0308413069a026a05bd04521fd02ce2dd838e814b152c7da84d10c3a1074928409b9a9e200a03dc03b0a990186030888100f623f486986ab219a02ca03dc07b11861824030809b11ce33d401d837b0136239c485808b014901ee01d807b1061026e330807500e602dc39f86b30342072c0fe88c322aa026a05bc06100ea01e484a852f1186) (ReplayFast.packedGroup 6 0x14d426090e705a60edc0e593688083014c0e98041065e016404282210076018c8629156810b172412d9433052e10fc12e404180b2014c01d868f0082088419780630cb617241308cc900b6023c73f90c504c626fc54180850179014e30a803b20ae014c19780631576185436f86f327de04262ca915c81cf00ec55d40b38c2a18b43bd86f3084a0cbc01d8063156d014e30a8389016618b41d2878d22ba1de43c284a1035e1ba438383b10566031c2e286fd0e8e05340af8053066502ce19780b301ce43ec95f40e780760e2419780630c2a0e943c6915d0b8617040e581af018e522c02c8221218a2a0c41281088167018c30a862d0f0a1c1c91a86150c5a1e143838389074a17042e18d1b0762076c0e788ef0c2a18b43bd86df00f6495409b4021804209a463e402d855e085a010c6390bea18cc30485f902ae314c02d8c8b0042145c0dc840908e211f423084c10a6632146438c57093a0f6c2ec8651086e16ec3b286870e121132010c1571c5202cc0ab8c5302b6176463e8c8d190600b464584a5085e0fa407380210bea18cc32886090c1617e428d825718e605ac19e81251902318432383ae82d705640b7816b035e31b20adc0b302ae18e4304840908fa0f843cd84610f6a46c472c8c6f18ae318410b819d0556109c63640b3816631ea0abcc531912016c05986330bca056c2fa85f9087a055c641415b816618cc2f291c918a64e4c02d41579d56145a09ec18f15ed04262de813681cb0acc10b40b384ca31f204cc6350f2d018621691650d09016e072809901ca02cc09e815b0c62016c1c785b90f0a00ec08484c100c226cc31a89d8821329ac31a8b2480c303941c78109037a18c43bd803b00c2198474b80e50b7e0cd2094c28b29150186330838f10ce295c59286771e42055c028405b871e16e407286310f0a1c1c02d812901ca18c43c2803b00c2116c31a8b2c80c3039431887850e0e52a407286310ef600ec4318a570cee0144062867500c22cc20b8c60f02e1056e02d80e5016627f41c786310ef600ec8c586772162031409e852511521e1438387830e9e16e41a0815b0cc2042426081910379056e33a8613114a2edc0ef9031249a49142b981bb0aa60ac4065815a827b00ec1c7805b0cc604f41bb817b0b72462c2bd8219068105ee09e837701ca0e3c06086630c621dec01d85b902f6116c5c28677043205420bdc0e5027a05ec33a8ddf0aaa0df40db90f482f704f406080c503d600ec091817b06b238120f5c2ed10ea198c1ad876921aa369c1c981ed01b20efc3d291690c022ecc1ea919e827b039402d838f01660304318877b00761f744d989fd13ea19dc2dc8ee313de04140de89f91bba018433a40e581ca07d402d8bc3027a2ed401d8a77175a04cc2078b971bba144433a413d83d62e2c02d813d0a0a2ccc5e1803b14ee02cc4fd80e91e4216fc31a8d6e827b00ec53b80b313f607d45d6837705da0fb43818b9709d204f418f842283eb244466d805b022a022ca3685850ce907ae2dc838e83c3154422d41d3819e21020c6c5450cba172426090e7066e0bd416140f980b2088406dcd930c61033e2fd862501f2033c031803b00ca298c06d8a50819f00ec06780f9831a44dc07c419ba18a0b2a0c6c0a70cba4564053825b0c4617ec2e485b1085a189415d8fb70336485c07480f900b6108c204841d1e3a40147cd859d0e4e187c870818c8337188c0538c250b722f442a2865d0b92130412585e500b611cc1338d26831b2c6c0cd8c24823b1b748a040f9823a03e407480a704b62ffc3128af90c462fd401d8a95181a161c8b086dd2285047601d8623014e096c07c92170c1a2a543128af905f62ffc60680e90b0e1d8437a8bf522c21b740c594ab00a209c47f6807681f31894032806300762a4457b80510c1a34aa053c6250c461834053806500c603e40a880510c5e1de4374818d15ee302c5f881d3023a2fec2a5916109a21cc42cf937483a7029c07c860d0c5e1dec36f8625031a018c57b84a32281063605380f90c4a018c0c940f98c4a029c03180f900ca183401d845b031a298a07cd137014d036e15d826d1b95029e06d811d01f203a431185fb0b9216c4216840900b6108c05340f98c4626945e840db81f2188c90b80db01d2189430685fb0b920aec02d85b11f6e111421681eb083a07847918fa9162a074c62141eb9606309417d875283c3107405290271e4630dc58681d38b3a0ff417d87fe81f3036c07486250c4605445fa8af917fe303417d858701f2016a08ec5fd22f1036e01d80cf952a03a401d8ab90b0e188c55084cd0c4a294c30683010e56016a038c0db023a0ef4038865f019e07ac28e40cf81b6033a0e8c1d126aa30ca06dc11d078e036c19541d1820a116a0aec2791e0d047601d811d00ca002c03b411d83da07c4067c65f0b9245a4067811d2155033e8f88d3f238205fa040c5430cd22302036ce5906a101960678d3f00760194179836500c63ec49ca808106fa05740ba806d16122c648328779219a1402036c36505e602041cd837d0c560b9c3bc82210dd201649388bb3047245a42e7806c82bb294455383010316435a067c065007605741ac826100c601647d8862b0ef61bcc39480cf14a22a9c20f93b3152218242a3832106020742067c0631f6218ac3bd80590de61b7c031803b00ca)) (q (ReplayFast.packedGroup 6 0x18c0618af7027a351a081c54108ae015c29b81c50efd037e03280630186037c08593f30206001c2a7890909321592085cbb901ad037e06b8bb901ae151c06180df231a03fc075c06300ca23d47718b1c81bf019403180070186234406f8b1d15fe144458840df886e001c317877b0e724d8c6ec8c2681af0164110806301a2066c06140d18186016c06880df00b20884032806301ae0164110806320921dec36f90f722822c445758af709664524484800681bf019403180d10186005407581092092037c3bd86df024d042658e87ed1351037e0aa800706ee452403280631bce4fcc824877b0dbe1ca416688d901be001a075c02101a20ddc061806300ca0b941b280eb27e6183c08186631b4e43540e581e706fa44641d2854f0b7e001c0d083ea8207018c58887c702a103ae010811081bf00842a0916a81af431458e40d1804219941bb863f04fe088438180c300c643dc8628af68187005403180c3137e0bcc33180651576294406b85bd01a22a0a06bc9bf08b60bcc331806515762adc83287791f8216f454180d701bb1bc400340d787160432061c2f30cc6005403280631576016c1bb8ab720ca1dec3bc87830e523f043a780c308b61bc40039149022a2a4454183f925f213d40e5929d1bcd034637590e6818700841bb86631712001c03180870e062a0c8438a90809b4be402d4041850e34da003c00700820d7a003c0070cc200840268041000e00ec55588e905fa30dc2dc8bd7286a00d460c802101d21874a1a80350982161c02d8f21083a16fc145876b26d2485a026c041009a01da05fc3fd00b5010605f81d301a2010431883bb01850106318877b01a202fc02080510cee2d8a068c03b154e00ec05f804114be074c06180070c621e142dc870714fe13042a2913b0db502fe01d8007017e18c43bd80d700b2088495586df0eae1c5418980ff0bde034445940d79dde001a05fc03b154e001c06b86310f0a01045b1804d1332237c31a8b870185013602d80dd186e16a406f804101ba2d9c0eb80bf020a001c02681591a8a030c69881672915037e1af80dd800e159c585934d017f00ec0208a5f03ae001c2b38aab161618bc3c2870707660df4a4c837f0186293432e8db11cf22a642df8aa705fe2aa2026c03b0082013452f8aab03ae074ca5080c2809b001c2b3804d017e0fd4a0d8bfe817f02fc61b80bf007605640818bff02460ff470640bf800e159c026cb0b2699001e020803b009a297c4388b6116ce44dc0288b6301ae16ec31889e10ef61de406286df16aa040430985b921e2438c7958b3b01fe042c11185970b262574847937b00b60ba41ae84d30a0e2d942188007096a107417f867128123d12026c04d18662c2c01d845b017e030c2e480d70c624ddc3bd837d0dbe1bcc08440bf809a30cc01d83cf08b5013601d804d1556077c318878529421c1c02380c2809b013487186e70f0a18c402690e30dbe1c0417e81df29521b84061837d06fe02fc033404d81ba077c61b8225145a01340558d450b72306407f810f17ae31745ff404d85d2077c47480c30b722f5c2e4832b073e12bc586837f0099037606b86310f0a1c1c1dd9031067e030a06bc041003e018c58440bf8c4a2c32042c23b0c61010605f8041010a28a42dd8c2e808303040204085810a019406180dd01ae1ecc02c40d79dde035a06ec02101ae19941bb803b154e3f1407540d7817e237401d845b0082021431887791f820194061847506fa0e541c98eb10b7e4b3c7098221088d02fe01080d706ee02fc2b380850c621dec36f8065018600ec06e84d70aaa4d7460a916b17da16e42a38bca81bb035c04286310f061d3c03280c30f1a15941be85bf1975035e05f808500ca030c020803b01ae03748978a1d0f1a43d41be81cb1231037605f80850c621e0c3a7877b0de6019406185bb182a0bf477192cf232a065c0e640d781ae26ea05fc0df0cb2037405f8547010a01940618f131dc5037606f80bf010a44dc06e40df804202fc020808500ca030c307837710ea0b9c110866305da18fc02c8df31c5e120423c847f10ca172c1ac80d921bd02fe2b3803b0082021455385bb13760d6400581eb082102ce7b78ce908723dda042c04100760d7c1bb808505da0fb40958076810b0d7c0208ff9186600ec555835f06ee010419780c305da021403b810503b243c437286a90d621d3c279819f034a494c0d9838d031215cc2b68163092602fc09c408586be010401d8aab1866030c176866306ee0d6c86a8da706fa072c0428bff1bba3064044826d04320d52042c10f09e50106020808501662c3461b8bff05f602f602d83fd1e8502ce042804100c6037a042c041010a018c58480650186431482480b304421dec42e86f3225902ce515806501864314824877b050e1bcc69b4085986e4abc1bb8663043216a2020c03b1556018c553401f865e018c00f80590442010401d90c514c5007e01d832f00c601040428b5914c61f1c0288eef16d63efc47a877b0ef21e0c39c874f07ba2d8c445943716ed003e4e4858f003e003c2a2865d213a07bc0bb8d9502ba02d2042c02100820cbc031803b14c60bec30a82dd286a2dac89b808500a2007c2a384d90aee48cc1ab8b62810b21e489b934b00a23bac4af40418c2a02cc02980410c5a1e1438381d30076196c2e4914f008e) (q (ReplayFast.packedGroup 6 0x16ec02d86310f061d3c3bc90151f821dec39c80dd01d628d492689ea81d7001c06e905d0aca0afc00d89df249a287a00dc4d12122414400d852881bb001c97e854f2549032624590af19bd0226061809d011207c41ae81e9028e05e46a540a59be6016204ec089013a030c64c92d3028e0d74997409d81860ee404e80a504660b9402c808d130502960618e730186029401284e303ce07b4a2780b50856467a052c11f013b00ec04e8089018618c43bd86ad039602946e2800701922e0414f854f08b603dc0878324819318c43bd87290b7602dc2a789c51436043c46c40b78c621dec39486df08b60c1407b40a58396027491181e0813b37740614089818637740e94079997e001a033c05103a626dc3f381711435003e007806716ea032403c81f11fda0272007c0c905fa019c5ba8c43001e01dc04481d9020a1a0c18a800702ba1b948a48be30d621cb43a78c0d034a48642358fe881130324007807702ba0502007c00f014a02240038c43189e309428880c88113029461280c900ce2dd4044914901f63032044c14118860294612800f189e03240338b750a8205541bb8a39016e2c6c1ad808906fa03743c891d90b7e115c91585b51ab6504a06ec0c90dbe4d748418c0c811343940448791050e363a05bc00f189e03241c592e301121e4413686f307be51aa052c0a51636003c08b800709c2313c1c580c9016e14fc41580ff027d02de02d80c9181a043ca0d813f0a820a42052c05b019202942708ddd181a506c8bc8290814b37740078c4f000e310c06481331819019e03380c8813b522c0a04067801e05ac00383ad189e019c04e856280cf003c0b58007075a313c06e818b147202dc1468e02801f019c312800f00ee00ec55c8105014a2dd40758c4321e21b7c32d874481d7003c01d80791571019e007807700762ae43f7807901d5003e08480a516ea00ec55c82fd001e04941be837f00ce189458d4125814a027401d8ab916ea0ecc092916e801f003c0a041098212197412d8173000d0426007825b000e062c32e80a516ea00ec55c890d170e172458d820706fe05da007c1090cba096c00381730212243400741099886042409a84db0a8200ec55c80a516ea16041bd812521e2051437241358a82029401d8ab9181a043c2c0837b006a04d46124109800e0294621803b15720274084824d01fe30342a3918d184a05ee8ef885082e700ec55c8c0d019e1682052c5c922d203a402d87ef184a21042fd85b1088a05cc260943718860294003417382820bb41bb890d06561bbc0388da70a1605fc069934882df0984005416b875a313c210816b184a05bc621809d015505be30c803b157205bc41e818702ed05be55c86350f2e0bf426584db0be630349ae86dd219a05ca0b5c16b02de28e20bbc0db0f164d44606416f8b7a51b45f1416b989e0eb421080c9075a04943c58d45030e40dc04e41638316001a092c3ad121a03fc0878c0d024a310c01f88d51056150c2fe8749052904960878c0d01fe0eb409286dd0dca40743a7882b000e057c1ee8c2482bf317401b4125821e303407f882b03be001c0c590e3273a088462787ef184a21442a584d10e7e1cdc38386f901060edc1ec910a80f3269c0af8079000e150c08290f103164d5436e86e503ae407486686b116ea442c0d182b50512309451c902f024a375203cc15f0ace269c082830f121a01e487886dd0dbe222c3808b1b2932113c24d415f8ace269c0828c0d02be01e429e90f11a461b7437286df184a43343588701206e52640c38b752216455409882891471057e4d38007181a04140ea415d85fa041418a86e50e5a1ac462186830b16001c0c391d50486102a09fd3a10f1503763208007052a2dd41c2803f181a062c06480db821e1e2a05bc0b72621032601d8ab880eb01d459c85b916b101d65ae80c310de2d642dd89df00ea1724174839e80eb00ec52e8b5d16be3b8c5ac80750b0e032203ac15d01fe423c5af8b5d075600ec52e80c30c621dec5ac85bb13be1de47e086f300ea256c43780db04420c443b6835d05d2132c46a868916ae04ec012813f0172061c79d910b06fa09b49959415200e037206dcb5d0076036c52e415d807629745ae913700a101d601d8f2b14b90086010807482b70084234415780420f4a0aac02122d50536010832080030084000413d804250d209cc02122fd04c60108d5e825700847e2412780420d3a092c0211fed0446010863e8217116c4288aa0821302749aa8ab881d72ae458d8c430262309206fc0210c020c8a06bcf55152d03462a080068187018c020c0410186007c56740c38076034406b80c314a2213c06f8d9d15fe3efc3bd86df21c643c41109063001e016206fc0d7018618c43c28707008e2c4206bc0410076007c52883cf16390346020803b003e3f8a061c01f0083005406180df0082018c032810b0ef61b7c6f38d470599010606f80c30082018c0328108808303ac06b800700c6037c06880c320921dec36f86f3022223d48a080ff231e01042ad8dd88083010451041118dbe018c83190f081d7018c06f80c301d6418c03180c301a2037c06b800700ca042c3bd811108ba0422088c6df22821bcc62280411461042e82493e681bf037c08580d789b645e406b410b8186042c06f801500c6035c03288f5197e1bac2a4410b802a) (ReplayFast.packedGroup 6 0x1e0c3a788bb17e2377c8ca80051e95015e02981d30c6200ec05680c30062014c50a81d3181e01341ac92cf051a0bcc7a5405380a6043c02640539a8e013601d803101ae183c0c9804d137e014c20f8de71c72001c82485bd0ef62a0c394836d09e1014e06b80310326013401d89bf00b6010431887830b7a2a0c029845b00c6015c39a800706fa2a7427082510aed014e018803b137e16f4541813d01820dea026c631006200ec0298a6303a61e0c3a780c30cc600ec018849f016e03040e58a83009a116a029c03b0062074c1d6805314a202dc541805b0c621dec394803b0062064c1fc908724f613d40038a9d1b8a379a06bc1d30062039a065c6011a3902de0188abb0c621e1438380b7153a031c003808b022a116ca548a62818f18c43bd873907ad02de0188abb018a00d4a368a91027a001c031845a815b00c4607805107762a4204ecf5508b501fe14b805880f3153c0034063a0921e0c3a7877b0e721ca41cb403da8da001a019c6310ef240543c0875f065e107482885a70b56144c15e823f0d420382018c5b900c600c401e8033013a01e405691490076001c03186310ef61ce401e8033018a00c403f8a8907ae29f2056c6310f061d3c02c8221018a2d1459c92cf14b20de472f943312ae494c59e409d80f200c401d806500fe296203cc07900ff00c407c407980f201fc01d803115120c1c031407f80f200c431887850e0e00ec544804708b501e61d68031007a00cc01b90490ef21e147e08707079e0a8c01d845b28d229f2024c0c701f500f602d86310ef61ca436f8757006200ec02c82210092166401e85ed09dd01268718106807b324491340318c621dec018803d0442363a01ec03305d209d401e804902523c82024c063007a00cc174827500f200c4024825900c600c403c803305d209d401e86310f021c5c024805f00b60d74197827d1e2a3d2c77a82af091a1b042cb86d70886032c16c404980b60d74318877b0dbe09ac12390f101fe061404e81fb0866060469384c51a0900f601e803305d209d403c8031061e018c7778049018a00a201ec2691dde018c01982e904ea222409d807900b600c418786310f061d3c3bd86df0092420c0628547000e02b401e807f095e0dac02180ff09fa046c6dc407f855218dc0d3403d8a8e07e404680f11d0e363407f8253008621b401e887280f300cc0318377010e21d41768e2f02aa21746f9847f04e6019e38c8769077d01260e98031061e018c0249129075e019c1c2805680cf043c07b40498fae00c6024803b00c618c43c1874f006604ec03388890062115c045946d0a9a078c006808d046a15dc3db805b099612bc096856b152e1554545403180c600cc01d804900ce222409d8079006a410406f80311e8e352a018c03300c600ec0248067111201e401a9041027a1534062813b00fe09b4018819500ae16fc1be867d0c4e00946b182c7029649bc1a540318c621dec00387290de600c406b85970b8d01fe0e4806300760124033803305d201e40628035054a04f4150808d0a9a08841628d6300620b1c0a5805724de4c4a03cc0490076001c3188779202a3f043bd873900fe19842a680b700f2016a05bc851154501fe024803b000e00cc17486310ef240547e0877b0e72016c03c8abf1546161c42887672142153203cc00700f22994977807480f3475ca508c9709ad019e31887791f8200cc03e807f22e247c4424883b100a51ac16e85fe8093018c024803280af0e9472a85bf00f101261bb82e5227a0d6401d866321be002c1ca839308962ecc62a83bf22d100ce03380630c621de47e0866301c600ec1ac82f3001616ec0608033089612ac2dc89b50de2040c003403380ce018c31880e301820bcc1ac803b0cc61e0c3a787791f8200cc07c80b70de2001c2a08457021a0df41e581cb0ae612bc26e8056806718c43bd86df00661c3c02c40338c621dec36f80330e1e0372019c0670cc6018c318877b01c616ec060803b06b2002c179860f0ef23f0437986df1262012449690e300661bc411c8d5b000e4f1422c40dd88c2019c03180650c62038c2dd80c105e60d6430787791f821da46ee805701ba192477b878d1e9a16fc1be82bf042e165c8b48d7b08fa3bc2071c5bb0076019c0318359001618c43c0875f0ef61bcc36f877900ca271449a90f121c6088451f80590c22161c9ae803300b603bc50d82391d1a16ac20e8a26806700cc1978f150242442c63a818701c60df40b28b7b0b12210c9bd84d5000d0216299800680e7090c0034067807618c43c28707021216ec1bd8067022e151c2c08073136252a44e240738c621dec36f90f101fe438c11182270212019c2dc811700b60dec2a385810f061d3c3c087170ace16ec3bc81010b26165c04289eb0fb6183ca308073231a4dec4f380eb00ea04347d984d3071a12d40b040858c621e1438387830e9e16ec31a81df206249343fb83b7010a0e0c1c08493096a04da033c5bb0c621dec0e980670dbe047c9ae89c4823f04242dd863100ce1e14383811f295226c208fc6310cee1dea084c10900760dec09e803b022f016411086310ef61b7c871832c8213018c084803b016d04262dd89e30c621e14383877b0de61b7c4938547007612ac1bd91850b0228d207dc2b3026d006e3bc90151f821dec39c925b0ab6006c15f905c81d7)))) (q (q (ReplayFast.packedGroup 6 0x6c02c80c306ba04bc018948b000627241008ef5005e35e2001c01f004a000c024803110f2077c4794025800a006c02c80c3003e0d742a380490112009c2028407004a3fc40b6834709fa17f4118884928a10096002801b00b2151c00f8089002e009c2038e5d08a6030c1ae805b004a09ac2f18d26804b001400d80590186007c1ae85470112005c01384071cba114c20286310f021c5c02d8049007600c4122824704aa019470e8e530236009403180b9013e131402a832906f609ec83c858102b6026c27582371476191c3e94027800a006c02c8547004e11cc061835d2342016a013c01b00b200142a38017215e01ac229804a8007001400d805901860d7402d8547002e3a9c6ee84731d86009c06487ad0bb2178c85782591d9a3ae46a480031e29009e00d8ea700b604bc00b80270b4a42bc12c82670051009e00d8ea7025e005c2ec85e301263b3475c80e51a91007e0248031003e38040fc80271d9100a66a48eb9005a3c52013c0050036016401d84bb0a8e009c99c80270092007c0fc80311c02016c13483c0804f012400f81f90062380400d805900b6009c23884a904d2094a013c00500360164024801f03f200c4700805b0a8e005c01d826906f6049c0a480a30c35007e00d80590cc2005c024803b06f604aa00dc01b018600ec00285cd002e1a3c218826304c2016c69391a1098232e200dc0c304420984127805b0c621dec3c2870700363c5436f8031000a009c1898209020a17bc2f882f90bd600a400f8c41133e37740198c1c8053005c0188a37125e00cc93b8a20803f0414318877b0dbe08243c287070f061d3c3568049003e0014018802916e6257c6ee803300e900a6818924503be493414782d50ae6124c78090ac804f18c43c28707009200c400b80050076298c4df949300f62adc2de9381008e2a0c55d908300f1006e36f86ad009200c400b803b0632298c4df949300f645f474d40178186005c31282e903060caa00bc005002e38ec0248031002e016400286310ef61b7c01b8233045a088401d8007015e006c2a18027069203fc18c8a9d018e2aea00dc0050c620124018801700b2001c3c1874f0ef61b7c02d8037044200ec21b81ad248e006c5f24027802e0014a19866100fe02042db4017800a030c0628017004e00a402d85470056098c23984c11a4d00ae1308016805300c40248e0103f209847644027800a030c00b822d06ba272403e88c502c63a4200bc0050a8e009c72b80c3018a118401880170106114c015802906ba272477a8201005f099c0be402b81860cbc02d8d2719ae095c1328cd901e60c6a014c0050a8e009c72b803900ae030c062803b00de03542c182690051005e0138039000a18c43c0871700b6151c01d802f002e03c41fa8441082a00ac0cc82691af100ae3c4802a802f00bc00280c30072005c2a380271cae358c02b803b06ba27246bc8ce7048a086414c91ab043e1b34458937c805f00142a380271cae015c06180c500be0864017829d00560d743b989c8805f016c2298198805700142a3802700ae030c062805b009200c42bc8e0103f211cc12940278072001400b80c30c621e0438b832f018a016c13e8031095e3f2402583f51b1a110c01780271ab2095c132802b1aba35b410182410919009e260827d08c2001402d80c30072005c0628fc900960fd425786310f021c5c018808d08861d9434586b9004e11c482380070f061d3c3bd86f3009200ec70081f91d5a15cc1158205013900be00280c3018a00c40468039002e3f2402591271b1a118413e803b1af200bc2908eef0051023601c8005002e030c0628fc9009636341fa84af0c621e0438b805b08c209f40ac835d042a110a025c005002e016c061854700764cec9c1850301e217f426f835d046205a48d04039800a015c06180c500b6151c024803b0062012c203808d0072122c244845302ae059c1e0857d1c01019699d88cd1cae0d144834057800a015c2038637014a373c06180c50a8e11cc032806f06ba272412281270bae0332032c0050a8e030c062847300b601941ae81271a4d0196002854701860314239805b009200c409394331c0207e4129406386ba012413582450232009202bc6371b9e030c09d800527064104681405388e2468a026c4db000d006e318805b0062006c5e64049809a001c00290830076030c1ac800b05e6012400293fb0ed240ec415404d809a030c1ac804900ca00ec02b90af0cc60bcc00583a70a4618c43bc8fc1000a00c42a3805b00a6377421b84730652024c0594057809a030c318877b0e720d640248005007600c402b800b125e28c44288ddd1441015e01d80c306b2002c17986630a46013431887791f820194002803100a6377421b8f4d051e35ea029c031133e1bc44d4404d8182030a024c0c3009208841bb800501520162024c0491fda18c43bd86df000a0314032803b006206b48718a9d01ce377c1be884680930014062803b08d90016002804d0062012489b89848093013490880490076074c05686308093001401d803100a626140058359018501062048f6c800b074c0188005009a00ec787829e800b074c0188c0f117600145a693f50c1e015c13e83a50f1a457433984a1035e0122002c03100820d7402b82e506ee3fb40a8800501124a72002c03100b6074c60794610c62) (ReplayFast.packedGroup 6 0xb04012902503563d9200bc06b0a8e00ec01f80810016003400785bb000a055405680af002e0f146e3402581aa003c030822507160092040c071007f01141b38f7c802f03fc00b80af26aa00fc04e40418a9e010483485e901c9002e01080c1001500fe028803e8043000404e400b8a8a01dc01d800b0042522a03dc03b000900fe01f808480e3002c03b406d83d207f2035c09d001a00da033c04b0109019606e80e305fa19bc268806381c201f2030c0c70061017604180290a9600aa02dc05101a20212003c0d100a2001a02ac43b00b5014e20e805a800f14dc003405188ae001a025c53f000d012629e8006807f1384003401d803a03a2005c03b00150016024800500a60044012804b011600fa025c05508b6077c0088025007e02aca36807a807f001c06b803f00930004002c005002d00fe0408055070a00fc39f873d0e0e1be43ca91a526523cbc2f5820d0aba157c32582b90db62ea487f403f80aa0e1448b807b05ba0204025826d0186185c01f85bf0c961e443cb86f30e0e1b6c87f932903b6073c14182ad0be20834020855d0d9500fe2da800f088a16ec84a852d002e012401f845a80970e141b886f90f2e012c028864d0a9e116c09e805381d6003a028c5e90c860102025c385239e030a020c52b0e7e1cf437c87951e5d008e023808700a100660d8805e802b16e402c40119082189400a801100ba0272008c0150b92196c00888410bf60aec2d880190962008ca2a845f0bca44cc05891b2803345a40ba8ae328a9004600a85c9002200648b48175079221047e585fd2706029a00cc0150022196c01d88410e16029a00ac01100020ba41958015108217f42fd80a700a64e0a00ac011251202841d091328023196c2e4801100020054873948b05be119a00ac00f0022000418380c30b0e00ec10e80e704b6001c031805f00b201ac26882fb252a062c1bf885880230874073825b000e003c01d801100c6017c444806509a201ac11280c327120472008c0110a86172432d84c1002a17ec2d882c108a20adc84f81c10cad00568f88e71031900468f880cf1ce2063404e400980b2025c34640018cc60bb4000801109820024873401180020bb4008850b09f604c2008c00105da198c0088015013e07cc28682ed0cc61794168832b219500561768663002217940068409014a000400a8875064e0efc0ff81c71fda09a403b809b024620bc652401180020ddc43a82ed097e131c75282c91a5e362417683770002131c75284bf0022003400a8fed04d201dc091922e802343546978da68003005400080770016003402d837705da198c04d8123022200447068409090201b41f0847b1c5e097c0a94011802a026c02d800f014a0ff42a080a9003100061bb887505da198c74a848318aa070400083bf0bc9000600083650186198c74a848303820ddc62a800d10ea386408880fd016a2ecc2528211014a10247db8f991e3e168c7d140018cc60ddc006836510ea34fc008814707723a5462a80d9090607041768041208212f42f28de1000101063318377001a0d9443a8d3f00223a5462a80d905da019c3d283d50195004605981110a820294020400d802a016c1bb887505da198c8a48007001a03143818ff901460d642ba849f00160df41ca81cb018601dc62a806100ce3ddc25780b9083a06fc03e400d86ee50cc02583770cc6003424180111c26044410c93cb00e24322009c5b90059004600686630906079c0f68875077d0036025801500b60ddc43a82ed0cc601dc00583bd01da0b2406f8e2f0f1200342f28155043217242e58fc31bda1eac04894470022004a006c04b002a01dc00580df1c5e1e241de83770cc6034c08882190d924a24048800d029e48ba06fc01502de01da025c50b21aa012c1b2889b01bd03b6130885c81bf435428583650385012e28581e700ee072c8a48007002a037c025913301d9012e341804a81db03b4341802481db153c69e40eb8b72018a06fc0df08b503a601184c881cf16e400740e58f221932001c0032595003e001800e81c7000c08540e1800608ba06fc00303a101de001807681bb000c0ee40978006025a00cc0030031035e001850881ab000c0a14069800601a2066c0030a6103260018494818f000c24740c3800603a205cc003036902de00180ec8167000c31440af800612e2056c003070d02a600184e4814b000c21140a380060dd204ec0030281026e00194b28127000c9f0408d80061aea044c0032611020e00192488103000c416407f80062fd203ec003184101ee0018aa080f3000c5b7406f80062f1a035c00315dd01960018a0a80c7000c543405f80062f4202cc0031685015e0018bde80ab000c533404b8006294a024c0031529011e0018a188073000c5194033800627a2018c003148100be0018b7c805b000c5f5402b800630b2014c0031891009e0018c12804b000c560401f8006275200dc0031449005e00189c2800b000c2dd800e8007001400d80590186151c00b80490076007c1ae8003004a09ac2f0837b02210096002801b00b2009c203840500060094061801f06ba18c43c0871700b6151c01882451bba019470e85de804f001400d80590186007c2a3933b004e09144e44027800a007c00d805922ee000c061835d00b6151c00b826b0bc611cc0644003803e005c8578025000a)) (q (ReplayFast.packedGroup 5 0x2c05c40178022000c00580b900060004005838500ea003602980c28003008418f802100060034008800b001e000421880c30012017400b83591eee014c2dd801a802f00ec00280030042004400480190186014c005805d00760004218801706ca3dda00cc0030016018a00bc2fd001e161c001800b00ee041418a86dd203a0194004c051001100060018001001a345a000c00108aa0272004c04d00cd000e001809d003a09f40018011003e003c2dc806f005a0e1401d8005002e19dc0048d450d221c0411181db22a243fa004c38500020bf4189867700124b4436e8791009209b409c85e7006a0064061401f8002000c0738058803b00040018011003a039c016401d803a000c073806e803b000c01d800501ce01641c2801e800f062c02040038022003c01d800505fa000c05e80268007001c00180c2800f00ec00282fd004a00040078089070a02fc04991e48007000c0c3818b000d000e01d800505fa0094000802300220dbc37a86f920221e5c00190e5017600f400e4025801e16ec02380bf004a00ec00280cd23c9009617e807a8047003c2dd8023008e2e9c4b5844500a2003c05f818b1cc9008e007813d002216ec000803506f2030c7908005012a16fc17e80250046009c04480990c95009605f8f430009007e0c580da803b01f403f802b27c601d2001c0030085005e087806e8017005c0008039002e00d4005801d006e057c8bd9177080a044c8b882c4803b002c00b822d05ca00d489e89c900d5005e0058017231e007401d81e4803b002c00b918f0a86528ca5a8213011e1a3c731820f09b2086c2db842f08e206a200bc011001e011426c806b016e16ec02d8025003d002e035803b002e002c16e8c5d01fe003c0088045027a02dc2dd801d003d002e0058017006e00d4744815f22ee00fc775401d8b760014019920b0061005e0058011002e12bc007804509b2000456f801d01aa01ac05b85bb00b600961b08030803b002c1b28ef4801700e4005803b0072000400b84af001e013c035916900c209a400e85bb015d00762a38001002201140a6801d204a01a40128cc300aa3aa2034ccc700aa3b3a030c663078a0862027c071007300ec02283670022013c1d182dd00c207e401c4061827a3cda00bc03b002d00e60348ebe802f00e403580170a8e0b74093403980d600742a38017008a00e48bb918d08fa11c400084c508920cec9d185b10bba0efc7af877e807301dc0358017001e000426085bb000a02b401c836321e100fe744827706760a9c23b85b6802f00440228017009e0e8c7c94017802e01ac01d801d008a0d94779800d011a3bac2c7866322d2) (q (ReplayFast.packedGroup 3 0x400a80038022001c00680090006002c1c2802a80130004008800d000e3bbc0048385005203240bd400d8006002c777801100120174006800100ea00bc03c84d10c3203d428740078002004400480030016001c03a8917005d001e008803b000a000c0058eef0012006448b800700f9006600080c903160cc2004c0090005003601d8001001a003c00a8005001a00440078013002f000c0058635070a1e5c2dc840300be01dca34891700ae012c330807300da41c2006c0170006003c00585bb001a006a00bc017003200ec00280010006002c061908d00a601d431a8797239e19342df8f210106002200cc0110006) (ReplayFast.packedGroup 0 0xec00280110006003c00980010006005c0074001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33495 : (runProg 6 (evenMask 217) (s33495,get4 s33495 0) p33495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33495 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4262,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5259,Z811,Z811⟩,⟨Z1729,Z5767,Z1729,Z1729⟩,⟨(R u121 Z2961 121),(R Z7130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4463 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5366,Z1079,Z1079⟩,⟨Z1968,(R (R Z6586 u44 44) u108 108),Z1968,Z1968⟩,⟨Z3355,(R (R Z7339 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z446 14),Z4670,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5476 u115 115),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2187,Z6869,Z2187,Z2187⟩,⟨Z3615,Z7552,Z3615,Z3615⟩⟩,⟨⟨(R Z596 u108 108),Z4858,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u29 Z1555 29),(R Z5654 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z7012 u44 44) u108 108),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3862,(R Z7762 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4287,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z5279 u114 114),Z864,Z864⟩,⟨Z1782,(R Z5800 u124 124),Z1782,Z1782⟩,⟨(R u57 Z3034 57),Z7181,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4494 u100 100) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R Z5388 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),Z6733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3427,(R (R Z7384 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z488 u78 78),Z4769,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1328,(R Z5502 u115 115),Z1328,Z1328⟩,⟨(R Z2241 u111 111),Z6894,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3670,Z7612,Z3670,Z3670⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4884 u115 115),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1600 u93 93),(R (R Z5675 u100 100) u115 115),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2630,Z7052,Z2630,Z2630⟩,⟨(R Z3967 u124 124),(R (R (R Z7812 u44 44) u108 108) u111 111),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4322 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5312 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5838 u114 114) u115 115),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3211,(R (R Z7261 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z339 7),(R Z4571 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5417 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2070 120),(R (R Z6775 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3501,(R Z7445 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z523,Z4792,Z523,Z523⟩,⟨Z1384,(R Z5603 u115 115),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z6927,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3752,Z7677,Z3752,Z3752⟩⟩,⟨⟨(R u71 Z739 71),(R Z5203 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R (R Z5701 u100 100) u115 115),Z1640,Z1640⟩,⟨Z2842,Z7074,Z2842,Z2842⟩,Z4022⟩⟩,⟨⟨⟨Z156,Z4368,Z156,Z156⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5345,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1924,(R (R Z6154 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7298,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4630 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5452 u100 100) u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2121 121),(R Z6841 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩,⟨⟨Z557,(R Z4833 u115 115),Z557,Z557⟩,⟨Z1432,Z5625,Z1432,Z1432⟩,⟨Z2423,(R Z6972 u28 28),Z2423,Z2423⟩,⟨Z3818,(R (R Z7729 u44 44) u108 108),Z3818,Z3818⟩⟩,⟨⟨Z777,Z5239,Z777,Z777⟩,⟨(R u65 Z1689 65),Z5737,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7101,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z4209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4268 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z5263 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5773,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7146,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z285,(R Z4470 u100 100),Z285,Z285⟩,⟨(R u54 Z1086 54),Z5372,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1975 u118 118),(R (R Z6674 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3373,(R Z7353 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z456,(R (R Z4686 u114 114) u124 124),Z456,Z456⟩,⟨(R u121 Z1276 121),(R Z5482 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,(R (R (R Z6878 u44 44) u108 108) u111 111),Z2202,Z2202⟩,⟨Z3620,(R (R (R Z7561 u44 44) u108 108) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),(R Z4866 u124 124),(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨Z1560,(R (R Z5658 u100 100) u115 115),Z1560,Z1560⟩,⟨(R u57 Z2515 57),(R (R (R Z7031 u44 44) u108 108) u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3868,Z7771,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4294 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5285,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,(R (R Z5809 u115 115) u124 124),Z1791,Z1791⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7192 u28 28),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4512 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R Z5392 u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2016 71),Z6742,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3437,Z7404,Z3437,Z3437⟩⟩,⟨⟨(R Z492 u78 78),Z4774,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1338,(R Z5589 u100 100),Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u61 61),Z6901,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3708,(R (R Z7623 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z707 7),(R Z4893 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1604,(R (R Z5681 u100 100) u114 114),Z1604,Z1604⟩,⟨(R Z2635 u52 52),(R Z7058 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3989,(R (R Z7829 u44 44) u108 108),Z3989,Z3989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u115 115),Z5317,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1876,(R Z5852 u124 124),Z1876,Z1876⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7268 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4590,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5434,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),Z6785,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3517,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z532,Z4798,Z532,Z532⟩,⟨Z1389,Z5609,Z1389,Z1389⟩,⟨(R Z2396 u78 78),(R Z6936 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3757,(R Z7692 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z754 u111 111),(R Z5210 u100 100),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1651,Z5716,Z1651,Z1651⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7078 u44 44) u108 108),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4429,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5351,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u54 Z1934 54),(R (R Z6218 u44 44) u108 108),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3318,Z7302,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z402 1),(R Z4644 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5457,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2128 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩,⟨⟨Z574,(R Z4839 u100 100),Z574,Z574⟩,⟨(R u29 Z1459 29),Z5631,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2463,Z6985,Z2463,Z2463⟩,⟨Z3830,(R Z7741 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z791,(R Z5245 u124 124),Z791,Z791⟩,⟨(R u65 Z1698 65),(R Z5746 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),Z7109,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4275,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5269,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),(R (R Z5781 u115 115) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z3020 57),(R (R Z7154 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4478 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u54 Z1095 54),(R Z5376 u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1984 7),Z6715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3384,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z469,(R (R Z4702 u115 115) u124 124),Z469,Z469⟩,⟨Z1296,(R Z5488 u114 114),Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z6886,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3649,(R (R Z7584 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4871 u115 115),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1578,(R Z5664 u100 100),Z1578,Z1578⟩,⟨(R u54 Z2566 54),Z7040,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3882,(R (R Z7783 u44 44) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4307 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z5292 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5818 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7211 u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4554,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5398 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z6756,Z2035,Z2035⟩,⟨Z3456,Z7416,Z3456,Z3456⟩⟩,⟨⟨Z503,(R Z4779 u115 115),Z503,Z503⟩,⟨Z1358,(R (R Z5593 u100 100) u115 115),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z6918,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3716,(R (R Z7639 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),Z5195,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5687 u100 100) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7062,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3998,(R (R (R Z7850 u44 44) u108 108) u111 111),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4350 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5321 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1900 117),(R (R Z5868 u115 115) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7283 u44 44) u108 108),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4602 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5438 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R (R Z6789 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3525,Z7456,Z3525,Z3525⟩⟩,⟨⟨Z541,(R Z4811 u124 124),Z541,Z541⟩,⟨Z1393,(R Z5615 u124 124),Z1393,Z1393⟩,⟨Z2405,Z6940,Z2405,Z2405⟩,⟨Z3763,Z7705,Z3763,Z3763⟩⟩,⟨⟨(R u14 Z762 14),Z5215,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1657,(R Z5723 u124 124),Z1657,Z1657⟩,⟨(R u120 Z2860 120),(R Z7085 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4046⟩⟩,⟨⟨⟨Z194,Z4437,Z194,Z194⟩,⟨(R u29 Z1028 29),(R Z5355 u100 100),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1951,Z6422,Z1951,Z1951⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R Z4650 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5463,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6851,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3589,(R (R Z7518 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z580,(R (R Z4843 u100 100) u114 114),Z580,Z580⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5637,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6993 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3839,(R Z7747 u28 28),Z3839,Z3839⟩⟩,⟨⟨Z803,(R Z5249 u100 100),Z803,Z803⟩,⟨(R u65 Z1704 65),(R Z5755 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),Z7119,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4282,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z5275 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R Z5794 u124 124),Z1768,Z1768⟩,⟨(R u57 Z3030 57),(R (R (R Z7167 u44 44) u108 108) u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4489 u100 100) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5382,Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3390,(R (R Z7373 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z481,(R Z4730 u124 124),Z481,Z481⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5494 u114 114) u115 115),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6890,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3661,(R (R Z7601 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u14 Z654 14),(R Z4877 u114 114),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1588,(R Z5671 u100 100),Z1588,Z1588⟩,⟨(R (R Z2584 u52 52) u58 58),Z7045,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3895,(R (R Z7799 u44 44) u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4311,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5301 u114 114) u124 124),Z917,Z917⟩,⟨Z1822,(R Z5827 u114 114),Z1822,Z1822⟩,⟨(R u126 Z3205 126),Z7241,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4563,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5406 u114 114) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),(R (R Z6760 u44 44) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3491,(R Z7434 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z517,(R Z4787 u100 100),Z517,Z517⟩,⟨(R Z1365 u28 28),Z5599,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),Z6923,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3735,Z7667,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),Z5199,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1633,Z1633⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7070,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5341,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u117 Z1909 117),Z6122,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7294,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4616 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5444 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3548,(R (R Z7470 u44 44) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z546,Z4828,Z546,Z546⟩,⟨(R u84 Z1425 84),(R Z5619 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2411,(R (R Z6955 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3780,(R Z7715 u111 111),Z3780,Z3780⟩⟩,⟨⟨(R u14 Z771 14),(R Z5235 u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u1 Z1666 1),Z5731,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7095,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4448 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5362 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z6506,Z1959,Z1959⟩,⟨Z3341,Z7332,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4665 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5471 u124 124),Z1235,Z1235⟩,⟨Z2180,Z6858,Z2180,Z2180⟩,⟨Z3596,Z7532,Z3596,Z3596⟩⟩,⟨⟨Z589,Z4851,Z589,Z589⟩,⟨(R u126 Z1544 126),(R (R Z5645 u115 115) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3858,(R Z7753 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5253 u100 100) u115 115),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1723,Z5761,Z1723,Z1723⟩,⟨(R u121 Z2952 121),(R (R Z7124 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4263,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5768 u114 114),Z1735,Z1735⟩,⟨(R u121 Z2962 121),(R Z7132 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,(R Z4464 u124 124),Z247,Z247⟩,⟨(R u54 Z1080 54),(R Z5367 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1971 u118 118),(R (R Z6614 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3357,(R Z7343 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z450,(R (R Z4674 u114 114) u115 115),Z450,Z450⟩,⟨(R u121 Z1265 121),(R Z5479 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2188 u108 108),(R (R Z6870 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3616,(R (R Z7553 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z597 u108 108),Z4860,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u29 Z1556 29),(R Z5655 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2506 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3863,(R (R (R (R Z7763 u28 28) u44 44) u108 108) u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4288,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z5280 u115 115),Z873,Z873⟩,⟨Z1787,(R (R Z5802 u114 114) u115 115),Z1787,Z1787⟩,⟨(R u121 Z3056 121),Z7182,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4506 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),Z5389,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),(R Z6738 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3428,(R (R Z7388 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z489 u78 78),Z4771,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1331,(R Z5508 u124 124),Z1331,Z1331⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨Z3689,(R (R Z7614 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4887 u124 124),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1601 u93 93),(R (R Z5678 u100 100) u124 124),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2632,Z7054,Z2632,Z2632⟩,⟨Z3984,(R (R Z7814 u44 44) u108 108),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5314,Z943,Z943⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5841 u114 114) u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3228,(R Z7262 u111 111),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z340 7),(R Z4583 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5431 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6779,Z2071,Z2071⟩,⟨Z3503,(R Z7446 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z525,(R Z4793 u114 114),Z525,Z525⟩,⟨Z1385,(R Z5606 u124 124),Z1385,Z1385⟩,⟨(R u126 Z2386 126),(R (R Z6928 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3753,(R (R (R Z7682 u44 44) u108 108) u111 111),Z3753,Z3753⟩⟩,⟨⟨(R u71 Z742 71),(R Z5206 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R (R Z5707 u100 100) u124 124),Z1642,Z1642⟩,⟨Z2843,Z7075,Z2843,Z2843⟩,Z4024⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4421 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5346 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1925,(R Z6158 u111 111),Z1925,Z1925⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7299,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4631 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),(R Z5453 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2123 121),(R Z6842 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3568,(R (R Z7497 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4836 u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),(R Z5626 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2424,Z6976,Z2424,Z2424⟩,⟨Z3823,(R Z7733 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z778,Z5240,Z778,Z778⟩,⟨(R u65 Z1692 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7103 u44 44) u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4269,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z5266 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1760 u100 100),(R (R Z5774 u114 114) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7147,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z289,(R Z4474 u100 100),Z289,Z289⟩,⟨Z1088,Z5373,Z1088,Z1088⟩,⟨(R Z1976 u118 118),(R (R (R Z6690 u44 44) u108 108) u111 111),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3375,(R Z7355 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z4687 u114 114) u124 124),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u121 Z1277 121),(R Z5483 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R (R Z6880 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3635,(R (R Z7563 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),Z4867,(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u29 Z1566 29),(R (R Z5661 u100 100) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u57 Z2521 57),(R (R Z7033 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3875,(R (R Z7772 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4295 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5286 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1802,(R Z5810 u115 115),Z1802,Z1802⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7195,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4532 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5395 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3451,Z7405,Z3451,Z3451⟩⟩,⟨⟨Z493,Z4776,Z493,Z493⟩,⟨Z1339,(R Z5590 u100 100),Z1339,Z1339⟩,⟨(R (R Z2318 u46 46) u61 61),Z6910,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3710,(R (R (R Z7627 u44 44) u108 108) u111 111),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4896 u115 115) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u93 93),(R (R Z5682 u100 100) u115 115),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2637 u52 52),Z7059,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3990,(R (R (R Z7837 u44 44) u108 108) u111 111),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z87,Z4341,Z87,Z87⟩,⟨(R u84 Z997 84),Z5318,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1893,Z1893⟩,⟨(R (R Z3233 u61 61) u64 64),Z7273,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4594,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5435,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,⟨Z3519,(R (R Z7450 u28 28) u111 111),Z3519,Z3519⟩⟩,⟨⟨Z535,Z4800,Z535,Z535⟩,⟨Z1390,Z5610,Z1390,Z1390⟩,⟨Z2402,Z6937,Z2402,Z2402⟩,⟨Z3759,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z758,Z5211,Z758,Z758⟩,⟨Z1653,Z5717,Z1653,Z1653⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7081,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4430,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),(R Z5352 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨Z3319,(R (R Z7303 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4645,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5458 u114 114),Z1222,Z1222⟩,⟨Z2131,(R Z6847 u28 28),Z2131,Z2131⟩,⟨Z3574,(R (R Z7508 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z575,(R Z4840 u100 100),Z575,Z575⟩,⟨(R u29 Z1461 29),(R Z5632 u114 114),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6987,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3833,(R Z7743 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z794,Z5246,Z794,Z794⟩,⟨(R u65 Z1700 65),(R Z5752 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),Z7110,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5788 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z3021 57),(R (R Z7159 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R Z4479 u100 100),Z296,Z296⟩,⟨Z1103,(R Z5377 u115 115),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6716,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3385,(R (R Z7366 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z470,(R (R Z4703 u115 115) u124 124),Z470,Z470⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5489 u115 115),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6887,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4874 u124 124),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1584,(R Z5665 u100 100),Z1584,Z1584⟩,⟨(R u54 Z2567 54),Z7041,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3883,(R (R Z7787 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4308 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5296 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5821 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 Z3200 126),(R (R Z7223 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4560,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5401 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6757,Z2041,Z2041⟩,⟨Z3458,(R (R Z7419 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z509,(R Z4782 u124 124),Z509,Z509⟩,⟨(R Z1362 u28 28),(R (R Z5596 u100 100) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6919,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3719,(R Z7646 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z719 7),(R Z5196 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5688 u100 100) u115 115),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7063,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4351 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5325 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1902,(R (R Z6014 u44 44) u108 108),Z1902,Z1902⟩,⟨(R Z3259 u125 125),(R (R (R Z7287 u44 44) u108 108) u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4604 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5441 u124 124),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6798,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3545,(R (R Z7457 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z543,Z4812,Z543,Z543⟩,⟨Z1421,Z5616,Z1421,Z1421⟩,⟨Z2406,Z6941,Z2406,Z2406⟩,⟨Z3764,(R (R Z7708 u44 44) u108 108),Z3764,Z3764⟩⟩,⟨⟨Z768,(R Z5216 u114 114),Z768,Z768⟩,⟨Z1658,Z5724,Z1658,Z1658⟩,⟨(R u117 Z2865 117),Z7086,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4438,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5356 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,(R (R Z6434 u44 44) u108 108),Z1952,Z1952⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),(R Z4652 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5465,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6852 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3591,(R Z7526 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z583,(R (R Z4847 u100 100) u124 124),Z583,Z583⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5638 u114 114) u115 115),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6994 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3840,(R Z7749 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z804,(R Z5250 u100 100),Z804,Z804⟩,⟨Z1706,(R Z5756 u115 115),Z1706,Z1706⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7120,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4283,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z5276,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5795,Z1771,Z1771⟩,⟨(R u57 Z3031 57),Z7176,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4490 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5383,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z6726,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3422,Z7377,Z3422,Z3422⟩⟩,⟨⟨Z482,(R Z4731 u124 124),Z482,Z482⟩,⟨Z1322,(R (R Z5497 u114 114) u124 124),Z1322,Z1322⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6891 u28 28),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3663,(R Z7602 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u14 Z657 14),(R Z4881 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1589,(R Z5672 u100 100),Z1589,Z1589⟩,⟨Z2625,Z7046,Z2625,Z2625⟩,⟨Z3915,Z7802,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4312,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z5302 u114 114),Z932,Z932⟩,⟨Z1825,(R (R Z5830 u115 115) u124 124),Z1825,Z1825⟩,⟨(R u126 Z3206 126),(R (R Z7244 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4565 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5407 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z6764,Z2058,Z2058⟩,⟨Z3495,Z7437,Z3495,Z3495⟩⟩,⟨⟨Z518,Z4788,Z518,Z518⟩,⟨(R Z1366 u28 28),Z5600,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6924,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3737,Z7673,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),Z5200,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1635,Z1635⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7071,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4365,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z5342,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1911 117),Z6134,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7295,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4618,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5446 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),Z6823,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3550,(R (R Z7475 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z547,Z4829,Z547,Z547⟩,⟨Z1426,(R Z5620 u115 115),Z1426,Z1426⟩,⟨Z2413,Z6964,Z2413,Z2413⟩,⟨Z3784,(R (R Z7719 u44 44) u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u14 Z772 14),Z5236,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u1 Z1672 1),(R Z5732 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7096,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4201⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4451 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),Z5363,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,(R (R Z6518 u44 44) u108 108),Z1961,Z1961⟩,⟨Z3351,(R Z7333 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R Z4666 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5472,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),(R (R Z6859 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3606,(R (R Z7535 u44 44) u108 108),Z3606,Z3606⟩⟩,⟨⟨Z593,Z4852,Z593,Z593⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5646 u115 115),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R (R Z2502 u108 108) u111 111),(R (R Z6998 u28 28) u111 111),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3859,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5256 u100 100) u124 124),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1724,(R Z5762 u114 114),Z1724,Z1724⟩,⟨(R u121 Z2955 121),Z7127,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4264,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5769 u115 115),Z1743,Z1743⟩,⟨(R u121 Z2963 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4466,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1082,(R Z5368 u115 115),Z1082,Z1082⟩,⟨(R Z1973 u118 118),(R (R Z6638 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3359,Z7346,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4675 u114 114) u115 115),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u121 Z1270 121),Z5480,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6871 u111 111),Z2189,Z2189⟩,⟨Z3618,(R Z7554 u111 111),Z3618,Z3618⟩⟩,⟨⟨(R Z598 u108 108),(R Z4862 u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u29 Z1557 29),(R Z5656 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2507,(R (R Z7023 u44 44) u108 108),Z2507,Z2507⟩,⟨Z3864,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4289 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R Z5283 u124 124),Z882,Z882⟩,⟨Z1788,(R (R Z5805 u114 114) u124 124),Z1788,Z1788⟩,⟨(R u121 Z3057 121),(R (R Z7184 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4509 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),Z5390,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2010 71),Z6740,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3430,(R (R (R Z7392 u44 44) u108 108) u111 111),Z3430,Z3430⟩⟩,⟨⟨Z490,(R Z4772 u100 100),Z490,Z490⟩,⟨Z1336,(R Z5587 u100 100),Z1336,Z1336⟩,⟨Z2308,(R (R Z6897 u44 44) u108 108),Z2308,Z2308⟩,⟨Z3696,Z7617,Z3696,Z3696⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4888,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1602 u93 93),(R Z5679 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2633,Z7056,Z2633,Z2633⟩,⟨Z3986,(R (R Z7823 u44 44) u108 108),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5315 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5842 u114 114),Z1871,Z1871⟩,⟨Z3230,Z7265,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z341 7),(R Z4584 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5432,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),(R Z6783 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3505,(R Z7447 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z526,(R Z4794 u115 115),Z526,Z526⟩,⟨Z1387,Z5607,Z1387,Z1387⟩,⟨(R u126 Z2388 126),Z6932,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3754,(R Z7690 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z745 71),Z5207,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5711 u114 114),Z1644,Z1644⟩,⟨(R (R Z2848 u53 53) u56 56),Z7076,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4422 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5347 u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,Z6166,Z1928,Z1928⟩,⟨(R u126 Z3306 126),Z7300,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4642 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5454,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2125 121),(R Z6843 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3569,(R Z7502 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4837,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1437 84),(R Z5627 u115 115),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2426,(R (R Z6978 u44 44) u108 108),Z2426,Z2426⟩,⟨Z3824,(R Z7736 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z783,(R Z5241 u114 114),Z783,Z783⟩,⟨(R u65 Z1694 65),(R Z5742 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7106,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4271,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z5267,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5777 u114 114) u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z3018,(R (R Z7148 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4476 u100 100),Z292,Z292⟩,⟨(R u54 Z1089 54),Z5374,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1977,(R (R Z6698 u44 44) u108 108),Z1977,Z1977⟩,⟨Z3378,(R Z7356 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4688 u114 114) u124 124),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1282 u93 93),(R Z5486 u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2207,Z6884,Z2207,Z2207⟩,⟨Z3644,Z7572,Z3644,Z3644⟩⟩,⟨⟨Z638,Z4868,Z638,Z638⟩,⟨(R u29 Z1568 29),(R Z5662 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7037,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3880,Z7777,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4305 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z5290 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1813 u100 100),(R Z5816 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7198 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4535 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5396,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R (R Z6744 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3452,(R (R Z7407 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z496,Z4777,Z496,Z496⟩,⟨Z1340,(R Z5591 u100 100),Z1340,Z1340⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6913 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3713,(R (R Z7629 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z713 7),(R Z4903 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R Z5685 u100 100) u124 124),Z1606,Z1606⟩,⟨(R u117 Z2757 117),Z7060,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3992,(R (R Z7839 u44 44) u108 108),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z88,(R Z4347 u114 114),Z88,Z88⟩,⟨(R u84 Z998 84),Z5319,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1894 u53 53),(R (R Z5856 u114 114) u115 115),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7274 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4600 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5436,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6787,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3521,(R Z7452 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z538,Z4802,Z538,Z538⟩,⟨Z1391,(R Z5611 u114 114),Z1391,Z1391⟩,⟨Z2403,Z6938,Z2403,Z2403⟩,⟨Z3760,(R (R Z7694 u28 28) u111 111),Z3760,Z3760⟩⟩,⟨⟨(R u14 Z759 14),Z5212,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1654,(R Z5719 u114 114),Z1654,Z1654⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7083,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R Z4043 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4434,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R Z5353 u100 100),Z1023,Z1023⟩,⟨(R u54 Z1940 54),(R (R Z6334 u44 44) u108 108),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3323,Z7308,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),Z4646,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1223 120),(R Z5459 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z577,(R Z4841 u100 100),Z577,Z577⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5633 u115 115),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6988 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3835,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3835,Z3835⟩⟩,⟨⟨Z801,(R Z5247 u100 100),Z801,Z801⟩,⟨(R u65 Z1701 65),Z5753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2945 57),Z7112,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4278,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5271 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5790 u114 114),Z1765,Z1765⟩,⟨(R u57 Z3022 57),Z7162,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4482 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1104,(R Z5380 u124 124),Z1104,Z1104⟩,⟨(R u7 Z1987 7),(R Z6721 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3386,(R Z7367 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z476,(R (R Z4704 u115 115) u124 124),Z476,Z476⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5492 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2235,Z6888,Z2235,Z2235⟩,⟨Z3654,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3654,Z3654⟩⟩,⟨⟨(R Z651 u93 93),Z4875,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,(R (R Z5666 u100 100) u114 114),Z1585,Z1585⟩,⟨Z2570,(R Z7043 u28 28),Z2570,Z2570⟩,⟨Z3885,(R (R (R Z7791 u44 44) u108 108) u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4309,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5297,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u115 115),Z5822,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z3202 126),Z7232,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4561,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5402,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z6758,Z2048,Z2048⟩,⟨Z3472,(R Z7424 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z514,Z4783,Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5597 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6920,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3722,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z720 7),Z5197,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5691 u100 100) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7064 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5326,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7289 u44 44) u108 108),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4614 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5442,Z1196,Z1196⟩,⟨(R u57 Z2100 57),Z6800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3546,Z7460,Z3546,Z3546⟩⟩,⟨⟨Z544,(R Z4826 u100 100),Z544,Z544⟩,⟨(R u84 Z1422 84),Z5617,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2407,(R (R Z6942 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3775,Z7712,Z3775,Z3775⟩⟩,⟨⟨(R u14 Z769 14),(R Z5220 u124 124),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1659,(R Z5726 u114 114),Z1659,Z1659⟩,⟨(R u117 Z2866 117),Z7088,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4440,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5357 u100 100) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,Z6470,Z1954,Z1954⟩,⟨Z3337,Z7325,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R Z4654 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5466,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6853 u111 111),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3593,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z584,(R Z4848 u100 100),Z584,Z584⟩,⟨(R u126 Z1539 126),(R (R Z5641 u114 114) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2495,(R Z6995 u28 28),Z2495,Z2495⟩,⟨Z3841,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3841,Z3841⟩⟩,⟨⟨(R Z805 u78 78),(R Z5251 u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1712,(R Z5759 u124 124),Z1712,Z1712⟩,⟨(R u121 Z2949 121),Z7121,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5277,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5796 u114 114),Z1773,Z1773⟩,⟨(R u57 Z3032 57),(R Z7178 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4491 u100 100) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1116,(R Z5384 u114 114),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R (R Z6727 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3424,Z7378,Z3424,Z3424⟩⟩,⟨⟨Z486,(R Z4732 u124 124),Z486,Z486⟩,⟨Z1325,(R Z5498 u114 114),Z1325,Z1325⟩,⟨(R Z2239 u108 108),Z6892,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3665,Z7605,Z3665,Z3665⟩⟩,⟨⟨(R u14 Z663 14),Z4882,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1597,(R Z5673 u100 100),Z1597,Z1597⟩,⟨Z2626,Z7047,Z2626,Z2626⟩,⟨Z3939,(R (R Z7804 u44 44) u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R Z5305 u115 115) u124 124),Z935,Z935⟩,⟨Z1831,(R Z5831 u115 115),Z1831,Z1831⟩,⟨(R u126 Z3209 126),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4567 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5410 u115 115) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2059 120),(R Z6769 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3498,(R (R Z7440 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z519,Z4789,Z519,Z519⟩,⟨Z1373,Z5601,Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z6925,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3739,(R (R Z7674 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z733 71),Z5201,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R (R Z5697 u100 100) u114 114),Z1638,Z1638⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7072 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4366,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5343,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u117 Z1914 117),Z6138,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3293 126),Z7296,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4624,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z5447 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3563,(R (R Z7479 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z548,Z4830,Z548,Z548⟩,⟨(R u84 Z1428 84),(R Z5623 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2415,(R (R Z6967 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3787,(R (R Z7723 u44 44) u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u14 Z773 14),Z5237,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u1 Z1674 1),(R Z5733 u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2914 120),Z7099,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4461 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5364,Z1076,Z1076⟩,⟨Z1963,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1963,Z1963⟩,⟨Z3352,Z7334,Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z4667 u124 124),Z436,Z436⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5474,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2185 u108 108),Z6863,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3613,(R (R Z7542 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z594 u108 108),(R Z4853 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1553,(R Z5652 u124 124),Z1553,Z1553⟩,⟨(R (R Z2503 u108 108) u111 111),Z7002,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3860,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z809,(R Z5257 u100 100),Z809,Z809⟩,⟨Z1726,(R Z5763 u115 115),Z1726,Z1726⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4266 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5262 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5772 u124 124),Z1756,Z1756⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7141 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z270,Z4468,Z270,Z270⟩,⟨(R u54 Z1083 54),(R Z5371 u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1974 u118 118),(R (R Z6658 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3372,(R (R Z7349 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4676 u114 114) u115 115),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u121 Z1271 121),Z5481,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R (R Z6874 u44 44) u108 108),Z2200,Z2200⟩,⟨Z3619,(R (R Z7557 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z599,(R Z4863 u115 115),Z599,Z599⟩,⟨Z1559,(R (R Z5657 u100 100) u114 114),Z1559,Z1559⟩,⟨(R u57 Z2509 57),(R (R Z7027 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3866,Z7769,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4291 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,Z5284,Z884,Z884⟩,⟨Z1790,(R Z5806 u114 114),Z1790,Z1790⟩,⟨(R u121 Z3060 121),(R Z7185 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4510 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R Z5391 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2013 71),Z6741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3433,(R Z7401 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z491 u78 78),Z4773,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1337,(R Z5588 u100 100),Z1337,Z1337⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3707,(R (R Z7619 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z705,(R (R Z4892 u114 114) u124 124),Z705,Z705⟩,⟨(R Z1603 u93 93),(R Z5680 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2634 u52 52),Z7057,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3988,(R (R (R Z7827 u44 44) u108 108) u111 111),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4338,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z5316,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,(R (R Z5845 u115 115) u124 124),Z1873,Z1873⟩,⟨Z3231,Z7267,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),Z4586,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5433,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2076 120),Z6784,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3506,(R Z7448 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z529,(R Z4797 u124 124),Z529,Z529⟩,⟨Z1388,Z5608,Z1388,Z1388⟩,⟨(R u126 Z2391 126),Z6934,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3756,(R Z7691 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),Z5209,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5715 u124 124),Z1649,Z1649⟩,⟨(R Z2850 u56 56),Z7077,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4424 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5350 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z401 1),(R Z4643 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),Z5456,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3570,Z7505,Z3570,Z3570⟩⟩,⟨⟨Z573,(R Z4838 u100 100),Z573,Z573⟩,⟨(R Z1443 u124 124),(R Z5630 u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2454,(R Z6982 u28 28),Z2454,Z2454⟩,⟨Z3825,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3825,Z3825⟩⟩,⟨⟨Z790,(R Z5242 u115 115),Z790,Z790⟩,⟨(R u65 Z1695 65),(R (R Z5745 u115 115) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),Z7107,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5268,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5778 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z3019 57),Z7151,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4477 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u54 Z1092 54),Z5375,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1981 7),Z6713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3382,(R Z7357 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z459 14),(R Z4692 u114 114),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1288,Z5487,Z1288,Z1288⟩,⟨(R Z2210 u44 44),Z6885,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4869,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u29 Z1569 29),(R Z5663 u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7038,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3881,(R (R Z7778 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5291,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5817 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7208,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4547 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5397 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z6754 u28 28),Z2030,Z2030⟩,⟨Z3454,Z7414,Z3454,Z3454⟩⟩,⟨⟨Z499,(R Z4778 u114 114),Z499,Z499⟩,⟨Z1341,(R (R Z5592 u100 100) u114 114),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6917,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3715,(R Z7633 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z714 7),Z5193,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5686 u100 100),Z1614,Z1614⟩,⟨(R u117 Z2761 117),Z7061,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3997,(R (R (R Z7843 u44 44) u108 108) u111 111),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4348 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5320,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1895 u53 53),(R (R Z5862 u114 114) u124 124),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7279 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4601 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5437 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3524,Z7454,Z3524,Z3524⟩⟩,⟨⟨Z540,(R Z4807 u114 114),Z540,Z540⟩,⟨Z1392,(R Z5612 u115 115),Z1392,Z1392⟩,⟨Z2404,Z6939,Z2404,Z2404⟩,⟨Z3762,(R (R Z7701 u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u14 Z761 14),Z5214,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1656,(R Z5720 u115 115),Z1656,Z1656⟩,⟨(R u120 Z2859 120),Z7084,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4436,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u29 Z1025 29),(R Z5354 u100 100),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u54 Z1943 54),(R (R Z6386 u44 44) u108 108),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3325,(R Z7310 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4649 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),(R Z5462 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6849,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3579,Z7515,Z3579,Z3579⟩⟩,⟨⟨Z578,(R Z4842 u100 100),Z578,Z578⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5636 u124 124),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6992 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3837,(R (R Z7745 u28 28) u111 111),Z3837,Z3837⟩⟩,⟨⟨Z802,(R Z5248 u100 100),Z802,Z802⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2946 57),(R (R Z7114 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4235 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4279,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z5272 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R Z5791 u115 115),Z1767,Z1767⟩,⟨(R u57 Z3029 57),(R (R Z7163 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4486 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1107,Z5381,Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z6723,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3388,Z7370,Z3388,Z3388⟩⟩,⟨⟨Z480,(R Z4707 u115 115),Z480,Z480⟩,⟨(R (R Z1312 u28 28) u58 58),Z5493,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6889,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3656,(R (R Z7594 u28 28) u111 111),Z3656,Z3656⟩⟩,⟨⟨(R u14 Z653 14),Z4876,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1586,(R (R Z5670 u100 100) u124 124),Z1586,Z1586⟩,⟨(R u54 Z2579 54),Z7044,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3886,(R (R Z7793 u44 44) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4310,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u114 114),(R (R Z5298 u114 114) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1819,(R (R Z5826 u114 114) u124 124),Z1819,Z1819⟩,⟨(R u126 Z3203 126),(R (R Z7234 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,Z4562,Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5403 u114 114) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z6759,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩,⟨⟨Z515,Z4786,Z515,Z515⟩,⟨(R Z1364 u28 28),Z5598,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6922 u28 28),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3733,(R (R Z7656 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),Z5198,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5692 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7068,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4363 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5340 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u117 Z1905 117),(R (R Z6086 u44 44) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7293,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4615 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z5443 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2102 57),(R (R Z6802 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3547,(R (R Z7464 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z545,Z4827,Z545,Z545⟩,⟨Z1423,Z5618,Z1423,Z1423⟩,⟨Z2409,Z6953,Z2409,Z2409⟩,⟨Z3776,(R (R Z7714 u44 44) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u14 Z770 14),Z5221,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u1 Z1663 1),(R Z5730 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7089,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z4192⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4446 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5361 u100 100) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z6498,Z1957,Z1957⟩,⟨Z3339,(R (R Z7328 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R Z4655 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1228 120),(R Z5467 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,Z6857,Z2171,Z2171⟩,⟨Z3595,(R (R Z7528 u28 28) u111 111),Z3595,Z3595⟩⟩,⟨⟨Z586,Z4849,Z586,Z586⟩,⟨(R u126 Z1541 126),(R Z5642 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2500,(R Z6996 u28 28),Z2500,Z2500⟩,⟨Z3854,(R (R Z7751 u28 28) u111 111),Z3854,Z3854⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5252 u100 100) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1715,Z5760,Z1715,Z1715⟩,⟨(R u121 Z2951 121),Z7122,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4285,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5278,Z859,Z859⟩,⟨Z1779,(R Z5797 u115 115),Z1779,Z1779⟩,⟨(R u57 Z3033 57),Z7179,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4492 u100 100) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,(R Z5385 u115 115),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z6732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3425,(R (R Z7379 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z487 u78 78),Z4768,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,(R (R Z5501 u115 115) u124 124),Z1326,Z1326⟩,⟨(R (R Z2240 u108 108) u111 111),Z6893,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3668,(R (R Z7608 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4883 u114 114),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1598,(R (R Z5674 u100 100) u114 114),Z1598,Z1598⟩,⟨Z2629,(R (R Z7049 u44 44) u108 108),Z2629,Z2629⟩,⟨Z3947,(R (R Z7808 u44 44) u108 108),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5306 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5837 u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7254 u28 28) u111 111),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4570 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5411 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2064 120),Z6773,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3500,(R Z7444 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z522,Z4791,Z522,Z522⟩,⟨Z1374,(R Z5602 u114 114),Z1374,Z1374⟩,⟨(R u126 Z2380 126),Z6926,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3741,(R Z7675 u111 111),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z736 71),(R Z5202 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1639,Z1639⟩,⟨Z2825,Z7073,Z2825,Z2825⟩,Z4020⟩⟩,⟨⟨⟨Z141,Z4367,Z141,Z141⟩,⟨(R u84 Z1010 84),Z5344,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,Z6146,Z1919,Z1919⟩,⟨(R u126 Z3294 126),(R Z7297 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z386,(R Z4628 u114 114),Z386,Z386⟩,⟨(R u120 Z1212 120),(R (R Z5448 u100 100) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2119 121),(R Z6840 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3564,(R (R (R Z7483 u44 44) u108 108) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z551,(R Z4832 u114 114),Z551,Z551⟩,⟨(R u84 Z1431 84),Z5624,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2417,Z6971,Z2417,Z2417⟩,⟨Z3789,(R (R (R Z7727 u44 44) u108 108) u111 111),Z3789,Z3789⟩⟩,⟨⟨(R u14 Z774 14),Z5238,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u1 Z1675 1),(R Z5736 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7100,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4462 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5365,Z1077,Z1077⟩,⟨Z1965,Z6582,Z1965,Z1965⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4668 u124 124),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5475 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2186 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3614,(R (R Z7548 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z595 u108 108),(R Z4857 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u29 Z1554 29),(R Z5653 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2504 u111 111),(R (R Z7005 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3861,(R (R Z7760 u28 28) u111 111),Z3861,Z3861⟩⟩,⟨⟨(R Z810 u78 78),Z5258,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1728,(R Z5766 u124 124),Z1728,Z1728⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33495 ok33495)
