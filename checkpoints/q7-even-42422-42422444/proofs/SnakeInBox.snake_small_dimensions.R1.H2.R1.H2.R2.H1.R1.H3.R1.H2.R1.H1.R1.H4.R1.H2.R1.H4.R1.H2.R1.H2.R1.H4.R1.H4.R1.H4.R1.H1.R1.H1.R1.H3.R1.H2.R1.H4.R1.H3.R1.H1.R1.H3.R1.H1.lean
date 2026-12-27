import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s32039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 936856481612562500) (lf 57349)) (node (lf 2886000675) (lf 5100634136) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 9150566945342316298294) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9740205143286557491204) (lf 105557411430411) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053937981793255562) (lf 981870486713892892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167996941) (lf 8634112164368642523208) (lf 5167996941) (lf 5167996941)) (node (lf 140753461969072) (lf 765688909446594572) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 11879587985) (lf 864790088797028363) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1053942375476805676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 9371981942711529554020) (lf 1827027) (lf 1827027)) (node (lf 140203773386943) (lf 6494019608349008805910) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579283) (lf 128652189450316) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608588390430) (lf 7822284277342989189172) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321375) (lf 1103490771766001706) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 891820489096872004) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1116991671687872536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 8412616123096857378880) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 7453376393276635529224) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 136348502523928) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 7379517370382741323804) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1035951066443415628) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 101165808386068) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1144013270459334708) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1053952271081603116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 1103472078054785036) (lf 1745097) (lf 1745097)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 1144030862645379156) (lf 121506572230805) (lf 121506572230805)) (node (lf 9371810785588483047582) (lf 1053941275965358132) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321425) (lf 1103489673596534846) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 891802893152731172) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 954873077803057176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 8412724209487914467392) (lf 57729796874249) (lf 57729796874249)) (node (lf 827469) (lf 7231790286609372577804) (lf 827469) (lf 827469))) (node (node (lf 647215) (lf 1035913685262712860) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1053928081825824796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 8412724220483030745172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 828759098391920660) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 105558217064459) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 1117009263874179116) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 134700241584150) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 891800697484918810) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 9371972909123995729972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 792726999885283370) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 9059893259) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 1144030862041055256) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 8265096218100487585864) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 6272586616372495335436) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 119852807585799) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 864790088797028396) (lf 1499315) (lf 1499315)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 747685509140365334) (lf 2105565) (lf 2105565))) (node (node (lf 10671546515) (lf 1053952273028038728) (lf 10671546515) (lf 10671546515)) (node (lf 104466222563498) (lf 1117019159478976556) (lf 104466222563498) (lf 104466222563498)) (node (lf 14832803997) (lf 1103478676735262756) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 891803996422455334) (lf 3211543) (lf 3211543))) (node (node (lf 106113677910173) (lf 1144042957273284714) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 981884780365316150) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7674521149379438624776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424585) (lf 909835988728627270) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 8191291226307494019142) (lf 548869)) (node (lf 15235063971) (lf 125351036813336) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 9150593966940080570422) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846502) (lf 6494019600652427411464) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13490069641) (lf 5100470283) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 1116978477548273692) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 981901273039798348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 98965375254580) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 105558217064492) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 9372063008604333998182) (lf 2023647) (lf 2023647)) (node (lf 1153061708313116862) (lf 7674611229068567592982) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1286173) (lf 139647037456460) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 8486367063997741006900) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 1103489672657010736) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 936857584882286662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 981884780365135896) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843527) (lf 1026926274868248640) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962059) (lf 7674755336560062316552) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017446539126980612) (lf 810733703893778460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8264961085922410414108) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1053967664244621388) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 909815095591780372) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 119852807847980) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040009) (lf 1103490769752735756) (lf 2040009) (lf 2040009)) (node (lf 3293443) (lf 8191246163922941165590) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 1026940568519524363) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926223028272) (lf 8412670159695316156468) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490593) (lf 1103490773510832196) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 1035937872303685656) (lf 15503515811) (lf 15503515811)) (node (lf 12101532530700077006856) (lf 8634103152771341254720) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324327) (lf 8191020978444014092300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 8634031075386093895708) (lf 12953460911) (lf 12953460911)) (node (lf 15101206735) (lf 8486529211176512684116) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 7305766418486741418004) (lf 2023655) (lf 2023655))) (node (node (lf 810733704834072708) (lf 1116998270033264704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1035947767908483116) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 1103492969715548186) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 891813891624452122) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1035953267681312868) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 9372062981116543303732) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 891806191687614506) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 116557292929035) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 1026943867054456856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206509461699) (lf 8265123239698251857992) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994831) (lf 891800696545394700) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 125353654517804) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 981883680853491756) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 9371981937213971415130) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 936836693490270230) (lf 1810621) (lf 1810621))) (node (node (lf 13745439023113) (lf 1144024265575612488) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465551409306) (lf 1144050653250650156) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825498701915) (lf 1103496268921569316) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 891806195445710890) (lf 3326231) (lf 3326231))) (node (node (lf 123705863938193) (lf 85764859985944) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336097181763) (lf 1053942375476985910) (lf 42336097181763) (lf 42336097181763)) (node (lf 134155788124324) (lf 7305604282303086018568) (lf 134155788124324) (lf 134155788124324)) (node (lf 3260747) (lf 936859785516154954) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 8191291228506517274698) (lf 548875)) (node (lf 12013887651) (lf 139646432804888) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276696404100) (lf 9150611981338590085174) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 119852807421963) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 7822230220953321111580) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1053958868151468108) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7674737324360576057356) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 981883683873701940) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1026926274868150316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023575) (lf 134702523547656) (lf 2023575) (lf 2023575)) (node (lf 17249067201) (lf 7453277321781414592534) (lf 17249067201) (lf 17249067201))) (node (node (lf 156132597514260) (lf 1008922873824018516) (lf 156132597514260) (lf 156132597514260)) (node (lf 140200686117023) (lf 8265042163909842763828) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 134702926594110) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 114359947558992) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3260783) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 900825483422728216) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 8265096213702441074752) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139978) (lf 5682263784414951669772) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 79174300680324) (lf 900805696441352220) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819226795) (lf 8486367050803601473564) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1117019159478976588) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 6272631656766815633428) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074117) (lf 1008906378532012043) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 128649974612012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950537) (lf 1103478675661520916) (lf 16711950537) (lf 16711950537)) (node (lf 3514795) (lf 8191264178321450680342) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 1117012562409111563) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744825) (lf 8412697181293080428596) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821457) (lf 1103492972668338246) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 999900283486847014) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 125351037075480) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 9372062987713613070400) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538449985582) (lf 6272568601973985820684) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 105562176487468) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 9371981933915436531796) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161192) (lf 8191246162823429537812) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7822230220957683957892) (lf 954873077803057163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819341483) (lf 1026943867054456876) (lf 12819341483) (lf 12819341483)) (node (lf 999920078253801626) (lf 16443179168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 7453376403172240179226) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 1117018059967332363) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 7010429355525432049672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 7674737344151785357360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 85771235328024) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 1117018059967332376) (lf 101166882275464) (lf 101166882275464)) (node (lf 1053955576127045770) (lf 9371927884122838220872) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9372022478413690945710) (lf 6272640659568023879692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10035389090457605734408) (lf 128649974349831) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1387137825643986964) (lf 1116991671687872556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647124) (lf 8486529217773582450784) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640414) (lf 6272631657866327261206) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 119855827861580) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 8043600170231632674868) (lf 12953559221) (lf 12953559221)) (node (lf 12913153249393756454942) (lf 134702523793446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 107764488863812) (lf 3162395) (lf 3162395))) (node (node (lf 1008894837821505680) (lf 1008892084880637976) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042054213) (lf 8265096208204882935862) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 855771899257929736) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 7453376422963449479230) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 981883680853491736) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736542807803314182) (lf 900825483691229248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 7674701293364533772296) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1269899) (lf 125351036649483) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8633886960198017777692) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1053962166686400588) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 1071933684510949388) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1035926879402246196) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1144019866924613676) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716375) (lf 134699302060040) (lf 16577716375) (lf 16577716375)) (node (lf 2105569) (lf 101165136936982) (lf 2105569) (lf 2105569))) (node (node (lf 88521223397525) (lf 1053958868151468043) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 981883680853688372) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 134704134553680) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 891813892295540772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1035933474257109016) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071985919098699946) (lf 6272559594774731063308) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 954848888546885643) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 981870486714155036) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 1144050653250650188) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 1116992771199516683) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1008922871206674476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1103478675795738646) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 8781587010278994346006) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1144034161448697946) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557105825) (lf 9371954894725486215220) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005126304) (lf 1103512763877933126) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522871) (lf 855775195645329446) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 981901273039798296) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 1035937872303718472) (lf 13490495625) (lf 13490495625)) (node (lf 17114718443) (lf 7453160222693544607756) (lf 17114718443) (lf 17114718443))) (node (node (lf 1695879) (lf 9060319276) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 8634103132980131954716) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 8486511200076538052698) (lf 6107586627) (lf 6107586627)) (node (lf 16712130745) (lf 936830093333495828) (lf 16712130745) (lf 16712130745))) (node (node (lf 30238650343447) (lf 1026930675263766600) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819259563) (lf 1053967664244621356) (lf 12819259563) (lf 12819259563)) (node (lf 14832853205) (lf 16442982504) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 90170691747876) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1117019160485757030) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 7047258149) (lf 7674512142180183867400) (lf 7047258149) (lf 7047258149)) (node (lf 3227975) (lf 891820490707484740) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 98965375057944) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 810733698323677212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 9371954905720602493000) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248690353) (lf 747674510937079820) (lf 17248690353) (lf 17248690353))) (node (node (lf 14026940557) (lf 136348770959404) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 954863182198259756) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804037) (lf 9150621011627589025888) (lf 14832804037) (lf 14832804037)) (node (lf 141304358953151) (lf 7674584207470803320854) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10671595675) (lf 125351037075467) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956087) (lf 9150404814656219037748) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 1103496269055787046) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 12349341800) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453062800) (lf 1144000075715018776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681115943859833552900) (lf 9371900852629469298742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526599) (lf 999887087334047752) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 1071961172301643838) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 7674755370644922777670) (lf 90117)) (node (lf 11208532131) (lf 116553870049304) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 9371927874227233570870) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 828753600028393480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205143287027277830) (lf 109960223064088) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 1008892084880769052) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 9150620998433449492552) (lf 5436448837) (lf 5436448837)) (node (lf 17181573296) (lf 792710507210866700) (lf 17181573296) (lf 17181573296))) (node (node (lf 14027071633) (lf 900818890580885556) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1116992771199516716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728711) (lf 9150639028225121796196) (lf 1728711) (lf 1728711)) (node (lf 1153061708850118878) (lf 7231889371298733047830) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14698143899) (lf 136348502523980) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 8043645206227906461748) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862815) (lf 134701583761450) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178789) (lf 936856485370658884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1144013269854748696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486189767) (lf 9371846814931498893376) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960523) (lf 7674737322161552801800) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 136347495104523) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 819740899189112860) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1053965465221333068) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 855771900063236116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 1117002666804314156) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040021) (lf 1103473177566429196) (lf 2040021) (lf 2040021)) (node (lf 3195139) (lf 8781532967083465801750) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1144030862041055243) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 1116991671688069172) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 1103490773108179006) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 981894675969933336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023300) (lf 8486511185782886891584) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 827437) (lf 7305577262904345001996) (lf 827437) (lf 827437))) (node (node (lf 81605370723245044590002182) (lf 1053928081825431563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 1116978477548535836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 8634085149367948017748) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 891813891221798932) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 954868683179196480) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 1144030862041055276) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 1103512760656707606) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 936836693758705690) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 9371981916323250487348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 720652915320127496) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 891813892698193962) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 85770966892555) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1026940568519524376) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 8486457146985404858440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 828747003226963980) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 119852807585803) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 900818886352863276) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 9371972930014716657754) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 792721505414152214) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 1117002667811340360) (lf 12282159251) (lf 12282159251)) (node (lf 104466222563482) (lf 1144040757645852716) (lf 104466222563482) (lf 104466222563482)) (node (lf 1008927827197329564) (lf 134702523777060) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227927) (lf 936839992696242214) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954589) (lf 1144042956669141003) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 1008906378532192310) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370116) (lf 675614717875765256) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490121) (lf 936857586492899398) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286727) (lf 3277151) (lf 936857581124190278) (lf 286727)) (node (lf 11476983971) (lf 126450682658840) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 9371954895824997842998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 7674611221371986198536) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 900799099506311300) (lf 116557292929048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288703013) (lf 6715425576528734748700) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1008922871206674508) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 954868679756480556) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 1103463281693196296) (lf 1826967) (lf 1826967)) (node (lf 17249067257) (lf 765694407004733462) (lf 17249067257) (lf 17249067257))) (node (node (lf 15944730714125) (lf 139646433067019) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341567) (lf 9371810779537410097204) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 1103490772168654896) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 108862389420102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 1026920777309929496) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 1035933474257207360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 8191291192222633558024) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017453136196747268) (lf 810733698323546123) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 8633895967397272535068) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1117018059967332428) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 936836693356052500) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 954863182198259723) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505322647) (lf 123151745384492) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101239497) (lf 134699570495500) (lf 15101239497) (lf 15101239497)) (node (lf 3318163) (lf 891795196571336726) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 1035947770123173978) (lf 103914654638221) (lf 103914654638221)) (node (lf 21475369008) (lf 8634031088580233429044) (lf 21475369008) (lf 21475369008)) (node (lf 15101305041) (lf 1103496271069052996) (lf 15101305041) (lf 15101305041)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 1053952271081603096) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 9150611986836148224064) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 666609717644263436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 1144000076319801372) (lf 1433745) (lf 1433745)) (node (lf 1581233) (lf 9150539909450900865052) (lf 1581233) (lf 1581233)) (node (lf 15101206729) (lf 8634103163766457532500) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 855765300040679444) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 109960223096904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622837) (lf 1053962166686400556) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 134701181567012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 909828290133966874) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 1053967664244621319) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 7379562420672666271798) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 909820590197129258) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 1144037459110920216) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314800843) (lf 8412697192288196706376) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994799) (lf 936836692819181580) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 126452897726508) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1008905279020367916) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 9150639022727563657306) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 999887088273571862) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 153933305790484) (lf 1144024264971190283) (lf 153933305790484) (lf 153933305790484)) (node (lf 1581245) (lf 7379517383576880857140) (lf 1581245) (lf 1581245)) (node (lf 53332690034719) (lf 134701181108260) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408153) (lf 101166882226224) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454621) (lf 819740897712504856) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734143692867) (lf 1116992771199696950) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 7674539163777948139528) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 111063023288394) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 936859780147445834) (lf 286739)) (node (lf 15235113123) (lf 819754091852234776) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 9371972910223507357750) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 936849886690279432) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 123154362794008) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8043591149838238384156) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1117009263874179148) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 891789699013197836) (lf 2007251) (lf 2007251))) (node (node (lf 5570224147) (lf 981883680853491723) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 1035933474257109036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005383) (lf 1103489669972656136) (lf 14967005383) (lf 14967005383)) (node (lf 2105593) (lf 7674638250666331865110) (lf 2105593) (lf 2105593))) (node (node (lf 156132597514252) (lf 1026937269984591883) (lf 156132597514252) (lf 156132597514252)) (node (lf 12819292335) (lf 8412616116499787612212) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 105558217064472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 8412670166292385923136) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139946) (lf 720657313635139596) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 85771571798154) (lf 900805692213133323) (lf 85771571798154) (lf 85771571798154)) (node (lf 16040452267) (lf 7822320292945868685340) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1144040757645852748) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 6493992585651732906004) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 1026920777309929483) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 136347495530540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354475966664) (lf 134702523645972) (lf 136354475966664) (lf 136354475966664)) (node (lf 3547567) (lf 909809595080851478) (lf 3547567) (lf 3547567))) (node (node (lf 6936696433977169445004) (lf 1117012563684425818) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 9371927873127721943092) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 1103496271203270726) (lf 15101206689) (lf 15101206689)) (node (lf 3359031) (lf 101166210678822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 126450682920984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 981894675969966152) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 6493929530858903093260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 105557411594251) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 8412724189696705167388) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9150639019429028773972) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 891794097059708948) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087519248516) (lf 981894678989979720) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819341467) (lf 1053965465221333036) (lf 12819341467) (lf 12819341467)) (node (lf 990912328639266970) (lf 134703329050692) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 747687708834709540) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1117018061242564708) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 8412580088802280210486) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 891809490222497840) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 9060057112) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 1144039658134208536) (lf 101166882259080) (lf 101166882259080)) (node (lf 1053962173398212746) (lf 8412724213885960978504) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17248936145) (lf 828753600296828940) (lf 17248936145) (lf 17248936145))) (node (node (lf 9731940489) (lf 128652189450284) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 1144013269854748716) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681532436) (lf 8634103170363527299168) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640382) (lf 6493992586751244533782) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404098780955983101962) (lf 119852807847947) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 1103489671985922086) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 108864000491590) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079196) (lf 1026906483658555416) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042086981) (lf 8412670160794827784246) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 882793497022201864) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 7674737351848366751806) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1008905279020367896) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 7822320312737077985344) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1621353597059760200) (lf 7305793433487435923464) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1400971) (lf 126452897726488) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 9150395794262824747036) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1117012562409111628) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 720658413683654676) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1116991672695062580) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 109956263641132) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577519767) (lf 1103512759717183496) (lf 16577519767) (lf 16577519767)) (node (lf 2105537) (lf 1071957876451164182) (lf 2105537) (lf 2105537))) (node (node (lf 88521223397517) (lf 1117009264881107028) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 1008905279020564532) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818512) (lf 134705074077790) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309867) (lf 101166076461092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1053947873035026456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 8412697187890150195264) (lf 57729796874309) (lf 57729796874309)) (node (lf 876645) (lf 6493920523659648335884) (lf 876645) (lf 876645))) (node (node (lf 385041) (lf 954848892238331932) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 1008892084881031196) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 8412697198885266473044) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 8191102047635353419796) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626131) (lf 1116992772475125814) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1026937269984591916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 134702523662358) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 1071939182069088278) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 1026943869403299936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 8486529193584326639668) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 134704133898320) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8781505954281794551846) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 1026937269984591896) (lf 12416589991) (lf 12416589991)) (node (lf 14027399305) (lf 1053952271081635912) (lf 14027399305) (lf 14027399305)) (node (lf 16040943823) (lf 7674521151578461880332) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 5100634123) (lf 1433759) (lf 1433759)) (node (lf 1482931) (lf 9371972895929856196636) (lf 1482931) (lf 1482931)) (node (lf 1745107) (lf 8634085152666482901082) (lf 1745107) (lf 1745107)) (node (lf 17249018041) (lf 1071938082557460500) (lf 17249018041) (lf 17249018041))) (node (node (lf 84022336846697872777953286) (lf 1026930672914726923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819259547) (lf 1117018059967332396) (lf 12819259547) (lf 12819259547)) (node (lf 14832853149) (lf 134706147623022) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 792724804620124198) (lf 3490065) (lf 3490065))) (node (node (lf 12819095703) (lf 1144040758250029158) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 666607518621007880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 909834889216999492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 100064618266648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 819740897712635932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436448843) (lf 8486529204579442917448) (lf 5436448843) (lf 5436448843)) (node (lf 17181819088) (lf 8781397853597086302220) (lf 17181819088) (lf 17181819088))) (node (node (lf 10805715081) (lf 139646432804875) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447573) (lf 981884780365135916) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 9371981940512506298464) (lf 14832803989) (lf 14832803989)) (node (lf 141304358887615) (lf 8781388851895389683734) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10537361555) (lf 125353654517836) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956079) (lf 9371765743541136310324) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862875) (lf 134701315325990) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 130854233047150) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 98959536521240) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 8265123229802647207990) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 87970057879560) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 7453376426261984362564) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 8191264204709729747014) (lf 155653)) (node (lf 11476967587) (lf 119852807585816) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 8412724203990356328502) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731907717) (lf 109960491499544) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 1026906483658686492) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 9371981927318366765128) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 882806691430170636) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 900818886352863243) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 1144014369366392876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 9371999957110039068772) (lf 1728663) (lf 1728663)) (node (lf 1153061708850118846) (lf 7305676347593705472022) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14698111123) (lf 136347495530507) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 134702523875376) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 107762877792324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 900819985864507416) (lf 12148056227) (lf 12148056227)) (node (lf 15503794375) (lf 954868679756578880) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 139647037456408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 7822239228152575868956) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1144037459110920268) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 882793497827508244) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1144024264971190316) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 1103475376589717516) (lf 1843401) (lf 1843401)) (node (lf 3252619) (lf 7453376400973216923670) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 1008926169741606923) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 1144013269854945332) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1103503967247908926) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 1008916274136809496) (lf 11745419427) (lf 11745419427)) (node (lf 12101532526851584983048) (lf 9150593972437638709312) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 630829) (lf 7453151215494289850380) (lf 630829) (lf 630829))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 8043735265026314502172) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632368042000) (lf 9150593983432754987092) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089207) (lf 936849887495585812) (lf 2089207) (lf 2089207))) (node (node (lf 117110136348821) (lf 1008911878707740736) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 1008926169741606956) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1103475377529241626) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 87971265839130) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 9150639001836842729524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 6051162634893771505672) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 7453376411968333201450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 98965106622475) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 1053962166686400536) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 9150539933640156676168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718415) (lf 747685508469276684) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140957193) (lf 123154362794028) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 98961147199532) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 8634112174264247173210) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 101165808402454) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1117002668079775816) (lf 12282224791) (lf 12282224791)) (node (lf 104466222497946) (lf 1117021358502264876) (lf 104466222497946) (lf 104466222497946)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 91270203375654) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454623) (lf 1144050653854679160) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 1026920777310109750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370084) (lf 720660611901636616) (lf 134155788370084) (lf 134155788370084)) (node (lf 3195211) (lf 108864000032838) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 8781587036667273412678) (lf 155659)) (node (lf 12013854883) (lf 128649974349848) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 8486529194683838267446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 7305703361494888349704) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 116557561364504) (lf 1138699) (lf 1138699)) (node (lf 3288702989) (lf 7084360458003596869660) (lf 3288702989) (lf 3288702989)) (node (lf 5436465227) (lf 1026937269984591948) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 101164465848332) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 954862082686615563) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 981890277923356716) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 134700912934920) (lf 2023623) (lf 2023623)) (node (lf 2105599) (lf 8781415873493153955862) (lf 2105599) (lf 2105599))) (node (node (lf 1279038238836817932) (lf 981901276059746388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117047) (lf 900818886621462580) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587343) (lf 1103503966308384816) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 1071965573703647302) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 1053942375476805656) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1053947873035124800) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 936823496263729160) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 702640716170477700) (lf 810733704162213916) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 8043645193033766928412) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1144039658134208588) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 999887088139354132) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 981884780365135883) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 125351037075500) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950549) (lf 1103472078591655956) (lf 16711950549) (lf 16711950549)) (node (lf 3326211) (lf 8781541974282720559126) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 1053962168632688730) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 9150539922645040398388) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304993) (lf 1103503967650562116) (lf 15101304993) (lf 15101304993)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 1117002666804314136) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 9371972915721065496640) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 8781316788803793485836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 98959536521227) (lf 1695889) (lf 1695889)) (node (lf 1450129) (lf 9371900838335818137628) (lf 1450129) (lf 1450129)) (node (lf 14027399313) (lf 9150611997831264501844) (lf 14027399313) (lf 14027399313)) (node (lf 2023607) (lf 7305793440084505690132) (lf 2023607) (lf 2023607))) (node (node (lf 954862087519248530) (lf 109960491532360) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711688377) (lf 1117012562409111596) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 134701315784742) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 936849887898239002) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 1053967664244621323) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 864791189114060854) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 720657313366704136) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 85770966892568) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 1035953265466703896) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314768067) (lf 8634058121173113978952) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485263) (lf 87970326315020) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957257) (lf 126450682658827) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856932) (lf 1026919677798285356) (lf 169328347856932) (lf 169328347856932)) (node (lf 1744981) (lf 9371999951612480929882) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 87970997403670) (lf 2089087) (lf 2089087))) (node (node (lf 153933305790472) (lf 116557292929100) (lf 153933305790472) (lf 153933305790472)) (node (lf 1548469) (lf 819754093328646196) (lf 1548469) (lf 1548469)) (node (lf 69825498701903) (lf 1103512761596231716) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490073) (lf 891809493980594224) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454609) (lf 900805692213133336) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 1144014369366573110) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 747685508200841224) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 114361558171728) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 900818886352863256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 9371981917422762115126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498697) (lf 101164197412872) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 123151744958475) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8264952078723155656732) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1008926169741606988) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 8781541968785162420236) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1008905281637974068) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 1053947873035026476) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005335) (lf 1103490769484300296) (lf 14967005335) (lf 14967005335)) (node (lf 17249018081) (lf 8781442895090918227990) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279038238836817932) (lf 1035944471588290644) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 9371846808334429126708) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818512) (lf 134703463465030) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 765702103586127908) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 8486457142587358347328) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857655943338) (lf 6051198665889813790732) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 85771370446980) (lf 85767007469579) (lf 85771370446980) (lf 85771370446980)) (node (lf 12819226791) (lf 8486403079600620503068) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1117021358502264908) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 828752501322055700) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465157) (lf 1035927978913873974) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 139646433067052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 8781559988681230073878) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 1144034161180262490) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744801) (lf 8412724202890844700724) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821409) (lf 1103503967784779846) (lf 17248821409) (lf 17248821409)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 128649974611992) (lf 11879637157) (lf 11879637157)) (node (lf 14027399365) (lf 1008916274136842312) (lf 14027399365) (lf 14027399365)) (node (lf 110621361574202983892762670) (lf 7231799293808627335180) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302663) (lf 109960223064108) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 9150593952646429409308) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 9372062998708729348180) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 7674755343157132083220) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 981894675969933323) (lf 1237015) (lf 1237015)) (node (lf 12685041835) (lf 1144037459110920236) (lf 12685041835) (lf 12685041835)) (node (lf 999919527894007962) (lf 134703463268422) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 891802896910827556) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1144039658738401380) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8633941017687197483062) (lf 5033746499) (lf 5033746499)) (node (lf 6778806341) (lf 7305577260705321746440) (lf 6778806341) (lf 6778806341)) (node (lf 3162439) (lf 891817192172601406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 2952986635) (lf 1630343) (lf 1630343)) (node (lf 58826892337187) (lf 1144040757645852696) (lf 58826892337187) (lf 58826892337187)) (node (lf 1053962173196812426) (lf 8486511190180933402696) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248936113) (lf 7305658327697637818380) (lf 17248936113) (lf 17248936113))) (node (node (lf 10805715085) (lf 136348502523948) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 900819985864507436) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295916741) (lf 9150612004428334268512) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563509310) (lf 7305649325995941199894) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590831888008332066826) (lf 119856096297036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 8412535051706494795828) (lf 12685058205) (lf 12685058205)) (node (lf 12913288357932668928030) (lf 1103490771497566246) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244315) (lf 114361558630480) (lf 3244315) (lf 3244315))) (node (node (lf 8265006124671624773776) (lf 1053928081825431576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926090784102505085681668) (lf 8486457137089800208438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 891800696276959240) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 891817186803892286) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 1026919677798285336) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106338197510) (lf 8043681241621995257920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311496) (lf 7674728314962298044424) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1663115) (lf 128651921014808) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9371756723147742019612) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1144034160575987788) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7674521155976508391444) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1116991671687872523) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1026930672914726956) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568218308758) (lf 1103463281961631756) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248821441) (lf 7674701301061115166742) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638235) (lf 1117009263874179083) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200551833775) (lf 1026919677798481972) (lf 140200551833775) (lf 140200551833775)) (node (lf 23623114832) (lf 16443179112) (lf 23623114832) (lf 23623114832)) (node (lf 3326251) (lf 7453376408669798318116) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1144019866924613656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 8634058116775067467840) (lf 44535120437257) (lf 44535120437257)) (node (lf 876621) (lf 828743704692031500) (lf 876621) (lf 876621))) (node (node (lf 647185) (lf 1008892084880637963) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 1026906483658948636) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 8634058127770183745620) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16712130791) (lf 6494019607249497178132) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 900825487650652224) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 1035944469373550636) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 1103492969447112726) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 747685509408800794) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615890572) (lf 1035951068658057312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695649) (lf 8634103146174271488052) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 134705073422430) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 7674737338654227218470) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 1053958868151468056) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 1117002666804346952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 675616916899020812) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 9328754732) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 9371981903129110954012) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 8486529214475047567450) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 7674539171474529533974) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256524826167014998022) (lf 1026930675532202056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819194011) (lf 1144039658134208556) (lf 12819194011) (lf 12819194011)) (node (lf 15101305045) (lf 1103473179177041956) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 101166211137574) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 1117021359509012586) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 9371846809433940754486) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 720658412878348296) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 100059182202891) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 85767007600668) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 9150611991234194735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181819056) (lf 828755799320117260) (lf 17181819056) (lf 17181819056))) (node (node (lf 11879456905) (lf 139647305891884) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 1008906378532012076) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 8634112179761805312100) (lf 14295802005) (lf 14295802005)) (node (lf 140204310388959) (lf 828753600967917590) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407060603027) (lf 126450682920971) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 7379562419573154644020) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195679) (lf 1103512761730449446) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 891817190561988670) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 100059182366744) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 8412697182392592056374) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 1071944681372106760) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 7674737355146901635140) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 909835983359918150) (lf 286725)) (node (lf 12013838499) (lf 123151745122328) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404162) (lf 8634085132875273601078) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846534) (lf 7674593206973476683784) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13490004101) (lf 9060319256) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 1053928081825562652) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 9150639012831959007304) (lf 5436448781) (lf 5436448781)) (node (lf 974899) (lf 891813890684928012) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 98961147199499) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857885867424645268) (lf 900825483422728236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827015) (lf 9372063007504822370404) (lf 1827015) (lf 1827015)) (node (lf 1153061708849987774) (lf 7453250300183650320406) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043492070650799079562) (lf 136348770959436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 8412580087702768582708) (lf 12953575599) (lf 12953575599)) (node (lf 17114587355) (lf 1103486374122078256) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 909835987118014534) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 954863182198259736) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 981890277923455040) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164155175485482) (lf 891787499989942280) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000833945388945089052676) (lf 85764859985931) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8043600157037493141532) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1035953265466703948) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 891800697082265620) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 100060658843659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 116553870311468) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040033) (lf 1103478675124649996) (lf 2040033) (lf 2040033)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 1026940570868416602) (lf 103914654638229) (lf 103914654638229)) (node (lf 21475369022) (lf 8043735278220454035508) (lf 21475369022) (lf 21475369022)) (node (lf 123710025113761) (lf 134702925938750) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326257) (lf 855785095410728998) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 1026930672914726936) (lf 12282290339) (lf 12282290339)) (node (lf 12101532530700077023240) (lf 8486529200181396406336) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 8412670146501176623132) (lf 1450159) (lf 1450159)) (node (lf 14027448521) (lf 9371954912317672259668) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 101165002719252) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283269) (lf 1116998269764829248) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1026940568519524396) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 1103478676064174106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1035953265466703879) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 9371999930721760002100) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772475619) (lf 6272523563778688778248) (lf 15772475619) (lf 15772475619)) (node (lf 3506497) (lf 7674737340853250474026) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 100064618266635) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 1117012562409111576) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 9371900862525073948744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718383) (lf 882793497290637324) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 125351036813323) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 954862082686615596) (lf 1466531) (lf 1466531)) (node (lf 1728659) (lf 9150621008329054142554) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 891800697216483350) (lf 2007229) (lf 2007229))) (node (node (lf 819742003734659206) (lf 1144024264971190279) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103366039781530) (lf 1144042956669141036) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332690034767) (lf 1103490771363348516) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 101166479573034) (lf 3293463) (lf 3293463))) (node (node (lf 106113677893777) (lf 1144050653250650123) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1035927976699068470) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 828747002958528520) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 1071965575314260038) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 999907975907491910) (lf 286731)) (node (lf 15235080355) (lf 136347495268376) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 8634103147273783115830) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 882806691161735176) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 119855827861528) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 7379508363183486566428) (lf 3020201997) (lf 3020201997)) (node (lf 5436465223) (lf 1035944469373550668) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 7453376395475658784780) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 954862086377865268) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 1008911876090232876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630359) (lf 1103473177297993736) (lf 1630359) (lf 1630359)) (node (lf 17249067233) (lf 7305703369191469744150) (lf 17249067233) (lf 17249067233))) (node (node (lf 1279038238836817932) (lf 981901273039798283) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117039) (lf 7822320306140008218676) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587295) (lf 134701986414640) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 936859783905542218) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 1144014369366392856) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 1116998268757835840) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 5534689831825006821388) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 702640716170477700) (lf 819740903148535836) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 8412580074508629049372) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1053968763756265548) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 87970863185940) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 1008906381149601846) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 126450682921004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711852233) (lf 1103473178103300116) (lf 16711852233) (lf 16711852233)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 1117012563415990362) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 9371900851529957670964) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890896033) (lf 134703328591940) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 1144024264971190296) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 9371981922920320254016) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 6051207673089068548108) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 100059182366731) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 8412697168098940895260) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 9371972926716181774420) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 7674737328758622568468) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 954873081225707592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120780468) (lf 1144034160575987756) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999920078253867162) (lf 134701986873392) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 101165405372442) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 1117018060974129252) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 7822284278442500816950) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 828743704423596040) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 7453376415266868084784) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 85763786211339) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 1053967664244621336) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982089117834) (lf 9150566955237920948296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452495) (lf 738667311682322444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219409) (lf 126453166161964) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 1053941275965161516) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681647172) (lf 9372063002007264231514) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 1071944682311630870) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 153933305774088) (lf 116553870311435) (lf 153933305774088) (lf 153933305774088)) (node (lf 1548445) (lf 7822239241346715402292) (lf 1548445) (lf 1548445)) (node (lf 69825498701855) (lf 1103478676869480486) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 104465953980478) (lf 3522841) (lf 3522841))) (node (node (lf 864779649745649808) (lf 981870486713761816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505183301) (lf 8043735279319965663286) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 101165808287752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 122058139566174) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 98961147199512) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9371999931821271629878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7305766411889671651336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155211) (lf 125353386082328) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8412526031313100505116) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1026940568519524428) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 909804097522712588) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1026919677798285323) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1116998268757737516) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 1103496267042521096) (lf 14966907031) (lf 14966907031)) (node (lf 17249018049) (lf 936849887629803542) (lf 17249018049) (lf 17249018049))) (node (node (lf 156132597465100) (lf 1053958870097805396) (lf 156132597465100) (lf 156132597465100)) (node (lf 17114325175) (lf 954862082686812212) (lf 17114325175) (lf 17114325175)) (node (lf 23623114846) (lf 134703731900490) (lf 23623114846) (lf 23623114846)) (node (lf 3195179) (lf 792723701350400036) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 1026926274868150296) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207784521898) (lf 6124985642184786214924) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139271) (lf 954848891969896476) (lf 139271) (lf 139271)) (node (lf 16040452263) (lf 8633977032190565351452) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 1144042956669141068) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 738671709728833556) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 981901273039798316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 134700107366420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 936831192845123606) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 1144034160575987723) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 8634085131775761973300) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 134703462809670) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 7305766428382346068006) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 136347495530520) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 1026930672914759752) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 7305586270103599759372) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 5100634119) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 8486529180390187106332) (lf 3557187603) (lf 3557187603)) (node (lf 5704933443) (lf 8412724223781565628506) (lf 5704933443) (lf 5704933443)) (node (lf 25233924200) (lf 909808495569223700) (lf 25233924200) (lf 25233924200))) (node (node (lf 30238247673875) (lf 1008916276754251848) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684976283) (lf 1035953265466703916) (lf 12684976283) (lf 12684976283)) (node (lf 15101305051) (lf 134705073881182) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 936838893184614436) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1144039658134208523) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 900819986133090358) (lf 13356277955) (lf 13356277955)) (node (lf 7047258181) (lf 7453151213295266594824) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 104465953521726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 98965106622488) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 1117021358502264856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478159274122) (lf 8634085142770878251080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040730801) (lf 7453232280287582666764) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 136347495268363) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 100060658843692) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 9371972933313251541088) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884026638398) (lf 7453223278585886048278) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404368998033136959498) (lf 125353386082380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 8486322028001467220020) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1103492970520854566) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 122058140024926) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880453079184) (lf 1116978477548142616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 9150539923744552026166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 936836692550746120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8781541996272953114686) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1053941275965161496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512067) (lf 8265042170506912530496) (lf 13490512067) (lf 13490512067)) (node (lf 1621361843598295112) (lf 882780300735184904) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1155085) (lf 128649974185995) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 7084369465202851627036) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1026943867054456908) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 747685509006147604) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1116991672963498036) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 1035937872303685676) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843413) (lf 1103466580496564236) (lf 1843413) (lf 1843413)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1117009265149542484) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833759) (lf 1035926877187440692) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212113) (lf 134706147819630) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 109956263641112) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 9150566950839874437184) (lf 57729259970569) (lf 57729259970569)) (node (lf 876589) (lf 7010429357724455305228) (lf 876589) (lf 876589))) (node (node (lf 647199) (lf 1026906483658555403) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 1035913683047907356) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 9150566961834990714964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 765693307493105684) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283283) (lf 105562176585792) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 1053958868151468076) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558295504352788506) (lf 1103496267982045206) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 882793498230161434) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1053965467167572064) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 9150611980239078457396) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 134706147213416) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 891803992664358950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 1117009263874179096) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1144024264971223112) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 8781325796003048243212) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 116553870049291) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 9150638988642703196188) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 8634103167064992415834) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 738678309885607958) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856606773254) (lf 1035937874518523976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12013887643) (lf 1053968763756265516) (lf 12013887643) (lf 12013887643)) (node (lf 15101304989) (lf 1103475378200330276) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 882796797167697958) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 1117021359777448042) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 954863182198439990) (lf 13624729795) (lf 13624729795)) (node (lf 13134550210374361710628) (lf 7305586267904576503816) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 107764488405060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 105562176487448) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15771984035) (lf 954848888547016732) (lf 15771984035) (lf 15771984035)) (node (lf 42336231399437) (lf 9371972920119112007752) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973613744) (lf 7305676342096147333132) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940553) (lf 819754097288069172) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 1026920777309929516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 9150621013826612281444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 7674593214670058078230) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698127515) (lf 128649974611979) (lf 14698127515) (lf 14698127515)) (node (lf 11732417495893667069982) (lf 864790089602433076) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114603743) (lf 1103478677137915946) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 104464342908990) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 105557411594264) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 8486484158687564480566) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 6272631650169745866760) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539285) (lf 891820485338775620) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p32039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c1b440ad81f602b2058c0970161459e0e985a303e145962d981f28f771d8c3dd51638b22458627185528f7b19643c8c70d0e110f2640687bc87871b8437483c287830f2437183c08ee3213c3b8472980321ca43c8515f813207648a9504180de41028aec1cf01c11e5e3cb827aa05b015c816515b8506437a8acc2b30ce108f6035823ca2af01bc8ab47558b6607c2061c7550185455e292808aa2ab041425180e0a2a704148a8c4a501c1434686880a8a29f024c869514d859a44fa84dc7d50e6d1d3e061909b0e9d452e16380e0a2931dcc3eb514787aa449a859c29b216545160829140a2871f5c3f2c8510fc9450604d82a701c111ce04e8472a277019c061874f109e1cdc03f800721691f6608081f08ea7030c3a78753109e210439b87d92276105223bc09d08ed44fe03982a901c144f621e84bea273070c0489138a277002403f50c1861a430289cc111226f0c348695135807a02a23abc0c30eae203441a86528f3343e43cc512381d612548915131891a019c1ea9130a267019c898c437082d44be075849b0be2448a3acc759018544b63778382a257030c3a7884f0e6e01fa894c4fd0a65449e3128466a24b43e43f8512388721c960338724a2431d3c06150b5a16a08f241ec853107a1a3288fc067223d020e0338082a23f010403d50b180ce42c286ec067008610fc03e50c180ce437440687910476004c00390c0a1bb019c39f876721b944763b18774a18f006406190c70e451e6e406879aa2370ab4338437f838602441bf47d190821f423efc7bf0fbd0dfe1bf81730f7a20343bc50d1a1a2030a3a8c7510185432606190c902e54466156867a9757287c1d54ac987fa08a252ed0f90e8d09de04982768e9b1fcc3df874c8e971e6c406874a943f211c3e249f593ea287c5d5812f153127d64fa812d02662b224faca5d026e27d2394c80d0e5142b626a90ac8e631cc43fe5117a0d2165a88ac6af0da5444e42c880390a6200a423c849108d44463ab80c28fef214c3fb510f856619f2886d0a105d9442e22a8682a213213480d510785960f0a882c2ed22071ec43e5884d0da942be07a90aea203129c07050ff8966164287ec0f3015943ee03881db063a059a3cbc0c3218e1e5a3cac84f0f291e36420878ca1f3210439d50f380d643ca869c0690186434c0af50d9a1421b4a3a2d0d90e8943de3cb90d9a1b20b0a87ac053209d43ce01f807aa1e321443a250ef90a21e5a872c06b21c943463a7884f0e851e260738289058502b604b805101591cae028805303751c863c487910e421cac39b87dd21a143b63a980c28e4b030c3a787530e421c9439b87d921a3434403f50eb90821f62874c791101a1f72873c7a505854396100823ca1c70f5420e50e1820616cc0fb50df81861d3c390879f0585437603d800502b5436e3a290d990a21e8286bc09d21ab1284070476390821d8a869c76310821d4a3d2c72b0f4943460048416a15f025c0d290ae8ebf213c3af50b180f6030c8588736a19f0e8c162477790661dda85ed0bd0f11433615a8334a197213c3c4477390a21dca3eac84f0fa943263b990c790a21d42862c0c30ea61c943b1815ca18704540b347658eca20cc3c750c182b601ec85fc75f217b213c39b475d90a21d7285dc051208542e616583caa16f1cac3c8482990a620a285ac79101861cac3ab50b3840208ea858c84f0e9d42be02c80aca04b408436847b98d5e4092399c70d0cbe1c12107c7330f710836106820f0d4542b627890ab8ffa1b54398c7311095215635790a30e6b1cd442a50a98596429e38d8682a14b1ac430b86d0a1471abc37a50a1908a1eae42987aaa13f211436a50998d56426239ac73510861b5284ec2bb0749426e39087ed0981426616c8300a12f04a417750958d4a1c4c36e50938d160bba848c6af0da9423e8228038a11b1fe4278508b902e1cc43e383a6a1131adc37a50878f821ece42b87b28f5b16543fb885310251cbe3d683a70e5e1f12842c85510ae1ea2841c2d305dd20fe41f868ca1031df43fcc8490ff141fe35d87048edb1cc43b6507d8fea200642b8800a0f71a344028849107d41e61b1836505ce0a0283bc77d20eb21243d642c9859e0b240705073806600d42e8507184260acc140506f86e61baa836c2af050141ae2ca9069908e212440a45e38d4e178a833c70b0db9419635b8379061d418e00f8035081141861b1836720bf026c10282b10501144e28b8513024d417617c8119029116be1ef85aea0b71aac1a3837105fd416608a8148a0af0b0c82ac789109e1e7a829c0cd01ba07c2828c0750d9210aa827c06f01f6022a826c7db209720cc3b2504986da0b6c17f504781a6036401c5045840e0824351504380de040c820c45b011540fe07d81cf03dd40f633d8683055a40ee25980e0a07303ec81bc1cf03e140d607d806f08b2022a0fcc115029507ce0fc80c903e516de25f87d5109e1fb22d7c09d095211ba2d2c5b70b5e1baa2cfc5a50b3e1baa819c6ab045a17a2815c09d07b240aa818c4a300ea112c1eb842aa05f074c2d384a50b2140b603780ff08ae022a815c4a108dd08a6118822900712076429881ca053118429f50278c064052812c6d320471bcc810c843203f215c42a501d824a061a80dc6b30da9406626f84e10071405e36a868705d9405610582af04a5) (ReplayFast.packedGroup 6 0x42b20a9c4e30a9d05360a9801f029949be2f183e709dd49b604880950ad248dc401926b9026165a934c2b10741499e352926688230f7c2154407880e008c20852678e261baa932c05d24c70f6420452618ad2165a92fc2db06cd49763fb84eea4b7137427f525982fe06ea92bc6470de14956366851ca4a71b3419952518e360b2c33e524f85a60de4188524d8d3a17942f1806307b61022925c3710dd549262b290a2a48f1c6437552458b8218c2921c1eb078949061bb8362a47f170c2f150698b3a41a436a523d8b8248ee20085e2a4731b8c33d52378ad214f291ac091012a481c26a908da11a2012919c55b244542e638d90b8a4631c6c375522f902620543fb884709e21a1436a522da4520bba915c5c50b8600e2914c6870da9489e26e854ca44b1a9c375522382fe153a910c66701c1487e50f83a6a43b07a40f180e0a4370dbc3755219828a0c124bec137032923b64be864511d9485e1bb83a6a42b1a4431852138b821792908c2050501483e048808f03254836402920b908e1b52904c4a5099e0382903c4d50a7d481603587dd21d642dc876800f0479480e04a84991031480602e80aea373040c8dc51ffa1e21f5a8fec3d5087247ee20b91f9a13601fa8a8c1d3020645428fbc069106a41340af51f5808603ac21f807ea3e7171c31851f18abe06f28f7c11d036940762c284e30a9915262a4901ca3db17b4327415b838e0c340ad51eb8aee15328f4c1a9034e46128b7c1cf076607da808c1ab0dd54016020807e8b9f173c8b75003a00a124424d9002a00b40442479004a3cf17e42ff86a2a3cb1aac37551e38ac21baa429c85321c947863ef8414a193024c14e90c8a3bf0dd417f479781260a743cb50bda17a08f28eed13308110ee61df83b90dd5476e251842aa3b3053c2b081b8a3af199438151d5a17a08ea874d0e9047d474e16c82fea3a3114c04551cf8e6e124440c51cd80e2076c07051cb8d8a1c3c2bf8706a39300f421e848500fa297652e80a6a38f1d043f984c2a38b07740b351c38cea1baa8e0c5c10bc546fe32c8634a3630e841b791b0a2bb01c48ae46798cf21baa8dec0df09a146ee29a8176a373169c0fa51b78e221c128dac11102e546ce0e18172a3630b841b351af871203828d6c2ab03be454a8d5c1df207546a60a5815302320bfa8d3c3cf0829469632d80e0a2e7076c0389172a3470a542f7864ea0770ae481d51a18b8218da874d0e90835467e24280a6a33b3a3c2f88e968e4f05748258726a33716cc8ccc4a309a1465e1eb8408a32b00dc2055193801210528c8c6e30d05410602880f32081463e0198232a31b04ec1128038a31714a41a751898c6e17042e78232a30f411411951858b6a1baa8c1c4b107ae10aa8c0c6ab0d4a0d3a85ac5f1216a43928bfc6c50e0545f60ed90c2a2f7132c3415179857245de25880e0a2ab1c0415c83a0a28f43e403d513d81f202c2873d0e70e7d1e663cc807aa273040c0f851358f920e9a899c3dd07b61a8a37dc2b90df60e822d4c5a90dd544be38786c50afe1c0a893c7370ebe05723d9c7b30f5143de149828303fe43dc13c5123902e165281fc10309a10b060738295008e07f4144823b0f16432c878879f014a0b040c483a3207d44863b1815ea1df1e3c825815ea1c703d405843378d9a0cc2197c32f0d360cda868c241216b43a420b48578612080485988538f1643bc13d4851811e4342427c06b2169212604a912290830a54897472180da1c8241fc0ed227920ee04a9126907302548a34837854244e241ac49721c520ce03a9154905b123c8994827811e44d203fc06700fd01ee033807a8103019c040407d80ce01f20b9c09102e508ee035823a8153023c05440ab811e02aa13cc09304f105d6048817482ef02440bb441980da106220bc06d082d029604780a488cb0254232441580da105220ec06d0839106e036841a847f01ac11f424380d6090a120c06b0481057e034815e82bb01a40ae415b80d2056a231c09508c5029e04780a684f7024c13d4467812a119a412c849107d1f8642487e08f6f21243db477b90a61dea411c84110451e1e42087869033213c890471f909e1c7a3e5c84f10591f263e587c88f631f2c3d847818f961e023b7c7cb0edd03c640c80f0902f206440b4809903220223fec8190ff91f8e40c87e28eff20643bf47eb90721faa346c8570d191efe3df8836901f1efc413480d8f7e203a3f9c7bf0fe51f4e3df87d29017203441a47cf901a20923c2c83310151c8e42887228eb721443e7472d90a21e12346c83b0d1903c63ad80f080331cb400c47278e4e0062391c72300311c7e38f8018a16701ac8595071813641c2836c09b20d9419e3529066a0bb017c82e446f813a11ba05ac0970169179635385e486071aac18143058d560c12813c073204d11c604e847088eb027423a425380e6094a140c09b050110ae03a842a82cf01c40b3408b80de022a059c097016517a635385e88bcf1a9c2f344ff8d5213fa180c6ab06010c1e355830685ff1aac17f46dd8d4a1b7280ec0992039061e04c8186a0931aac824503580ae40d280ac073202945d638786eaa2e70ae48805171839e430e03890c2a2df173401c473b8e7621043d182c4a1e703ac879516d8e321a0a057c097015d06d603881cf02cd06ce0da86e9036545ae29281f6a2d3)) (q (ReplayFast.packedGroup 6 0x3abc21c894f12ae166c409881b127a17c430e87f70f92203c27983ab0e8247d2987d34926da01bc6e6834b06de4c3a877d0ef04854d26013801b05f6053a4bbc5230a124d249b8807500e600ac00d840926e63e447c48f831ec64d6c2f8894f12be4cfc4bb537380de37da9b8c0d9018e13429a4c0d901aa164435280c703ee07c438b93489c57148c715536f89f61baa9b6c0d5018e07dc1b981f09c571afc84a8529224601bc06c80c726de3bac2688e2a9dd7009c00d8eeb26da4dc2775c0711dd54dc60b48eaca6df0354063834d03ed4db61a5814ea6d725a41bc893ca6cf1af484a5123a6ce4da489186bf25d1448e43d88931286229443f83792112448c42e536980e601c436082e106694d9e4a1935d914a1b649ae536586f242249b1c3a526bf1f2442f535d80e601bc1a592fd068a21dc43f887b26b30b4c1bc86b70dea216442f87ab0f920bb49ae83a4a653156c0bf81b69287250c06a80c70d764cec97e81f7068a01d4039806f1bda37ec6fa85f126524d4449a53298d764cec1a280d5018e4bf40fb894300de37e403a8df51bf601cc6f685f100e237741a5830d1be21c04307852326b1250e99d83450d764bf41a5807300de250c449887f10f64d7c43b4943a6760d2c35d92fd068a148c4a193290a52255c492935712054d863d582ee928701cc037890b132224a44a1935f8b360b4c409881b0f561f2417683ab26bb085c15d826ca6534cec1a5852301aa031c35d92fd03ee0d149a89359085a036406384d126513dfe1868f7ea65301d403993291f1217c47c8535b9f0610fc7c85359937a226c48c8935132a4d5e16981330b364d56177907510294d4e7708eed0be23b9a9a8c07500e6197c307534f88723cda9a6d33f112d4d2e1b583c6a6234c3c98853498ab61baa9a3c07300e20e5c9a2c2e106714d0e03a8f72a68301cc03882d906694cfe03a8073267b16fc306533b8d76419a99cd07f0d760eb4833427b8c4a09ea99bc73d0fb610dc20a800900f94cd6316862f0c0d4cce390823ca66307f4997c2a304794cb602880f301154cae258842aa6533d8421b8f62a3af1c348eb532781ba03340fb477987b211ba3a5c5a303e91d263638704814b0a140528173000a004c3a540a58ef21ddc3cd874904ee001c05253258a6e05da896c1cb054a44b23a5c2930e954c8e0e0811102bd4c8603481c922214c7e27283e30d454c762a585aea6370a6c121531980c213f42075317838e057a98ad21f0dad4c4e256862907c611c293ec36b24f92a5e54b931313e604cc5635313825a04dc52d4a97943a2a5c0978ba8a62321b4445813710ed4c3e98788a9026622da987c12f025a242a986c36b0dd54c2e32f86c30e054c2635886d0a60f136c982c6cd0d454b76342868725b94c0e2af85b8a5ab1b1c1c692d4a603138c2a684110a39428685082f0a5ff074494b52fd869a4ba297dc5bf0bc5498e2f285e300c6498a97cc2df027e0c1297bc5690a714bd61fe840300714bce1bc83a6a5e3017405a52ef9c063ea42198faaa5db3e8c7d686251f6942f685e807e8e671b0c39952eb813a02642ad8550a5d31c5c36e51038ac20dcc88152e785961a0a456c64511594b9632b867ca5c708b42f252e191d2237296bc1331301440e354923091d3027404d88e89303440c17748e98c8218f447491a111e5243e169812d05dd22ee1b980970132157c0f581b8915b027404d863f0c862602446c4d509e121e604e80990ab24b5a438c871115a21e409b888c915b04bc096890e90e321c4456813311754b7e26a813325bb13c496dc2ef25b31ec43ff51d9812e00b400e809923b206ca96bc4dd0aa54b563888706a3fb12548fe4981930246844bd52d3813a02648dfc4e30b0e1552188c09d013646fa107c20f06214b4636a820f841e2132925c6ab24954b3e2b4853aa59b027404c9160a597017405852c98f560a3c17942118422084c351514381260a4c8884467892a0f5420e914308cd1c7e03581fd0e3d4b1e24c83d50bee1072962c5f708354b0e04a849710314b0615081cb21d94afe0fe821ea57b1ad437952bb82024ae60e880e0a56f040494ec1d301c1405e3e187c50f56211c80b528d80aa022a2d4d29d03a207dc0f792b70b524ae4362928ca57307441d082ab0e3219f22d4c34f06ea1aac2af85a8a447138c91152b783a24a741a781ef03ee157c1ba86ab03a21bec3754977a56e252c1f88976a56f0fcc1f68958a56b11f423c8e40a567487c80d529d83a24a7238ac55f0d4a1c5490d52b189621c0a957c10301ea391a956c48f086e4aae8fc841aa53f0ebc0e8830905b60d3c94f929ca553189487b529f875e0b6c94f52a7807a11f4053474b850a1d2a3cec7bf0f394a7e1a781d101960e843858103253e1a0a952c16925254a8e02f814e8e9702943a58276a543180c129529f83a2040494ec52703ed46d60e091b4a537449426052998c4a194294bc09b0562038294ac7230e71431603490c4a527042c0c5911d838205cc88e815ca5230a141008276a51f018c01c528d8e1e1c0a945c6cb0d454a2624e85ed082d10462548410a50f0b641ba8300a50b147c2928408a50703dc0585281a0ea1f1293fc3c503521baa93ec38505c20d8293dc8590b7a20f293cc4790b2949de80f86f0a4eb165c40b885ca4e7157437552718d5e) (ReplayFast.packedGroup 6 0x3b48604e6980ea01cc2208fbd1fa23fcc14a80eb2181383603a80711c19376e2b08dda9c4b03640638dcb8b6613423ccc7991b9538867fe843d087e402a70bc2610bc9372e1dd939b0b5a0eec06a80c7273607bc2da921a8f3310b403a93ab1b950fa621f8da882b70e0468580751ee6056c7b6879907d1377e2d884d08f33031c00d80b087d301d40388ee7021601cc7b08129271600fc21680650056006c734808f01ca1e646ef8747014e09847aa911f03fa1ce4391875d07d204e47c084ed0811377e03a8e6901ca04a49c58dde8f3301d473480e500e23b9c0398f6102524e2c01f8f410f323df40e3939e8f3301d41ae8f690f320a1c1308f548f3301cc03a8f6104020a6c072879904ed056e685807500e23b9c08580731ec204a41c0938b21e60a5439b87950ebe056c7be8e171c4239a47a0835d25223da2710cd0b0702385c0c480c7003602ba70bc07500e23b9c0858129271601cc7b090f30e721d7401f842d027213b49d38f81087e3e2a706cf2708823caa702c7371bd31dc48da4ddf807e451a6e5cda9087e36da2d8c5ab0b610e0603a806f1a1638446fa807500de01c46ef810b085a03640638ecd070213447114381a7360e8c037807500e2377c1d78e17038e01cc70283bb1c1a0a54186815f0ece0f241c086ed275a03bc71090d3106e023c6f4819b1b9538869b6806f00ea345406c80d5092212347128e210b2215049dd4ecd80ea01bc0388ddf0b6a042c9d6855f00de01d476653ad80e601d40378e0500e2377c06a80c722ce07bc0f88e2507760ebc2d981c91c1a385c711829501de0c3424890d32746219a775c6cd06713b3e015801b0aba1022766cd151bb3035406386eb076e0dbc0f74d0b885a03640638d0b09a237626edc4db09fd37666ed8ecf1bab01d40378dd31c36388c21d8e269ba7387470f842f1c59342e7678ddb00ea01bc7758d0b1d9a374c6fa93ad1ba9374e7668d0b00de37646e993ad1be5376603784311bb216cc6fd4dd9885e3b34685806f1bb24eb46fb4eeb9d9e376c03a806f1c22383c6f7842f0b66384a2d8c5b10dd53b6603a80730d921832766c027003616ac2ae855f0296376270ec4351c3937660378ecd1bb1342e037802700361aac354814f1a153b3e7678ed9278616ac2d985b100ea009c00d8ea71ee6355477553c3a69a3b6676c843f087a3b3c03a900aa75b4eb48c253bba48e4e727ffc28901513b667678ddb1db23ffa9dcc7190b713ffe03a8ffd9ffa11047ff4ed9885a036406384d100ea376c76785b31f0115c62b8880d0ed13b3e21c84370866376c21680d9018e400426885b31f09376e21680d9018e00ac00d8ecf081213f46ed843708723b4c76c4ddb80de10b4015801b081213f406c80c71bb63764769d28509a13b3e03a806f27724eec7698ecea78313e437553bf83fa08ea9ddc42d27751cc639886d6a77b01d4038869d0d2e14729dcc42d269a4ee49ddc4fd274d4ee603a85b31d4d4ede1b78186a76b1ffc3d882f2a7671a8434d851ca76303ac14a8819218a1cdc002807aa75f080442750e585364392860c1c721814eb6013801b05f6069c0a441af818e006c0d753ab8056006c35486a708194ea60bf82e106c54d1e3639346a74f00ac00d8408a74b38542188e0ea7471b349a25371908a1eac8414ed39baa110476949bf8b8e26ec31d89bea69b10b49b84e1d88623872852c8a10daa429436b86ad113618649a653a18b7e17923f1c7e310954e7e15090c0a73b4e6c9b692308c1f1eac179460b8c1e1a5c305539b81aa031c0fb5399a0d61b5a9cbc4331fb94e56008841c835f06bc05753938cf209c29c8cfc3050a3f327a0cf41031639a29c7c70d0dd54e363869224a71701d40388ee7270f05a4753536b8d924cfa9aec6af0de14d4638d906ea2470ebc0fb46c38d864d42833d1170dad3bae37582fb06de0522231c3d508c53796354930c9b8737346e1818b1bc925de38d930c9287035406381f726e51b6e9bf8e1082634de44a180d5018e01d403980710db607dc29486bf0a464e149c3935d12ae253c2cb881310221fdc80f897701da448c8338eeb0b0e254c446816902623bb47738ee10be24ab2891c96926d642224bbc0d5018e07dc03a807300e201bc4bb8dfb1bda37d46ee85f1061a448c4af535d81aa031c0fb935ca71301d40378e11086a38526edc07500de376a9c3c0d5018e07dc492935da6ba22726edcddb086a37529c2c34526d147ee00b800723f5448e8918df0a70701d4038806f1bc610d46ef535d80ea110421b8f8a913b01d40378dfb086a37d236dd35d27021b6c4a184b50cf6196444e863f10e54d769ae93818e264dea994c36f26513b3603a9381086e10f4766538180ea01bc6ea842f1ba5055e0ac8157218d4dfe21b843d1fb14df639b87d5082947fe8ff80a686871b041a192e8a6f71afc36e53798d7e4bf29bbc13309e54dd688f873704722062987c6c1067e4d02891d1550c1d38ae1688df986ee0ce24bbc0d5018e01bc0fb8df89287250c89185291c56148c4bb936d261e4d6c9b9c071269201bc6f7535b804e006c0a58375029d4d2675081691dc94c3e89189430a5238ac4bb936d0a4601d4038930f269205a47738eed0872253c099834b12054d264a191230a5238ac291897726da4d2498786cf069a01d40398ea71d3e))) (q (q (ReplayFast.packedGroup 6 0x4e741b7817f029e06eaa34c54f0d261baaa33c2bb28cb12d434153ffa7564ffc6545463895a0382654d45716612d661b582e1070a0d8a598cb590c8619045984b5996b2191465454618c7e18f4596545f950e51763228ac0a8b72d943228cb4a8b31c4ca1f54578c7a18ec31f8b2ca8ab33cca29c64316a54eae019803527554ffe9d6940108e24ffc823545195de19145d0544f80b602baa26c6132611512e09b93f6a893093c30653f7a5ba4fdaa23c023015d4fc61bc93f0a88b18f431d8c9ea88718f431d8caaa88311c4a1fc4a1095a19ea7dec3ed09723ef4279543d8daa2114425877b102e064c243859ca87750042385439894212b4340543789d606142a75435894211c2a19c3970d8e1c1aa18cc8d0c7a332aa17c6c90c0d50b61ef84a908e150ae31e863b1739217e89a885ea853056c4ab542785a64432a12c1ef2771508e36286a28c231af430854218d9218429f7d3ef0da94f0604e803902924f02a0fc0dd074150761f185e2a837008c1ec84ff022e05229e5c70b279550660ad8962927b056c49e541786f24aca4b0c15b12c1505676683aaa8270b4c178541189ca00e2a07cbab0da9503609990aca81718ec67154098c763382a03c6b706f21bcaa02c24f0c15500e38c867aa8030f8c1ec85e2a7ff084c10285e4a7fb1abc9fdd20d27d921461bd8850a7f3075408e8186a0f716f483d53f78daa424e42287ab0fee424a9fac21707ce179a9f9d10d0dad4fc6397908293f304dc09989f8a7df183c42253ed89aa4bda9efc13727bd4fae01c93e985d24f9e27386a2a7cb1aec8eb507d89aa41f490353e389aa4bdc83ed07d09dd4f86273816324a94f7e841928107554f76077874ea7b70eac50f86d2a7b341d440253d7825e42b29ead0ab09e54f4e2de86490c4d4f4610285e6a6e34dc480d53cf839a03824f8c133026e27c2481c15b12054f36159867ea10342040c853b5a76a13ca4a7c15b129d4f2e35d8706a127424c27853c98d5e1acc5bd40a5852e02928c6c22b231943260e190c88f2f070c3cb4ec1895a3b0299bc0ed266d4b0603592c0a55b03b495651f7839247da8f6c49d23d94cce34f9332a0db12d483640f3812e03ca8b7c10122dd3ffe0238ffea6731c5c99c4e1d88723872992c1c526494c1e3549306a57f010495f52c5893a4b128cfc0e9233d4aee15592baa23b044488e517b8e3245ea8e4c0e923914f1e14e82769077126441d4839892a20e241ac06d10694e0e2ac93829c4b076471252a1856e4a829e2c379211145560ef9154a447156c91151b983a646e2413c0e5104d4d3e388934ea69b0b6c9a648e98c8a23a2985c70d26154f0e0ec8548a0e318ac838507f8e1641fa9ced39d275a02c29e0c3d909fd4eee133867ea75b008401193ab8502037c23853a58bee449a9cfc17f0a9e1a841b3539d819603349cdc281006e11c29c5c4b3056603829c4d07705dd4e0e0bf900ea6db0d3499d534f871a1d229a6c36d06c146de36291b6a66741c41b4532fa3f608fa98dc2ed0d1613ba948c0eb224d497635083348b530ebc2d4521b85b60db41b151cf879e10628a3c0f90165449e8fd9332a23f12cc0ef87010b2143ce100931aa183161c0a950a580be0542644cc890c8a2cda836c4371c4140ee36585bf0c0d03ce03780f3207540960fe82a10475403e26e854ea013172c01c4ffd8d5e40943784ff38e361a027e9c3a106d60d9a760c62d08e13ad6105906c809f013c21d85db07ed3896255854b0b21373e0ed83a09a17080c12948219d82373c1318eb48177123c2f885d903fa186c410881f10461cb43ea90cb0fe2105c11e80090176088432284c08b6b17dc997415b9a1601c403785b502b610b406c80c71c4a3f4c2688de09fa716d49c14e2580e210dc21c934d1e6d342e2da815b1a16389421c85b31fa301c47764e2580e201bc2da8d0b0b663772685c5b51a1601c403793831bc1374e3a387870441342e0ad85b500e210dc9a745b582b6342c2198437087216d4800842d1c4a374a7dfc5b31bab1aa435285329ba7342c0ad8439086616d47c24d0b8b6a056c6858dd31ba93da6349868f0a3937562da8dd49cd3066c0574dd38b663da2685c42d01b2031c03784d11ba5227626a84ee8b6b16d42168d0b01b2031c037889d02d24e9c7348df70a3e1342734c4f9085a4eac28f939c913b22742918e69113a1b642da83e700ea01c44458527112604c42b2851d09a613bc7dec7f71efb204c2ce489d8b6a227444990a51d9f3b4c4254dd989aa497244ec02b00364a1239ac7350de116d60ad8437085a39a42da889d275600ac00d936d1efa4f0420445b582b610b47348ecf1f7a16d49d58dd89f7b10dc44e4f7d877a4e6a7b6c6570c153da60378df3086237ea795c43320013b4e40b859c9d9b205c3e34e6980de39a476693891c253b360ad806f1d9a39a49d24ecd885a0364063802b00363b4a734c15b085a0364063843708723fb46e58f78876b0ed49864799821605721c0c1c902b9056e1c080750f32056c21680d9018e3f942208dcb1fc5383614582208f3310b4685838102b638943cc807500e638340b4810b10c239a41d7939b0b463b342208fbd1fa2402487981c9224d3b360b4807500e601947df900b1fa6403c14a80ed21e607248e74e699c1a01d40398e691f7e402c7e98ff5052a) (ReplayFast.packedGroup 6 0x1c34a19874920e21454351520d80ae09b260ecc1d07da309a23dd20d08f537666ec941aa41b0b841b7928b02e248345b3528ba9c241842f24cc38d4e4a2a23dd3ab05c20dbc5b38cc3191215a435786d51086212c423901f102e4ffc37885950c4611ec648528b8b7e4a2a906c6af16a6506c90692cea837506c31e863f16514b3e26a92ce9987322c31e8cc2a9cf08bc2f454c18b8a170ca6054e58b0e488aa21d44319d5538e16986b3061d53560bd817902fe02642e285c3208e5354a6054e18d3e1714a30488382b6220a012c099004a532aa6fd4bf06c1534ea6994c0a9bb02640179460a9b71abc35986b1182953662559484a9af08b418254d58b224ef25dbcb9b0c7a2edaa69c0d7050153461b79461036e06ec01081e70161533e1b794bb06c653360e881b6a9970d8c1b2809b297d532604c809b06c9476606280cf03ee4762a60c36f297e00e40bd9460a7570dbc2b0938d275552fe17382e9007152f604c8097037541e61b2836301361a6c83c54bb836e06ec07a81f6a9730ddc38354b3854e0a0283cc711071641e41b282b30e09527617083970d8e52e419c549786c241c435154898e220e2c38353ab8ac20dbc9d584dd270605fc2a984ab290a1424a39949728c152161ec8470a8e71a9c17385c50d454eae9d58b6796ce18f431f8b3496cf2d9c3228cb6a8bf095c36e53ab96a615841b7945f0ac21a9c35794730c7a18fc594856912ee2c2436a8843203e52c49e28b2f27562bdaa39c6af0daa212c40b92612835517e933945ba8e6516aa2cc1e7078d50f6365824f0b7e1822a0dcb4b0c8a326284bc4d30d16425a9b1d3630de54f062f1949d0bd1428685086d496a72d4c31f863d16554eae2df9486a12f425c27f539f85c20e5c1b14bc785c20e5c1b04bc58f860eaa5dec28b28f12e862ad93ab273d2cc609682f295b30f6423a48d78e16522209ac13508ea235ca008b30826b2b64354855912ee2b642ac813509ba153c0c1943727064f02478cb01121e283209ac1350e26235c4784a998c8e19f209acad90ab21aa44bb88d7026a2f145db8ba1177a235c56c938315322e842ac84dd0a9e05c4a42870d178e1abca1e413591ae04d438688f1a90a2cc209acad911ae4e0c2ac943709ba153c0b88b3111e210044b083d9013a101401c85c509ba1aa417386a30d5a516c5a98135194730b43228b14826b517ca1e8135196d2d4e651864516a523c604e940108e20364a0d94550bd104d635786d5108a21343bd87c903260eac14688f10269506ea59803891af506ca6088d6a8372b642ac938311ae13742a7941b28b211c2677c12d27e130066008c3f06f233baa5cceb506c152ce2e285e2a8c30d9c1b182b10501235e31d88d708ea5004a30548785c24c1aa3fd1170da9235e56c86a90ab225dc46b538985a604b49c4819491af235ca3954258b8a089c2f248d791ae2b649c1947e91af515ca36863d0c7e2c2431f863d15b213742ac9383286e153c0c193c102e2521446b8b2b0e1a04d459a53f38d921a8a428c68727e504d635786d5108a212c426877b102e1f240c881930b2e16741d38135092215bc0748850a783509423880370056008c9e05425819a1284a1254558ab21374031805f09fd4ffe2b4880510b648dc920d0a302e2490256cd3ff15b252cc648847507b20f8c32085e31995337e66f8280a87f41ac88a53fb85c20da256cd3ff15b21c34a1f93fb1661514e386867aa7f7515c9ff8ad90e1a50fa9e8c80b0fb92b669ff94c127fe2b6438c943f27f62cc2577c13309e12b669fd8aef27fe52fc56c4cdf8b8a4f4256cc45f15b252ec66f94bd28aa1abc9f685691012200c42e88130de2521c2ca4cdf9696190c66f4ad995b252e4a6494530c864ff45b254c98c862d2a56cc6e119be341456c93fd19e5531e1f884eea7f74fec9ff94c0a7f74ffc9fd8719287e515aa62c06308194fee9ff94bf27f552c632486b50de1510e31f8b4ca7f74ffca58845f2886511435793fb0c7618f464b54c382664fda577d3ff15de52fea00847495df52cc9ff8aef297e5306a2c8472a97f512ca5ecb650c86340aa5dd4b91a092ef63208bbca973190465b543fa80250fc23b54b78146065aa5ac28106c152ce9ff84752802515aa58c63b295f18f465654ad8d7e1a8aa55c12f144552a696d84f2a94f1f3c3ee54a584c21a0a1a9d0c106a61c1aa51c2cd0d055286a5094a30c86332aa51c63f29432cec31d8b3ea2334464341511ba2361a0aa4fd47905160e92a4ec69f20c1526e2dd82170bc952663678532a92f1a7c2f14ad99a062b641b7926693db04cc4f654958436509ea13901aa20b0b4c8825493859a0382a34c36f02fe51a2a48c7132915523e1658ff2a91b1ffc3b7816ea85750ac577caef0c862ef28a5c2cd2295522e36083450db9522635d8702a90f12d4323867aa90b5004a2053ffa7fe521459f8645192152169ff863f0c7a2c9aa41c4b50c8e1a02a40c05b016951d615d867ea7ff4ffc9cf947528be4ffc9cf947528ff18fca3ec63d14f951ee10d947985a60bb2a3bc69b25f94e7e2ad836f273d51d6a3a945128ee500423884a1095a51c4a25945aa8ef2cc4a3ad46d28ae500423884a1095a51c4a2594738c7a18fc59954718e2619eaa37c2550cfd51b631f863d15c951ae36e93ad84b619f29d5d3ab275a)) (q (ReplayFast.packedGroup 6 0x8a416f9540aa87321c31e8c5caa8304ec180553f807e01f2a9ec43508823842a9dc5010a124112a9cc6cd27cd54de2f2869f0b8617141829535827600e216fc2dd05be00e2a94c2e32a5154ce02e913caa630c64351552f8a221414351552d81960334338552b894e1342a94c2e50071549e25284d08a2b1abc28a47358d5e1cd29d8c06b2761549634284eeaa335464a5d552389721672a90c6cd09ce0b94351551f8abe491a775d11f0b22077477546f78dee4af4673856919f154760b29254988b30fc2b48c448233046408d86a2aa371af4306551983a606daa8bc55b0a9954560fb81b2aa274214378551184021e5a8d7c5f50d190e1e1c391aea5030dbc94082fea9bb00b4a6e550f8d921822a86c15b11a9542e06580c9074109a610b8268a2eb157c1b79174aa1309c4946826aaa0f536c3685505868e42e2925c55f0e3a492aa81c3970e6553be01494e58e320dbc2af91e4a9c30de41d254d387e6534aa6ec01d029e52f2a6bc38b239553561bc885f90be501aa69c3f118b953461cc86670e0953063208b28a95f19045cc437f821a0dfaa3bc64116694ff605881b8a7831b2435190098b924022124c5cb04914eae26a9241908a210c401901f248214ea987c8170b2d4ba61a091078e36441a945c225045600e2210c6cb049e1724210860ca50341840cc8300a4f718fc6244d0396b618fc681520b8e9a12fa8bbc63b141941ee386865f261619f48d6867aa053190c31d8b64a047190c31d8b4a9a0b0b34266867e98ab0fcc1f88c5499bf0b4c09982ee996f52bc6824029805232a2651c76f103532461d3928105dd320e3d5876a959301d48bb49ad82fe533a4cbc34b2675262602c814e92db098c2f2480985a64b7a2ddc133295100a61b780290ab616ec014817f06de0b6c94545bba4ce538228ad0230da900a6014851528d9068606e84d080530dbc014938d05b64a2c0d094d6805300a45a9447b89ca107c1f2402995921b3c23d85bb275600a44048997135a1eb44f04029a7560dbc56486cf08f60b6c5d094dd0b7620249458029005605c4a69934d06ee506c4b6898913421184814907d100a0f9c90592fb0d62276a4b6c5690f5a428c4b6885908c2200c91b4ac9a8b614a42dd480986de0b6ca6e8ba129824f042f188090bc911ce2558472901305ec564480189ca1a8a3d6c5690d5e482c402885b259e428c0b88377243516ee5a993ab29d20dbc9d585bb08f60b6c66f81710f5a506c26a88090fea20049678b6690130dbc16d8ba129ba13bc1f385e312c253023d6d41b06de4eac2dd847b05b62e8466f817b02e253745b384d50ad24b3c40288091006211c3fc885d102652c464187ad09de16541f3843b25f644546584c83a49a320c62e8c592036330c5eb4c8388c232449fe8c82992316fc35386c91db21a8c2728cb68b771454a3685bb06de0b6c5d093ab19be05e40bd94dd29aa324465b8029261e328a65bc4090452179a648c4e51921328e1b782db29ba00e4a6980d707424d323d6c7ad0ad22d9a648c6a70d7e53543514ba1828208c418245bb8a2a51b41a4c71706924dea28ad3ab06de0bac28a85bb02fe156c5d08c9128c253440108033029d32462ad817f06de1a841748553095611c4011814f21c516ee17594e10a2a4db42dd47ad87da12e43d6889c8b7716ec9d582eb29c214545a98c910a520dbc651817128ed328ea74941b0c8a2d9c59092cf07da20143fc889c992318f42ddd3ab05d6538428a8b5326da0d0c1b78c9128ee05c42dd4c9186de51dc0b88ca30a523242651c34316ce506ca7494ef0c7e4b3c26a86b705a641ec5974c918d7a4bec9d0927b25d116ee65b8c9919222fa496784d505a61adc40288250ff216ec93745159946539428a52dba1c601740dd4515a9c2328c9d586a70a2a4b6ca0d94e929de18f431f82d325be2802a80c5650a394b6e65194e127561a9c28a852929de0b4ca74941b25b6191459083ed113a1ffc3d882ef0266283296dc2d314aa04cc96d8c9109aa13c40998a54994753841b78ca3293b156c933549ba5ea178a651d4e127561c4c65186bd25f64e8436e852924f7018c2df840907ae095c3064ca3a9c2328c5a993ab29222d9ca0d94e929de18f431f856909aa0b4c35b8b09165e49ec9e24ca396a653849d5949116ce506ca748ca329de13542b482d30d6e4f1442c87ab107a526ca3c526986ce49a41b145158e160dbc1708397293a2f1ca19907f20e21454a115477a8ee4a2a83cc38b20f1538623d93ab02fe156c1b794e11742337c3508553280253fe255847099bf0d9c1b182b119bd5386a7085e32516100c1fe86a105ce0ba482384710aa52e860bf855b17421542a7ec5650b2953ee099888ca7834a2c9e082e705d24bd2a7cc665098e19ea9fac6c927e90926124860ca9ef0814a5954f58b7e179aa79c425285d53c62b28706a7eb1094306447ba8da11ec9fa47fb8fd61fea9fad4f128b6506ca7786b327e953ae35994eaa9e34eaca7454efa9de191431e8b00a7eb135416986d5108a1eac3fb883d05da22742dd93f4a9df2fa4a76c63f15ed53ae855889ca0d741ac36a54e9a9d2191431e8b3ea9d3324431f8b26a8db51b4a28447b88f6516a871c1b721c606ea814c4d52051337e66f828127ff008401b840888f70dbc353847b293a2f1c363839705c2) (q (ReplayFast.packedGroup 6 0x40460d69010a85303bc26053ab833e061a895c06722554d66316921b02691e9e07782c309821fcc3d352bd81360abc0705231892a0f5420a51e38392057a8d7c45b01fe448e2d09526a22f170431950a18cb219f2807c6590c653b462ac900e9d771c444e0c373137b1aa48f149bb8d6626f488249ad81aa031c891495786ee53c24a3c0eb00fd24f62b2859692431c34383487f8bce225a3d4c64724a109a684190770321055e0ab826910fe1ea4098891b00e601bc36686c5126e4d644f247a984d2159435f86ad0d9a1b24362941913b214843d4487f8d7e251a134c157004e006c367826910fe24f43668521069e053c4a14269935a224c4ab8269111e15a44dd42698d9a1ab449086d5109a1f24367815700e601bc1d582bb069e250c094826927dd255e44989570dc21ab436a884d0f92212c40b89bf8756519c2ce495792ae26b24dec21704d9255e35688930daa21343e483ab1096205c2ce80ef00ca0e9c14b81cb09221a642b288450ef6255c2a781710a9a056c06c802b0e9e11c44df89bd090e064a4dfc6990aca48ca4dec3770aca1ef446583790d9a22ba4abd20f12ad248636781570d9a26f43628920937b23fc06b80d5018e1bb41bc83a103ee0d3c7b749bb8d8a22924d6c6ad28fe224a4d3c55b135926461b7836292e304dc8414957a466218a497c55b20dd2446089810b09e12356169922082af055c0ad85211296191446a41578d8a1b2436686bf0d5a14240ab89d90f53246c49b82d3112627944cd80d5018e01d40398071004e006c450814f026624444d7922303e2420c3d48e9b1d4e3a7c80f85f7061a4af2488c1330ad253ec26a8ebb1da246bc3fa41578a121b1436486cd0d5a1a6c449892f11fe242c49089190daa211442587f70eda205c0ab8373244624444a2c5692755055e013801b029e21dc449890b10ca0354063807303e24c4427884f30b2e135c2b6859d02d605bc74f804301da08e411b8156925f1b344978929298621ea497c6ad11261b5442287ab0d8a24bc4a28957108a1fdc4b889a129f622924b8c569222d255e35686d5108a1fdc34b898d111e04cc27983e70bc6269c1f98970928b0dcc347855b246124be9889082922b1b1403a807109c65722472c6cd2b8d224e472892f0d9a571c44985212851224e4c889152b722704a61889291cb23940ad89572b7227044df89bd0d6201cc037852111262644ae1826d042e26ec4a28347122a04cc16990a0ab93161c28e49bb861256e41d189bb069d570eadc89c1137e26f435882bb0596503c4a248e5ab7227044df89bd0d6201cc037826f042e23948828915045a570a4dfc6c91db24cfc4df55c7867a4d024ddc22d1376190c47255c582d237eaae1c6431375570603980710d3e1a5c19a55bf80e601bc1658270ab7b03ac1d455bb8ab21baa94ad29500fd56e60ad852912ad56de3868748ab6b196492255b38d964d02a8dc5bf00ea01cca8d55b192ee4552ad7c2b304230844140472983fa1ca48125337891e4cda801c5652005534638694d0aa0b0dc4a824ba186ea2e82079c1df01e53ffe0738ffe8aef155c2bb555786da555a9bac06b26e9055e0348156a4ff0dcc93f55ad887a010c03e55ab8cae11c2ad4d57700512f1614692c9178915ee38785570af5569e030906302955696029808aab4741ec39955a18bc6509497a559f80c21022971c103220146d63b991b4a43f487c3695221825a2602332c66524410e4615692b6871f0e441c780e08af715ec2dc511ba23619ea8ecc5bf25c542262b49088a2531a9c8ec8375206608b42f2869f2a3e44a4182559d813202742a9559b82c60cd2199c33304ae0ce2accd5292a71545604c8097018a033ca8a559788521984a1755958d321a6c09355938eea1d8c991402586de026404d80cf01a246c401255918b860ffc2f140a581ce0292ac7c5e90bca170c2044449889205a4776558d880a539aabcd56f2af1562e0e681f6a59b156c96646018c021a8aac4c37303d647c2ac3c7ab05e651b26ecc8451bb253a2ac2d3a10b7e093ca67822f232d560e25084d0a99f1b2c30651d98d4e0dbcabb80290b82178c2f2822f044e560c2b083ff12ee4764ac294bf299d5616a86815b0c8a252aac1c6a72aee14ca57dcafb0c8a2f82a67c561299e00e2ac0c061029d4b369669517007155fe0e881b2aafb17142f2557b807205eca6543e589ca0f92aa0c1a10b2120063668800a48315a49204231846255022bbc57702a54d269a48deeaaf32c5431e8b08aaef0dbca8f55759786185c5ca5573913a2c32ab8c6570c6555be322863f18594f9e36493e6aadb026404d8366aad71b8c0de5553813a554aab4c5911c4a559e0ef8362aacb1b8c33e55638aca054a982c4e32609458e8b18550aac30a9c1568632834303240d0555faa5a19f2aaed52d2a55556e1bb87b8aab3018c2f14c9d8c8a32728cfc049233d555e16d8300aaab075408e8166aaa70f6401c555188ea170c1ec85e6aa9f50042375003892e400a1f0c3e108dd1cbe39782ec86ff0a741bf554186ea5502aa6c1650669552e15c8670a49f1adc927554985b24c12aa3d1db265619faa8bc55b09d605f4a8b94ff0aa5545e2ad95170a9e11c40be90468f6751e43d9924eaa8b1a6c99f94bea99f04f40bd94ceaa571a0ca95867c841f1abc1079090aa83) (ReplayFast.packedGroup 6 0x38846f18439086a37826f1c50b0a0e38847c884371bc54ade4a587130cf6196c88c86830a0e3884800925f256e3e4421b8dfa9f23252c389867b0cb64464341900124be4adc7c850018a0e3884b1f8e1d1c3e40042198e2c9c3f10dc2178e1eac7f1c4c34185071c42099cb1f8fed085e3f7ab1fc431086a3f72710d63f12961c4c33d865b22321a0cb228e271c42497cb239492a4bf0074018961524bd591eb1f81d31f155916b1f87130d06099c7f2563f8e261a0cb1f80fd0116099c02b8fd908763f8ab1fc94b0e2619ec32d91190d0623a495b963f1be945868b093130a46590e93184069d931504764563f8882388429184070e261a0c90982611fc54e9e12a92132916094c01080370819252eb1f852d02b64e9c4a591c10c822562b20d57703dd58fe7eb86bf02621594449807500e2056c4b485690a3a138c4a94fd78e260c4432c8fd711ae19ec2b285a1026158f626d93f28897112c2f154bd828a0dd42b094bcac77027404d809906ca0da437486a10aa558e626a812f09e158d6b1a80290d3e587ab1bc01d005e08ca474c8ad11d20cfa733ce672789458e06980cf013a02648b14eb3850e0a14759563586d655b2b19c03d21363cfab18c03d0c3e3cfcb17c80f0e8158b621c8e20a72316c43414f4185c255b2700c18b1cc937269c88e869b8f3d047534dc59b8e38046e282831b91380614282871c0158ae35395a8a8bf16fc35e860d28be4e82b14c26d2742094ab13c4590bd158961418e3aac4738d42ed8e40ac43026c04c839727f5587e04e809b0c6d587634e851ca4bf148c2065149813602641b583649c13026c04c836d24bd37fe8a493249b8f371c6ff82891c11586e2718554ac2f00e40c294caac2b026c04e91a0a2ff161c8bf412b85ae04ac1774a279a32585c6dd4a13ac2a2eb24f5ca13144e04dc4f554498d221a3c2129448ac331b7c3415617886e36da5b5c10b07012a865b58137154158561f98ba2ac2706248ff50d98d664364a3c40818102584684d92308583363c6b58d2b058235eab07c2950479583684d80808b6f123c2db9230a3ff03a4918847d23fd582e0e38798ab5b03b4ad65609840a56e290fc6b3243d475e2c691d69597037436f84a520792a6e56581331535581e09486e50dce1aa435594bd10e15816333867cac071b7ca51c4cd2945580634a86e72ad957fe1668106abfb0b1c1258270abf7133434155f98cc619f2afbc6cb067141fe28e852126553f5e32c870b28e241fc33e4f199f663c641868fd6a7870d7c9e19496a32b00848ca55f581f607c2accd59900710e462598390abe71b142c78706aacf0764ab355f189c60f826fbc0eb01de37daaedc0eb2bb556ee35495baa0ff235c8d6907ea6bb15a49ae55ef80b644f2ab8c5c72ae1415e14480e720ad57b63d182c2abd7158427f51d3867a474a8f9c65723e557a604d82b325c53f567ea85f11f4d4e961508240a1a317c415090d0a6bf12749d24f3f81ca01fa733d35f25e5374e79f818b1ccd274e4e988f90436247a023c0470512374c7ff415d82220572af3c5c12ac2454aaf2c37303713b2e29a8ec989561de21e2c36b0789102e1ee840a9ba3374476484391d95578e01e807ca90b1284a4255e18e3a4c326f2c71d0aba3792aefc5e12501577607e8682abb70a4c16255d981f6073c0fb54bba976073c0db55a380a6053a998c5ef26621e4c407861aaa0b481420b94d9802252e600b884ea7a318fc32752cd87c6154c2a794d90bcd44162f6841d27a2193a32ac49f0ca90c4e034806b062532463b1879891b30adc685433fa59a0cfc5728c9116662c6c30c8b2d11ba236430b8b2f2b462cd435793a1042e4bec2df910515ee521cac252df891a1302966cc9116660cfc57285211402530c593528180c608ca648d381067e2b941a2834d14022bdc58482d325022cd41bc8c910266148c5935281867e2b949c0834d16120d1457b82d314021afc3858523164e4b7c0998b291922161ca5c433f867e2ccc389833f166611461a5937a867f0cfc57b8451165e184c30b8b2d163608b49099033284a0f9c20183fd08022c9c46c901b108a1fdc44e8b29259a29f42799107825e2802228c33f15ee236446e91d9165a186458d84511612505cad18b34a173132ca01445191b223741b882cb2a0a0d1c88381d108a2197c33086570cc62cd407082db250207b485c44519a0a19fc26380e1056a182c2288270abaf0db418255d38cae32a2210c12f09e50cfe2108b330d820cfa210c2d9067a1084ae98b2e88430cf416c86ab11b22374365824f066a4764596861916361084824928b02421a8c2e38ca8867f0cfc84a55d58b92109c30655d391b2237435886130c2e2cb458d822d24260bfc18185e50bd25094374812925ea100408b8b2707c642b45945287828a4a1a1f1c69d0a9e154c1f194feaba31ffc3fb87c9102626faa46d48d09e5573e36287030b0e12ac23750b986ee0b2c85c95cf0cfe191c28a55cf83a244e2ae6c5c70c1150e6a1c865b0c61570e1b895c2ab9711b42a655c985961c6c9d086830cfa17942f484a70b8219c4a9682b704da015c22b808a95772a0c3228abaab8f0dac1b283c7039a4b8a19dc33b2131570e19d91d2ab73018caa947b38d6e1ecaa78c5f70bde3f92948c2952521519e13e8028a1ab073404c810321a9))))) (q (q (q (ReplayFast.packedGroup 6 0x315416185ed091e318441793d098c30a640778c55058617b421a88230c86186a62ac5ed086a123c3d190eb083530c671d829901de10dc9af8e37186230d612b8e3c986338ec72584370532123c0778e35008201fc39b87410f961fcc8f6863d2851307e71981b51837047471881c517f3142c7244bf58bee0f3c24e841c97e30b3434180ff04e52f6e17f909900be052a5ecc64117491bde37986af0ded2f3e5c28bc3941219145284bb98c8651da5c8c88d16512e16321864114012dde5bb89e89703136c83f4b778c862a5a5b9c50d0a061a8a550cd0b04e52a5680d8c1294ff29fc14382831ca529fe72782851de529863208b32946b27e4530451b8a361a8a501d52924a527a64f48a0314fe04cc53c4a03825a04bc57349e9940627a409b89fa94471c34af94a1b879e4a224a5c02308551d3628781691a75185623c92de8b3f0a8c89d459b8b3617bc2f88db88b3735f42f68d748a871d342604501853e4a62228c6bd0893195cae643b7802a105217dc7130d7e1b741a58fd710ba1a9417d859f0d7e1c4c291850b0a8619f4630894b08a2197451194912a76085c32b8647076e11248dc85070dba12d42b282650a024a040a68615152e27e450d83f11542175c2cd46159d5e3a8c7528e9f1d4e3a6c6e6843f061a17c45ed45018e263f5c42e86a505f6167c35f86dd1296148c375850b0a8619f428084510cba288ca4882650892053410b86150cae191c1db91b90a0e12d42b286cf0ba617048e0822f0d460f9c764918906be2a5450d89f91c663a9c6e684392c6127e64fc94ab1539286e51a8a1b0b2a574440884ef203e1a143784a959bf63abc7a28e6d254a3bb2511cfd70e26077ca4583a09297217438986bf0a8619f4630894b01fe09b24a5c85d0d4a0bec2cf95268c2b03e4a93454390ba0bec352859f0a85166e7768f7f1ec911463898fd710ba1a9417d859f0a020d0c228867d0a870414a9344518d4a167c35f87130dd6129432e867708a216242a1903f078e18442a0859a8c231a7c3158fd28b371a8c1ac863688a340bc88f83c6876f1c4ca4584511fae217429182fb0d4a167c35f8449096a159428085070b360edc32b85c7285d166e5fc8a61175e331c56682d30b2a04b49aa43b78e261a9430a8595076e204c90985c10f56085c3518a2305a20bb45c044518e261142224c6a50b3e1294a4e9540876f288c619864316150bee291885d096a15947eb87130d7e1b742d083b718c6524497e850b0a0e18444a582fb089218542cd8a23186518566188e6717e1166e5118c350b36185460d459b979e1adc2cd8f8b1eca20442fb92769447166c408881b203e1f249e283ab17ea0aec35a92570cf911266338bf9187233446678cc70c2a166c7768f6510360c3489a42fb9296318c38986bf10ba168436e85070c22142c1a59491076e0bec25a85651fae2a54224494b8d7e14044a586a52c2a484c2e091c1045e509435193eb06aa0f6431b444996e62ddc5c28595102620543d587e11722288c5ca8bc307e218542244b91826628bca3d8a10970b29ac0998bb896ef2ddc409859519f631e430a8eae96ef1eac3fb84f109e61a2c1f882ef17292dce67b8a7318264d5c5e04a9598c621742838611235e2a5229cc4d5211a14e2308c6570b8e184254ac7130d7e21742d086dd06964bf4a4886e9094a12d42b2894b1fae2a5415d810504c20b1c63492130b122f645b98b770b2a204c3fb8b8517a630ec5c38809146d2e1632183f12ae52dde587864318812dce9b28f9118a92a5638986bf10ba168436e850706964bf4a488c6305f61ba425a85650d4a19f413686472b62085c1b78a351436165440988110f56407ca0386f10d0e1ad41768b7694372e1454a8a1b17222dcc09783791ba12e164f882f325ba544a51acc6b146a2e1455d8c1f025e4ed41f383f123823102635c595102620443d5901f0de21a1c35a82ed171131a62c8916301c1318e38986bf0dba4eb4630c65d0cae1404352820d2922094a1dbc5a102060edc0e981f685f71c4c35f86dd05f6148c1b7814c98bf03fcad24c55980a190c57e4bd997b23e4470c4bd998f2307c9b28bd892bb558432e867c90bb149c42e494d8c86190458d485d9c1647046f087130cf6195c32386830aca3f5c35f85230a161b744a6911f04b621746318c6118d2319a42ec95d18aa217462f83f318fd21766f18c6b18ae31ec35a86f110b22174401881724f24fb26f1c3f318b231a635a92750de1315662a8c7292bb31a47148e210de1253670591c11bc2378c4ae86411299378e2c487130d06378c33d4f91a82a165a705c7130cf6196c88c86831296497c70581d92925382e29387130cf6446434183e71bc2195c32385651fae382c35f90ff223e077429193a71c4238a4378885d18d2205c2cb8c609c433884714cc7918ce31c444e87f724d5388635a86b7268a2f6a634c85d102e21643fb889d0b2e31a2705c7130cf6382c8b04e19983219046104e0b8e261a0c27c84070d7e484c13086dc9bc31c4c34190011bc2381e07e8deb80ae022a6f0c7130cf6446434186570a0e38848008de1256e10e421a8f9103be076470c8deb0a464e9c70385f105420c3499187670ed242dc3ef90f30486382c00b862d083a12547144f918e2619ec341900124be378e32d91191296524a6f0c50b0a0e) (ReplayFast.packedGroup 6 0x390a880c2ad2201456e71c913b8126456a329d0b721e506fe89d8dc1037e10b43298e470192022c02b8e410876392a89dc1bf0ca6391c2cfc4411c9506fe3298e47037e12449e8429f8a0e390a0dfce330ca6391c877859f274e38dc0df829f039a07446e08e311c7e0244150913aa1df03b49ab459f8bd646ec721859f1b82114c8dd8e4301ba032421580230115167e2f591bb1c8606fc06e90ef0b3e10ac20883d71c8a390404a932ea1df4e9c8778e368b3f17ac8dd8e43274e38dc0df80dd01b611347258e410b3e010c726912b012602540488e391c8a38c431681d7144619c2997c043225546ee8dd932ea75f10bc8d351bb9c66194c723848f274e38dc14f81cd03a237047188e3f01da20da329c65326ad202e7798e328ca7392c40580eb1c76194c33b8e4ca1a30c342f8843921a2005c874480ba3764e9c71b81bf1016390c2f884392a0a43be15093ec90174e9c71b880b1c9246ec0df93af1c8a02548778e3f25821e34a0a94778a1e38baa0ac2a1061a08ec00990d2a75f113c9d7459f8546167a9d7c3df274e38dc06e841120a217ac9d78e41008610fc03f87372196439471c84710b8e18b430453af88220684a16851f0b8e590a8ddc0dd253239344058e490936125c7218e4507be46ec21695ab082146ee94c8e4d017a202c724849b1c8646ec39b84971c8a0f7c03f803b0086113c7209285034146ee865877101824e9c71b93af0bd6439411e82411c72004c8dd8e2f061a4fb68778e3ea37706fc06e81d503ba38c472484971c8a0f7c31691bb08ed4ebe9d793d1901639229d7c497275a39129d3c1bf1c663bcc0e681d303a237047188e491c7e194c0488e4d1c7a096c12b8e4b1c7638d4075829700824c8c72393a72256126c24b8e431c8a180c9d6c44f08214e9e21f84391c82390c3019030a6471104991539b81d64d5e7198ef31b814d5614c82c4a68b388471f5331888203b4991c4912255202e0e98e328ca74a64725880b1c6e0a8c2f793231c5e38cc0e981d11c9238fc377830d04821e4c3df86529017202c997ce2f2647073c71952df8a1e390a405d0ef101538a66338dc09017319c40580911c5238c2405cdc11c7e0a940df8e3d1c66096c12b81d31c76392c71a8e4901d6010424f86ef264244ac4058439087e11043298e431c82391c2f59030a56f38ec952c25b1c7943be0e88e3298f701d447480e1252e0a4415a82ab1c7238dc71d820121de08f43c987bf2346189463d8e4489870a8c24584af094612a43298e491c8e391422080ed18c215bc261519b81da44aa85ec4390be24cba85ac48d07a21192827c25d1d4638ea779c29f18cf097c71e429f9c9603ec71b829f206a3bcc721845318ce413c9468e39004600ec71a96230402466a779d0b51c9240d4720829f1c6e392c47480fb00de17c421883cf0936105c3ee90eb216e1fc48728e39056642f471781cf22ba4b8c2568e471c8a3bcc71d80ef0c2942f671b8e4b0be240d47208431079e42d4724849b082e1f7485b90e51c721f6c825829f254a0c3471e8e3f04ca099c0e88e35217a38ea952c23f0026478a8cdd32b0bd643943c5872d1c7a08841339624853f40d47268e411c9638dc07d829f254a10b4218843b1c86466c723429f9c9603ec02a928d2086114c723829f1c854a9671a9623266145e6216843f08560f5c7204c67896203ec037809b25fe0acc71f80e122ba0a840e68e2f1c620c349918767216e4efc63350bd8566026c07d806f2bd2391c85e80e0a1df23a42f885ef1c8645e472650559c9a124c07785eb0522143c7178069038e090c71b82af1c72450c40586530dde4a3a121c1c700d20c3463590ed21a61e34009824298d7003400790ee858703bc14882b5056238dc71c8c6b1c6a439482a82c2a533127424f8e43251f141c72452799c5e0c9c71f527785260b0a93ac1671c5d09de149828304ed47be0e481c51c5e38c48f78e32a4d70ad468e8033024649ac35195390d92094a935c033056a17ec7108252a4bf1f547109027202a390c2f5841b0872392a92bc5171c9147b62278e46a37338f412b8e3498cf319c71a51af886e1684723518981260a748765145852a0a6c71d91451c714586899928e864338f41908e2ea16b01bc07d903503a6390428391af1c86391c1e7848f085e392c474829f0966038414882b3056e38e485a8e36a26b10d472550bd83fa0a5407784b3095a39247228e33012a123c0368e53217a1f7487590b721da08ec0e481c5061238bc8f78e30a17b0f5484cc417211b17c4725507f81f64abc6e08e53200301047bf4f91803e413a7bfc0ed00fd3d1614b8e3e853f40d472083cf1c9a315471d8263053d3bce1338e3c9d9303bc2614ea398aa392a729c437085e370481a8e409c9f0acc256862d27350b0e14182c28f3b0c8471e429f8bda3904b1184312512529c30d4279853e09e43ce864e9c5307347194e21863638f270cc093275d31ae6f08c6a9c1717dc24e90eb0f1a105c6f1c0170b69378607782a3086e4d7a6e8c5ef109e35f60498091198f38e4631c35d1c61213e14a806b109e44440fd8201101638e4327835106ba18841ac94608b3f17bc631859e98f712a403a85ef052a4a5c71c90e50f261efc3278621285931ae6e08c6784ca38f2631c003001e42f2630c095091a44ea62ac29901de)) (q (ReplayFast.packedGroup 6 0x30c717829b089a38f47198e4100861d9471b830d1c7e44ac94f8093024e1fa61ae8e388ecb0a6c80a8e39012644aa2d4c51b0612030c717803301be03341298e37061a38fc71e85a91c65146e0618e2f0536042428d848b095e12a42518e491c8a391c0e4809521de434a28dc7651c8e146c71992af1b951d9694790ef006a146c21585eb09ce030c717829b021234740e4849121a602446358e311c6e048c633451b8fd2412c39e84531b821d9471b882d1c76113428d8e40905b00b40df914c8ecb114c6e087e920961cf43b390b7085a0a6c418882d1c7602f43b2482d885a0a6c416807e9063251c416c00704751fa60618e2f0caa1fa214ec29d1c991fa60618e2f0212057a3b2c0c31c5e01a414d8109006a1fa415482ab054e38dc71f8e39038e024c89090ed21de391c227842b0bd64c5c3b290f28fd3009c01681bf01c21e860808e328f2f38bc32ac1c9251d18469528e368c0312bc2548e490a6e391228dd1f51c95145e186823a8187030c28b8e4d05660ae408e91688a2f030c28b8e3b023a0aac15391688a2f4b7c28b8e3710163704033811d1c62030c15a8e3f055e38e49cd8c1b0196024414d8109037e127488890c90f4a062428d83a303de38ca28dd39b26a9145e9cd850b1c92127c60d806b023a38c4048829b2269144e0df829d98f6392a061d2df018639340168027037e145c070829d1c6e0a6c71980e31de64abc195ce5326be3702061c1bf0a2638fc14e8e37023a048408f829b1a3a1804061862106561a8c315861110ae38e2195c6010a2e34740df811d023e04842898e3f0186146c722802d004e03840718e310536042419583a107460b2471d82c50f421dcc99285191c91146e314862d0a361a8a061c6010a2e144c71f8121023e00d468e954b23ce390c06184711c89030e0168027037e145c07080e3053a38dc08e8e310536042424a8bf900d602440e280c28c0300b401381bf0a2e038407185131c7e0a7471b806b023a38c40488121023e0a6c08480351a3a1bfc38086a31c9207149ab8e45092e030e06187772649146e37f832b1fa5145e28b85131c7e06fc8778e47101637040758e3b1c660ecc87045178a2638fc28b8e3d063a307a28bc48b053a38dc035811d1c62024414d801f018644448768777216e43ac28b8e4d0c0212a42508e431c8e17dc6f1848b019a105c416851a8c03047471880910536122c14e8e3700d6030c3bb85171c9a43b487580cd0212007c72293251c9212bc2528e431c8e17dc1ea9131082e146e6e0842d0115145e084851a8a27047471881090a2619543bb85170a3712cc2568f448a2f00d428986010ae6047471880910536070c14e8e3700d6047c090851722221e6c019851b050238e410093c70c7e1e5a28dc06b1a3a188428c86a30c56146a300c5130ae60474718829d1c6e00d408f81210a2e19543bb81091c921804718847100d61884316851baa2238e228bcd1d0a2e392424d84971c8639149d3851a8a2f347428b8e430fd2125472247e9a626146435146558a2615cc08e8e3103860a7471b806b0122048408f829b006a030c32a8e490fd2123c28b8e428fd3144c08e8e310386024414d829d1c6e01ac2b980c3005a009c0df848b01c21e169578e328cab3474248849b1c86479c8f6932a8ae7009c01681bf01c643bc07084a71c8d144e08e8e3103860a7471b829b0212009c0168033037e393428980e321de038472384a3094a12847218e491c8a17dc37785370ae620c43f48655107218841408e388ae743bc72384a51c9212847228537017a1ddc3c281750ae606242c990531c65144e726811d1c62070c14e8e3700d6024414d8513226b43b4875850f1c8617dca5c841ca09b17bc7254513823e047424f849d1c92144c721429d8f3a0a72392c49d209e370421b87251bff17b4725429d8242047c0198d1d04a60a747218c678bfa1814351429d9a3a048408f803304a617ec72685eb023a38c414d904d18ce370414e849d021243bc72384a1094a39147248e4b07aa10e46ff8416853b319c14e8dc0a09b3474090811f0066094c2fd8e4d004e00b40df80e1209a370482780ff1c8d41360168027037e03840718121023e00cc129811d1c620a6c14ecd1d0bf6393424e85eb0122392c21c8c1f0e490a6e148829d209a3934019829b226a195c129513585364a9471d829726894136826829a853b0a6c14e8e4d209b0a6495b4f459c9218069928e44865b0cb40af429d85360a4408480330c02129c25884b3095a391c7218e491c8a3d141298309226a0a7471791e3065b4134918429d80660a6c1488f4504a63474090832d064e38fcad7829c9e8b18042588e43095a39141ea84b31c92129c723829b0182042401a801f004e00b468e85eb1c9610d420b87d70ee652fc99285fb024a38c2300c02d0522009c0df80e1053600d400f80331a3a52fc27385fb04a619c416683971e8a38ea2fdc5fb0c01426675a8368853738dc1508e3f052a38ec016829b004e4aec719429b9c6e0a8c72684ad1c8a12c472183d50966392401391451c8e0a6c71c82a11c7e0304084835d1c624c943ba90eb226a42628a2c2a31c9a06fc2539144a7a31c0c34b8630a74f12b49abc62908e14cbe0e58c1f063a38fa261c5ef054608f43c987f30f7e130a14ec29d1c7146ee2f58603105a) (ReplayFast.packedGroup 6 0x439471f878d0a0e4a649608e488cab194c47481bf227e10a472182551c6a0b0c32a46538ca6184232ac80b1b8210e4020848b2555194e2fe8e4d101637040df82a30986450471c82c321ca432c39b86531c86127430a4653901637048bc880b1b8201fc0218e4107ae113421544c3854623a44058dc1037e037c24582c30c2a390c41984af0952391c7248e450882318426181c50396080471887e91c7d185621c91268bfb23a44058dc1037e05f41568e4701c243bc24584b1095a12cc7218e451c9244c404a87dd21d642dc8fe80411c6a095471b92c121ca17f471f8e390cda417a2fec80b1b8206fc96090bd1c7e0c241d083b31c6517ee01c85b587ae0f7c7208e450b5310ec30a457389224a3a105ce4d0966392403690ef0916080c1058e351c720a4c89d851b23dd140671d939b096212a47268e450a02080c1058e35255238e2280c4a91c8a12bc72484b11c9a4e6c06182530a3638a422085008a3707240e592788a03019c04a829909164f7489592b500760f5c8234477a1961f542da80172511119e2e085e68657059c28285112a610b0e719939b1c7643bc72381bf1c7a0eec870429b837e01cc95e8e390e7e1e9439b87cb00ce23a4070913f056e0ad471d8e4d1c7e4e6c24c920326aa0df4280417d820a4402092c8e91c95030e68e80350a36390c2fe8e3102460494061848b093a126c24a848f1c9a39247228e470a9611dc31486a30dfa168471240c3804e00b40df85731c920b0c1958e4d096603843c28e3305860cac72686550ae639242d4817d1c6e146c72180c31c5e01a414d8027005a3bcc1c88e531b8238ec3a984670fba1f7c85b87411062056404144678a36390c729832b1c9a15cc72484b30bfa38c401a92310f763912195c2c30ae6392401385fd1c62119c71d915f1c8e146c721817d1c6e16a414d8e331de60caa233c51b1c8605f471b85731c920b0c013802d1c663bcc8a88dc11bc2391a161c17d1c6e146c72180c31c5e0a6c23386530bf639342fb82431c7e0aac1588e3b1c720b0c8728e470f261f7c9638bf51c8a40ac720465381be05f471b85731c92146c72180c31c5e042405c90ef2736391c71d882d055a0a9c0af8e4d1c721d9c2fb86528bf705f471b80c31c5e0a6c08482b9056638fc71c81c7061a453a233c17d1c6e15cc72485fd1c62030c717829b0212152c72280950bf6119c72682b91c7e071c89b44678bf617f471885731c92152c722853502fa38dc28d8e43018638bc14d85f70486119c71f8625056238e22fdc0df0ae639240618e2f021202e4877939b1c8e38ec41682ad054e057c7268e390ec21f942fd417d82fa38ca2fdc5fd1c62146c72185350a9620e4722417d9de637042fd82a9056a0adc72680cb0ae639242fe8e310a36390c0df91670b4630c40be81f71c8e46dc81745fb8ae639242fe8e31024a048c0618e2f053604240198d1d0b521c9472685fb0caa094c18490d3038e49ac71f47258e4a215c6e0851b1c864a9461848578a36413c721483589561eee2a5846e8ecb164c25f47258ae63924013802d1c8e454471945a9804e00b40df80e321de03842528e468ae71eec71b857327364ada2b9c5fd1c621d942b9830900661eec71b82b504a6347409281230bf60d7471c80931c9a17ac0618e2f0392146c72180690536009c3ac87250fbe391c41a8e4521aa38ca2b9c7bb1c6e1d9415a80c31c5e07242fe8e31053604242b990d301261fa22b9c51b1c8615cc2d447658f7638dc28d8e43004e00b40df876510ae038c877939b1c8e38ec88082a90b5339346ff85a890af38fc42b851b1c8604240618e2f0eca478c3b487df0ec61eec71b81c90bfa38c40918069053600cc8699189002238e420e82af0bd6494c12948578eca146c7218109018638bc8f187690fbe1eec71b81c90536096c42b8e3b082a4e6c00890d28ecb1eec71b80c31c5e072428d8e4305360c249528e3b1c7a4e6c12f825710ae370471a804100fe1d043b2912b0fbe17ac9ca485784be392c21c8dc08f7738cc60f8e4d183638ec2fe8e31018638bc084817b10ae0aac71f830d225a1eec8f14857983638ec080851b1c86307c72685f7018638bc0df88570b520c3471f8e3d075a07ba60fcc1b1c76030c71781c90bfa38c414d8109037e0ab42b9865521a60c347198e3f076604040bd81ee8cab17f471880350ca918162fb860498374e6c42bc0c31c5e072428d8e430536213e84686048cab024c04a8e391c8a12b4316818508ed181690294d9083917f60168027018605c401a801f297e307a2d4c51b1c86030c7178109004e00b40df80e321de038472384a5094239248fb8e448a3734742d4851b1c6e18142fe93e88a37030c7178655006a00b4013801f018638bc28d830d1c7e0a6c2d485eb10ae306c0df884f1c7652fc4198e4721de386471c835d183f139c093484f8b52213c2fc85ff006a007c013802d006634749f5484f85364e6c42b85a90bd6386471c80c31c5e146c1868e3f1c9a213c0488c6298370aac1588e3b1c724e6c70c48578b5200d400f8027005a00cc68e92991c9a17fc2fc93ea905b030c7178027005a06fc42b45a9806a16a4215882d23d9215e8d681051c7e44fc1868e36905b4a3c87780350b5210ac0618e2f0392124441684531b8120b601a85a9085610b4273851b0612))) (q (q (ReplayFast.packedGroup 6 0x8463d08e3a837f00ac71781c7000a038c4058dc100ce206439b8211037e090c72042118f0a00120dfc02b1c5e071c4058dc1000a038c06380c50186347471e8317064606fc71a80410b3e44aa0dfc20322c104960158235274500ae00287a125be06fc39b81251c6e4234285802b1c9106fe06181bf02ce38ec0928e3706122fe414a880b1b82001424d8e33255e394c2fe8831001247843c9419d800a038c4274125818606fc3ce81668057126c3ea80051016370420d84370f0900160028e43024a00ac25783211c9100ae0028e43024a00ac71781c71c7e0abc0df81c11c62026403a81c91c9246ac14e4125833a391c15780051c8601d416181251c6e0a544058dc12736030c0df827b1c7208447208043087a090c8958737012a003c8658e45047612a418492970a3638fa108c27b1c72026c0ce8e47055e001472180750586049471b8295101637049cd8067037e0f5c10890ed012a3914254929701c238fc1598e4d20aa049471b904d11d9084613d8e390136067472380051c8601d416181bf065a0844215929701c238fc159905484231e344058dc100ce0b0c9cd82af024a38dc14a80051c8612a472280950ea21dcc2578e4925861e7c16283a301be09ec71c81bf083238fc10886ed07420c241ae823b1c62004c300817684230b0c0928e37052a4e6c4058dc100ce0abc0028e430952391404a87590f7e12c472680df04f638e468e86510c42140c286821088330b0c0928e37052a4e6c4058dc100ce0abc0028e430952391404a8759101a12bc72492c30f3e12c472682c507461bbc2ba8e330b264c9a13dc19d1c8e0abc0028e430586049471b8295101637049cd80670126080470c914321da17ac3cd90f9048639041eb832d08224cac722827b1c990cb64058dc1033a391c87c82431c8200142268e428487010c21e8f7e833b0abc0028e4300ea0b0c0928e37052a202c6e0939b00ce06fc251819d1c9623a407082b31c72024c12190ed1c3243e42f591f520623902121c19d000a390c03a84a3037e392c47480e10572144a0cec0051c86128c03a880b1b820b0c0928e37273606fc2808513252e38e412185eb20623904021819d0fce43e43c6807b053642ca0cec419000a390c25182430bd610ac1e6832d1c8a39340df80750a02144c94b8e390186347441d8535233217ec72481c51c6638c42d2819d030d17ee2d38e328a030b0c0928e37052a4e6c1968e45101637040338e4d24061e7c0df85011c65146e18692748a2738fc0e381cb24ae38ba20cc005089e390a196c0051c864eb42f58243824a001472182c31c9a0cb471f82af1c6e0a549cd824328ed0cb60028e430946144c157c0051c8601d40df92991c9a0abc7248491092e391c722844f21ae198c20842af800a0a7a015d2df000b00ac05f800485370c2406181bf02b249d2015c1251c6e42344058dc105860a549cd86151c95001600280710536125424d8e450056392214dc2c3024a38dc14a939b109d00ae14d8e47094a202c6e081bf21ae00ac21691af09a100ae16181251c6e0a544058dc127364d7c7268e4b056617c471c90e50f26432c3ef8737083200244a340058536391c16181251c6e0a544058dc1273638bc71e802b0bd60abc7268e4b11d210e430a849b1c9238cc2d380051c7e26b48d54005861a4e943c790cb20961cdc98b8005128d0abe16181251c6e0a549cd82ae80570b0c0928e37052a4e6c0158e4d055f1274302402b8536391c16181251c6e0a544058dc1037e392c25385f111da21244208e451c9238cc2d3802b1c724394865873723ea390422a84d0805757a4316802b29fd0a6e16181251c6e0a544058dc1273610dc247908d224d082e0338752824b0b0c15d880b1b82049415b8e4d0536391c105824d9862390a105c51b024a0b0c14d8e47055e38e49cd880b1b82392c220832d049a38d4208820a8a37049415b8e4d05860a6c7238493055e38e404982b51c7e0a4406880732736202c6e0842d065a38d41018ea31c86392c947880b1b82019c06181cb2646206401d87ed0bf50cb6020807f0e7e1e9493b429b824a0abc71c82b71c9a0b0c9cd880b1b82392c61a8e3521ee49dc31086250f46391487c948523ea3902105c2030586202c6e08125055e38e415b8e4d0522037c068807301863914312829b23ea3904031803907ae0f747218639087217b41268c80824b01cc0df820b1c8e435c7228125065a390a092c20b1c8e01cc0df84a302490cb61058e4700e606fc1968e49094a049609280e08a030a6486790e0865b082c72380731c960b0c4058dc1037e23a407084a71c9a17b414c88490643184471e420b80e60b0c15d880b1b8206fc72588e90882038432985011c863154726820b096612b41298e491c8a0c2428d8321065a48c400287df0e8217f2329ce4b0ca610a472146538bd6122c4058dc108820b0c0df8c551c9a12b43348e4522621f7487587a50fe23b242c98e3303ee0e8caed8eb51c7109e631282788c234cbc0e48e2e85870b0c71d45fd886e3dfa161c2c31c95130e8e38f7e8587184416188e9037e17bc2f88e4d1c860ab456442c390163704261807300ea0b0c71b8e43087238f41308e3503fa010403f87370faa432c11e80c10835130e2fe8e4d11d206fc32986551c6e182c261914101c238e416182ab0126) (ReplayFast.packedGroup 6 0x1eee0eb83a08f4718ec590430fa10e0c3a3d0c48f09811e7e35793ee8f3b01a4033816c8f370b2438d80e2820f12cc15c81df0f3a1e7c04c87a106e606f408b87a30f361efc35586a905921eec90495a3020d1eee380879d03be1eec3cf47bf8f3a4d443d047a38f3a1e7c2b287a30a4e04c23d1c70103be1e8c3ddc17f21fd1e8e38083770aca14940ad941910aa25a23d0c79d0f3e45541b7817f02f606f488f87a10036147c472814e8f430ae40ef879d0f3e05fc88f836f0f3606f40bd80992a3e482435586a92b4657fa3cfc36f03711e762ad855f223d1e6e38081df057212cc8d59297013246c4af288bb0ab643fa3cbc69f05ca0b8ca4d44b7896e15b4a1f4795871e288c332478f813e29fc77882891e011e36010803302951e165c983f3971a0fcc5c74767828204ec804476385fa4a8a3a8d5dd01151cee07a80b28e53549436a4725894211ba37ec5fd091e4df237cc1b900b206da336c05f00b606ea32ad1f92461194e06280cf03e9194608d94108c734564aa583608c4b045c0c34615825a05ac64190828c231b84973422989d613a411446078d560b7c35146058cb21806362870d0e0917ee3228641168d16d664d86451699167e0ef87328aeb1c649394573a426018c8e0451b8282020a289c6590e0914068f995710b5e4cd2213c70d058e581220cd5a1284a48ac97a94e6881751e48429406875f19748d2432d875e1ac466c832d0d662feca1e8cd7075e190464a43af875e0cb489743af865a1abc3588ce90d66300c1d7842528090ebe357840b17660ebc6718c710c32214410d8b4e88171abc3598c0308160cf4824440b8d5e1ab44da86b318061ac467489b905b20ec4127833d2b364a2a1d8c5c9084e181a1d7c6af0d66300c358943d19d10cb635886b30d5e1ab419689b5180633a44dc865719da0ebc35385bf27424bec031824f044e5754acc43af8d5e502a196c65f06590cee9db8360865b1ac466c86b10d662ffc2bf83218e1e50ca18fc31f158a04b45d3431f825e04cc5494317813a01cc15b946285870274255929c80f701ec7418e6f05063a02157c1cd2be90a7e38e837324850a76922840b0c610a6e3228c9485330dd490c429388da18c213dd213259909de8488379109a14543e4864728ea0e92126c31f07621be41d040af81f202ba11dc36f1379084624881cb1031080e15c92b8837f05349a4419d822e4eaa092c10b061a1ca2071c373078d030e02991d080f701ec7e082871f2d01ee14482851f2900ae370956a8027075cabf400fa27a008ca1a400d86e20cea002ce33001a00140808e3b052e38fc1498e390532393414a8e370182202c6e0800f24be1cda007c005020238ec0078e43001a0a5471b907f2371003e00682971c7e0a4c71c82991c9a0a5471b8e21204d0036002800d001e390c7198573255d003e002848f0f0900360078e37001a0014071880b1b82019c71e8e330636095c1d781011c6a542c71d80130056020c1a7807b11ae390c83f873724be456a041c2db2bad01ee015800d001e38dc00980051016370471981011c7638f418d83af2a16095c71a80e300ce0d3c46b902722b500ae006800f1c6e00144058dc11c66040471e831b075e4abc8aa8e4d18620a7a009c80b1b8200ac7178e3d0636001471983af02024abc0e48e4922aa04941268e4c801f202c6e080131c6a07f400280e3001a01ec39b90cb0476020c3ca800f1c7609dc71c823d005638bc6be835d26ea07047184083802638d40fe807b0e6e432c11d800d000a038c4058dc100ce0a6c6be881880f7004c71a880b1b82010400280e300fe38cc2cf92ae80270014063880b1b82030c71992af00f61cdc1218e4100261e4c85b87df0106024c04a8e392c123912041c80b1b8200140158e2f1c664abc07193211c92141c7218437232617f2009c005101637040098e33255e01ec39b82431c82018c04187ed020238ec00680e3047a08ec2f5829b033a392c7218dd10b6a11349958e4c8107202c6e082431c82001406380c5018607ec00380390bfa0f5c721407b801a202c6e0802b1c5e004c00280e300ce432c6be8819053607048598cc680270014071800f1c7606fc1d1873b000a038c4058dc100f6020c0018012837f003c71d800d005638bc002880b1b8235f400981c1039238c47248e33255e020c39b90cb024a390c6f08e4d22aa0c2485987e8824b00ac3cb4083800a00ac7178e33255e072472480e3101637040418e53053d004e0078e3b005638bc40593b11b81003e3d08004801b0014108800501c6202c6e08067005638bc71f81c7001e43b43c68763001a38dc186851700264c5a006c00d005638bc71f81c710163704033800501c6003c40c8737037e3904092803b008238d410180050196031c062880b1b82030c12985eb0072554c1eb8e451c8621247254125805638bc71f81c710163704033800501c6003c40c87371c6609ec957400f9c7e00ac7178005018e030c0498095001e38e472281251c6a0814adc8e41037e1cdc8658517186a38da0dfc005101637041218784824b0aec405821704da00140068e33255e040c4058dc1012638e400880030576038c80a8e4b088201fc39b87d5237619fa006ce3f000a049471b81bf0f0a00340018309005638bc13d87370ebe4c5a13dc80b1b820014071859f00fd)) (q (ReplayFast.packedGroup 6 0x165c76683a8817302e403e42f980ea01cc4f08f6d13b5035e06b82f91e02222a2eac1452aad0be606b8ec905f222822b5c52511250be617c8f2511250be62b595c100e201cc3ab82f901ae2fe443b456b8b26234406b80d5018e01d4039807100de21840fb887b1dca3dcc7ae8def0d66406c186947f109a126c0e487c927620ea217cc0d71de63b24468852505d6055c449807500e601c4450856b0aca0be435786b30d62229443d889b065e5704380942085f341ac36a884510861fdc80f82f9114a2454447889d0906221a2b5c07500e2219c28e93bd10f6134c27186b305a6509c80d888f042e2114a75883d07ce175443f42f980e601c442a93c506ee0cbc43d40d781ae3bcc013801b1e02053c292894281af3bcc46880d701aa01cc7808f2b1eba4d0c17c87ff0ad6268449f892907423baa49fc07300e20cbcad983771e3226522b5c56b127e24a22b5c86900e201bc9a180731eba10b480d884b109a205c3e489e50936149448a8893131a15ac7728def0b3a0c340768f3f0751279680d884b102e14942cb88928fff3cac3ff82f926e604a47798525112648bc2cb49118d560b6c35147ff8aca0be47959373025201c49a180731eba01d49de88670ffe1b1428e84d309e21ff4425901b0dae17c4306893490cf01d403980710eae49523ffc06f1e563bcc0388525112637bc17c9373025248bc2ce80ed1dca07249a1849b00e63d7406b80d507423dbc150830d21a2219c36b90d3108a1fdc48842f99e564dcc094807100de4d0c0398f5d1e021aac779842d1d92234406b80d51336412417c8f3111263b946f789e50aca126c0e493bd0ffe2fe4a11893707420c347b747ff90d601cc03884d30eae13c449b87ff061a1f241d495bd1e7f0a5410549e5a6e604a47bb85970a12204c40893410fee407c49b888d278a26bc48a89e49e631c647808f2b26e6009c00d814b0abe4d6c8f24f2b81aa031c0fb8f258a4a3bca780c5211de73b24468807300e2056ca0c8ef31eba3b947808925061a4aca78cc5f70a293bce764941911a2035406381f702b63c0477989249e0301cc038832f2b820ddc0ad807500e60e9c3e28847299e1b54358895e9de7056c959941706ee472c4b44ef18d664f52775c3791edd3b269b4852901ae035499d83a111a24cec03a807302b624944b483790e263b2436e86bd1faa257a098d501026124fe363934091a32344322893e9d9301cc0388f189d6b0f9c22e4e2d8d42392c713c27f06cd372e6e58e2d1e56402a6e5d06d1b96389a759c6a728e64faa751c39f14451e5636294d10e1a180433d867d0e060e6c8a9438f8f2a0e3c3004e83872e144a73fc6df0cf539be04c93ce8f0b1e145d483ed173939a638d867c8a8f12a4af843e18a8e12ac1f04e53a03213fa400c8012b3139467288f25092e3ca2728c49b092a3cc2726c6a31c9713ac27480388d03133c3404e4989fa0532723c44d08210cee19d83689c8b061427581268b5303bc2d44c8f81364e2a62ccc59191e0fc46534e4381d6439c8fa4e4187160dac1b04e3fa0364084a034e3d9d66001271dd4bf24d138e638283910e0d38de2e38b729c6b024c0478e7e9c671c3485044df8d42137c270928b053138c634d869f0c1129865308cab0c8a2d6a530c64314c1340e8148d029c5f190c320833e8deb1ad42b486f4861f0c3c1d34e298f562a6a6e8d4fd0a392f2696c888c8def1bdc5e44bad8d8a0f5c6e8842a8f133ffc86d8788959b0eaca0787c30d0e4d8254dc8130f86255e4ab83a68e63186439894c692af255c2cb4a35895a11ba50fc3a7143e44524fcc9f9146a2b340968bae94b31a7c34e8a1982c6049a501c0d12a521b348668a02863f0c7c52c81371431297e1d387c30f8a1eac423922c944304bc93849f793ee2a6c097812d175927de52f89f7026e2882710ceaf2b8a3bb270fc7af1c331db440b816f088216726ffc25f0671145e14a81fd20ae145a6f1d01504a60adc88b42f1a5b20bc26f0c65922fd37462c692b099d750246754839820620e228bc2a10a2d372e21a8e1e9b831aa4b1e4d7d86e6516268ec4932851306e0198c1a9807174c65441c398061cca05dc435017502960e180a488c712542314ac9889e2b22676c4412001336624793ae8a271c3428943b18d920ec2663c1cf21c122ee45d963484130824aef4c8381ca578a640c03d1e7d31ee36495d4804b00c40124c718ab2489a635c45b18bd319e36291d698c703e49004c6186ea54da62ac4ab2ad130d61b7957a986312cc7754c1f8cc256aa60dc01f2a2d300e361907a97ff03ac8fe4025803a00925fcc6ab2a912fd61b5907897271c34a7c4ac989461fa22b8c5710f312a861b594ca94ff2a841384a1b81ea48024dec0f51cd126e6208850318ce543a4dac05f211d05760e0815c935b0acc316921091af113c2d78577233121762188a1a8eaf1a6492e46ef83961bbc3ab46db8db63f8a42bc4d30d3a49ba428c6b10da9213e1f8842090931c6c16795fa9083156ca34483b8cbe4d3a12bc6bd2742095c99e41bbab1606ea41cc4a7040520c6ac292fa8aeb1aa42ba482d8f7e40541b0480d90ba446a19bc33702cd202e1b7855b02fe438a3f6c36f29391fa62d9903e8f1f1e3c53f8e508fbb04040fb4235846a419210ac27f04291f2e03084fd20c6053a3dfc2b504a5) (q (ReplayFast.packedGroup 6 0x8fc0c4815b01b201d40b4801b000e1e0c39687d50ee21ce464080271d563e247c18e6b2462067c7c78f430ef20704088821e804f04c429080d702b601d40138f7f001201040328ea70ec63d52032c48f0829006e0b681690262148446880d5018e07dc0d7815902b601d40378065004e006c175814f14be2b349fb8ea71d56071c1508df710d2123c3a9400782da05a4098852101aa031c0fb81af01ae056c01382410472005c00381fd0dfa3aac3b18f56847306bc06a80c703ee06c4098852102da05a412080d7004e08e418687631d56123c361830a861b3d5c247830b0be23d62185c1310a42056417c815b21d23bc44ca4239847206ba120c0d700ea009c75387631eaa07f411cc04104724afa0d8c13100ea01bc75a41af82da056c06a80c700ea01cc037830d03ee3d846f681691d3e06bc7b181b11ebe010c1e786fc8363035406381f700e601bc6f680751ec2056406b815b004e13f4ac08f650ec60bac7a9804119da4ab437e87390c26005c3968222835f035406381f700e601d47b0889302b204c425a84551ebe06bc39b87d503621ac483441b182b6473a0d7c0d5018e07dc039813108aa3d7c7b2806f1bda353411f815b190247d47328f5b036206bc33c421f8a6a05d20b6c07300e205b409880d5018e45ac770416d861602f4060821f05f205b40ac86cf01ae056c1d4884b0eda05ac094803f00fe1cdc865824106120d3c041822d11d6190c4e443a985f2056409880d5018e01c4013801b203624d4290852511ca26540fb814f123204cc74d430b843e05b40ac80d702b60354063807500e20c340fb8ee725223b8c1308edf03fa0c2c80d90e886172eac468421f82620354063807100de45ac6ee416d82b21ac436a884b0eda056c06a80c700ea01c40b5816d007e087c77381f721c2168c2c98f271e5203b424884c2843f056435886d510961db40b5816d007e056c06a80c700e217c47e881f721c2164c79b80ed091e130a0acc1310a420be4098821f0616228406a80c700ea01cc0378159061a07dc43981691bea37b42f895c4861b1494098430b8a5204c210fc52913b10566098856b047e04c406b80d5018e009c00d859303ee14a44cd81590b3a204c3fb888d135e2454994836f02fe1d8c0a782f723a649a20acc0d5018e164c0fb80d702b601d4039806f004e006c0ac8f611d3e37b43b1814f1ea60bac02085fd0dfa1ce400b872d043e08e6321822282b304c4294886b11420354063859303ee234406b815b00ea01c4037802700360c2c6fa8ee71d4e1d8c0a78f5505d60cf402089371efe08e40ac830d0e72466c3968491257e0a2c1d4430b826214a443580d5018e164c0fb80d702b601bc013801b091e17c47578763029e0cf449b823906163d646fd804123350c2e0988529126e228406a80c703ee01c40ac8eec847f04c417c80d5018e01d40398027003607bc294852102960c2c11f89d91142266c0978e9f0d863a9a11fc1310a4a224c18588d10a420be40ad8065047e17d4358940f0daa2114425884d0ef6205c3e4920f0b2e167437fc3a7092203bc14b81cb0d1b437c322874e8beb226c0978994847f04c4292889306162344013801b0a42052c06a80c703de056c03a807300e201bc74d8dcd1d3e3a9c2fa922f0b2e167424d80ed0d1a4a4439091fb281e1acc11f468d8d6217c436a9315108a20dc3bd81908beb035406381ef00ea04c44688027003614840a58ea700e63a7c0388e9b0bea0be406b89950be20cf498a830d125117d6098852511a20c2c290852905f2035c039807126220d3c0ab85f5132a222c48586b1244238ac52f45f581aa031c0f780750262149444988d10616009c00d852102964c4475380731d3e01bc6e680711d360be40ad944b245e246443285970b3a1ac40e4849b01da3cfca07430b8262148429488b7118a0c2c454931127ed0c2e0988529118a148406b852511260be446086b110da51fc36a884b102e16742488565277a210c43180270036052c06a80c703de056c03a807300ca0cf4457887f02b20c2c0b480ed1d3e3a9c11c8752861722bc80f80d5018e07bc468807500e601bc6fa8ded0bee17d4186830b280e37f46f8868d11961bfc269891090ff035406381ef10e701d4039807126a51ffe11688970c8621ca361c5f11d5d04c606b815b11a203540138131067a0d2c49289630d864acca0b837712d2486c48a81868d87035c0ad813106960be44af83750d861ffc0ad85330abe1c64912887e8d87035c0ad834b067a24940ad896311a21b144b4912906f2256430993148263056c441890302621b0c09688b1225221fe4ac86432a191ffe28f815b12c61ac436a884b102e01d4038889309b61d5e49e851c8d87035c0ad82f912be04c44b188d10d621b5442687c9108a1eac1a7890300e601c417782d10d86055c6fc83a68d87147c0ad813112c6240c44194c3129d04c606b89031106056c03a80710db24e142918925129e337c09987af0ffa22344a9852709c604c217cc15b00ea01cc17c86c32832546c35e89590c1a171c3ff46c385f214a43648ed9267e171c3ab42f98bd601d4039860b0c8e1b0c43f8ed9277a159439a863b05f121fe361807300ea182c323936b1db24ef44ea85650e69219e7fc8fbb0be23fda430c217284d1ffe31d89608eaf277431d89ce8753) (ReplayFast.packedGroup 6 0xafe1c289a1188e23b4848884b109a205c3e483a724c20ddc66e801b15ae263434642bd954226846808cf1070a332458e8bbb067a555c0948b57188e1abc4e388ed14da4244917940f28fe1914425859d057e0af42b7856d1c321d3a58ed4c314d92c4e3228ca6954326843098aa10c262684589864119412c4e30c861313422c4c476868d0c82294a589c613070a268450a4acda446407c1bb9248959722c42aa4aa18c862d8a50ac64316251a36848884b0eda1e7442687c9102e1abc2cb859d281e0e9c2b7856d01de0dec346438586d60e149744a0389b614724f6c6171a011be637c80b12bc9279622a84fe93c31c6c32386610cc6145416480e106ee35f24eec21b13d1276e38d88e9059257e407049d9819203342c8439f873e0e744e749d58d52137435149cf898e1334070439387260e54070433185c20cc419a83932399260e0a3898293931c642d5867a93770b3446049b58d5e15a483549af8dc219f24d5c4cf0d05268612786cb089232a24cdc063241916262c085891861108e211860a932b2e5430c8bc0931b04b470c496389ba258a4c1c13f00710f161c283c492d313b41758a9727ed258e3549455230d258680b83a492bf49ec588488f825a387c17747678f462002328c3472aae0b6c82d822504561aac328895f111e1d9c2e3813f12a5257e32893f292b31394447495385b60dac82d834704564184aab894f822e052a4a1c38710d124fe323955a927b195c92844dfa97a137a335c71d03d6038a334c6690cd6038249bc2e103ba076484c8338926b0e2c1b586c725aa4d3c9e1927c9253190c58f49258cb219ea48dc6c50b0e1c1a48cc3772629245626d888e9223033406e81ee8b1b1634070490b9216244423e84791d0924467ed84851d11242e7458fe908fe3f72481c1db0a3923d613788f504d523fe1378e0704d523d607e808a91d75554a5d48e583ae5332468c30b13d91e363c68304871f0b2c1c591490e2235f4633838e919703dc05940d98e1a378406c4007800e394a462c007191d23060038e6e916f001c72648b1800e392a3cac0070f2920060038800915f001c75948a9800e26d226fc00709bd22960038e389143001c550489b800e280a44bc0071c7520e600388389127001c8a54797800e1e5a114c00704510b0e00382c28ca3001c328488f800e4f023b3c0070ecd181e00386068f37001c3cd43af800e0eba1c7c007071d223600390d69117001c8b04887800e56e20bec00702f9080e00382029107001cb0b487f800e48aa43dc00718d121de00393ea90e7001c565486d800e579a435c0072bd121a600394de90cb001c9714863800e4352332c0070cc90e4600383908833001c20c4861800e571a428c007186920de0038c608fff001caa94231800e08c21c3c007070d0b7e00382de8f47001ca944763800e4a2a3abc007297d1d4e00394ca8e43001c97a46f5800e4bfa361c007228117f600392ba8beb001c90e45cf800e46322b5c0072355158e00391ac8593001c16444c3800e40f2070c00701c100e600380388753001c80c4359929a0be617c8c56861b1964897430b826e04bc50a42f98c8a2c72178c4d502660bc457742418c861e8a11cce33047219ea11fc0070cb21c3433d8e3306224f4431891ad0d2e144a11cc0070d8e1d248d68702843f047c87d41b19da2077c2ac84dd0aa61aa44bb827d06b218bc98283a0835f2f74a4a8b24833f02d4978805b08cd05662ad800706da05fc0ac9233028238b20b6cc6529a631f20adc0071c96572c01c415981060db40bf81578cda438a098c36f24b101d600385ce80e7001c112928b0b9a3932038d08b0b3901be00381412a69001e003806f069a056a037c007059601cc0378271000e0d040cf893700de01cc1368217114205b448d8159026212d403a80710a42266c09994130f5e1ff440b888d135e1494449815709c637420cfc15902da04c40cf8159099604c20cfc4b51126148400383410b3a204c40a87f7108e1b5434286b311fe21ec5778928826304c40b6c00700e601bc1a38270826305b40ac800700ea01bc098815b068223fc35986d5108a212c3fb88170a42242c292889302ae3ad403a807109de134c3ab413182da05640cf800702620d0443d8521298624a20cfc16d00e601bc4dd416d9306191447a415bab7e001a0acc131283201cc037826d000e056c1a08925068e2184481413180e601bc1384111a0964cda06cc5630dd5035e0a295ea81ab155c92340c78ab2496a032c6a72aed009e10b9212800f035406381310a4a07dc44980d702b20be4003889b0d621b54421901f0d9e08fc0398071004e04a4994888f00ca0d3c0ab82e1268e0ce445283770de9019611f836f000e0b6c3ff8304804f08fc1b78131000e148444580d702b20be444d86b10daa21143fb80d5111a4fdc4478877122a05fc19e82db24d1001e0988525000d006e1b793a8800f06bc0b6815902620be406a80c7112607dc00384b50a42006c094859d102a48bc42388511329006e00d859d102620543fb88470dae424480d85f113b6265449a891511ca26aca7d8918803701d403793871be9001e0d8889301aa031c0fb81af02b208fc09882f900ea01bc29080071bea37ec2f88995291a04cc48c88e5126a1acca75947f1356159491140078362035406381f702da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2784928460b95fe18fc60744298cc210a430545958d4e17844d3453b939e1a0a193c05b00be06f218dd56f067e18f458a430384e60c6c1364127824e0c0c47483258e1a3a8c633839d02bf528c0704127864a136c0af8a39080a23a418183ff0f464c1c43f8163139613f4093817109f21b1c193851f13e61c347518c67271a2eb44499191140612d42b28b530b2a41ac40986850d62200c29d8ce50c7e2d22193c5870ab24c02192c15f13960c0c36386a711d228e4a4c870f239615fc5d693e1064e089c1e2888b09ca0c9492a4327864e493492a4327863a0c9c47f4a398606057c4e586c711d21c347518c670bd2178ca7388930d3e170c43f867d2a8e058c9f0870106650e761ce86672b6d272e0af86a70b7e54841278c7b139528762af871d20dd27d6458854c93e71b3435388e9242647044b5942505c2222a4e5c8e927420f16a12822f00710c0e1e2852506051e5e2ab879692d30ee42dc47978afa16e2181c3030a3e0f12346c9c7195e19145af43318c8a2e32181c969078a1c643cb868304c20954166867b11d21b34181865b06610c0e4b4815f078a1c643cb91190cf61b3c8948831045e0c0c4748671096212cc9f0887f0d1a178a3cbc15f078a20c44b4822f0992133c35388e90d9a1e5c4e581630116038443f95fd0bc60c648ee49cb82ca1e5a4e3c63d0c7e0cfa4b4c15f0d9e44a490985e906061a361f38b6721221a344224797899249342d09255085640c491f43c5878a14840af83c511d2106401a8797284a007c366896892d71a9c2e0952092d31a9c01485c110ed1a364c6868c8f2f057c3cb833d045a41223cbc3c502be23a420c84e702c600d400f94250f2e1a9c0a68767024e17040b88e4516ce4244a368b5329d221149fb944b100604cc96789ee92cf30943228b0a92b711548e0488f8d1a427a153c281054e4f3240ac65b0ef11e9e5b3909110963b4c5a9468d8fee13cca744609972e19145734591a15613ba128c6cb0cc6094430443c582be1b3c894895b078a0c0c2c889692aea1e9c4b38c8518f225ac358868c8f4f185c4e58a7515ba33ec40a88472452223a181d42511d20cf416c822d2066179418185c31306567a2c8c6cf02be44a44ad83c5284a23a42c889f329325644ac683a90f4600e44fa90911086407c35786cd02c6271c1bb925306720ccc12d85e90bca484caa38e4914b24f840b8856529622adc3d38c7693eb4244422877b18ea29242e78ab493e730643228b068b231b3c0af912912b60f14a1288e90a665644ac683a90f4600e44f986cf225214ccac886cd02c6271c1bb925306720ccc12d85e90bca551c72493e114b215940ec87350c8e19fc25281850b21271e848884d0f92271a4f9c61715622e246218a39025a424470c884a878b1c6c1a082cb24a21a0c253903f0789272e30b8cfb2a4632ca3d3d091109a1f244258817108a1dec0c98597074e503c2ce849106f60a3424387a6938f21542b29255213a551a4d3c4f50d452686a7f8134875b1c6c1bb83ad153214524c6c9e90c7e27d24b4cc4f0c2e308a0fac0cd01ba07d24adc6cf02be16fca438532928b2d743228cac92531914576489b957a1914542456f9676191464642f99622191461442bd93e629440518a0882bf057c29282bd0ade185c17c456f93420af45898b56873f311c30b8c20857b18644d08613125108e632395b682bf08e41cf815f134233c430b8359057a511467942398ade057c11c861706b20af4358839f28ae272c4e6868c8adf057c11c861706b20af41cf838512bd08e61cf815f13422d5c38688e90c7e33f432c8238873f057c30c8359057a184c4d086410c7632ba15ec6c70e1a23a432c8513073e19ea0afcaa10ade0af430b8c730a42057a3d6c56d16a11d3e2c890ff094a19ea37fc89304d915be0af82bd0c2e2a842b7852118fd1a3636a884d0f92212c40b85970b3a1bfca0745cfa41e1a322b7c15f0b9e0af430b8aa10a4215ba2e7c15f057a185c55083850a4230822b7c95b0d1a291a2b6c645193d0afe90b801a82bf0af430b8aa111d20b840af8cf718e6330453482bf176a1aac19e90492aae0db42b7822b044a04a45ed880124e215b466b42bfa98633020afc2e1057a1ac430b8aa111d2057c63f8a73199e530c36a8bc1108a1aac19e904906da15bc3fb822b044a2f6c56d9639100215b4671415f857e0af4358861715420e14474889b02be15bca3f85650ad2488c5d8456f85c21aac19e90492aae08ac11285cf00521734400415f8e9e0b8418487ad0daa51fc422884b0ade1fdc3b688170b3a251419e955706da04a45ed816b02de13cc084815f217e090a4a2c9170d191eb617088e9148e2874355833d20920db43d6822b044a2f6c531856d1001226e17086d51096213440b87c9113625141d3926106ee006c65d494586de530c9fb8129134e2514531489b92d21d3e4c9868d14b50afe17086cd057a1ac430b8aa1070a23a46108c4d18660afc5c386ab067a41241b6822b044a1eb44008c3b0ada2f6c03980288adb0b8436688e9006a06140b1888311360d9c19a8395139e41c4a3742bf946e5034a2586d518762abc4218acd00350af615e86a9154226841708d0119e20e1462388ed11d21b3453682bf21222eec425833d2092555c943876d044a04a409f81f302de222c346843f1ee1) (ReplayFast.packedGroup 6 0x4184934895901ba10ac38c86eb0b56172a27bc575027f382433a813f068e0b6c3c6904901961b6c163822509ee20b413844f78d9213da09fc13f0ceb4e04299413fa09208ac11283470d560ea416f80350b9a04fc183826301fe032434186e105b62e345b186a284ef28dc5388a7304ee28aa09fd0490456089416f82db04561734112813f172a20b423695bb0c6219d41384b95aaae0d1c16d86ab0b9a08b45b98035171a068427e85cb8b960d625c6c18724d10dc6aaa917d06c50d1e1b883470d5638241e1c71b05960f0c3754b89ac3e2002039c22b044a1aac0398b638a12056a5afcb330c7e32d25aec08904e111ae235901c96af1914658495399ce254c67c4b498712486a59fc88d0c612c865a6864319c10c1e946808b00a60c1a0f6c1ed24962c82516ccc107da327a4a9c5691eed0f2e1f783f1191507b61b8834716420b2c38e83cb03ca07b470486ab145a147c4a983af291d2c7e58f899496434de45904b25a85a55c42084b2186e20d1c38d85330d564dbcaab4a45807a1bf2521ca43149e15a45224b1f89fa569a4acc5c712b12c6e6e38dc30866374c58d4959a7ce256401c4b1d9cb63c241428f1296373a942198ea69603171c6e043019602380a16fc2df06012c563228c5c96272c4c2f785f11fcd2c4e7d585ed1f692c1e7bd94f11eb92c067d584371f5d2b9e3198635013a01d2206c06108192b8e0f68664945b169489c44df89be28b256ec0350046052a566d1a9060d2b2e16d808328c201844a74ac18196036c0f84a55807e00f40024995932a372a4c0ca551302110421d8e0e9303385421e8fde8db74a340458147060d17264c085c88b971b6c56093971c2513de35584f68b9338547f684371fc913de70482db2aae13dc34f85c90b960c064c1830095834dfc2178e0e94ab3fb4709843f1fb913de27b86a2922b24541834a49994605ba511c87f0f464c1a490c6c7124123c615b8704911f2144447803891bb03b403e48d18c7e18f45004897828604f443f488f82f6239444b45f58bea2b2c2fa8acc8f4f41cca1145f5911e17d4654822d0bca170ca1290330f4e567c04145f5911e32a411685f52065223e07186b3111e1b4442287ab28a223c452a88dd28f658ac46848dd941a337c59f488f8d662a3c5118ca9045a17a41f388dd0c7e18f4a74888f220e29f246ec22d0bca170ca12863f0c7a23745244a238d9e0d3c0718a8f158205345118ec69583147c0f98f78951f58ac6544a6faa3e14ca52ac51f005116362c7858c93fb191452a48d19996337c537430b8616234454747a79c121e9c20c44df8c7e27f206bc4df01ad23c6a2888f10c8a2b0256bcbd50c7a2f32566c63d29d92b2e5f4864516012b0652a8883158124de1ca893682b34bac0ac46818e321a02098c55b02612ade3868de090db03344364ab5806a306a558c1a909f60532092c06b02492aae033929490c3452443048d5893a441237ec4370df9220e35988d490e758ec441486d81a621ca434d61510d90dd6a648868846308c41ba4a9988b619fa511c63f13d1282631e8b7e91e323c4543491580c246a22fac4fd010506de2fa81b6827f382416d9557027e24524e3ca7314560de451b45638ac61c0a24cc4010bd109e624c8278934f486c9a6817928ce03820eec1dd03b61c1a4a1c18315950c6eab3926883030d3c53f415fac3a178a071c31b01c632a45c9870d11d21064a1284270502057c174839b03020da241ccdc70be23a7c7008f3c8c031c34af986650c0120de0f089ce8d1b0e6c511431b99521a9cad4831a8c172e8411688368b9f29bc31f8a088637038c2928b6701c6250c346812729b632a420090330bd2085c41c81270daa21143bd80e3085a0c6c5a9860b1532271c2e78a2c907332a4071868d2b22563491d8943134e23a492882cb20e2429c2638838934f54b468247a785d22aaa346cb670f4e049c4a194db01c623a436a8843195253a418d868d203e1064a1282e9134e51b4555c36d045a518408b8082934f049ca258a9906f2501c2f789a68f4f1c6c16587a695430ba472247a7a8ca1e9a54ccaa30c7a2aaa2bec57d11251eee1ba822b044a1eea1bac37523be0c1c0a082de8f770dd403782df06011bbe24f86ee8f1b0b6c1b690490f1a1eec830478d85b60db4824921106c10b7616e878c9287038c65488e908324bec1fe84030b7e1b2427388ae90730dac4a143c3935e0f0c3418839079529660d088649493260c04140e39396038c30b868c948f04dca544a3987da31624f0c64726b9272e4e58b1b0c7a2c824e5c63f0c8a316a4d3d2d129c524563548914932b58b470e8e1b0876388a4c0d53d1c2610e47f1495f8aba5782071cca901c64bec20295910b7e23a4aa28dc091ff2bf43228be291172fb43228b048ca3053400240e381c6476432847a9a84e2b8a328c0e3284a23a40e193a1042e4bec03185bf0d4e1b2443b913305a22d9c848910d28d9182ea13946c81c7038c47481c28483040c46041af8d660b4c96b40e381c6090465b40e381c623a412086510c15038e07181ae8d0b4dc460941af932a32dc0938619035d038e07186850482182a342c3770f521452120c6190481038e342824101c6182a342c6190d0a182e093860b282e257a342c61901c750ac093860b05a61c6c16586af11d2260454b80e303c2)) (q (ReplayFast.packedGroup 6 0x3824041851b025204ec10a80b100ea2b9c318827d08d203844d3817906ee1bd40dc89af05761bfc5ab83a5214631042b48c3a80e7046c1a586ab000e0db4537400796020d1c00380df076201ca06fc2db06da18e406f80dd11aa12b42598b0700662b7416e407380e614840a3811b069629820a3c11b068e0db40398575160207cc003864705b62c9c13b8359028e0e7c17e82651709051e0398147000d09de1a3811b06da01cc2ba81f3000e191c58082db164e0d641cf814705fa0994a408e21057a39b20a3c34706da0b6c32e8a710c5618b413f8e090d56020c4c184fd16e60f92039c11b069629841d4811b0f76020c130917b068e09941b682db164e2e443dd80830752046c130917b04ca001c1a3836d05b61974538862b0c5a191c5808b271c120d2c3558b73028e2a843b1807307ca1b848854147a9b62c9c51084b504ee11744168acd07ce0ddc1b18171028e15bc243812f1579051e4a18a99028e13dc3218a0f025e2a224a1c6d5108a250c3fb877b0c86253c44e81931501253e3218af9048a38fc58549438fee1dec0c98ac7113a2b3a416c56f215a17ee2fd8c968f77046c1a58a61068e046c17e83a9000e2c0416d836d1c12536c094865d14e218b413f90150c8e272415d826d010e02244a783af06c6559c4a183770a2a2ee45ab43a982360d1c1b682db0d562e3400384070e321974538862b06b24e444ac82670f75001e1b68007075208b42f4921309320b7456543a9868e046c1a5813f000e2c041a3811b06da0b6c5938e09069642e441682fd044a08ac1328261163e26bc33f84b514420ea44f24a2194c2536c36a884b102e28845c8c1f31c5e2e167108b84944316745348ad319ee33045108cd6905b046c00380830a4220b463593ba905b020c094834702360d2c58082db06da0b74416826d057629844e4d4db0daa21143bd89c90daa21343e48bb90c82190c14e94e115ed2726a078c29155e52dc58846ff8ade19043218b90853b19043218b08828f33d45d08ce10ad2341a003cb0105b60db4704811b068e051c003822d2426509414e400782360d2c1a38007027d0a7641688d514721bfa003c11b028e0db435580071392491a0a3c2652776317c0414007868e046c1b682db164e38241a5814705fa08941158261135e19fc58f8533000e40ac14e4b1f84563824550876300ea0a4a0a3cb0106da38240418b8d25f2051c5738075202a09fc318826d13060f7c23482cd09a22c7c1ac4ba19822341c7338c4a972b01d44ea4b0182360d2c1a38b0106e128e606d828114712e3608d834b0a652d8e2e394f29603171c32b94f302360d2c1b686ab0cae171ca87825b135e491c29982db16010c6e6438c5d08c231ba10ac2db06da382408d834705fa050409d806f00ea08520acc2db06da05fc18d815896c3020c115822505b60db470483470ec621440bd950b24d202c40094b5799c642b466742458c862d0a10ac21504fe09145384b27aaaa49a40ed8362960f48445384add98e22e32538c361074228e61b081d706cd285620891830c612566355836d0b61254e1bc8d0691ab037c2d594b4915b1e3c0b48dc48f772dcc4ca411b86da046a3a8d28d04c626aa2eac307115a185c51c44e980ae40b43a843b1845a484a1b8c5f528b5046e08d94e52092089416d811b0baa38243dd9557005217341b88631045604ec5738469076220b4355931f0d5a11b462a83df0c420f3409484e50cea34144d386f506ee13a45838d0919d242b466844e9960e3de44a985151eba0a8c46a8f7288db05fc2ad84e908da154a2d5c0df283d139627294ac86e3256429482db2092046c0148e0912b2555c1a385ab0cba28541d7817906ce26b4ab387bb0b9a0dc4094822d0baa107c27283e50a3a0f9c3568a7114c12a6661b8cd529aa2fda538c6d5108a1fdc279856e942b02241668a7e92b3046c2ea86748de717bc2f68fb689ef13dc27987f5203e1bcc50a8d068de71bcc3788c01188a15a4a038c0889ef331427b8cbf0ad23352456c6170c3233221cfc6170c320e7c6808e3f18191e364ca83588adf15bc36dc6410b97190c59345ab8cae198c3c644f7986e33547338bf6860f0c1c27b8ccc8aab22b497044f787da0fc4655430787de0fc4649413f8bea340a08dc13f0a4a04fc294811a85ff51042aa411b85fe08ac116822509ee04fc1a386ab1c120b6caab894f20c20d8c08d8959105a172c1bb83070a2a191c2d582bb153209c22d5d4db170a503c51b411b85b613dc17f822b2aae253c1b1837720c20d9c1a385ab2ace0dc4704813f044a1aac4ac882d0456052c08d894f045a0d1c36d826308b6114c33f851d0c8e26b4356961b14e22b346088c4b29aa341a566c515199e338c9eb8ada94e329847178a3d8f722ee236dc0db045a0d1c0f98a7f1ef20aec36d8a3d19fe30446258d0729aa17bc7ae4a3da9b63d74a078c47189a17bc28a46db81b629fc15d834703e63de436d8914945f2d5c5b04a158c862da248ac22d14c11b6ea6d86130daa21343e483a514290bfe27b813f05fe0b7448a8acd010e1a7c139826f0552094c212942f0cee11722e5ca710c86283a27bc521027d0c1e51e92b3145d04fe09f84f7060e03f407f916c8b570b6caab894f24d113de16d9557209208ac11682251c1204fc1a386ab09ee052c56e840d022e) (ReplayFast.packedGroup 6 0x232a447c0070ec5205600383c1102a223c7178a9726e24fdc5f9488f902a18d600383c10c692056165871b000e115c1e08683096a4f2436a884b102e20542ce8bb488af379422b8341024e570c1e0814d111e232e54b8ec6911f115cae18341024e223c0a68f9b13ba3b1a447c4572b861d8a31acb770c6a15ba3b1c6430c822b9222bc71d07820b2c3b18457111e195c44bc3c11951223e165871d0cf9115e03d888f07160b2c38e914908ae4d2a447c07b111e1684a47488f87161e4243ccba921062fca3b1c8e901c638cc341917b0cfa133c26486470cae197407081e50ec61e9e1ac861913d91d8e28a837726951c26ae9925089cb1a9427246ef8e3a25a20dbc55f036d1626003918683630d740d842a5854a1bba092c04b024915b649a8b58863f163c2c4415b8aa2056a05ac189063d01ee928864707821d8c03d81590ada3ff203dd4db0da221143d592510c8e0b2c00383c1016a20b43d38ffd19522f3c37f856529861c242b7807b0c5a31c2416c3c1000e20523b1c2cb078245ec00394db0da221143fb87ab0a3e1d8a40acbcf0c8213ec3218ae5110629f22b6c56d102a17ec2b48b50902b035c3208569165115b6321856d0bf51d8e1ac856f16ee13cc0ac856f07e21d8a2b6c5690ad91e9e5398adb1782243c60947638f4e1d8a3dfc5590d5225da3ddd35d290626d23d3d115108a1eac2b78645157a2e744b88be48ec72cec5768a8512e22bfa384ca85121e2bfa37fcaed0c8a2e7237cca9d01462e92315c0ff2a550f2e1e58a2c8aa3026404e85508a3717ec27cc64329811266320856f0c8a2bb4a258a8487834e84041439986de2f1a1c6c7ff13e9020e1e084990bd2020c1cc86c70782100c1f3838d08f6484c2f2957d0d3a1a7c27c86a7156a156cace83a887330e641e0840307ce0e3423d85e5242655f434f869709f21a9c55a855b22c60ea227ccdd90dad119e3638e8287830e34367912887330e34367852522510e36041862b07820e34abc839901061b1c315851f078211ec36b870d109a1f24425881712ae2d4a1e0d61508ce25ac1e04399a4262d9c041921308f6179431584990a3e0e6427c85e8873321e41cc44f9880a1b3443f816309f21bfc1ccc6f907322d4c2b4851a8dff4c042b283988df30e645a9863d0c8a15a45a546f58b8218dc40a91168c730074449462ba426001c23d94e928da18e4315863f28b9169e34e88972bd50e361c6808305960d04b138272878310141ff8a2283d707ac2af83730df10e3616580830dfe572437a92d5071a0f0438885a70d051bfe1a080828deb1c6c5f8952a8d5b100c1fe88508cdf001ca364639826e18d696e90930da118aea3e8a868c170e2c302445783ca2b8a041c0830c1617a42f2957d2b920b2c21390a70b8658a402b84570811182e04185e92742572438d82cb084e1264a12825302351746500812d15c917360ec80e08aeb1b2443b457185123a1a28dcb290c7e326227dc64109ef190c57b44e995fe19145f2447ba426038a234c5570a9d108e64980a31681107e0e4857087c726541d8c45d06b10ea643f88b6873f1b841f143998dae212c9878b52872b00bc01885d086db197ca79434b94ce118452b4347894e1294384433d8cde108a19ac05b25050c361bb921e85bf028c64d42db820a1342115d1c101c5046e274826c800f08ac003811b132e001e003822b05b50b76062808a8237524408d42db922a41220b6c30702d90ad615a8600857b12b4381429989ce1e9a149c2530f7e23c213bc7250cf508b631e8a7684570d2c0038a610696001c116921328b502d6a4088cb21fa02cc05a826d019600841294141a38a0502112c6330c6a17342374141a1f61c1a003c007045a0502041d2130be901d671e8eb080e70b34039400799520504003808300ea08ac11282d90d561b345c483350b9a058c704876280eb05041158225000e0b6404180751c120db416f85cd260d01d60a08255000e092c115822505b2020c36786ab1c120db4aab8b8900ea045c1b18367072a41c40dd867f0e32273c2994215875e18ca0ddc2550cf905665dc8944828f2b9c04d8075052600e20a2c64314f9001e1a380068283020c824413b90f22e5206cc77102ed020e1a3833d000f17d4003830d06da001c355870d0dd6020caab84fb000e18141cd8e0907321964386867b139e19d2041c00706da04ec04186ab0e1a1bac27d80d88277098471940d9800e036470486050736196409d814100ea2b9c318827f00de11a44498e3281b3001c1b686ab01b1037e32b8b6281af19043218b2a80e754b4340400785b63824003860b000e53bc003834702360db416d8e0906961aac0ac951f00e6158414c814501ae0894115888f07ba44cc1ec86ad0c62191c53086d51086407c06f864317721904595935d1651037e2fd894526ba3104a6a8c0480e7046c1a58a61068e001c1b6815916020b6ca6d86d5108a1fdc03980df0cba29c4316862b028e2d8423d83e7037615bc3218641113a2ca20ddc56f113a17ea0a3c347000e0db403982db01be1974538862d0c562c04a6d8129042a1b5442287f70ade107c27983e707c9037e03986ab000e0db4a8f811b068e341406f82fd0456098405889af0cfa06ec01540df868e001c0ac86ab06da547c0398d051602536c36a884d0f92210c80f88450fee))) (q (q (ReplayFast.packedGroup 6 0x8c13b91f306a20ca4a33805500c6085c68594db056209c415d82cd264e004c46086d513222114168869f0f5618c433b890b281e0bb45bf43518e1a09dc11f432980de29820f4c06f06520b84a33836f08ee015403181e301364c9c0098363039a23044e787dd2c060c9a009c06f08ee016c02f81e3013607a400985fd0dc214ea193c45d064e19fa194c02928ce01bc23b805f00b6078c04d824c864f41c45b942b1800e0d3a126c02b036605e44e7853b059a2352037c6a72aee078c01491c108aa078c01491c1040a026c356802903c619ac04d820523820ff41f385a7042e0ddc158835d06a20c9c32386570cb60934370855b0d06447c15d83350bfa06cc094806f2946098430883930a520ca424e83a50f861f043d5901f05e61bda24ec51512c22dec5d994eb175d0ca67bb8329188a3142194c51518724fdc5c5424da3821c8403185c10d4e1bac4bb81572386046412680c903a24ff2126c6fb075e09341948b5c864f19ec33f86e10e360cd40dc81d10fb907a61ae835102ad078e102849d0abe1c641b7922508ee008c02f805b064e04c40f481e30ac6484430dd4b3221d158e38c809b248e09dc1d79214893b1274894849d0ac6158429940d781ae1eb2302d32b23b619ea2b1c2050052001c23b805500464a04a33836f01360c9c33681cd0ac6181432b932b0f191816102847700aa001c33f8261250226041ac4563a07e2194928932684ef18b413b449d8e26127435295a9047617048e0857308120f5c83182fb2aee493438986a526f6098436c86830a3a0684195449d88ee017c02d849d06de158cac491f103c643822b1c49d292211dc02d805f00aa018c011801f0e2600a409881a10e4a47cc8ed816726f60984a958103179e38841ac851392d210c421f8df4893b1c4c341826126f511de10280070465089632c870d062208fc719866b020a12841128477201e1a5c2b1851288ef1b0c2c5839b0f79089611f866b094238cc0828659044a1b0c1cd860484b3086c0038b788013484c8e086210ba63dec922825900123dca12cd1c1248a484c88b820500c617047bc88e91aa2096492291c107b2484c88b82051ef6018c2e085d31ef223a46a885750c42405450a90311eba10b47ba82a30bde124c327861b104620ba12cc3d90ecd002624e86471ef235440048def04b23d741318f6b234620bc705842d086a3dd407f84a120561344ab280d4801317b421c861b0bda127440f880f0faa1d0420b800908ee3d7412c82551bde251c7b5483f891a11e441f47a1885e1e821dbc75f0faa126c1db838092e307440e993ca92d33e0421c8df292b34c7c23749579472061ca30494f819646f24a2c06700da38424a1c55d0b7124fe019801f046524d67d5849b1f61223e474809701363f2474982871f41169e20085a70bc5139e366888e85cb0b942734929899257f407042df85be2d32492c9cf11a92456a1286a70b820b84478c5e30bca018c40048d5875e19ea465d077032d226e0028e3d05123af244bca89025a283a447c2e52b352146165871b2aba494241bd31f08e920b61f88b96902b016c057479580be08ca273c4e714311a0606d80dd0ce119ae38689248cbb411401c41eb9c5e07aa15ec2c3057917462e88850871f55540b382e9132107ae0f5838f09ed07ae27b910318061c6c27b82cb03d6494434186470cba19ac1bb8a3c8cd70b2c38d8373229220dc1e341eb89ee1b3c1658bb90a6619ac49f83732a3e1a4433586330d020d740f547459cf217dc749460b9fea17dc7dc45d184fe0dd227bc00700f6085c32085d10ec613dc3098619284e182a27bc07b042e436427b45d18ba21d8c320807b0c26038c10b9427127a2f9a2e8c76300f6085c86c84fa8b3313fc02f918f029112668ca928080f7001c1e08ca9061a0f042e88b9d0b3232b424c807a8b3301ec09383c10ba20c3455e9115108a2cb440a8a5080f70c341e085d100f630a45f29417195a17d44bd879489030a2c1d5430d800e225c3a283c10c8a0c3424084998dda223a240c745105a0f042e884990c8a0c3444d81270c8a2d440ac9115143e211442583770ef61eac401881705c2232c0c882ef032e05c43458481090e0d8c97b85990dd2558c2fd48cb825a2f3a186c30d11d21e542e883c102b2505c57f430d8ba20f044658aff061a181244dc5d10782226a465c3c102b2445442687c90ba20f0497984e88f2b19643ca482d8ba20f0449444998a3e0f0424c4745878201ec2e886451621174600383c119521d8c321882d00f6190409383c1111e051414e9115109a1f2442287ab0ef617441798197143e0eac10e80e701520dec3a2488f88ce0562305c5f517ce037c5eb407b8782182c03d47098e122ed231ac0a308c23a5a305c38b0c0a32a222bc60b01c501ee00383c10c6a01ec093845717821eee56d8c130d660b4c9108a728e1329a4569890f1809115e357807b024e115c1e08635000e1c6c16586830f7612d4834407b87821c2403d48158ef604b496481968f7729a45698bb51106301231ac6350c26038c32087bb024e038c49e8a53157e220c5f347bb800e24f45cf46358c6a0f040ac46358c860b2c88a8843203e18d422b87bb01ad01ee1c2807a8f77190438d86a912ee15643dd8b288c6b223c40a81270c69223e40a8341024e0f044478007029a) (ReplayFast.packedGroup 6 0x3d7405282a5a15e3ae2052c0a51c050a7e2fe8270814b05a400bc50f1df900366b880171f52003477e829f019e037415e8e0302d23ae403084fd014a0f5c226840d20a210ac28185bf0c0e046424e40a59ce63d7414f81cd03a63ec415e800d1dfa005c7d48e0302d23ae427e81d11f4e029403480e9011e35c47d982a505c6069c0d491c285c7486c0a642bd9eba005c81a8fa8854b3ed458982a4853f005c7d480a5001a3bf47ae865b1ae21c4470181691d720a7c0f791e90fb90a7e6b8865b1eba005c7d480a5001a0af477e87111c0605a475c82e309fa0cbc14f86fa865f02947ae83bf001a3bf46b8865b002e3ea415e87111c0605a475c82e324fe07c2171c2ab07660e840f791750fb90af6197865b1eba0ecc0f7836f0fba157c124cd71230900362878e731eba073c00690c31d720114aaa8f47031602940b3801f096a196c7d582491f5a47fc216808b060109267ae81cf2aaa059c01a801f0cb609241c788a103dd09260e78167005a0aac1d985fd22de16ac362870f0579003605280171f5239cc7ae86cd09ce0f4475c8045001a06247d988e9024e0b8c2fe916f0a4e0cdc7d583dd086a09248ff8a2f1f5a12b45894337896a12c4a0142e39ce6005c7d480a507a200340c48eb9008a139c7ae81cf066e0b8c28783dd9f6623a432d8fab086a47fc7d687ff00ae380c9568b13055a12b48ae400d9d723d740e7865b0fb207bc293851f001a27dc0938fb287b7380c01e8061096a0f6c1ee83d907ae2fe47d68fab0602584c82c43d1802e3ea40038243822a1272052c0171f523d7481a827080ab03a42a180a6802f005c027c43b1f65005e73984850092005c0278055014a02747d683d107ea001c276802d003a24240a781331d710296701848501d23d74111929b0485015600b8e031ce61f4c37a404f802e380c7d28e730c9e12143a387e70fe2209c7ff8d1d050a3e4c7da8fa3040a26b415982811f5a188485a40179ce6029400e805500a63e4c75c8fb30bb6005c1fb867e802f3ecc2ed848500923d7432d9509044611dc3c387d1009e005c1fd4477890a03a47ae87470fe2467c25f81890316164c1578f4687ef121402483cf07ee1f343ea8cd8814b3ecc32d808b014a39cc1318f93090a11dc3e8804f079e19fa23bc485009203a43a3828f0151088e24984911f6a0e447d84017802e04cc11140a59f66001c739848501d212d47ae865b1f4a09ac0528f47039a11dc26087ef21e2467c0c481f103de1c743414477891e12342488fab1f5a4c747d840a591d212140748f5d0cb611dc2d48d1d098a13047d68fb50b26122c24882031f623e9c1618ac1056606240528fa288ef121402480e90fe21fbc3e890f1233e02a40c4818b050a3ae47d1814d08ee13b42e983fa8ea7196c058471188b2015c47a82632a111bee003814c8df3001c0a746f7879e58cc20a46f58e823202364c10d02e51ab6242920b233d19fe2298faa8cdb38dc723465b9eba03ec08082708c9f43e464046119f5e3eac2d3c4351f65162e2858efc8afb34dc3754563800e2ea21a9c6e30b0e0d4a185c30b14822acc0968b8e8a832f140cb84818efa1dfc83a87c709020bca28cc6f5238114062d3912888df04b4465890e846712b4989846f0bc600de01b8023046513ae4fe8a0c893b13f4ac0447597b22f0203ac8ad113601d2083c6cf024e07ac1a740f381e6041a234d615122911767f5847d1d19100e8e0847687c3004c2f2439f8d7a1b721a3c133153607d63d587f703e909061b5838b0e2238cc341867d078e2fd41a3866704810b761c58711059649443419425084e38cc140886083eb0bbc3458aee83c749142e0871328e2470417d867d094240ac449926303063b420d8c1b10011078600e82dc801302740f1824d2802078423a846f2382484c06680dd095a1bd446a867f00261c6c0fa826100110c9e28c9594860b19145d2427b93f6191450b427794aa01f20f0c27b04ee151412681e11c4a500404e9437078909eea0081e30bca17a42e29313247209ec202887284f7078c2f293132802484c91c85c50d3e17a413b824d03c2389413d959f060a04d213dc5e9080621ca13bc39f0bca0e7ca00809d04f61b8c3748277064d0e7ea00869d0b8253fc1cf82fe86a31be457943299552028c57e427ba80209ec2f143278a9e13ac1e2427b80c61d4a13bc1e30cf64c4c2f1854b07c2150413d89ad07b202742f180630eae0da2126c1e3013a1c64341867b223212b498985e30bca1de4031824d0aae152c4dd93b8849b15f423482271161078e0f1895b03cd078e0f39213044e079c2e091c1242612843bc964303c63b440c2888683d31a8c8228123110d079ea1a94852839078e8e0921300c61a9c04e83d90b821424a9d887683c31c340f087bd0cb212ac8e0867b0cfa1de42c5886883c3500423894ff095a1e420dec713101906e60de81b9022e568a015c02b180501be0f585f4805747ccab886c90a024cd428392228027078c292806f08ee017c02d81e30052519c0158529002500ae04d871b005606cc1ae81790f36273c098c65b0cf500ae38d81e103ce2492009c06f08ee017c02d946706de015403181e30136004c36f86e1005619b40e6835f139e1f7419340138052519c037847700be016c0f1809b049a07a4003802900de11dc02f805b0262)) (q (ReplayFast.packedGroup 6 0x3ae4006865b0586218c8ae8fb1126a3d1c77e810d029502fe05f8fae8187036c7d78e0301da019c32d829f1f4e071c13882230d8646247d140bf802a3ea400680c30e6e56b405f8e02818700547d487d50ebe33647d5850702e63ec205fc09f1ce601443a9409f802a3ea40248eb9013e02fc7d580c31f5e0154074848519b2123c2178189031643ac7a387f10eca0aba061c4a108b61fa205fc0bf01d2030c7d740bf813e196c229850f1dfa141c7d884a900923ae40d281890316055c7a38faf092205d204fc09f002a3ea40068e0301ca02fc2838fb102e6412c39e8114817f380c00a8fa900923ae40068fab25de09dc39b87d50ebe469c05f89350f32162a0d2cac900a9052e1c087690fbe469a00ac14b002a39ca061c3df0952113c8288411089211c2052d61100f901567d780491d72011432d80a501863eac02a87111f51015624780548187012475c8045001a114c283850f1f623bf40b9810b0ec243c43ae919f02723ea42768057232d0156242842f00a902967d780491d7201140068e030186121c05240c39f5e030c701417380923ae4006850f16d63bf20a5c65b259500561ec809d001a196c047814b085a113422c84551f56380c4a28faf1f6603b4641848f0e6e1f5420a841b002a2c4c0d484ad1dfa142c7d88f5d040645720a5c0491d72003432d81730296141c2878fb11dfa07243cc904b0e7a320c3888e0282e705cc7d784a10fd23d720b9c173034e380a0b9c0e9034a3eac24780491d7201141ec800d266e01f43bb87370faa105400a81a91dfa142c7d88f5d04223d1c0e2818b02e508461ec8fab034a03a400680491d72011403e848f0e6e1f5420a801503523bf40ea850b1f6201b4047809d0cb608c425680e10407080c14882111f4d08c67d5848f001a012475c804501d201f439b87d5083607e65898fb28353003499b904b02ba0e047a388351f61069e32d8dea834b12d432d87110601052e2838fb1029610b41ec84a920a2104432d8d710b5e50b42a385350b8e07a40d28faf09a24e8428f8406834b012475c800d0cb612442878efd083e12ec0ba8f5d1ce6066c9004175811e012475c800d0cb6042c0e490c5052223047ae414b8a0e10b420883d9095211c42e385af1da2590a088c96d0d050186ad69125107d012602480610a3e1bea061c4411f6501860308e730cb6016405840619eba04440618fa900c2062402481991e8e052c77e91710b663ebc1ed9284829716cc6f48faf1c0603943a192a71f5a0f64942411181863ea432d87108187030c07480e502223eba061c1890092164c32d814b18d6030cad28faf1f5610b424786ac829706240068e0323923ebc2d98f5c822b43747d9411198d6380a052cc8301ca2972024c049014a35c47ae81a9034e31ac9c94053822a014c37c404980923d72052c0a50df501267d782a5085a0294006865b00923ea40308459089a380c7d5817522ce052c0fc8fb102123bf4088838082eb3ecc4748faf1c0603b47d5800d031206940cc8e731e8e320c39b87390ee243c49538fad07b24c64118849d0486042477e81c1076e05d47658fb080930a9421680a50cb6092470180c31f56001c247814d031206947398049090a0152124c0a50cb609240a681f303e207345a44249801a06240d28248854b029433a4249a39239ca0bed47105f61c4c99d84b3073e446a052c521014a3ebc0be80a51f5e13f47d4824909da003432d95a51c06010cad687390eb625341fd42498cb610bc21e8fab0186380a0bec4fd09063ea2052c00d0cb613f4052852123321344a938fb118e231ac9778c671485029632d84a10a42134201ed611190500360528e730492380c0068faf1eba196c01e916702fa10b422784551f5624d437b8fa882fb09247018f5d0cb600347d785b3007a07c40e78efd02d23ae40f98d7103da2ac44bb403d9eba00347d782491ae200f40d381a9272500f67ae800d1f5e16cc0be8455207e092470180a51ce600f4072800d1f5e128c2508fab1f5a1954135c4391f6505f67ae82491c063ae40b48efd039e00347d78cc7014a39cc7d481f7085a113c6408fb304e23eac39b88e902fa0b241e787d51626122c20b41f78b6607dc1354249801a3ebc7ae865b205a116c63585b302ae0924135cddb0a6509262d981f78cea425434c95ea82af16cc0d081f0814b07dc7ae80a5034a3ae40d581ad001a3ebc32d8d7102ae380c01f8ac91f56092426884a1094e19e47d68fb51f663e942f68bfe8493055c124833504dd09260068faf1eba02940d28eb902ae380c5648fab08aa3ea41e78fb3085a05a477e850b126a066c7a382bd039e00fc048810d012e3e940758aab225647ec1488865162507de7ae80a5035600347d78d710b4902960068faf1eba196c3aa81571c063d740e780a51df9055e00690411f5d02960b482a4801b0294006873b1eb902960528fab091e003425a8f5d0cb606940cd81ad1d723d1c0ab8e03060205a401f8efd039e09240fb826b057b07142858fb084d7380c0488d71076a0ee47d38fa5052e466a124c00d1eba06ac0d6824882af02947d5865b001a3d740ab82bd1dfa1c447d4819b1e8e062466c91b50fad055e0068f5d035a35c41dc8f5d033606ac0d681a502ae09aa15ecf5d001a06ac0d68d71230a5762052c00d014a114c99640a5801a) (q (ReplayFast.packedGroup 6 0x21143d580b10105042e353895e81ab01cc06194db0782085c00380bf01c61b4426f88450f5651e4a3640c380be3794061408381c6020c00282f306a1030e2df80e925f6017c29280650e32102401882cb24a242a43318661099e030c07040738a4a042c02f80bf01ce4944854834100e603443408928816353a4099946c80bf14948948719078202fc0568007009201942fa80d500be053482e81490aba00b427081172772330c03984c90161035605f85f50a4a0354085c51f106103562929129017e038c38c83c100ca01242fa80d52772133c26480ad0a3e0b84353924d0d9a1a8c2e1860527c254740c385550161035635387190dd215749c8826101aa3b1a074d5590bc9039e292804900ca1c643a885e50bd2170c02b902d1286102206ac007017e2632024c0bf009242e48bd84b3055a15fc33893a10b7e09549fa4049817e11cc38c85a10cf61a0c85484b3009216042bf851f112644a488d8831012e0352024c7190b4219ec2598683017e14b40be804904c2446cac785830c7103562fa80e681074454ac3884480cb1c642d98683010602fca7b80e90202446406a806502162304058410b8e3216cc34182cb1221035638c85b30d0602fc16580d506e103a638c85b30d0616b42d180830aa20984474809d012e02647f78fed1fd63d3c22e853712e9039e47488f91192277c4c38635136503562d980d50b5a168c38c8683020251c405f86a70dde385c99d839f0d02590206ac0830e321a5c36e85b32949020e05f86a70e324e8404185b30b4616b434186ef0202019448881ef12e2446a041d3a1017e020ca2d40d181a2034c33840bf8b821a9c0039577017e0aec06a91f3248a19dc0cf92130bc6085c13180631c2e147c0a68525250a28541e685c9061600144108ec5148a3b0a06ac0bf2c2a03542ab8577030611ac44940d58e32553c2648130817f170438c943901ce02fcaa785c12c2a1a9c06a857703060d5c10a40e78e324b9423480070a4e1704b0a8637248a09f405f83af2426178c031915714fe039c0f2834e81cf0604061c389269502fe38c89aa8173037423840b187264fea056c205014902ae375869506c1029e12c8c10814b186c140409f800e04d2040c36b0d4e0f0a03ed1c1005101b682987e880c327dc328405d825e04b45b74055a65a06e2027c39705c20cea026c69d0bc213fa024c6bd25f64e8436e825700c6465a00bc017167101161c281ea807b0de49b140178c8a322a00acd0b056e06ea006c03d1eba00345648fae801b00f400b800d002a380c7d9844100923ae401f80ed00fa1cdc3af90f9096a23a401e8f5d0cb61e640ae81c91e8e3ec425780c3118100560228faf007a3d7400a800d08a640d49968fa91216013c51f4045807a2b247ae403d9eba0124022803d009a40b422d81f6809b3eac701826b00923ae401f80151f5a3eac0068080807b3eac00a8fad00923ae40068faf0c2248c43ef8741007a380c01f88dc807b01140c480551ce63d74308803d033606b40d5872b0cb6455a01ec0451eba062402a8e73035a3ebc01e8d71009a03b40778e031f4a0ee4aec404d802a3eb47d592310fbe1d040228f5d0312015473981ab035a066c0248eb9001a196ca9f8e030e5602c2022c03d1f563d7400a8fad00923ae4006804d1f5e011481c8e03060200fc07680a4808b01347d78fab002a3eb42c9804521fa39cc074847d0b4e16da022c04d1f5e00547d68fab092a380c1808044809b3d742d98f5d007a073c32d81f0808b3d7400a8fad00923ae4006803f01da018403e8fa90e821fcc25f847d143639ca01ec04d007a012475c8efd021600547d68fab07aa12540368f5d012a0174918809f0ec21f94878846308ca14d431080ad1f6214dc7a380b90312066c7398045014e039c05587231f4a07ec13a94b31f4502e67ae81cd085a3e440c340ad9f5600547d683d5092a3bf401e805d083a027c3b087e508ca1884231853521e217ac0268f5d0cb6074c05f88c5021a02e408a80ad1e8e061c00f803506d60dd2056cf5d00923ae40069293015a39ca08ac4b30e02552a086c189022a04347a3411583123d740248eb90132066c1c88e731f4a011407380a6821b003488e40bf9f5600547d683d5092a00f404f87610fca11943118fb481733d740e9865b0e95027e00a8fad1f563bf401e805d07aa125420e80491d72042c006865b07020574b058fb11e8e3e9c04c856b03f101760248eb9021600547d683d5092a003432d87d70fb61f94825846507020574b058fb11e8e3e9c04c856b06ba4bb2026cefd1f5600547d680491d720034701803f009a02e4918404d9c0609ac7d5403d80923ae477e80151f5a3eac24a800d00ba3ebc01e8fa908fe39cc04f8e0325de01348d380b98fb61f7c825874101721e6204fd0bb1eb900f67d58f5d013e39cc05f80151f5a0034135803c813f3bf402e8faf1eba35c463181ad035640d49c9405d802a3eb47ae847d08f239cc7d4805d143626f40c48f47013e03b405fd0351c05027e25a80491d723d7400690351c060c0401f8e0500f900567ae80491d7200547d4804d0cb635c404f8e73017e128456487e91f5610b422d8fb3021a036c0a58fb5022a21720a5c4a1013a19cc1d79011288e11c208ace03001a5832086c0bf09421fa42168ac91f5600547d4809d0092) (ReplayFast.packedGroup 6 0x42001c003000e1fb4124819d02f624c409888950346148c00b41a38122025490393d919bd05ee12487ed000e000c0ce817902f623ec322898a833b24b448989b711224fc40998523131d05ee1bc8091012a48dc889908882f3233c322892680b304cc9f84051919a1914483401190ea191444440038d4a0b84008802904b218bc001835d068a07ea008c095011e08cc001836f0345000e04880950486016417086c10fda1a9400181b3264e2562001c1790d4a0b84360931f0fda00a412c827f011a00e402885af0e4a0d1400880030122379c7a486fd1e9905e602c817b05c901663f68059068a024404a808f1e963a240bc819c80b300a412c827f05c21b04352808d0122023c98f862f023200e402c83451cc60d740fd4259868a0b841b78367011e024c73e819b1ecd093609980168493234c322894084870d147a541a38346499a119c3451d11063e0ef887a80c3018429388f700c2190c02489d080c3063c12180611146063c12180611362001c48e822d133a001c121818f00c226c448e808f0d5249b44f38ebb118e11bc2b6893880c3001c1198061012a0244124853d246e159429186bf2912268a124c095011e201c3f585290a4625444b784b9091219041f389930c7a47044cc406180c2241c04a809120fa0fb4294890480c302540489207100a1fe483e94fb00c108ce48988910a4614a44c78955026625cc04a808f0465090e0c789c3134a0d242918131002e2254116c1332469063e10f818f000e1c5c352822d125e21ba116c36b0e2e56ec13d822d046b25bc118c64511bd08b6048808f026e25f43be87f909e6018629480611111063e00383430e2e1a94048808f045a24bc1188529046a04bc0c7877d20ea1fe421084f10d160bbc48283ed120d08d604a808f115622cc45a8133046712e41f684f30ff61222118c091011e04c44989389117908b6003834306d61c5c35295bb011e2434495846f125e22e2073c8ed011e024c073822d1ce239d472785ed1cf5039e4768223011e024c7408e4f01cd08b604785ef0be23a543168e3484470254047919d1ced07be0bf855b06e602340488095011e024c38d897710821a546a28d491a3e12ac0f78ec101ee03e47f9421f91ee0856322898480df190432184f700de15843548b2b06de087c2b29383165215a410a421f89ee190c0f58af700de0cfc35986d310860dbc80f8b090ac21aa49e28215a71e2cd2037c64300de1904595406f8c8208542e983590db61cc410f84d500de13dc3218b29156e088a10fc64303d6190458442158c8207ac3218b09043e085427b864304472cd457b837910aa15942b492231651087e10a806f194a037c5f183791942184c50f4215844a01ba101c75706cd069e0d380c682c7047ca97415fa41e22aa058c633146a18da03ac2030d8e1c346338ea32c42070c449810b0cfa38cc03a85e30bd202c434f816302be0cca03ad62103721c346338ea311261a0c07c80ff0cfa38cca12948b0d4e0294170839728660e6447893330b0e178431293f907822d7c10a80750459085631e8b648423170c1f2415f822a057a101c555064907eea97925283f3030c0fbcd330dd507c644b8af083df0e1c1b1405d93d6017455281331515079e1b58367043e0d920f2c5fd1149078e4b890e0838b48f42fa41bb8e361a9c08695a88373319c751839d01c106b634381ab824e1b4a0d4c1270dad01861f6803d82ea001c0308a4b06b2484c10b827b007a509c526403d80c2292c1ac803d068647042e0871312ba24f4165834d215240b453f403d80c2292c1ac8fd7149e1c4c4428a31000e524413d8a25007a191c0f1403d8d6e0b4c2059407007a085c42d82bb0bd21edc11a811a817f144c05f41a786de15840d2c17f25b5062e5e490828297195c0a541878d4e0ea20c1c42d0ba906062a8838c82fb0124299417586b205cc23489ca82e72bd43228bd682bb04a44054157824e44520a5c6bd0e2651ac2284135a47a44a2098caeb0c8a2e6a08bc39705c2525c2a4939e821b1a9c2e083e1125e1462085c70d08562eb491f40e78e8a3a6206aca0f15e204cc5a040c393ee13dc54b40bf9f163e142198dfa814f029c5814083825a2b52032c64322ed01260248065017e45ec265857b01064e842df92fb089a030c34c82550c19030e03280490aae02fc265917b0e3216e42bc87972b3a224a05fc0490aae01cc12691ea816740b494685e8816317a42f185c30789020e024855700ca02fc38c85b90af2446a039c4dd24990056a45801480c318f451f405f87361992024c52701ce149405f871900be0184039831b00924bec2f189950b861812024c0bf00be1c64032804900c24c0c0398083000e16e42ae86e90a4a0f9c83193ff016618f45d180b1192502cea288cd30163291c168895680e702fc003871900c219ec058806500924c0c02f85b90aba27dc0a6852501ce01ccaa140b1aaa22b6411940739dae3b542208dd680c31a9cabb851f00ca012402f80b1017e01cc0038083099e27dc0a68ead0166018421182df0a6e4204b1c40b1817e079c02f800700ca147c0a689f71d51020e56f8ad108c22b0a039c34b14ed017e02f8049017e01cc19085f480e7535c02fc0070a4a44a402f851f0299017e03980c329b6017c29280bf000e035408591290782520410b80e30da2))))) (q (q (q (ReplayFast.packedGroup 6 0x57bc7ce40f78a1e0e8c663849b1aaa54bc18c811f05620cac29485270341039e18e90fb2302058a058c093092e126c248848b0aca02c42878fe30197400c6d985050a224c4c3518f890632047c0da40b187463c5c7978f27016217e42ff86031e6e3c4c03b8503084a02b4790826d1a7e26b40f48b1d24ca3b443bc40b9847a43940fe8f09135a3be2056d1f5087e02b2058cf371a7e3c4c72384111e4210b4294850d0a0647d4158873f024e1f3c30f85d30bb63be44d6858900b62c72049c3a3092e126c24880bd0182122c33b80931e2e3cbc79380b91c8e104412d8f21085a14a477f8043056202c403f830923a902e61ef809d1126195c05c40b1840207f47848ef90c5a53da049c67709361244049850f1fc5024e130850f012502b6b1785eb0cae038c30e4093855a19dc24d8491091615948018db3111e402c7cf80ad01c203dc74882871f8e18b404940ad8cee3e7c03b80c903b607549ac93131f8e17941438e91259658b41d840959e263c44787844f1649024e065828105ce084ca97409188064842047c2a9202a29c2046c4a50b99018624b849b1e6a1044796405194ae1914507402b80920dbc0bf802908da170407483e10405004617e8e488007000c0088845035205e400888452036000a008c011000e0144015864500c1014610b8195016100ae02887ab00062334a3c82ed035a233a008c77b0022014400380030122190c01583c1042e1eac046808f11da1ac4a3c81ab02f1023e3bd800700220234048864300564e8404792fa8057483c45f4011802215843548051000600ac1b7938f034500ae001944d005623b2008c01100061b3c09a4091a41e229a028c007012201443bd808d919a000c367808d0c86057c28089168123014440187ab012202540738093042e0bcc17681290d16031c05686450a7e25ca056c091012a055a049c0e70006014440187ab078201ec2b0909702ba02b4049415d86de004404680c702fe11b40a1813d0eae389c01c40e78006014404783c101630574056c6430c82236a047c3e705d61eac008808d042e082403182f305da51e409482d102f605741ff8179011e52042b0836f10164b6c2e8835d0161023e001812708020ffc3548011012a023c0568e971d1a26e481d80e7064616520bdc0030f560bb43449479103a190c2ef8127119d0576473864512f1055e29f88e28127024404a853f13510146028806180c206544b780950122200c903808f042e001c3d5877b045e241c4b9897d05e6057445a406192f2190c46d4051909a1f240018641046201441e0864511cd014604a80911006481c3d5877b00c2023c10b864511c6001c466947912fa233c15f88a680230144008863b00a3000c03083a30bea024c02889e302ae21143bd89cd0d4e483cad488c28127000c07180931056211c36b409380a205ec476819d000601841d185f50d96038c04a80930d4e16fc9d0825105c2067c41b92111f95067e2df80e925f64e84353800300c20e8c2fa86cb01c6023404a809305c2330c89988b7045226841028fca82f7025404993d30c7a262a028c051000601841d180750be901460bd88ed00a22114414800300c20e8c2fa8095012627342de83970472189a0bdc00300c20e8ca8185f480c30924001804502f60184001819f034742444eb419f800605ec0cf89330d66018412484570da5067e001806102ae049c0bd8249033e275a0bdc17b0492000c8549251032a068c0718127045624f481590312a6623b446c822283470924854819524a2025404780932bde3a044d68e96832b0f04001417b82f60e14124417b8492065438d86a7125e05ec0478093215250940d181b3014a451c74041b380c2000c12482cb127a38cca8341a3a4a242a400180e308f608ac2e0893d11b22854a9988ed01ce088a0cac003049207ac0bd806106b224cc359819501c6185c49e88ec833f20ec98488ec82f709241c280610492000c0f5817b203624ca0cac6d3000505ee38d8003011a1a9c42483c1125e513c9288419006a02b40bd80e2815b025404780931d2e3b047404061849221140568195000e1efc3bd8061012202540478093122e264c4be88bf0ab605fc4bb8d1f03de35246a2846d2739067631e8978832b21140038195042e1eac1c2800303d624cca3c8916832b200c00180450e36000c04880951352481c4c989c100f502b60038385015a05ee2e081bb0d4e1c6c9868091011e024c0cf817b2802065405885451cc106560bd862d24a105ee00181bb033e0f042e091f30c6223b446c91c1044642a42259182815b000c38d817b032a02b41e041958006038c04a80931f9505eea0089a080c3011400140518006038c36b4003800601844408007120205ec10f80510efa41d448794911245014600180611102001c480808f02f604b404881948007000c0288007119901460018875000605ec10f8091011e04b40c6877d20ea243ca4888ce8007001c0bd821f000609ec90794910efa21f483a863f0c8651e444f80271131000e0288007043e000c0ce813102be1c4c3c0877f10361f1c4df419d82f60244047812d090206320bdc003114e191445a40518a4e087a008c64112fd000e00188f7042a000e030871504921fb400380030d761c2c00889a5122608ec4c7834711210046003805100061c2c11d8235045a) (ReplayFast.packedGroup 6 0x124353894f04a658a43388a7f1336178435d93cb033a477407393b2830350dc0c0419f811a0764261418b8bae291a05ec6f30c1502167eb94e91fae1aec8eb943b0e26067c275800728a204cc0c580850179067e7eb80070366067c09841b39fae1aec8eb943b010a0b4c0d982170bd20f9ca54813311a106ce1698fd70dda0bb43d787fd11a2067c1789377192a0fb403141ab8b1e240caf941a385a604cc4048c1d2951067e35d80070e2619bc54d87ab0c7e420c01489e881c3475c38680e10cca19f41558704830f07641b440858e1a1b1427192d3123645fc8df866703ae0d6ca398185030e03841178893010a068a0cec70d033e06742ac83532b7506760ce82dd009201d42fa852318ce50ec29081ab018a23a44b289b313be27144c384d108c212e480941ab85ba067c0e180750e1a109cac8852303560b3434180ff035b0ac453f41ab98ce1c34300858d01c2076c5c08702834717942e283032c51067e35d819d05ba1b1c1b841118bca0124131862b02210676ada94010cb21c34ae7410187060f240804195968205ee3228c928007000c3934125800604920bcc0030415058e00190b082bf000c8cd415d80064cc20abc003218d04d6001871e8243000c86240198006006208ec0030e45046600187588213000c40c4103800643b2080c003222103e600190de81ef4d2402840f587e60fbc41640c19fae408a049c59f2615018e030809300c603047eb8b2081830184049806306b2030467540cb8e1a06e475182cd0a75030635d92fd0d7614c4297870d000e02f431d8c3b1762335c5318347197502f600380bd28a1018e0318c6f1fae31b431e8c5280c72e4c0608063047d03062949442817b336c61e8cbd068e2992049c093017342a40499251012619dc12040b1800e52ba057cb370c8632ea049c093013f01d404a40938126025611285f48127119c65440638ef24702030cc9d169d016e09981f4807f00fc14382891afd00fe6af82851ac1003e01f806100c619dc24b849b0916016c2878e4f001e36046c58093050657bc6b3400f8936122c24b805b0a1e003c04f8319012a18a4a97409f8936122c24b805b0a1e003c72780950c52144404f90fb02ce06d40648505015a1a8c05786e305ea02c4158918b0a4e54aa058d55503cd02be0648673015a16c41e382b10a52560a056c6df0dce0f1c8c0409f803e047c090913d01261a8a04ac49b0aca122c24b809f00b5024e6948d81050a362a007cfcd012618b44d6800f0ae23e62049cfcd1f86372414195ef1f31016e0ab850f1f9e016c016801f0212047c090811d1ea214446d886a320e23f141428e8f01f254cc05791731ff606247f891b3200e1dd487c91f480b7143c7e780950a1e3f3c6d885050a22024c7e2828505063a3c7ce809700b61972049c50f01263e1a04ac50f1b62141428880951f8a41c4195952f07ca03241aa84551bbd02560118db1050a0a0c7478f9d2a6608442c44093839e21aa031c061007e018c24d849f0a1e39a40564063893e126c01f806100c60b2c05640638a1e018624b849b093e018c79a8f2d285a126c24f80631e5a125c79a803f089e01846a185c7137255c4049835f11ad024e0818eee80c700fc24b85650126394422786771e22018c77b828905063964783953302c5018e24585651ca2125c33b8f1100c60252048c15f01210256af78e58812700fc24d809302ba19dc7874093807e4eb41ef8c1e807f024c24b849b0922127c05e80c1012a3c5c7978f391e4e0f7c01f8e9d017202c40218f21089a13f4acf40b987be027469f84110a1a140c290931302322dcc45482f71df226240a78e5b00420a1c1448f091e2618b4a5940b19e6e34fc2f585ff0bf2180c08c8eff0172432c39b807f087e3c845b982f7093900fe248849f1e72126c79384971e5e34fc01f931316e500fe248849f1e72126c79384971e5e02f4060848b0aca02c4774869f0d361a8401f8f371a7e073406585eb0c063bfc05c90cb0e6e01fc21f8f2103d250b404e862d0cd2040407a878e8197104429482e1019502c61ef8edd08e218b47848ee9016218b4784869b07be3cdc2088b810a52032c184831505b2049c78e89f703120dfa065c2b1077a0eec34140b18c4217ac3018eff0402214a04ac50f0936124424f8fe301964032049c49b0922127c04980951e72143c80640958126025424f849b0a1e0e8c056ccc71f19025604984970936127c78d8f351a863cb42278411012a3bec0569533290a19b472f8e310512096c78a40ad9e763c8ca7a80ac812b127c78d809504c23c5204ad5ef1cbe0e8c1428f0d1dde004c8b24093892e126c2488565012602c407b81351e223c3c2278179135a02520bccf0f1e221044301807704d904d624581351ca2113c0318e592a6657bc77b82831e0e058e8388f1f0bce3ccc056c43f06b1018e2278d3d05120a1477b8f07040a026c83880ad00c6057a056cf3305663c7c04880ad1295057e1eb905110ed04d609a815d82ba3c1431689ad001e3bd41448e5682bb0a141418e572bde3bd209ac44f07be476c828860308920f7c8ed860300ee003ca42826d135a04d40568f0b050a397209ace55050a3c0a07bc0b1093603dc09a41578a1e3f8209ac3a3198e143c7b940f78162024c24b849b01ee143c83893131f9e3f1414282831d1e)) (q (ReplayFast.packedGroup 6 0x586201fc00d007e349c69082831a49014e00680eb01ca349a020c5f1145d00de01b83e91a2900de21884391a25008e34a86e72ace366a009c7df02310036165800d0d4e1a3c35280130046096c224813e8047003400986a70d1e1aa46ce80230bea037c224802704ba344421f84071b25008e006801302ea1a44acb81c3006e358c35386a5014e01040118d910bfa3542020c5d91b3900de00686910d4e1aa4355825504c600dc9fa950f298a009c33b898080471a9c35289531895004e009816501ba033c00686e50d221a5436f86a50d52093ca2495f70bfa077ca8785330cee16e2009c00d0dca1b9c36f86a90d56093c2148893003a00b4474960729ba05442be400d8d4e1a4435486ab001a026c04b88e92c3e58dc0738d6b1b0634ac032828701a223cc47e88ef0c9236fa006c023001a0b1c449886d03323da2006c023002603f404786910dbe1a9416382670a1e36746ca800d0be228bc07183af167e2352011c0db002603f404786e50d4e1b9c36f86a50d521aac165826304ce01046b1800d0046014c0b0810b03f1008e6ce80231baa114c22d8d9501763662011c6df0b023da48ab845300461812020c68f0d2a5532009c08f0d1e1a5435282cb0026039c51780510156085c1379181028235ec68c804102ba03740b283390bfa35620aecd19058e1a4c449848b10da36f40cc8db724aa17dc18e8dbf1b4e19dc15081cb144e057c6dd41418596023c352801301ce28bc02880ab042e09bc8c082c70282343c020815d02e6224c0ccc833096239fa0b9c68f0d2a03740b283390bfa35320aec6950d2635d42cd84390cee35e407686551aee12b4449831f2a390506165808f0d4a004c0738a2f00a202ac10b826f230217c42f7814102ca0c74449886d02e601042878db91b4636d433b82a1039605746d941739a2a12c468d41418d4a004c51785ef0be2023c16582cd01ce0144055821704de46043478695067205046dc856b1ed1050604786950d1e0b2c352801301ce28bc02880ab042e09bc8c08339058e1b7c0a0867b1ab607444194141811e1a5434782cb0d4a004c0738a2f00a202ac10b826f23020ce416684b1072502ae3478695033202ac8c082611aba17c42f78d671ada12c44498165067207446a540ab8dca1a9c37386df0d521aac1378d11001a24fc2f892a31b2a1d340fb4013811e1a9416586a70d221a5437386a90d5601940a081990156049c0718677056218cc6cf826f001a05cc00985ef21722c9c0f984f7037e29b2055c6a9059a1a9437286a70dce1b7c3558e7f033223a409380e305620ebc137893f254607dc061801311ca02aa0cccd6b04c236720a0c2cb011e1a9410b826f2302049c6bd83090d52050433b8dbf05464efc3c987df033214cc2d98d58833310b422792c51b6d050668c86a900ca1a9c73f8dbb0c8e03b40a0842d200a1cdc86590250f7205620a0cdbb1a32050401341758d22587c2fa80e682e7009c35386a90d5609bc6ce8d11006e10fc21c91db298a3f620a0ca27230610f46d740e78d4e1a9435588e92c6e274c6b5408f84b60b2c12e82a90dca1a9c34a86e70dbe1a9435486ab1a22367447480e704a60084019814f03ee030c0858d3b02d20144032808e82171b9437381672aaa23ac06e81b681cf096c12e86a50596344412a8d63008236741668247024e28bc07381650a1e36542f684391b3e19dc18b8d991b2e03b432a40e78d4a3674093805111d21b9434a86e70dbe1aa435592531a7605a40fb8d51029a07440cc90e111aa5182013c027002a0d62013c027139502fe99695a523e1009e1ac8027061205d2013c0e7000e05cc01387a9017d039e2e085e5042e02fc0038173284e0cc205fcb15164502f6037957709ed02ce0328ccd1fae50c203ac22f07810196032822501650196233800700ea50aca5094c300ca173a059c0b90be9020e0418130814b1c1c2598704810b08ac368403587c2146200ac007009202940ce936d1fae524400a86bb0e2614a42c380b3017a02fc04281a3006902fe05f8ad7068e51b205fcbe30c7a301a05ec0a5033a3f5ca7440b3814a0124a48936d033a3f5c059808509bd02ce519863d1475029605f80b3017a00542948585014902fe29480dd014a02f600a8713073e141c12b40b3802a1c4c024874e814b00540de82fb0e26012426882db2abd024605e8866802b0054389942505960b3416394910a521afc9bd82611c2e4e84909869d0d3e170c05286050a3a55540488dcf06d1024638993e52796050401691cc802b1c4c341801508b600f607f80b2802b5244a1287130cfa0054950826d045e1c4c341844f284a19f425380490d4e253ca9580c5007a02448d080bf25f6042ca9640bf889e148c8cb4091894e41c4048403d935a2c9201aca0928a10056294871328be00d42f185c323821a74389949128be005436c851d2aaa0bfc0aa80490a4619f4341834d0366001c2f484b5094e253c0d095ef0ce2430c9e5802906ee00f405f80e703722a7c0d18a8c83732c6c5be86151795039e0248071010a2edc4f88be30652001205fc96700e2005a01ec0bf007900d6389868308aa5094024801501ce58542e085730db21a9c43b803509ca068419593b281cf00541a680e6836743840f18680802b1c4c138801504e5039e389868308aa5244a12867d094e) (ReplayFast.packedGroup 6 0x1fdc29480270a46213c5d34063800e09ec027c041292201540208713002a013c06086bb159e335c5318bfd1c52243a027c055008201840318aa713de4fc4291804e80c701040318bfb145204b429480270a462fbc7de8be080c7018402a8041000e4fc429180b480ab0154291804080ab010c5568007170601044b3813700a62f441698015187607cc0a6818b1d5d014ea4880418086010461f805300aa30ec3218b0c80ab010c0038b83155a512c4b385c10782085ca13948717a1014e0218c3d0c7a309a020c04105362d12020c5b5008201540298063158a530c4f74063a89602ba029c043006e01840298063159e190c54040638d5e06a442687c91096205c42287ab024e0e9c9ed837b06fa148401384b70b3a12ec03188e101f1018e321828b1662298a02ad41b0b82010402a83c1042e509ca438afa80ab010402a8057957219145404055a8963222029c043003e13dc5fe404f825a04cc5624043870a010c9bc85b48087010403d8217284e2bea020c00715d219145cc403f828a2af201dc037001a01ec0d4884b102e136c366858928aa1484013815901ae4984a9185fb0c862ca201bc00d000e019401b8467072e248417095b70d8e1ccc49b807b12c60a64a439071009d00de00f84f709d1007e00f830909ee001c5c382d3155e1acc9108a368047001c5c3401f803e0c2404a401f861213dca0b8adb203621143d5801f0043001c5e0401f921e29ca009c00716e9003600680ba801f003c0b7400d80820032007c05b0ed50036010801f0026003c00686e50dce1b7c35286a90d560994996805513ee00dc12f811b0045008600f8013001e1b9437386a50d521aac07d826521ea022c0f0932d0042015c01180d513ee00fc39582b3050207341d74023801a1b9c37286a70dbe1a942be8d2d1a6234d400285db05122d6a00fc013001e003437286e70dbe1aa435580650046099400f8053007643d49968d2b1b1e35ac2be82890085014e3548065001e01dc35386ab024e041c6678a731782304c099816f0ede442201dc00f0046021c00686df0d06410c007401f8082191c009851506ee003c011826501f6009c87a808b265a007c01d805704be014c8c081b503d6019c30b806300fe35947df843b1ad101fe006807f1b1234e46988d6f07d6049203fc29700fe35cc69183ed0f1101fe0fe960f0f161cb47064067801a34ac6c78d6b1af6145c6a04053801e003434786950612049c1608338808728445a1813315e5008e35480650c8e1aac011856500a6019c7fe89f90a16010a033c0670046004c007800d11d2049c044856b0159019e01185650d52019432386a700ce1cd407186570f4d019e02980230aca1aa403286471ffa003c37286e70d521aac02a89f880a7004c020805280c71a9c35480e30c32185c32b8cc880a7003c00686e50dce1aa4355932d04ca015418680371a620014696825f1a5e0a543c440438026003c006868f0d2a03cc6ff80ac808301040074023801e008c020c45b011d00de35486ab0299008e6ea8013001e1b9437386df0b7203fc22d8265017e01ea009c00f001a3614009845b08a611646cc8d951b2603bc66c90eb0fe2120c3d040139baa1a9c35286a9011e132c0138d9d080e364c0c183070cae038a007c0230026003c00686e50dbe58648bd9603094a00dc33e40238d2a008c37383628047003c011854b08be004c21685650d4a1aa435585251c4a1bb4032806300822d0406a853880831aa400985250046117c007856502e2152c2168e250dda018c352806500a21a9c355817b20fa14e40998a13177d008e01180990026003c00686df0d0619f426682b30119008e00786e70d2a0104348868f0046183431b80bb022a0d82011c0230086004c04784cd00821a4434786df0d2606ac1b68293005e0ad44e740238086004c04784cb099a003c2528565001a1b9436f867d056e00dc43d81d3015a008a021c013011e132c266800f094a1b94125804310f6003c34a86e72acd010e00986950dce55b406540378e020ae40c74013806e003c35486a50082345401380431a2610bc0098d1680871aa43538406806f00dc020c507001d00de013800f0aca1a9c35286a9080e00dc020843d08660c1c6d985a127320f2a020c0270d4e1aa4203800f0d4a029c009c5a10a65003e00786a90d4e101c047800f1f7e009c0208013087e3562009cfbf1aa5003e020808f001a1b7c266844f08aa19f40078d8d1b5a36f407591f50e7e1e947b4800d1b1a02ac6d28297058a355c1d18cc6801f003436f867d08aa113c26584cd085a3da40aa80ab001e36246c58d8700860f3c24d81cb082a1f5c3ef87730e8201fc0298d4f206e42bc0c4819b1a621b246a3400f80ce03ac007849b01a236bc6d391a703960a5c00940d1893603446d091a7213647d2068c49b01d6072c14b8178801f03ac0338da91b6e368c8fa81cb052e43e4721800f020502ee00686df0cf902aeb0091728083010404784b5001a1a9c35286a91ed2104c251844f004e02ac26785b3080e344c688816d01764604b008387015902ee09381a90fc6111a055c44f1ba90106006808f0dbe1a94354850f1a2a02ac29984cd098e19f468c88e91a1a331c0e7886513b60ebc15b80e30082343a055c6a70d52132c0138407006e3462053cda91b5610dc689408f801a))) (q (q (ReplayFast.packedGroup 6 0x1484009403580260e142908008804705fc0204013806a004c1e08217284e008a009c045024e013c01a804504560f9c00987af0f621ff44268728802700d4022847b042e08ac1f38065024e008c003801305da1a2c2c84045808a015c0d488450f56017410b802300aa001c1798029131901761e0803480af00d41e08217008a015c0d488450fee1eac011805d07ce4c6a02ed1c10069015ea748035284a06a442287ab00461704b0a921300ea085c17682d100c10116022804f95f219145ef404580ae00d4032805d160a18fc60b804f0089017602a8023006a0f0410b8057222a21143d587f705da1a2c27783e700f9015e011944b14f619145514055809200d62b78035004604cc5e74035a7ee008e003801b0dfe001ca3680230b8201d4b0a803500f6089c1708060804700240038049026200d403d82270cde170403a961500ae470420c83fd07ce18248488023108a01043fb885709e613bc45781290d160614aca805502aa01741bb820e80af001c032830515e500d602b8035000e006c37f4035806a00a2022c0350be9006e022801a807f1534020403785c2069c09e81430d9a04ea00dc5d3007e01bc321801b00fe00dc020864100f6001c03185cb0d9a258a01bc1a9109a1f2442588170eda049c184803724c22c640408a1080ff00fc00d864100de06a442687c9108a1dec3218b0f1506281c1d383ab052e001c098812d00fe183a00dc641007e190c59585d3179e006c020803f00de06a442687c91096205c3b6812706120a74040c59d262a0eac93080ef052e419c3ce81cb0ace040200dc03f00de049c00d8919053900fe02b800709ee06a442287ab0ba61d8c03d821705e619045e7812d007d018e321864114fa512c5724035ac2a00ae015803480ab1d5c4398063030a1ba402a407787da009a006c00d022d01ce0068b7280cf00344784063801a22da030c00d1001015e006957680a700341064033801a1a8a009c6870d5e1acc1768b7a8013004c367817d0026015c2fa86cf00120674b0a921323820084a6d85c1142a085c89480070092009c15881f30b921b54088928d1096014c01989d9102e3ddc0308131284e23fa030c56900c6548c5d24009ac2a484c01085c1033a01240d0894f0742002492286730cee04440d6405780260b2c38d80492a560314040801300920674367912924a242a4253903f2b92085c25a800700c2015c0318b7b1d9e406a031d427111501860ce95c9042e42a440a804902622aec02b8a6b181632945aa812d0d6651e405187b1000a213427e808480af0b2c38d83ad2695008e9f1889d08be1fd4922901f13c100860068227045e17048f994010ae9004e00680bd00ae0be4010805700261c3411d803680430564a0b84e88027019402b80610042015c030801300ae0184a0b802280c301840318a2b282e28da031c06500ce21343e4806312ce4bcc5f9406380ca019c02d884480c30194039405783da015c03081eb0172018c039cc1314e606bc667406383d62f0c35781eb0172019c42287ab00ee212c40b8073008250340319261002d01de54b93f710f101ce00680b903d6019c42286cf00b62fcc38d9371125e030a030cde503da07ac02b8061008202e403388450f5601cc881870880e702e40f580671096205c93091030f7501860f5805701720184342879f042e440c03d406183da156409480c700c20dcc0d24067a1222a52031c00d1439018626e855900f612642cc405783da07ac37f4053808200ce02996150832003402b86c50dc217040749615006622dc09190c080af470402983fd2426170402b8633040a585439096150b8203a437186e123821c6c0c081850eae559c4b5926880af014c37085c101d24704b0a8061284a106438d8057030101868e0805307fa1b8c2e080e9242600248d0820510e50156193815280a75094006807300a61b8c37085c101d247043ff815b028e46842a9835d06be1424a4b40538b821b8402991c101d200cc0c04053a382418c03980550e36015c004805280af25ac8aa40558e1a470483185c10c6606c431840538dc217042a981230a122752023c2d306f21cba020c51b002a0034020804700c216d4032856106de4e3a023c0410b6a011c02985f5006a13e461d941717f9014e00680412b52010402985b5006a02bc02a8643000e2ec4a618a6280ab010401a94c1168d014e020836f1e820104280851a809f1c6c08640478a3606ec02040358b8200d2021c3f1004d0106020864300862812020c0410092298c021c0410086009c295804f008e010402a804f0082001c0248bb0809f011c0218027000e010427b81a9108a1dec0278a930a5602d40338196809f011c0218643004e0104a61852b166d011e0238043004e14c40204043809e010c023c0531641010e02b8077025a01042c9832d010e010c9f78a5f281e1b544419221042e211442582d505ae0c343bd876d02d6011c0e380630319010e0208043009230ea043c05700ee04b427b81a9108a212c3bd87ab0c86183c3b6812b042e0874186816f02d601e40cb81910152070406c874280ff1e240cb4077800e014c0588bb080cf010c0038b830082164c196940f051a2ba2031d59302ed015602494c31975014e0248040809f149c020c0070082005402a804f15262ec4060806100a62dc403192f30f86) (ReplayFast.packedGroup 6 0xe46154061807230a202ec0391881015e01c81f280ab00e451b405180722e1a027c039188d013601c8bd2809300e4570404180722c42011c03913fd006e01c859306de2db400d803100a6008ca8c8040808b29242ce402180120d14aaa850b004100f601e8a90807f4e0400440258e26002200bc529001100560068009002a33dc00b8043000e04c4a488c0b05a629ac00b8131004a52a201ec009007a1b6c00e949117e500f636d80390012259c01e803f19de0054014403f8012005452d403d801200542b1403b868a002201cd379001100dea488008801f01cc00740358aca15a4009c053002500ce02194a8805f03d43c2402d8ad200c2015c0090d7e15942b4851d00a6104401f4025849a04c200fc0671ef9003e099800e803b0054004401b80ee2272004c0250011004e01180408013004c00682eb003601fc90985c1042e00242f183e700fa4ed2008c2d30d6e0c3a006c02b005e147c290801f09b6564400685e925f6178c8e084ff003a1a7c34b86e10dd2034c06680dd0c0a0044501955520c1004689184c2801b14842919129005e147c00f8051002200b4006803d00da3882016d1292152014415881f3005a3a84003803480230044291801f0a22059c08f85952426006a008c4052b22147c2908523003e136c06780110a22058443f80390bca081c0194011819237ac0d091292152004200ec6e1000a00744a782db0ce226ba017c5210a46007c27e9591009244a497d91c1006e0ac40f9802f1ee23de48ed8065005900de0028850805f0ac40f98f711ee601e403a802d18d637ba016c2b103e63dd200fc523070a00acac6802b0a4244a40288007005a021c322801e805b00ac016851f03e600bcac88eaf11d2288a01ac01f0116020a016c02d005f00ac4b5801a805b1484015800722520522015c52300fd0096002802500fe00ac547402591760092010c5050081004e0038012803f01740968054801b148c03f88e9001a4e84010801a802307cc15884fd010900360068523000a00ec3228044801b148c00f800d00c201fc8948c63129e001c04086ed206223a4a1280570c8a013401a804f0e364944165802d094e00bc338952b070a378c07f8a7f006e0044043808f1071015e03f94252252318c4a78007010240c4474805700ba015438d9251059600b4253802f0ce254ac1c28de301fe018c53f801100a220e4096808f82e209a2030c523080201fa006c455000e0e8c291807f2252023c02a805d00c200340968050811f148c03f808f003627cc3228036811f0de418483a30dda148c040801f2062115403f894f03420e84a1282530122129c33b84d101fe0ac4138401f8a5a007a044c42d0979009e222802680f7110c0134079885e009a03ac433004d01ce21e802680df01e401340678882009a032c43b004d017e21f80268083153c02040538ab60102018c4e3008100be4a78a5880130054004402d800a5722014c0b3199d000e0348002803b001488d4013806a191402e400d80ba01542a08056800b1b14029866b0e1a007434f8683000a099c13190950bca004a002c70d011a014c335802923ae1a0c01780050ca60792002c70d00a61a0c16682bb005e0014006801d0d4200b417482e7011a19ac0148031212a09bc02f808503ba0384032807e80bf001c3ca819d214900c600e870d00a61a0c34f8e170cd632a2017c70d00a61a0ca68866b07162fd4a4482cf2292067a00ec06700a619ac01782a7000a1c348eb868300be0074018807f072a1b74019807304ce0f8c27a840e80bf0b34449805f0736061a033c0530cd600bc1538e4129a2003404680290e1a1a0c15d82cd00ca017c044819f06d100be029870d0d0600bca6882cd0b1a017e386870300be1c1a006c08d00a619ac014870d0d8e58841cb94330e92029449b800d11264642029c68d084e014c719823f020a2232029c053003501960038015033a01ec032807500ce4f7c0374053802a32a2016c05305250016386865f0cfa001404a9367011e024c449825b0679001632f808f012a4ce429780150bd60234003809b003a00b404b809d11d258dc0a7951510e23adc76b8edb1d7e001414381ff04f102560e183110035023e0e180d3011a0314268865f28a50236293801e811712e4013408987361b14070400980120652041c0090105021e00481f0810b002407b405180120142040c009145d01fe0048a6080fb00244fb407b8012247a03ac009127501be00488c880cf00244cf406580122522031c00917d501860048b3280bb00245d14057801230ba02ac0091585013e0048a88809b002458b404580122da201dc009197100de0048b02806b0024578401f80120124530401b8012516a009cd03001300dc03d80090a3e004a004c037006a006c004801f09d2002401a80370076004a004c217006a004c004809f035221143d58045009e178c8e080c70d3e013402086e916ce19bc1768b530d164902027c009035221143d582170026178402782ed05a24c1a027c0130bc20024ac882272b1a19bcb0a87a300cd011600481a9108a1eac0098217000e04a4179866f247a1f2c8e04009806a004c0e28008806f00dc027804508ce002201bc04f006e01040098045001206a44258817290e170428f80d724c2056201bc013008a00dc004404f808a1b3c8948ca8808b)) (q (ReplayFast.packedGroup 5 0x46808c15001e29d2006c00d1679004e0068cc88023004400a8013001218ec03640158c820042009c0010c82018a008c001009e002403a863d00c10006000801900220034039800500260912008c001002e0064005800f003a2f3a007c13305a600ca000c017001e0064002801d006e29cc02a80390002217a007c00d003200740078073002600a2007c00b00320b4c00281330022023400a94a900b6204c00740118016016c006801d00160064009808d00ba000409986b905a6204c42c86f10ad200c401a814d00ae52a4008859c8033003401b801d005a01340058bf31456009402d87c310260eac15d8683096a16740468c0480270004a6a400b803a001423a8019011a04c400e80170046014c010800b00560024a15400b811a007c00981290032002c0988037002e165c40988110fee407c9e2801a8047007c005808d0262005c01b801d0ad2498440988110fee407c44e93c500862dd200fc00d0c11004e005808d0262009400995d109e5004e00b801d00250066006827b011a04c400b803d00ae053400c8eaf003e017c0328044803f13cca4687f7003d0066006803d04f6007454b812f0c8629e2009c00d005d003e007859c80230194757400380ee16ea000c001005a00dc00e84e88003001c001800100170074028864100cd000e00080070c8e009433d84b506f2023403881308003000c00585f70bde0004325864d06f200fc9278e67074e07243e187c50f561f84a3c9083043a005c2ee807b004e03b40b4816280170044001c00300020b4c00b800d00e6010c17580232951000e3218001803a000c000864500c1000e00e837900020b4c325864d0d6a010403585f3046e17bc2fb800b249e00ec83a87e1104a51e4841821900924d941d287c30ef6004c0e4811319221e6409080030eea1d8426b84d902ee1d7409c80a10325004e1bc83a50f8e4d940e4856528f2086408984d3210633bc66f8169009600d400984d902ae047400c8645051e03c43f787d307f20224013404b801a2b1a024c001007641d45de403b86f200ea005c379001501061bc82d320ca002e3da87b70f561f14a4f400180020074020400185a6193435a8379009201a4000800b016e0c4c3d987b704421f143c395ed074901261bc82d30c96193435a803f20ca493c2f982370bde17dc73381c9074e1f0c3e287ab107a1f841779479021e012c1108783002e1d7c08481350f3201bc1e98026807f1edc01dc7c5074d00461bc80108043008401f4023809204cc011402d807e00ec27d402b805a00aa004c14b001100e601c89c680eb00e462440738072259a036c0391859019e01c8b7e80c7) (q (ReplayFast.packedGroup 1 0x600180010026190c0064003800a00dc00580110002003c0018a6d00b23032001c02d001e002c008804700160b4c000821b165e000c505400f8016) (ReplayFast.packedGroup 0 0x17000e007400080091951)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32039 : (runProg 6 (evenMask 217) (s32039,get4 s32039 0) p32039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h86 h93 h102 h107 h108 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7810 u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4773 u76 76) u86 86) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5486,Z1752,Z1752⟩,⟨Z2657,Z6795,Z2657,Z2657⟩⟩,⟨⟨(R Z165 u20 20),(R Z3999 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1072 u86 86),(R Z4929 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u54 Z1934 54),Z5698,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6980 u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4263,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1337,(R Z5218 u86 86),Z1337,Z1337⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5856,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3257,Z7227,Z3257,Z3257⟩⟩,⟨⟨(R u93 Z637 93),(R Z4540 u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1578,Z5342,Z1578,Z1578⟩,⟨(R u107 Z2434 107),Z6466,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,(R Z7461 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z4797 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,Z5592,Z1794,Z1794⟩,⟨Z2719,Z6863,Z2719,Z2719⟩⟩,⟨⟨Z261,(R Z4042 u76 76),Z261,Z261⟩,⟨(R u7 Z1146 7),Z4954,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5733 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R (R Z7072 u16 16) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5254 u86 86),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6046,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨Z685,Z4586,Z685,Z685⟩,⟨Z1604,(R Z5369 u102 102),Z1604,Z1604⟩,⟨(R u108 Z2485 108),Z6570,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3546,(R Z7550 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z4839 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z5632,Z1837,Z1837⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6893,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4102,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5008 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2053 u56 56),Z5768,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7118 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,(R Z4427 u102 102),Z483,Z483⟩,⟨(R u84 Z1425 84),(R Z5275 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2323,(R Z6226 u116 116),Z2323,Z2323⟩,⟨Z3359,(R Z7300 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,Z5407,Z1653,Z1653⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,(R Z7641 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R Z4867 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u120 Z2857 120),Z6920,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4221 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5195 u86 86),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7189 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4498,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5305 u86 86),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2393 126),Z6358,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,(R Z7416 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z787,Z4718,Z787,Z787⟩,⟨(R u65 Z1703 65),(R Z5456 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6759,Z2596,Z2596⟩,⟨Z3654,(R Z7748 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7824,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4778 u76 76) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u102 102),Z5492,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2661 u116 116),Z6818,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4007 u76 76) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,(R Z4935 u86 86),Z1088,Z1088⟩,⟨(R Z1946 u46 46),(R Z5709 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4272 u102 102),Z387,Z387⟩,⟨Z1341,(R (R Z5236 u86 86) u102 102),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5868,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3261 u125 125),Z7233,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z652,(R Z4550 u102 102),Z652,Z652⟩,⟨(R u93 Z1582 93),Z5347,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2440 107),Z6502,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,(R Z7469 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z4805 u76 76),Z899,Z899⟩,⟨(R u107 Z1808 107),(R Z5602 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2757,Z6869,Z2757,Z2757⟩⟩,⟨⟨Z270,Z4058,Z270,Z270⟩,⟨(R u71 Z1161 71),Z4959,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z5739 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7076 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨Z1385,(R (R Z5260 u86 86) u102 102),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6074,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4627,Z691,Z691⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5376,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2490,Z6602,Z2490,Z2490⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z4844 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1844 u44 44),Z5639,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2836,Z6898,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),Z5017,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2064 120),Z5774,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7138,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4464,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1433,(R Z5287 u86 86),Z1433,Z1433⟩,⟨Z2334,Z6270,Z2334,Z2334⟩,⟨Z3376,(R Z7355 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z4674,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,Z5417,Z1657,Z1657⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7671 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3935,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4883 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1909,Z5680,Z1909,Z1909⟩,⟨Z2863,(R Z6939 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R Z4232 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5200 u86 86),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2126 121),Z5831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7197 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z548,Z4510,Z548,Z548⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5312 u86 86),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2404,Z6382,Z2404,Z2404⟩,⟨Z3430,(R Z7427 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z799,(R (R Z4734 u76 76) u86 86),Z799,Z799⟩,⟨Z1713,(R Z5460 u102 102),Z1713,Z1713⟩,⟨(R (R Z2612 u116 116) u118 118),Z6772,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3666,(R Z7754 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,Z7834,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4783 u76 76) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u102 102),Z5497,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4019 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z4942,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5713 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z7017,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4282,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5241 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3294 126),Z7242,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4562,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1589,Z5356,Z1589,Z1589⟩,⟨Z2451,(R Z6534 u28 28),Z2451,Z2451⟩,⟨Z3505,(R (R Z7481 u16 16) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,(R Z4826 u76 76),Z910,Z910⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨(R (R Z2766 u118 118) u125 125),Z6885,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4074,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u71 Z1169 71),Z4986,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5745 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7083,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z455,Z4343,Z455,Z455⟩,⟨Z1389,(R (R Z5264 u86 86) u102 102),Z1389,Z1389⟩,⟨(R u108 Z2285 108),Z6126,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩,⟨⟨Z696,Z4643,Z696,Z696⟩,⟨Z1639,Z5391,Z1639,Z1639⟩,⟨(R u108 Z2497 108),Z6630,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3570,(R Z7594 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R Z4853 u76 76) u102 102),Z961,Z961⟩,⟨Z1851,Z5652,Z1851,Z1851⟩,⟨(R Z2849 u56 56),Z6905,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4202 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨(R Z2078 u102 102),Z5782,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7155,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z491,Z4475,Z491,Z491⟩,⟨(R u93 Z1475 93),(R Z5292 u86 86),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2345 u125 125),(R (R Z6310 u16 16) u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,Z7377,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z4687,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z6739,Z2556,Z2556⟩,⟨Z3635,Z7713,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4892 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1920 u102 102),Z5686,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2877,Z6959,Z2877,Z2877⟩⟩,⟨⟨(R Z360 u16 16),(R Z4237 u86 86),(R Z360 u16 16),(R Z360 u16 16)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5206 u86 86),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5838,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7203,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4522 u102 102),Z599,Z599⟩,⟨(R u126 Z1539 126),Z5319,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2423 u43 43),(R Z6410 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R (R Z7445 u16 16) u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z806 u76 76),(R Z4744 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1726,Z5466,Z1726,Z1726⟩,⟨Z2623,(R Z6784 u16 16),Z2623,Z2623⟩,⟨Z3691,Z7776,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z4791 u76 76),Z881,Z881⟩,⟨(R Z1789 u43 43),(R Z5587 u102 102),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2680,Z6851,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z4948,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5728 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7036 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4294,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z5246 u86 86),Z1370,Z1370⟩,⟨(R u107 Z2234 107),(R Z6022 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z679,Z4575,Z679,Z679⟩,⟨(R u93 Z1594 93),(R Z5365 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6550 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3521,(R Z7524 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R Z4833 u76 76),Z935,Z935⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R Z2771 u125 125),Z6889,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4083,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5004 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R Z5752 u102 102),Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,Z4363,Z462,Z462⟩,⟨Z1393,(R Z5270 u86 86),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6190,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7286,Z3352,Z3352⟩⟩,⟨⟨Z702,Z4648,Z702,Z702⟩,⟨Z1646,Z5402,Z1646,Z1646⟩,⟨Z2504,Z6650,Z2504,Z2504⟩,⟨Z3579,(R Z7603 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R Z4860 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1859 108),(R Z5658 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2853 120),Z6911,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4210 u86 86) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),Z5043,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z5818,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u108 Z3107 108),(R Z7165 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z499,Z4490,Z499,Z499⟩,⟨(R u93 Z1484 93),(R Z5299 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2380 126),(R (R Z6342 u16 16) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R (R Z7409 u16 16) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4702,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2573 54),Z6743,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3645,(R Z7741 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,(R Z3988 u76 76),Z159,Z159⟩,⟨Z1046,(R Z4921 u86 86),Z1046,Z1046⟩,⟨Z1925,Z5692,Z1925,Z1925⟩,⟨(R u120 Z2924 120),(R Z6969 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4248 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,(R Z5212 u86 86),Z1322,Z1322⟩,⟨(R u108 Z2173 108),Z5845,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3244,Z7210,Z3244,Z3244⟩⟩,⟨⟨(R u93 Z628 93),(R Z4531 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1560,Z5325,Z1560,Z1560⟩,⟨Z2429,Z6430,Z2429,Z2429⟩,⟨Z3447,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z810 u76 76),(R Z4750 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1737,Z5472,Z1737,Z1737⟩,⟨Z2651,(R Z6790 u16 16),Z2651,Z2651⟩,⟨Z3710,(R Z7796 u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7818,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4774 u76 76) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨Z2658,(R Z6808 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z166 u20 20),(R Z4002 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,(R Z4930 u86 86),Z1077,Z1077⟩,⟨(R u54 Z1936 54),Z5700,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6990 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4266,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1338,(R Z5220 u86 86),Z1338,Z1338⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5858,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3258 u125 125),Z7230,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4546 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1579 u29 29),Z5344,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2437,(R Z6486 u116 116),Z2437,Z2437⟩,⟨Z3488,(R Z7463 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R Z4798 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1797,Z5597,Z1797,Z1797⟩,⟨(R u54 Z2722 54),Z6864,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z267,(R Z4043 u76 76),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z4955 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5734 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7073 u16 16),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R Z5256 u86 86),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6050,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3319,Z7271,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4587,Z687,Z687⟩,⟨Z1606,(R Z5371 u102 102),Z1606,Z1606⟩,⟨(R u108 Z2487 108),Z6574,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z4841 u76 76),Z943,Z943⟩,⟨(R Z1839 u44 44),Z5633,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6894,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4107,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5010 u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),Z5770,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),(R Z7130 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,Z4430,Z484,Z484⟩,⟨Z1427,(R Z5276 u86 86),Z1427,Z1427⟩,⟨Z2325,Z6230,Z2325,Z2325⟩,⟨Z3372,(R Z7302 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,Z5411,Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z6716 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7645 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z4877 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z5667,Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z6922 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,(R Z4223 u86 86),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5196 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5827,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7191 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4506,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5306 u86 86),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2396 u102 102),(R Z6362 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3425,(R Z7418 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z788,Z4719,Z788,Z788⟩,⟨(R u65 Z1704 65),(R Z5457 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6762 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3658,(R Z7749 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R Z7825 u116 116),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R Z4779 u76 76) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),Z5493,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2662 u116 116),Z6824,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4010 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u54 Z1089 54),Z4937,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1977,(R Z5710 u102 102),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5237 u86 86),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5958,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7236 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z657,(R Z4551 u102 102),Z657,Z657⟩,⟨(R u93 Z1583 93),Z5351,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2443,Z6506,Z2443,Z2443⟩,⟨Z3500,(R (R Z7472 u16 16) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R Z4807 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,(R Z5603 u102 102),Z1814,Z1814⟩,⟨Z2758,Z6875,Z2758,Z2758⟩⟩,⟨⟨Z272,Z4059,Z272,Z272⟩,⟨(R u71 Z1163 71),Z4962,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5741 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7077 u16 16),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,Z4331,Z446,Z446⟩,⟨Z1386,(R (R Z5261 u86 86) u102 102),Z1386,Z1386⟩,⟨(R u108 Z2279 108),(R Z6094 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3326,(R Z7276 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z692,Z4630,Z692,Z692⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5378,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2491 108),Z6610,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z4845 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1845,Z5641,Z1845,Z1845⟩,⟨Z2842,(R Z6899 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5019,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u120 Z2073 120),Z5775,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3059 121),(R Z7143 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4470 u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1435 84),(R Z5288 u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z6294 u16 16),Z2336,Z2336⟩,⟨Z3378,(R Z7356 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4677,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,Z5431,Z1658,Z1658⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7676 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4888 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1911,Z5681,Z1911,Z1911⟩,⟨Z2864,(R Z6941 u16 16),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R Z4234 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5201 u86 86),Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z5833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7199 u16 16),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4511,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5315,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2405,(R Z6394 u116 116),Z2405,Z2405⟩,⟨Z3433,(R (R Z7434 u16 16) u28 28),Z3433,Z3433⟩⟩,⟨⟨Z800,(R Z4736 u76 76),Z800,Z800⟩,⟨Z1714,(R Z5462 u102 102),Z1714,Z1714⟩,⟨Z2613,Z6774,Z2613,Z2613⟩,⟨Z3675,(R (R Z7757 u28 28) u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7835 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4784 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨Z2668,(R Z6843 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z4944,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5715 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z7020 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4283,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5242 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2226 107),Z5998,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7243,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4567,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1590 93),Z5357,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u86 86),(R (R Z4827 u76 76) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6886 u16 16),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4075,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u71 Z1171 71),Z4992,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5746 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7084,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,Z4347,Z456,Z456⟩,⟨Z1390,(R (R Z5266 u86 86) u102 102),Z1390,Z1390⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6130 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3339,(R Z7281 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z699,Z4644,Z699,Z699⟩,⟨Z1640,Z5396,Z1640,Z1640⟩,⟨(R u108 Z2498 108),Z6634,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3572,(R (R Z7595 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z4854 u76 76) u102 102),Z969,Z969⟩,⟨(R u108 Z1853 108),(R Z5655 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2850 u56 56),Z6906,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4203 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z5036,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5784,Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7156 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4482,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u93 Z1476 93),(R Z5294 u86 86),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2346 u125 125),(R Z6318 u16 16),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7398 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4688,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),Z5437,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3641,(R Z7716 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3982 u76 76) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4893 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1921 u102 102),Z5687,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2912 120),(R Z6961 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4240 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5207 u86 86),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5839,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7204,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4523 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1542 126),Z5320,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,Z6418,Z2425,Z2425⟩,⟨Z3443,(R (R Z7446 u16 16) u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z807 u76 76),(R Z4745 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1729,Z5467,Z1729,Z1729⟩,⟨Z2626,(R Z6785 u16 16),Z2626,Z2626⟩,⟨Z3696,Z7777,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z4792 u76 76),Z882,Z882⟩,⟨(R Z1790 u43 43),Z5588,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6856,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z4950,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5730 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7038 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4306,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5247 u86 86) u102 102),Z1372,Z1372⟩,⟨(R u107 Z2235 107),Z6026,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7256 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z680,Z4582,Z680,Z680⟩,⟨(R u93 Z1595 93),(R Z5366 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6558 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3524,(R (R Z7529 u28 28) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R Z938 u20 20),(R Z4834 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,Z5626,Z1830,Z1830⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6890,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4084,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5005 u102 102),Z1182,Z1182⟩,⟨Z2048,Z5762,Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z7104,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z472,Z4364,Z472,Z472⟩,⟨Z1421,(R Z5271 u86 86),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7292 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z703,Z4650,Z703,Z703⟩,⟨Z1649,Z5403,Z1649,Z1649⟩,⟨Z2507,(R Z6682 u116 116),Z2507,Z2507⟩,⟨Z3609,Z7604,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z4862 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1862 108),(R Z5659 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2854 120),Z6912,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4211 u86 86) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5046,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5819,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3116 108),(R Z7172 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z514,Z4491,Z514,Z514⟩,⟨(R u93 Z1485 93),(R Z5301 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2384 126),(R Z6346 u16 16),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3397,(R Z7412 u16 16),Z3397,Z3397⟩⟩,⟨⟨(R u71 Z748 71),Z4706,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z6746 u116 116),Z2576,Z2576⟩,⟨Z3647,(R Z7742 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3990 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1049 u29 29),(R Z4922 u86 86),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u54 Z1927 54),Z5693,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6970,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4251 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1326,(R Z5214 u86 86),Z1326,Z1326⟩,⟨(R u108 Z2175 108),Z5846,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3246,Z7214,Z3246,Z3246⟩⟩,⟨⟨(R u93 Z631 93),(R Z4532 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1562,Z5326,Z1562,Z1562⟩,⟨Z2430,(R Z6442 u116 116),Z2430,Z2430⟩,⟨Z3452,(R (R Z7452 u16 16) u28 28),Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R Z4768 u76 76) u86 86),Z811,Z811⟩,⟨Z1738,Z5481,Z1738,Z1738⟩,⟨Z2652,(R (R Z6791 u16 16) u116 116),Z2652,Z2652⟩,⟨Z3712,Z7797,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7820,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4776 u76 76) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5488,Z1758,Z1758⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u84 Z179 84),(R Z4004 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1079,(R Z4931 u86 86),Z1079,Z1079⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6993 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4267,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1339,(R Z5221 u86 86),Z1339,Z1339⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5859,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3259 u125 125),Z7231,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4547 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1580 93),Z5345,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2438 107),(R Z6494 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3489,(R (R Z7466 u16 16) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z4801 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 Z1799 107),(R Z5598 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,Z6866,Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4046 u76 76),Z268,Z268⟩,⟨(R u7 Z1149 7),Z4956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5737 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7074 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5257 u86 86),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6054,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3322,Z7272,Z3322,Z3322⟩⟩,⟨⟨Z689,Z4623,Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5372 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6590,Z2488,Z2488⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),(R Z4842 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1842 u44 44),Z5636,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6895,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5013,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2056 u56 56),Z5772,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z485,Z4442,Z485,Z485⟩,⟨(R u84 Z1429 84),(R Z5285 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2330,Z6246,Z2330,Z2330⟩,⟨Z3373,(R (R Z7305 u16 16) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4668,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z5413,Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z6717,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7667,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,⟨(R u84 Z1010 84),(R Z4879 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,Z5670,Z1894,Z1894⟩,⟨(R u120 Z2859 120),(R Z6933 u16 16),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4226 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z5197 u86 86) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5828,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),(R (R Z7192 u16 16) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4508,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5308 u86 86),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3427,(R (R Z7421 u16 16) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z794,Z4730,Z794,Z794⟩,⟨Z1706,(R Z5458 u102 102),Z1706,Z1706⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6764 u16 16),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3663,(R (R Z7752 u28 28) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7826,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4780 u76 76) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨(R Z2663 u116 116),Z6832,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,(R Z4012 u76 76),Z194,Z194⟩,⟨(R u54 Z1092 54),Z4939,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1981 7),(R Z5711 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6999 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5239 u86 86),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5970 u16 16),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7237,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4558,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1586,(R Z5352 u102 102),Z1586,Z1586⟩,⟨(R u107 Z2444 107),Z6522,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3501,(R Z7473 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R Z4809 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R Z5604 u102 102),Z1818,Z1818⟩,⟨Z2761,(R Z6876 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R Z294 u86 86),Z4060,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1165 71),Z4983,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5742 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z7079 u16 16),Z3018,Z3018⟩⟩,⟨⟨Z452,Z4339,Z452,Z452⟩,⟨Z1387,(R (R Z5262 u86 86) u102 102),Z1387,Z1387⟩,⟨(R u108 Z2280 108),Z6114,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3327,Z7277,Z3327,Z3327⟩⟩,⟨⟨Z693,Z4634,Z693,Z693⟩,⟨Z1637,Z5380,Z1637,Z1637⟩,⟨(R u108 Z2493 108),Z6618,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R Z4847 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1846 108),Z5642,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2843,Z6900,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5020,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 Z2075 120),Z5777,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7145,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4472 u102 102),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1438 84),(R Z5290 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u125 125),(R Z6298 u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,(R Z7357 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),Z4679,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5432 u102 102),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6733 u16 16),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4889 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1914,Z5683,Z1914,Z1914⟩,⟨Z2865,(R (R Z6944 u16 16) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z341 7),(R Z4235 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5202 u86 86),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2136,Z5834,Z2136,Z2136⟩,⟨Z3211,(R (R Z7200 u16 16) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4514 u102 102),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5316 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2409,Z6398,Z2409,Z2409⟩,⟨Z3437,(R Z7437 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z804,(R Z4739 u76 76),Z804,Z804⟩,⟨Z1723,(R Z5463 u102 102),Z1723,Z1723⟩,⟨Z2619,(R Z6780 u16 16),Z2619,Z2619⟩,⟨Z3689,(R (R Z7761 u28 28) u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z4787 u76 76),Z859,Z859⟩,⟨(R Z1787 u43 43),Z5502,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2669,(R (R Z6846 u28 28) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4023 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z4945,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5725 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z7021,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4286,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R Z5243 u86 86),Z1368,Z1368⟩,⟨(R u107 Z2228 107),Z6002,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3302 126),Z7247,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4570,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1591 93),Z5362,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6542 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R Z7510 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z4831 u76 76),Z917,Z917⟩,⟨Z1824,Z5612,Z1824,Z1824⟩,⟨(R (R Z2769 u118 118) u125 125),Z6887,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4079 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u71 Z1172 71),Z4997,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z5748 u102 102),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7085 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z457,Z4350,Z457,Z457⟩,⟨Z1391,(R (R Z5267 u86 86) u102 102),Z1391,Z1391⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3341,Z7282,Z3341,Z3341⟩⟩,⟨⟨Z700,Z4646,Z700,Z700⟩,⟨Z1642,Z5397,Z1642,Z1642⟩,⟨(R u108 Z2499 108),Z6642,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z4855 u76 76) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1855 108),(R Z5656 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2851,Z6909,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z327 71),(R Z4206 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z5040,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z5788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7158,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4483,Z493,Z493⟩,⟨(R u93 Z1478 93),(R Z5297 u86 86),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2347 u125 125),(R Z6322 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7404 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4690,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5439,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2566 54),Z6741,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3642,(R Z7734 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3983 u76 76) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,(R Z4897 u76 76),Z1030,Z1030⟩,⟨(R Z1922 u102 102),Z5688,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2913 120),Z6964,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4246 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1315,(R Z5210 u86 86),Z1315,Z1315⟩,⟨(R u108 Z2164 108),Z5841,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7208,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4524 u102 102),Z621,Z621⟩,⟨(R u126 Z1545 126),Z5321,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2426 u43 43),Z6422,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3445,(R (R Z7448 u16 16) u28 28),Z3445,Z3445⟩⟩,⟨⟨Z808,(R Z4747 u76 76),Z808,Z808⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨Z2629,(R Z6786 u16 16),Z2629,Z2629⟩,⟨Z3707,(R Z7780 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z4793 u76 76),Z884,Z884⟩,⟨(R Z1791 u43 43),Z5590,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6858,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z4951,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5731 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7048,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4307,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5252 u86 86),Z1373,Z1373⟩,⟨(R u107 Z2241 107),Z6030,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3306 126),Z7260,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z681,Z4583,Z681,Z681⟩,⟨Z1597,(R Z5367 u102 102),Z1597,Z1597⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3525,Z7546,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z4837 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z5628,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4095,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R Z5006 u102 102),Z1184,Z1184⟩,⟨(R Z2051 u56 56),Z5764,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z3046 121),Z7107,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4422,Z473,Z473⟩,⟨(R u84 Z1422 84),(R Z5272 u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6210,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,(R Z7294 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z704,Z4654,Z704,Z704⟩,⟨Z1651,Z5404,Z1651,Z1651⟩,⟨(R u57 Z2518 57),(R Z6702 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7613,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z4864 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1867 u116 116),(R Z5661 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2855 120),(R Z6915 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4212 u86 86) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z5050,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z5823,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u116 116),Z7183,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4492,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1487 93),(R Z5302 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2386 126),Z6350,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,(R (R Z7413 u16 16) u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4714,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5453,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2579 54),(R Z6749 u16 16),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,(R Z3991 u76 76),Z163,Z163⟩,⟨(R u93 Z1064 93),(R (R Z4926 u86 86) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1928,Z5696,Z1928,Z1928⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6972 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4252 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1328,(R Z5215 u86 86),Z1328,Z1328⟩,⟨(R u108 Z2177 108),Z5853,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3254,(R Z7217 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z632,(R Z4535 u102 102),Z632,Z632⟩,⟨Z1563,Z5340,Z1563,Z1563⟩,⟨Z2431,Z6446,Z2431,Z2431⟩,⟨Z3454,(R Z7454 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4769 u76 76) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5482,Z1741,Z1741⟩,⟨Z2655,(R Z6792 u16 16),Z2655,Z2655⟩,⟨Z3713,Z7798,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z7821 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4777 u76 76) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u102 102),Z5490,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2660 u116 116),Z6813,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4006 u76 76) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1082,(R Z4933 u86 86),Z1082,Z1082⟩,⟨(R u54 Z1940 54),Z5703,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2941 57),(R Z6994 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4271 u102 102),Z386,Z386⟩,⟨Z1340,(R Z5235 u86 86),Z1340,Z1340⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5862,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3260 u125 125),Z7232,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z647,(R Z4548 u102 102),Z647,Z647⟩,⟨(R u93 Z1581 93),Z5346,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2439 107),Z6498,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3491,(R Z7468 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z4803 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1805 107),(R Z5600 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2745 u61 61),(R Z6867 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z269,(R Z4055 u86 86),Z269,Z269⟩,⟨(R u71 Z1158 71),Z4958,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5738 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7075 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,(R Z4327 u102 102),Z436,Z436⟩,⟨Z1384,(R (R Z5258 u86 86) u102 102),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6058,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨Z690,Z4626,Z690,Z690⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5374,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6594 u116 116),Z2489,Z2489⟩,⟨Z3551,(R Z7588 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z4843 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1843 u44 44),Z5638,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5015,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2062 120),Z5773,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),(R (R Z7135 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z486,Z4462,Z486,Z486⟩,⟨(R u84 Z1431 84),(R Z5286 u86 86),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,Z6250,Z2332,Z2332⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z4673,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z5414,Z1656,Z1656⟩,⟨(R u121 Z2544 121),Z6719,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3618,Z7668,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4881 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z5671,Z1897,Z1897⟩,⟨(R u120 Z2860 120),(R Z6938 u16 16),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4231 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5198 u86 86),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5830,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R Z7195 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4509,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5309 u86 86),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2403,Z6374,Z2403,Z2403⟩,⟨Z3428,(R (R Z7424 u16 16) u28 28),Z3428,Z3428⟩⟩,⟨⟨Z798,Z4731,Z798,Z798⟩,⟨Z1712,(R Z5459 u102 102),Z1712,Z1712⟩,⟨(R Z2611 u118 118),(R Z6769 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3665,(R Z7753 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7830 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4782 u76 76) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u102 102),Z5495,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2664 u116 116),(R Z6840 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1095 54),Z4940,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1984 7),(R Z5712 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z7016,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4276,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R Z5240 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5978,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3293 126),Z7241,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4559,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1588,Z5353,Z1588,Z1588⟩,⟨(R u107 Z2446 107),(R Z6526 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3503,(R Z7474 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z4812 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,(R Z5606 u102 102),Z1819,Z1819⟩,⟨Z2764,Z6884,Z2764,Z2764⟩⟩,⟨⟨(R Z295 u102 102),Z4062,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),Z4985,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5743 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R (R Z7080 u16 16) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z453,Z4342,Z453,Z453⟩,⟨Z1388,(R (R Z5263 u86 86) u102 102),Z1388,Z1388⟩,⟨(R u108 Z2282 108),Z6118,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩,⟨⟨Z695,Z4642,Z695,Z695⟩,⟨Z1638,Z5381,Z1638,Z1638⟩,⟨Z2495,(R Z6622 u116 116),Z2495,Z2495⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z4848 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1849 108),Z5646,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2848 u56 56),Z6903,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4195 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),Z5030,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2076 120),Z5778,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3071,Z7153,Z3071,Z3071⟩⟩,⟨⟨(R Z490 u76 76),Z4474,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1443 u76 76),(R Z5291 u86 86),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2344 u125 125),(R Z6306 u16 16),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R (R Z7360 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),Z4686,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5433,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z7712,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3975 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4890 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1919 u102 102),Z5685,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2868,(R Z6957 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z344 7),(R Z4236 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5204 u86 86),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5837,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,(R Z7201 u16 16),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4515 u102 102),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5317,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2411,Z6406,Z2411,Z2411⟩,⟨Z3439,(R (R Z7444 u16 16) u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z805 u76 76),(R Z4743 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1724,Z5465,Z1724,Z1724⟩,⟨Z2620,(R (R Z6783 u16 16) u28 28),Z2620,Z2620⟩,⟨Z3690,(R (R Z7766 u28 28) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z4788 u76 76) u102 102),Z864,Z864⟩,⟨Z1788,Z5505,Z1788,Z1788⟩,⟨Z2674,Z6849,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z4946,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5726 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7025 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5245 u86 86),Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z6010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3303 126),(R Z7252 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4574,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1592 93),(R Z5363 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6546 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7520 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,(R Z4832 u76 76),Z932,Z932⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R (R Z2770 u118 118) u125 125),Z6888,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),Z4082,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1174 71),Z4998,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R Z5749 u102 102),Z2035,Z2035⟩,⟨(R u57 Z3031 57),(R Z7093 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨Z1392,(R Z5269 u86 86),Z1392,Z1392⟩,⟨Z2310,(R Z6162 u116 116),Z2310,Z2310⟩,⟨Z3351,(R Z7285 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z701,Z4647,Z701,Z701⟩,⟨Z1644,Z5399,Z1644,Z1644⟩,⟨Z2500,(R Z6646 u116 116),Z2500,Z2500⟩,⟨Z3575,Z7598,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R (R Z4857 u76 76) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1857,(R Z5657 u102 102),Z1857,Z1857⟩,⟨(R u120 Z2852 120),Z6910,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4209 u86 86) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z5042,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2091 57),Z5817,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7161 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4486,Z496,Z496⟩,⟨(R u93 Z1481 93),(R Z5298 u86 86),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2377 126),(R Z6338 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7406 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4691,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5443 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2572 54),Z6742,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3644,(R (R Z7739 u28 28) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u76 76),Z141,Z141⟩,⟨(R Z1044 u29 29),(R Z4899 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1923,Z5689,Z1923,Z1923⟩,⟨(R u120 Z2914 120),Z6965,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4247 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,(R (R Z5211 u86 86) u102 102),Z1317,Z1317⟩,⟨(R u108 Z2166 108),Z5842,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7209,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4530 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨(R u107 Z2428 107),Z6426,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R (R Z7450 u16 16) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z809 u76 76),(R Z4749 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨Z2632,(R Z6788 u16 16),Z2632,Z2632⟩,⟨Z3708,Z7781,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z4795 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1793 107),Z5591,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6861 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z247,(R Z4035 u76 76),Z247,Z247⟩,⟨(R u7 Z1145 7),Z4953,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5732 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7069 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4308,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R Z5253 u86 86),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6038,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨Z683,Z4584,Z683,Z683⟩,⟨Z1598,(R Z5368 u102 102),Z1598,Z1598⟩,⟨Z2482,(R Z6566 u28 28),Z2482,Z2482⟩,⟨Z3545,Z7547,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R (R Z4838 u76 76) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6892,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4099,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,(R Z5007 u102 102),Z1196,Z1196⟩,⟨Z2052,Z5766,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7116 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z476,(R Z4426 u102 102),Z476,Z476⟩,⟨Z1424,(R Z5273 u86 86),Z1424,Z1424⟩,⟨(R (R Z2320 u46 46) u61 61),Z6214,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z7299 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4658,Z705,Z705⟩,⟨Z1652,Z5406,Z1652,Z1652⟩,⟨(R u121 Z2535 121),(R Z6710 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7616 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z4866 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z5662 u102 102),Z1871,Z1871⟩,⟨(R u120 Z2856 120),Z6916,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4215 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5824,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R Z7188 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4494,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1490 93),(R Z5303 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2390 126),Z6354,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R Z7415 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4716,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5454 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u58 58),Z6757,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,(R (R Z7746 u28 28) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3998 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1067 93),(R Z4927 u86 86),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6975,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4254,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1336,(R Z5216 u86 86),Z1336,Z1336⟩,⟨Z2187,Z5855,Z2187,Z2187⟩,⟨Z3255,Z7222,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z635 93),(R Z4539 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1574 u29 29),(R Z5341 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2433 107),Z6450,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3456,(R (R Z7459 u16 16) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4771 u76 76) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5483,Z1746,Z1746⟩,⟨Z2656,Z6794,Z2656,Z2656⟩,⟨Z3715,(R Z7801 u116 116),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32039 ok32039)
