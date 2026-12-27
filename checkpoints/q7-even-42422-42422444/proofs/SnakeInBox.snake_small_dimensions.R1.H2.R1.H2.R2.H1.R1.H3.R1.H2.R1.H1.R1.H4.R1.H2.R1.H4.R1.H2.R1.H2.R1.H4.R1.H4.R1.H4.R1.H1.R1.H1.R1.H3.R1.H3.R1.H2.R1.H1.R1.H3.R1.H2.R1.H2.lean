import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906381149601846) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1008900880974168108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1026930672914874440) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 828759099599880230) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 131948912148491) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8265105214304626065460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1117015860944044122) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 999913472794493008) (lf 3227943) (lf 3227943))) (node (node (lf 12147990677) (lf 8855247889082935050268) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 1035927976699183158) (lf 16711622839) (lf 16711622839)) (node (lf 17181712592) (lf 882806691161735176) (lf 17181712592) (lf 17181712592)) (lf 3359063)) (node (node (lf 6375858207) (lf 1008892086894460956) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1117019159478976570) (lf 14161600707) (lf 14161600707)) (node (lf 129757540335786) (lf 7674584207470803320854) (lf 129757540335786) (lf 129757540335786)) (lf 85765799510027))) (node (node (node (lf 1597579) (lf 123151745237003) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 819754092120686644) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714439) (lf 1117002667207360584) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 792726998811541546) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 123154631229530) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 1026919679543509044) (lf 3557187603) (lf 3557187603)) (node (lf 5973401673) (lf 9150666047623862812768) (lf 5973401673) (lf 5973401673)) (lf 3375413)) (node (node (lf 2214780949) (lf 1008892084880883740) (lf 2214780949) (lf 2214780949)) (node (lf 12684992669) (lf 1116992771602710582) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542244) (lf 936823495189987336) (lf 195719848542244) (lf 195719848542244)) (lf 3457381)) (node (node (lf 2885984291) (lf 9150395803058917769260) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1008911876090331200) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584177088541343790) (lf 7674737329858134196246) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 1035913685531148316))) (node (node (node (lf 13221568645) (lf 1035933474257108999) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1026919677798334516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 1117015860944044108) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 936856486981271620) (lf 3260675) (lf 3260675))) (node (node (lf 2214731785) (lf 1117015860944044043) (lf 2214731785) (lf 2214731785)) (node (lf 103916265447603) (lf 7379562420672666271798) (lf 103916265447603) (lf 103916265447603)) (node (lf 630813) (lf 828743704423596040) (lf 630813) (lf 630813)) (lf 3277119)) (node (node (lf 711654513434574986) (lf 900805692481929244) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372719) (lf 1035937872303685690) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911075) (lf 855785093665898508) (lf 16040911075) (lf 16040911075)) (lf 3506545)) (node (node (lf 55528894275589) (lf 94564040261676) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 105561572720704) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177937) (lf 855768597501820954) (lf 16175177937) (lf 16175177937)) (lf 94564040146955))) (node (node (node (lf 1122313) (lf 1026930675263766600) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 900818887560986676) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 8412724221582542372950) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 7674728344649111994430) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 6641602571436743295004) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 900819989488533558) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609909481630) (lf 882780298318970888) (lf 122609909481630) (lf 122609909481630)) (lf 3342663)) (node (node (lf 103914386186381) (lf 963856088204754972) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118384) (lf 1117010363385823290) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16712081637) (lf 828753600833699860) (lf 16712081637) (lf 16712081637)) (lf 3383707)) (node (node (lf 125905692565637) (lf 900814489514475564) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 963880277192048712) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 107758045659168) (lf 1859763) (lf 1859763)) (lf 963869285364187188)))) (node (node (node (node (lf 548899) (lf 1116992772206690358) (lf 548899) (lf 548899)) (node (lf 1368201) (lf 1116987273641672748) (lf 1368201) (lf 1368201)) (node (lf 6375989323) (lf 109959619231816) (lf 6375989323) (lf 6375989323)) (node (lf 1117028512710705334) (lf 891813892429758502) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 95118293082253) (lf 136347495530507) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 963869284760207412) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 1117018059967332442) (lf 135804653068487) (lf 135804653068487)) (lf 3195179)) (node (node (lf 3691175955) (lf 7084369465202851627036) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 8412724203990356328502) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 999900281473581064) (lf 6778806307) (lf 6778806307)) (lf 3490139)) (node (node (lf 12819095703) (lf 1035913684658733084) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 136347898544186) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941677) (lf 792716003695263766) (lf 1941677) (lf 1941677)) (lf 963856091224653852))) (node (node (node (lf 7158066364012550996100) (lf 131948912001035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1035945568885194828) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884026638398) (lf 936849889374634032) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302663) (lf 136347495645195) (lf 1302663) (lf 1302663)) (node (lf 12282405043) (lf 1080962875072053300) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 9150666049822886068324) (lf 8120967257) (lf 8120967257)) (lf 3522869)) (node (node (lf 5972959255) (lf 1116978477548388380) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244527) (lf 105559156588602) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 666609712812425228) (lf 15906676933) (lf 15906676933)) (lf 3408231)) (node (node (lf 11476967587) (lf 7379517379178834346028) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1116998268757835840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 936831191771381782) (lf 16040911055) (lf 16040911055)) (lf 1116978478823964700))) (node (node (node (lf 13221666949) (lf 1080969471201902603) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 98964502691892) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 125352782102604) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251))) (node (node (lf 5436088337) (lf 1080989263955099748) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 8265006136212335362102) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701915) (lf 675614713043927048) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 1286173) (lf 8412616103305648078876) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 117653516156986) (lf 105565935485086) (lf 105565935485086)) (node (lf 16040911015) (lf 855760900920426508) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 12148056227) (lf 1080958476085575724) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 9150593972437638709312) (lf 48933703852101) (lf 48933703852101)) (node (lf 141303419117745) (lf 891803990382395424) (lf 141303419117745) (lf 141303419117745)) (lf 1035922481355735084))) (node (node (node (lf 13490069641) (lf 1117002668079775816) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 8855337974269622157364) (lf 16040452267) (lf 16040452267)) (node (lf 1720516) (lf 1008923972731666518) (lf 1720516) (lf 1720516)) (node (lf 3326223) (lf 8191246185913173721150) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 774704903854850076) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1026920777310109750) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 999873890375434248) (lf 6510338081) (lf 6510338081)) (lf 3457353)) (node (node (lf 103364630364300) (lf 8855401011470265925660) (lf 103364630364300) (lf 103364630364300)) (node (lf 1153027620231119024) (lf 126450683035706) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876169) (lf 891813891221798932) (lf 1876169) (lf 1876169)) (lf 3506559)) (node (node (lf 56628540137507) (lf 9150485875051465343020) (lf 56628540137507) (lf 56628540137507)) (node (lf 936859236700815496) (lf 1035937872303718472) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523817079) (lf 130849266401312) (lf 8523817079) (lf 8523817079)) (lf 1026919680147488820)))) (node (node (node (node (lf 1204357) (lf 105557411708939) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 1008900882987483180) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 1008916276150272072) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 999900283486847014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 774698310208405636) (lf 1008923973604081750) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 1080962874132348980) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951382) (lf 126452293746778) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375405)) (node (node (lf 5838921751) (lf 8264961085922410414108) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629402) (lf 1008906380545622070) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 7674701293364533772296) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 4362346527) (lf 6715425585324827770924) (lf 4362346527) (lf 4362346527)) (node (lf 13490495683) (lf 8265042170506912530496) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 101165136805910) (lf 1957999) (lf 1957999)) (lf 85771235835932))) (node (node (node (lf 1409392645) (lf 9329164346) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 125351037190220) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952545) (lf 891809489148756016) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695903) (lf 8456454155) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 963870381587251254) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 1080990362862747750) (lf 52232909905947) (lf 52232909905947)) (lf 3473719)) (node (node (lf 5972860937) (lf 7896071240443822080028) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956079) (lf 1080969471201902650) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 12013887651) (lf 8486322023603420708908) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 8486466149786613104704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856716849) (lf 1071939182068957206) (lf 62129856716849) (lf 62129856716849)) (lf 819749693805658119))) (node (node (node (lf 73735) (lf 105562445430848) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 864790090541957172) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898621072) (lf 131949851967564) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 125352782102539) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 9150449851752004452406) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105784551419033653416149022) (lf 7010438362724686807048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 15944730714125) (lf 900805695837372444) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 126450682921018) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 828744804740546580) (lf 16711999717) (lf 16711999717)) (lf 3449251)) (node (node (lf 12148121765) (lf 864785691555921964) (lf 12148121765) (lf 12148121765)) (node (lf 12101460473106039095364) (lf 9150611986836148224064) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811091) (lf 108863999754272) (lf 811091) (lf 811091)) (lf 94566456066059))) (node (node (node (lf 221195) (lf 9328869452) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 98962086920244) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8855473100950141190230) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 1071961172301512766) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 963870381855916086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223393) (lf 828753600028393480) (lf 6510223393) (lf 6510223393)) (lf 3391821)) (node (node (lf 2214846487) (lf 1035913683048022044) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1026943867054456890) (lf 5033730115) (lf 5033730115)) (node (lf 2040009) (lf 855765298966937620) (lf 2040009) (lf 2040009)) (lf 123154362793995)) (node (node (lf 10847144912192639614982) (lf 1035922479140929580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263322349706) (lf 963880277460566088) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800679) (lf 765702102512386084) (lf 8523800679) (lf 8523800679)) (lf 1116991672695062580)))) (node (node (node (node (lf 1204359) (lf 117653516009483) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 1035922480751755308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 1026930674659786824) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 7674728331454972461094) (lf 2105581) (lf 2105581))) (node (node (lf 1187979) (lf 117656804900950) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 8855464099248444571744) (lf 53332287348809) (lf 53332287348809)) (lf 3522861)) (node (node (lf 819742003734659206) (lf 864776894657544220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 1859779) (lf 882780299661443080) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 4362346513) (lf 810742496027377708) (lf 4362346513) (lf 4362346513)) (node (lf 15369543813) (lf 9150485886046581620800) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574767) (lf 855766398478565398) (lf 69826572574767) (lf 69826572574767)) (lf 1008892087766876188))) (node (node (node (lf 4630814725) (lf 105562176700480) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059301) (lf 900818886352912436) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461298487312) (lf 8456454220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 104465953390654) (lf 3162371) (lf 3162371))) (node (node (lf 1140957193) (lf 1035951068658057312) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 1035927976698921014) (lf 169328347856932) (lf 169328347856932)) (node (lf 745549) (lf 630578720528236552) (lf 745549) (lf 745549)) (lf 3440955)) (node (node (lf 50031738724379) (lf 8486367050803601473564) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 963880277192015930) (lf 69823216705567) (lf 69823216705567)) (node (lf 13208400242012121219142) (lf 828753600296828940) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408241)) (node (node (lf 55528357404707) (lf 864785690750566444) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489704943750) (lf 1026926274868363328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248952559) (lf 828755800259641370) (lf 17248952559) (lf 17248952559)) (lf 900814488306286599))) (node (node (node (lf 1122439) (lf 963880277192015883) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 9150449850652492824628) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 1035945568885227606) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 122058139484248) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 1117024658043895920) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 8412616117599299239990) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 675614716802023432) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162439)) (node (node (lf 1946329101) (lf 1035913683047907356) (lf 1946329101) (lf 1946329101)) (node (lf 106115691421873) (lf 1008923970718318650) (lf 106115691421873) (lf 106115691421873)) (node (lf 1974503) (lf 828747003763834900) (lf 1974503) (lf 1974503)) (lf 3187075)) (node (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 1035933475868033088) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 936853181466918944) (lf 2023651) (lf 2023651)) (lf 900818886352863243))) (node (node (node (lf 1269899) (lf 125353386082380) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 1080962874132234292) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1117010363788755030) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227941) (lf 936857580050448454) (lf 3227941) (lf 3227941))) (node (node (lf 99516339626131) (lf 810733699934355484) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 8855401025763917086774) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589668560) (lf 747672310840082440) (lf 140752589668560) (lf 140752589668560)) (lf 3260753)) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1080989262411497530) (lf 13624713411) (lf 13624713411)) (node (lf 16040681643) (lf 891795194289324054) (lf 16040681643) (lf 16040681643)) (lf 774704900767711243)) (node (node (lf 12282290339) (lf 8265105209906579554348) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 8855401035659521736776) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 101166076330020) (lf 7986798647) (lf 7986798647)) (lf 900819990092513334))))) (node (node (node (node (node (lf 286725) (lf 1008906381418037302) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 1026915279752085548) (lf 1368229) (lf 1368229)) (node (lf 6376005711) (lf 1035937872303833160) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 7010555472807673069606) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 131950724382796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 8412679166894570913844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038389123694614) (lf 123153758814298) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260711) (lf 1071971067906162768) (lf 3260711) (lf 3260711))) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 1080963973643976758) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 891813890416492552) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 10671579287) (lf 8486529180390187106332) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 126452293746746) (lf 15235342531) (lf 15235342531)) (node (lf 130857051963562) (lf 828753600967917590) (lf 130857051963562) (lf 130857051963562)) (lf 864776894657298443))) (node (node (node (lf 1335443) (lf 123154631229498) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 7084369478396991160372) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 117653784674380) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 101166478983210) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302667) (lf 126450683035659) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 1080987064327864416) (lf 8120901719) (lf 8120901719)) (lf 3391797)) (node (node (lf 1543675913) (lf 1026906483658801180) (lf 1543675913) (lf 1543675913)) (node (lf 864795044384964764) (lf 900825483422728250) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603336999258325028) (lf 8191291192222633558024) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)) (node (node (lf 3422855203) (lf 810742499382820908) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 1026926274868248640) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 891795195497594902) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1080949679992307723))) (node (node (node (lf 10000375941) (lf 1035933476472012864) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1035926877187293236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 123153758814284) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 107764488273988) (lf 3293443) (lf 3293443))) (node (node (lf 3288473609) (lf 123154363039840) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740181) (lf 864791189114060854) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567305452923486236) (lf 7010429355525432049672) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3326271)) (node (node (lf 86871888846986) (lf 7896107269240841109532) (lf 86871888846986) (lf 86871888846986)) (node (lf 106115691372703) (lf 1080973869248479290) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007367) (lf 909828289194442764) (lf 15504007367) (lf 15504007367)) (lf 3539313)) (node (node (lf 10773132750418740527108) (lf 1008900880973905964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 8412724209487914467392) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057660081) (lf 891797394520850458) (lf 132507057660081) (lf 132507057660081)) (lf 94567328858156))) (node (node (node (lf 9740205138888510980100) (lf 1035937874518523976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 8265042163909842763828) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8486511197877514797142) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 882809986475393086) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 7084324429206577840156) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 963870381587398710) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 891787497707929608) (lf 1843297) (lf 1843297)) (lf 3375433)) (node (node (lf 103914386137229) (lf 8265105201110486532124) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545776) (lf 117656200593466) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1974501) (lf 747678907909849108) (lf 1974501) (lf 1974501)) (lf 3408255)) (node (node (lf 125906229436549) (lf 8265042159511796252716) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 109957203198024) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 108857557303328) (lf 1728691) (lf 1728691)) (lf 98965375369268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618856502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 94566456442924) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 8412724213885960978504) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 136348770959436) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 1008905279020679220) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 125352782102618) (lf 122609976533143) (lf 122609976533143)) (lf 3244331)) (node (node (lf 5838659603) (lf 7379517370382741323804) (lf 5838659603) (lf 5838659603)) (node (lf 1116998273120780468) (lf 8486511180285328752694) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (lf 3178845)) (node (node (lf 14966579351) (lf 9150666010240467468316) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 900825483691229248) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 855785094336987158) (lf 16175177957) (lf 16175177957)) (lf 963856087935844363))) (node (node (node (lf 872488965) (lf 136348502523962) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 819754094268170292) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1117010363385823308) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018097) (lf 101166881636400) (lf 17249018097) (lf 17249018097))) (node (node (lf 1433735) (lf 136348770959450) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 1116991672091082804) (lf 12148170915) (lf 12148170915)) (node (lf 8120901705) (lf 1080989263351119972) (lf 8120901705) (lf 8120901705)) (lf 3359031)) (node (node (lf 5972877321) (lf 85770363158556) (lf 5972877321) (lf 5972877321)) (node (lf 35738356244511) (lf 1008911876090232890) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676901) (lf 828743704692031500) (lf 15906676901) (lf 15906676901)) (lf 3424615)) (node (node (lf 12013838499) (lf 819749695282135084) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 105561572606016) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 8191291199919214952470) (lf 16040911023) (lf 16040911023)) (lf 85770362912779))) (node (node (node (lf 13221798021) (lf 1116998269764829248) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 7379562419573154644020) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 1117019159478976588) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3482023) (lf 108863999901766) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 1080989262411497483) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 8412580088802280210486) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 6124994647185017716744) (lf 69825498701911) (lf 69825498701911)) (lf 3440961)) (node (node (lf 18143888236565) (lf 8486403079600620503068) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 6040420410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781959) (lf 891789697939456012) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 15369281699) (lf 1116987273641410604) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1008911878103760960) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 91265370996768) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1116987274648551468))) (node (node (node (lf 900799099506311300) (lf 109960223506504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 9150485879449511854132) (lf 12819226791) (lf 12819226791)) (node (lf 1720468) (lf 8486529212276024311894) (lf 1720468) (lf 1720468)) (node (lf 3227927) (lf 936853182003937342) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 8264916049926136627228) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1035927976699068470) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018385) (lf 1071931485487104008) (lf 53332690018385) (lf 53332690018385)) (lf 3490121)) (node (node (lf 846763051944411276) (lf 963856090620674076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620096901296) (lf 131948912263226) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16712081609) (lf 936849887495585812) (lf 16712081609) (lf 16712081609)) (lf 3539327)) (node (node (lf 56628540203047) (lf 900814491930394668) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1080973869248512072) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 828753601907441700) (lf 8121147495) (lf 8121147495)) (lf 1026919677798285323)))) (node (node (node (node (lf 1335429) (lf 109960223064122) (lf 1335429) (lf 1335429)) (node (lf 1515697) (lf 9150611975841031946284) (lf 1515697) (lf 1515697)) (node (lf 14027448519) (lf 8486529204579442917448) (lf 14027448519) (lf 14027448519)) (node (lf 25233924184) (lf 1071957877524906022) (lf 25233924184) (lf 25233924184))) (node (node (lf 774704907278172292) (lf 1026938371845161046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16174817457) (lf 1116991671688183860) (lf 16174817457) (lf 16174817457)) (node (lf 1108003719927611542) (lf 1117024657037197402) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391789)) (node (node (lf 84023517546408279781031942) (lf 8855256896282189807644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 9150611981338590085174) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892579) (lf 855758701897170952) (lf 1892579) (lf 1892579)) (lf 3277151)) (node (node (lf 4362346525) (lf 810742494819418156) (lf 4362346525) (lf 4362346525)) (node (lf 15369543875) (lf 8412616123096857378880) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574823) (lf 999900282413105174) (lf 69826572574823) (lf 69826572574823)) (lf 1008892084880637959))) (node (node (node (lf 2483134469) (lf 900825487650652224) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 9150404814656219037748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 126450683035724) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952513) (lf 882809992917844030) (lf 17248952513) (lf 17248952513))) (node (node (lf 1695919) (lf 9329164378) (lf 1695919) (lf 1695919)) (node (lf 819754100241744018) (lf 100061598400566) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909840411) (lf 1117019159881777254) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 5972959241) (lf 864776896402423836) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956063) (lf 1116998268757737530) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808365607) (lf 693631314334793740) (lf 61029808365607) (lf 61029808365607)) (lf 3309935)) (node (node (lf 15235113123) (lf 8855256905078282829868) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8855401031261475225664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713616) (lf 101165404782618) (lf 202317723713616) (lf 202317723713616)) (lf 819749693805658123))) (node (node (node (lf 188423) (lf 109960223096904) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 8412580087702768582708) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 136347898544204) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 114361558040656) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 1080990363466727526) (lf 11879456905) (lf 11879456905)) (node (lf 846776247694688404) (lf 900819986133090358) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123710025162959) (lf 7231799291609604079624) (lf 123710025162959) (lf 123710025162959)) (lf 3178821)) (node (node (lf 1946378261) (lf 85767947386908) (lf 1946378261) (lf 1946378261)) (node (lf 175926223028272) (lf 131948912148538) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023753) (lf 7010438369321756573716) (lf 15504023753) (lf 15504023753)) (lf 3473785)) (node (node (lf 11611185285) (lf 864785692495446060) (lf 11611185285) (lf 11611185285)) (node (lf 12101460469257547055112) (lf 1026926276613275712) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811059) (lf 114361557975072) (lf 811059) (lf 811059)) (lf 98959939239947))) (node (node (node (lf 352267) (lf 123154362794060) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 1008905279020564532) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721043) (lf 1035945570495938646) (lf 52232775721043) (lf 52232775721043)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))) (node (node (lf 3556941843) (lf 810733698726395932) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 8265105215404137693238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287299617) (lf 7231871349203642138632) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 4228128799) (lf 1080949679992815644) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 1117015860944044090) (lf 5570601027) (lf 5570601027)) (node (lf 1117024664420122824) (lf 891794095985967124) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 131950455947275)) (node (node (lf 10847144912193109417990) (lf 1116987273641558060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 8265105225299742343240) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 792723700276658212) (lf 8523800663) (lf 8523800663)) (lf 98964502642699)))) (node (node (node (node (lf 1597575) (lf 9328869434) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1035937873914544200) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 7674737338654227218470) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 117656200593419) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1026943868799320160) (lf 66526963769431) (lf 66526963769431)) (lf 3178801)) (node (node (lf 963857191810515078) (lf 900805692213379100) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559197) (lf 1035927978309894198) (lf 12953559197) (lf 12953559197)) (node (lf 1859747) (lf 7674737322161552801800) (lf 1859747) (lf 1859747)) (lf 3375461)) (node (node (lf 6510092321) (lf 810742496966901804) (lf 6510092321) (lf 6510092321)) (node (lf 1026930679425286276) (lf 900825487046672448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438291535) (lf 8191210135125922136086) (lf 69826438291535) (lf 69826438291535)) (lf 1026906486007955484))) (node (node (node (lf 9463472261) (lf 105562445135936) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 98961147248692) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 1026943867054456908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 999903583229689918) (lf 3187075) (lf 3187075))) (node (node (lf 2214731789) (lf 1080987064931844192) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856916) (lf 1080963973643714614) (lf 169328347856916) (lf 169328347856916)) (node (lf 745501) (lf 5534689829625983565832) (lf 745501) (lf 745501)) (lf 3473723)) (node (node (lf 85231410240267290920763402) (lf 8855301932278463594524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672815) (lf 109957203165242) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219110) (lf 828755799320117260) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441009)) (node (node (lf 55528894275619) (lf 900814488306401324) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 1035933474257322048) (lf 1646665) (lf 1646665)) (node (lf 16175194321) (lf 909828290133966874) (lf 16175194321) (lf 16175194321)) (lf 900814492534374444))) (node (node (node (lf 1237127) (lf 109960223211592) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 864790092957876276) (lf 7449600047) (lf 7449600047)) (node (lf 12470404365078690807826) (lf 1080981565830021206) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3244301) (lf 130854232637528) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 136347898544135) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 8486403093894271664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340830) (lf 8191029983444245594120) (lf 123160269340830) (lf 123160269340830)) (lf 3211591)) (node (node (lf 10477894764999764770828) (lf 1080949679992700956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197744817) (lf 1026938369496236090) (lf 141300197744817) (lf 141300197744817)) (node (lf 16711999689) (lf 101165002129428) (lf 16711999689) (lf 16711999689)) (lf 3219847)) (node (node (lf 15369281669) (lf 864785694911365164) (lf 15369281669) (lf 15369281669)) (node (lf 110514274869385) (lf 9150666030031676768320) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 104459510726688) (lf 2023635) (lf 2023635)) (lf 98961147199495))) (node (node (node (lf 1400971) (lf 125351037075467) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 1116991671688069172) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 1026943867054456922) (lf 52232641470487) (lf 52232641470487)) (node (lf 3309861) (lf 8191291226307494019142) (lf 3309861) (lf 3309861))) (node (node (lf 10537312403) (lf 810733700873879580) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 963870384271835190) (lf 12416639157) (lf 12416639157)) (node (lf 15101313232) (lf 7010555456314998652936) (lf 15101313232) (lf 15101313232)) (lf 3342673)) (node (node (lf 6375596059) (lf 8486511165991677591580) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 130857723248842) (lf 82469277925398) (lf 130857723248842) (lf 130857723248842)) (lf 774704907143184412)) (node (node (lf 15503515811) (lf 8412679162496524402732) (lf 15503515811) (lf 15503515811)) (node (lf 5436448781) (lf 9150548940839411433544) (lf 5436448781) (lf 5436448781)) (node (lf 7986667575) (lf 855774095059959844) (lf 7986667575) (lf 7986667575)) (lf 900819985864507403))))) (node (node (node (node (node (lf 548869) (lf 1026920779659116598) (lf 548869) (lf 548869)) (node (lf 1450151) (lf 1035922479141044268) (lf 1450151) (lf 1450151)) (node (lf 7449747535) (lf 1080973869248626760) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 136347495530503) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 8486466143189543338036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122609976631495) (lf 1035953265466703962) (lf 122609976631495) (lf 122609976631495)) (lf 3309863)) (node (node (lf 810733704834072708) (lf 810733703289798684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1116992771199811638) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 936849886690279432) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 12819095707) (lf 8855464061865049227292) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1117024657037197370) (lf 14161633475) (lf 14161633475)) (node (lf 1974509) (lf 7674593214670058078230) (lf 1974509) (lf 1974509)) (lf 900805696441352220))) (node (node (node (lf 1597587) (lf 125351036928011) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 7379517383576880857140) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1008923970718318668) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 855785096081817648) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433739) (lf 131948912263175) (lf 1433739) (lf 1433739)) (node (lf 3959840803) (lf 1035926878798266420) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 1117015861346893920) (lf 66526963769417) (lf 66526963769417)) (lf 3424565)) (node (node (lf 5972877333) (lf 1035913683047759900) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 105558217064506) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 999873890375893000) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 2886000675) (lf 819749694074175532) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1035933474257207360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 8191246163922941165590) (lf 16175194343) (lf 16175194343)) (lf 1080949681804935196))) (node (node (node (lf 13221601413) (lf 1080969471201902599) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1080962874132086836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353681) (lf 1080989262411497548) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 1035953267681312868) (lf 5435957257) (lf 5435957257)) (node (lf 103915996995733) (lf 7896071254737473241142) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 85772310036618) (lf 900805693421453340) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 1117002666804314170) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577847527) (lf 936849886958714892) (lf 16577847527) (lf 16577847527)) (lf 3359091)) (node (node (lf 10773348923200854310916) (lf 1026915279751823404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 8486511185782886891584) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952529) (lf 891802890870751264) (lf 17248952529) (lf 17248952529)) (lf 1008900880973791239))) (node (node (node (lf 9731907717) (lf 1080973870792310856) (lf 9731907717) (lf 9731907717)) (node (lf 11745452199) (lf 8412616116499787612212) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 7379472334386467536924) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 100061598548022) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338137) (lf 936823494652723208) (lf 6510338137) (lf 6510338137)) (lf 3408201)) (node (node (lf 86321998758028) (lf 8412679153700431380508) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231151800) (lf 123151745499194) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16711983305) (lf 828759098391920660) (lf 16711983305) (lf 16711983305)) (lf 3441023)) (node (node (lf 8412526040113556504708) (lf 8412616112101741101100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 1008916274136842312) (lf 13490495625) (lf 13490495625)) (node (lf 135255098540210) (lf 114355115524128) (lf 135255098540210) (lf 135255098540210)) (lf 1008905281637974068)))) (node (node (node (node (lf 1106053) (lf 100064014286859) (lf 1106053) (lf 1106053)) (node (lf 1450149) (lf 8486511174787770613804) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 8486511190180933402696) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 936849888703545382) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6346382602072256233604) (lf 117656804606038) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 1026919677798596660) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 1080990361923141722) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260715)) (node (node (lf 3691241495) (lf 819740899189112860) (lf 3691241495) (lf 3691241495)) (node (lf 34638576050203) (lf 8855446061760190873654) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876195) (lf 7231979435594699227144) (lf 1876195) (lf 1876195)) (lf 3195229)) (node (node (lf 14966841503) (lf 1080949680932519964) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715013) (lf 7896107289032050409536) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175177901) (lf 891813891356016662) (lf 16175177901) (lf 16175177901)) (lf 85770967400476))) (node (node (node (lf 2483101701) (lf 9060728890) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 8264961099116549947444) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 117656200593484) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018081) (lf 7305766433879904206896) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695879) (lf 8456454151) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 900819985864540214) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 1117018060370149476) (lf 6376087579) (lf 6376087579)) (lf 3408183)) (node (node (lf 2214764553) (lf 7379562406379015110684) (lf 2214764553) (lf 2214764553)) (node (lf 69823350956091) (lf 1026926274868150330) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369543845) (lf 666609716570521612) (lf 15369543845) (lf 15369543845)) (lf 3457383)) (node (node (lf 15235063971) (lf 819749696221659180) (lf 15235063971) (lf 15235063971)) (node (lf 118211393151171) (lf 963875879414054976) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080995317645164718) (lf 8781587010278994346006) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85771236130844))) (node (node (node (lf 7231862348606289805445) (lf 105562176995392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259887) (lf 864790089602433076) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 126452293746764) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 9731940489) (lf 1117018060974129252) (lf 9731940489) (lf 9731940489)) (node (lf 846777897163571364) (lf 8486367065097252634678) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364451415) (lf 6493929528659879837704) (lf 69825364451415) (lf 69825364451415)) (lf 3473729)) (node (node (lf 18143888236557) (lf 8855337961075482624028) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 123151745384506) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143526599) (lf 675621310113693716) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 99517413499043) (lf 94566456180780) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 8486529200181396406336) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 891809487940616224) (lf 974947) (lf 974947)) (lf 94566456066055))) (node (node (node (lf 1138699) (lf 117656804573260) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 900818889976905780) (lf 16040452263) (lf 16040452263)) (node (lf 14094467220) (lf 8855464093750886432854) (lf 14094467220) (lf 14094467220)) (node (lf 3195163) (lf 8191291221909447508030) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1116992771199696950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 7010501413119470108680) (lf 53332690018337) (lf 53332690018337)) (lf 3539273)) (node (node (lf 103364630315148) (lf 1008892084881145884) (lf 103364630315148) (lf 103364630315148)) (node (lf 1597507) (lf 136347495645242) (lf 1597507) (lf 1597507)) (node (lf 2040049) (lf 101165002588180) (lf 2040049) (lf 2040049)) (lf 105562176487435)) (node (node (lf 10846928735012479320070) (lf 94564040409132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1117002666804346952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 7674593222366639472676) (lf 8121147479) (lf 8121147479)) (lf 1035926879402246196)))) (node (node (node (node (lf 1597573) (lf 109955995090955) (lf 1597573) (lf 1597573)) (node (lf 1450121) (lf 1026915281496997932) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 8855464086054305038408) (lf 14966989007) (lf 14966989007)) (node (lf 16712130745) (lf 855775194571587622) (lf 16712130745) (lf 16712130745))) (node (node (lf 139271) (lf 1035945571099918422) (lf 139271) (lf 139271)) (node (lf 16174686353) (lf 98964502954036) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553853078) (lf 131949851967578) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440941)) (node (node (lf 118209782145171) (lf 9150404801462079504412) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 1026920779055136822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 7305793433487435923464) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 6509830173) (lf 7084360466799689891884) (lf 6509830173) (lf 6509830173)) (node (lf 15369576645) (lf 8486403099391829803072) (lf 15369576645) (lf 15369576645)) (node (lf 62129856897103) (lf 1071957876451164182) (lf 62129856897103) (lf 62129856897103)) (lf 1008892087498440732))) (node (node (node (lf 4630618117) (lf 105558217064459) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 819754096684089396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 131948912263244) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 891817192172601406) (lf 17248821441) (lf 17248821441))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1482805) (lf 1008906378532044854) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 1117024657439916144) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3359035)) (node (node (lf 1269787) (lf 8265006121918684200988) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 105561572507706) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 101164465258508) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 9150404810258172526636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 963875881829974080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723713584) (lf 84668301180954) (lf 202317723713584) (lf 202317723713584)) (lf 94561892663303))) (node (node (node (lf 319495) (lf 963880277192015879) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 8486367063997741006900) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1008923970718351446) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 999913478834339920) (lf 3227913) (lf 3227913))) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 14026940553) (lf 14026940553)) (node (lf 846777897163456660) (lf 7896107283534492270646) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123710025162911) (lf 7305586267904576503816) (lf 123710025162911) (lf 123710025162911)) (lf 3227973)) (node (node (lf 18143888187405) (lf 1008892084881031196) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 136347495530554) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892581) (lf 7305586274501646270484) (lf 1892581) (lf 1892581)) (lf 3506553)) (node (node (lf 15369347237) (lf 8265006130714777223212) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039078920) (lf 8855473088855513284672) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 679987) (lf 12348751904) (lf 679987) (lf 679987)) (lf 864790088797028363))) (node (node (node (lf 614411) (lf 123151745384459) (lf 614411) (lf 614411)) (node (lf 62125695688749) (lf 1026919677798481972) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 9150666042126304673878) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440925) (lf 891820484265033796) (lf 3440925) (lf 3440925))) (node (node (lf 3557007381) (lf 7084360458003596869660) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 8412679167994082541622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738332016672) (lf 7305658325498614562824) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211601)) (node (node (lf 6375612447) (lf 1116978477548650524) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 123153758814266) (lf 5033746499) (lf 5033746499)) (node (lf 16040960227) (lf 747680004065984534) (lf 16040960227) (lf 16040960227)) (lf 136348502523915)) (node (node (lf 88859811120685952352403462) (lf 94566456328236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 8412679177889687191624) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 855785095276511268) (lf 8523800631) (lf 8523800631)) (lf 864791193341919286)))) (node (node (node (node (lf 1204363) (lf 123151745236999) (lf 1204363) (lf 1204363)) (node (lf 32438613270563) (lf 1080958477025542188) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714443) (lf 9150666034429723279432) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 891803991590617126) (lf 1941693) (lf 1941693))) (node (node (lf 1302673) (lf 123151745499143) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1008905281033994292) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 9150621011627589025888) (lf 6510288983) (lf 6510288983)) (lf 3211569)) (node (node (lf 963870385950048390) (lf 85767007715356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 9150666024534118629430) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 87046201075363972919820304) (lf 8412526040109193527340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 963875879145537600) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 7305793441184017317910) (lf 69826438291503) (lf 69826438291503)) (lf 1026906483658555403))) (node (node (node (lf 10000343173) (lf 1008911878707740736) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 98962086772788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 1035951066443415628) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 1071961177267748926) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 1117015860944044039) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 1116992771199549494) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794701) (lf 666607513789169672) (lf 794701) (lf 794701)) (lf 3506491)) (node (node (lf 85232590831888008332066826) (lf 9150449837458353291292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 1008916274136809530) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238163494748198) (lf 765688908372852748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457393)) (node (node (lf 55528894341157) (lf 94563100737580) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1080969471202115648) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194289) (lf 936849887898239002) (lf 16175194289) (lf 16175194289)) (lf 963864884028997643))) (node (node (node (lf 1368199) (lf 1008916274136809479) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 900818886621462580) (lf 11879702699) (lf 11879702699)) (node (lf 1761491) (lf 1117010363385856086) (lf 1761491) (lf 1761491)) (node (lf 3326221) (lf 1071978769453793374) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 136348502573176) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 8855337975369133785142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 747672307484590088) (lf 123160269275294) (lf 123160269275294)) (lf 3227975)) (node (node (lf 86322065875085) (lf 1116978477548535836) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 1035945568885194810) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040039) (lf 855765297221861396) (lf 2040039) (lf 2040039)) (lf 3416479)) (node (node (lf 99517413499013) (lf 900814488574951468) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 1080969472141819968) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 999903577189629984) (lf 2023603) (lf 2023603)) (lf 98961147199499))) (node (node (node (lf 1663115) (lf 126450682920971) (lf 1663115) (lf 1663115)) (node (lf 62125695672337) (lf 98964502839348) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1035951066443415642) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 999907975236354118) (lf 3162407) (lf 3162407))) (node (node (lf 12147925139) (lf 8264952078723155656732) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 1008906378532306998) (lf 12953526455) (lf 12953526455)) (node (lf 17181712606) (lf 792708307113869320) (lf 17181712606) (lf 17181712606)) (lf 3162451)) (node (node (lf 4228112407) (lf 8855446047466539712540) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 125352782102586) (lf 15235326147) (lf 15235326147)) (node (lf 130857723248810) (lf 999881586956828694) (lf 130857723248810) (lf 130857723248810)) (lf 810733698323546123)) (node (node (lf 12282355879) (lf 8486466138791496826924) (lf 12282355879) (lf 12282355879)) (node (lf 12248998395249496195084) (lf 963880279876485192) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130791) (lf 891802892078989348) (lf 16712130791) (lf 16712130791)) (lf 963870384875814966))))) (node (node (node (node (node (lf 286727) (lf 1035927978913873974) (lf 286727) (lf 286727)) (node (lf 1515687) (lf 1080958476085837868) (lf 1515687) (lf 1515687)) (node (lf 5302214727) (lf 1117002666804461640) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 882806693175001126) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017453136398098442) (lf 136348502523980) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 8855401024664405458996) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 1080989262411497562) (lf 118211661586583) (lf 118211661586583)) (lf 3326247)) (node (node (lf 1237015) (lf 819740897981153308) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 100064014581814) (lf 16711622837) (lf 16711622837)) (node (lf 6778806339) (lf 101164197281800) (lf 6778806339) (lf 6778806339)) (lf 3490135)) (node (node (lf 14966579355) (lf 1026906485403975708) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 131949851967546) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 747680007421476886) (lf 1941733) (lf 1941733)) (lf 85771235721244))) (node (node (node (lf 1597603) (lf 126452897726522) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 819754093328646196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434573) (lf 1026938369496236108) (lf 62127843434573) (lf 62127843434573)) (node (lf 1720444884563509310) (lf 891813893100847152) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695883) (lf 131950455947354) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 9150666023434607001652) (lf 3959840787) (lf 3959840787)) (node (lf 6510288969) (lf 9150621013826612281444) (lf 6510288969) (lf 6510288969)) (lf 3473717)) (node (node (lf 2214780937) (lf 1080949679992553500) (lf 2214780937) (lf 2214780937)) (node (lf 35738356244535) (lf 963875879145439290) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848296484) (lf 1071931485487562760) (lf 195719848296484) (lf 195719848296484)) (lf 3359079)) (node (node (lf 3422871587) (lf 7084369473998944649260) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 1080969471202000960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194287) (lf 8781541974282720559126) (lf 16175194287) (lf 16175194287)) (lf 1116978478555529244))) (node (node (node (lf 11074183301) (lf 1080969472745799744) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1116991671687921716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898670280) (lf 1117018059967332428) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 1080989262411497479) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 864791190053584950) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 666607517547266056) (lf 53332690034775) (lf 53332690034775)) (lf 3375425)) (node (node (lf 86871821664394) (lf 8265042150715703230492) (lf 86871821664394) (lf 86871821664394)) (node (lf 105565935550622) (lf 109959619084346) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911047) (lf 101164465717260) (lf 16040911047) (lf 16040911047)) (lf 3391859)) (node (node (lf 11611185315) (lf 1035922479140782124) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 8855446067257749012544) (lf 48933166964745) (lf 48933166964745)) (node (lf 16174948529) (lf 101166210138144) (lf 16174948529) (lf 16174948529)) (lf 1008900880973791243))) (node (node (node (lf 13490004101) (lf 1117002667811340360) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 8486403092794760036404) (lf 12819226795) (lf 12819226795)) (node (lf 14161584277) (lf 9150593984532266614870) (lf 14161584277) (lf 14161584277)) (node (lf 3293455) (lf 891817185730150462) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 774704902915325980) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1008906378532192310) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338129) (lf 74772696530952) (lf 6510338129) (lf 6510338129)) (lf 3424585)) (node (node (lf 103364630364308) (lf 8486466129995403804700) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620231151792) (lf 125351037190202) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2040037) (lf 855785094202769428) (lf 2040037) (lf 2040037)) (lf 3473791)) (node (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 1026930672914759752) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 122052099637280) (lf 2023543) (lf 2023543)) (lf 1008905279020367883)))) (node (node (node (node (lf 1138821) (lf 100064887291958) (lf 1138821) (lf 1138821)) (node (lf 1515685) (lf 9150593961442522431532) (lf 1515685) (lf 1515685)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 101166210547750) (lf 25233924214) (lf 25233924214))) (node (node (lf 702640716170477700) (lf 1008923973335646294) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132504104607917) (lf 1035926877187555380) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 1117019159478976602) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309867)) (node (node (lf 5838725143) (lf 819740900128636956) (lf 5838725143) (lf 5838725143)) (node (lf 1414164371814629418) (lf 9150593966940080570422) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 7305766411889671651336) (lf 15369789635) (lf 15369789635)) (lf 3211615)) (node (node (lf 999903581552459926) (lf 1116978477951549468) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953832472922519257092) (lf 900825484630753344) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676909) (lf 936849887629803542) (lf 15906676909) (lf 15906676909)) (lf 85767946993675))) (node (node (node (lf 4630585349) (lf 8456192011) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8412535051706494795828) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 123151745499212) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018049) (lf 855780692129726512) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433759) (lf 9060728922) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 100060658876470) (lf 12282388643) (lf 12282388643)) (node (lf 6107586587) (lf 9150666050922397696102) (lf 6107586587) (lf 6107586587)) (lf 3424567)) (node (node (lf 5972959253) (lf 864776895462899740) (lf 5972959253) (lf 5972959253)) (node (lf 69823350956087) (lf 1035933474257109050) (lf 69823350956087) (lf 69823350956087)) (node (lf 1062975421309026468) (lf 828747003226963980) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244399)) (node (node (lf 11476983971) (lf 8264961094718503436332) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8412679173491640680512) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974385) (lf 999881586957287446) (lf 1974385) (lf 1974385)) (lf 810742494416699403))) (node (node (node (lf 1105927) (lf 105561572507659) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906933904) (lf 1117024657037197388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 125353386295396) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571348) (lf 8855301946572114755638) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825364418591) (lf 828744803935240200) (lf 69825364418591) (lf 69825364418591)) (lf 3522881)) (node (node (lf 2214830107) (lf 9150485866255372320796) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 125351037075514) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 6124994653782087483412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 125906229436579) (lf 7379562415175108132908) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 8855464081656258527296) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 104465953177632) (lf 974899) (lf 974899)) (lf 94567060717612))) (node (node (node (lf 106507) (lf 6040420363) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 963869282075770932) (lf 16040583343) (lf 16040583343)) (node (lf 1605780) (lf 1026938371241181270) (lf 1605780) (lf 1605780)) (node (lf 3244315) (lf 999903577189843006) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 774704906270769180) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 100064014467126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 738665111585325064) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 2214846491) (lf 1026906483659063324) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8456454202) (lf 4765294659) (lf 4765294659)) (node (lf 1974473) (lf 999900282278887444) (lf 1974473) (lf 1974473)) (lf 117656804573195)) (node (node (lf 10847144907794593103878) (lf 1008900880974053420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 109959619117128) (lf 13893198019) (lf 13893198019)) (node (lf 8121147447) (lf 7674611236765148987428) (lf 8121147447) (lf 8121147447)) (lf 1080962874132037643)))) (node (node (node (node (lf 1138823) (lf 5100748811) (lf 1138823) (lf 1138823)) (node (lf 1515657) (lf 9150620983040286703660) (lf 1515657) (lf 1515657)) (node (lf 16040730831) (lf 9150611991234194735176) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477880) (lf 7305793449980110340134) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 81605370723245044590002182) (lf 1117010364392734806) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 8412724202890844700724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798001593970114710) (lf 136347898544218) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457325)) (node (node (lf 118209782210711) (lf 819740902544556060) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 8855473083357955145782) (lf 12953559221) (lf 12953559221)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 53330676293661) (lf 7379508371979579588652) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495621) (lf 8855337980866691924032) (lf 13490495621) (lf 13490495621)) (node (lf 69826572574799) (lf 7305766419586253045782) (lf 69826572574799) (lf 69826572574799)) (lf 1008892084880637963))) (node (node (node (lf 2483200005) (lf 963875882433953856) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 864790088797077556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 136347495645260) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1157561459784024256) (lf 936853188446388286) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1187857) (lf 1026943867054456843) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1026920777309962294) (lf 29140480991253) (lf 29140480991253)) (node (lf 794715) (lf 5460866824533992112136) (lf 794715) (lf 794715)) (lf 3391803)) (node (node (lf 32437539397651) (lf 8412580074508629049372) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705583) (lf 109956263641146) (lf 69823216705583) (lf 69823216705583)) (node (lf 65427854647335) (lf 738667310608580620) (lf 65427854647335) (lf 65427854647335)) (lf 3375473)) (node (node (lf 1351717) (lf 819749698637578284) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1008911876090445888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 202317723467824) (lf 828753601236353050) (lf 202317723467824) (lf 202317723467824)) (lf 94561892663307))) (node (node (node (lf 581639) (lf 963880280480464968) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 8855301945472603127860) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1026938369496268886) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 1071971072872398928) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 126452897923174) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 123160269340878) (lf 7674521149379438624776) (lf 123160269340878) (lf 123160269340878)) (lf 3293509)) (node (node (lf 2214830093) (lf 1026906483658948636) (lf 2214830093) (lf 2214830093)) (node (lf 175926222913568) (lf 8456339514) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712081639) (lf 675621313871790100) (lf 16712081639) (lf 16712081639)) (lf 3539321)) (node (node (lf 12148056197) (lf 8486367059599694495788) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 9150620994035402981440) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 122058139484192) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900818890580885556))) (node (node (node (lf 1155211) (lf 123154631229516) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 1035926877187440692) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 1080981566769725526) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277089) (lf 936856480538820676) (lf 3277089) (lf 3277089))) (node (node (lf 3556941829) (lf 7379508363183486566428) (lf 3556941829) (lf 3556941829)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490641) (lf 7674593206973476683784) (lf 141302345490641) (lf 141302345490641)) (lf 3244369)) (node (node (lf 2080595991) (lf 85770363420700) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1035953265466703930) (lf 13356277955) (lf 13356277955)) (node (lf 16040878251) (lf 101165136347158) (lf 16040878251) (lf 16040878251)) (lf 9060728843)) (node (node (lf 11745419427) (lf 963864884297777196) (lf 11745419427) (lf 11745419427)) (node (lf 5436448837) (lf 8486466154184659615816) (lf 5436448837) (lf 5436448837)) (node (lf 7986798679) (lf 936849888569327652) (lf 7986798679) (lf 7986798679)) (lf 900819985864507399)))) (node (node (node (node (lf 1335435) (lf 123154362794042) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 1116987274044571692) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 1080973870188331080) (lf 14966972615) (lf 14966972615)) (node (lf 17181802684) (lf 936839987864404006) (lf 17181802684) (lf 17181802684))) (node (node (lf 1433745) (lf 123151745499147) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 8486529193584326639668) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 1035951068054077536) (lf 66526426882121) (lf 66526426882121)) (lf 3244337)) (node (node (lf 963870386419851398) (lf 85767947239452) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058205) (lf 1080963974583681078) (lf 12685058205) (lf 12685058205)) (node (lf 195719848542276) (lf 8191246156226359771144) (lf 195719848542276) (lf 195719848542276)) (lf 3424613)) (node (node (lf 2617548835) (lf 8486313016404165951532) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 105559156686912) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503521126143398363182) (lf 882787996242837526) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1026906486276390940))) (node (node (node (lf 11074084997) (lf 1026926274868150283) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1008905279020417076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 1080987063388209228) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 169328347742228) (lf 100064014319670) (lf 169328347742228) (lf 169328347742228)) (node (lf 794653) (lf 6124985639985762959368) (lf 794653) (lf 794653)) (lf 3522875)) (node (node (lf 87421711769747) (lf 864776898818342940) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251522628260181950494) (lf 1026930672914726970) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012120989734) (lf 792710506137124876) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3482023)) (node (node (lf 55528357404677) (lf 963864884029112364) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 1116998268757950528) (lf 48933166964805) (lf 48933166964805)) (node (lf 141303419363537) (lf 101165405241370) (lf 141303419363537) (lf 141303419363537)) (lf 94564040146951))) (node (node (node (lf 1630343) (lf 1008916276754251848) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 7896107282434980642868) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 117656200626262) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 7305793463174249873470) (lf 3162383) (lf 3162383))) (node (node (lf 5570256915) (lf 136347898544139) (lf 5570256915) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 9150485880549023481910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 101164196823048) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511)) (node (node (lf 103914386186389) (lf 85770363306012) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 1080981565829988410) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892553) (lf 81369766297620) (lf 1892553) (lf 1892553)) (lf 3359103)) (node (node (lf 125906229502117) (lf 7896107278036934131756) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 1116998269160849472) (lf 13490512009) (lf 13490512009)) (node (lf 1859795) (lf 891820483057057824) (lf 1859795) (lf 1859795)) (lf 98965375254580))) (node (node (node (lf 42334217805837) (lf 131950455947340) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446929) (lf 963869282344288308) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 1080987063388209242) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 1071965570348023878) (lf 3211559) (lf 3211559))) (node (node (lf 10537312389) (lf 8486313007608072929308) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 1026920777310224438) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 855785093397463048) (lf 140752589668560) (lf 140752589668560)) (lf 3227987)) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1080990361923141690) (lf 13624729795) (lf 13624729795)) (node (lf 130857723052202) (lf 1071939182068498454) (lf 130857723052202) (lf 130857723052202)) (lf 810733704162213916)) (node (node (lf 15503646887) (lf 963864886713696300) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 1008916274136957000) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 828755801064947750) (lf 16712130775) (lf 16712130775)) (lf 1008906378532012039))))))
set_option maxRecDepth 524288 in
private def p25545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc043422180e6088238bc7510e551c163a887048dcf1d4437346af8ea21aba378c7510e3d1b463ae86f08d271d74349445b8e92116a31ec7490c7919e63a486788c831d64320465f8eb2197a367c6d10d9d1afe36886be8d531b4435446998da21a6238ac7190e2d1c2638c87088e0f1c6438346eb8e321baa389c73f0e591ba639f86e88e1b1cfc39045d78ec2175a385c7610e4d1b1636287348df71b1437d46ff8e2a1cca33dc7150cf51bf639887128cef1cc433b46438eb6190a186c75b0619175e3a285d689871c2c26146438e1a130a22dc6ff08b5190637e845a8017190c005463f8c82002a31ec63f00150c3631e800a84a70c340bc825306793c5602a8f149f0717fc30b4ecb80f63b2a11cc07b04710fc603e83f0812701dc049420180ba0802113c07b044d3aa603d8ea88767017c1d9411980b6046208fc05b023d01ae02c806a811b01dc046411d80b6047208dc05b0235050603c8140828b01e40a243b580be0ed21dbc05f076d0ec602f83b09d6f0dfc75b4e8d80ba3a327c0c51900513dfe31b861e9ebf1a9c34bc73f0d2d27de18c823e8ce30384076846a8773017c1dc43699ebe19c21b0c3690c360d821f1c4cb13ed020603780bd046200cc040428580820f8a04bc0970b620a127bec231017a3c4a0f7c05503dd199633280969ef700ec0668f289ef3035c7bbc41501693dd6483832f12313dce14380b485130a2405a44378b6210da7b8c6d90ca13dbe3a186d10d9e0d5a7b6c47109c11ca629c87470e5119f633e80969e2b094478a46ef8eb61bba174c2e906993dae20a84e09e1f01441e283a68cd319a404b433f8c420cfa21dc4ef0875197e32f8096850b3c3c1424f699e2e07ba3a3c75d0e8e175a360c335165119f633e81f28cdf1cc4360466b8cd619ba78fc00b012e3c7c31e468f8e2a1a3a36ac7490da93ac60d482428dc31b1437046618cc2025a21dc09708763ac432f4f679dc60d5a7b2ce9d01c605b27b1c32d06a505f60bf817d1e060c447b0c7630d6f1d7435b4f5f8e621a327aec6fb0d8a1972771c74f0d95191632286fa8d6b3b8c35a474f8ea21d3a333c667012d3d6e38387190ed13d6609082ba9eaf0a7415d4f55841e091a7a9c0f108d53bb61a98eed0d693d4677d82b89e9f17cc26586269e9b0a7415c4f4b830a0d327a4c5e90c1d051e0c181469e8f0a8c19a83108ebf1d843af8f029e8b0a741888f438d6a1d843a5860e8c8f03343234f0d813a028c7864f3f853a3cfa7a0c0550cca1a0c04b859b03e91a2610f80971e3e1a22340c7490d0119563a486549e7f0ae476d83109e7b1d8435a4f3b81620d3279ccefb0c1d1a76344869d05053bf677e860e8cb31d6c32c4f119e220a0a048c0770121193e327875f0c4d3cce74c871a9e5b0e1c2344f2b80e601540d28f33043e1b7e33f86858eb61a2233ecf2d0d01024606880908c8f01dc01d808c8c8b025c32386688c7719f4342863b0c8a194436f8f2a8cc7198c04b4f2b9e56018a36ec7490db93cde1f284689e6b1a1438a86de9e6706940f74f3181020a0432c869d8eb61a72797c07d082202d2335c7490cd53cb63a486629e5700141d34f2980ee0242793c7310ce13c961eb839a811f01dc0474f1b9e3619f2791c26b05e53c863ac867c8cdb1d6c33646d98eb21b6278fc75b0cc1050e03c81429e3b061474e4f1b8eb2194278cc6450d093c5e34280970c8a199a0a3c079028d3c560d281ec828f03a40a34f1385023c4604b8f0f8d361d6432f4f0d80860232785c09d0e7b027c1a6464b8c961cf2784c5e91df21892783c39508d13a7603c81468d6717a474e4347883e13e21a2c347015e0d12326c64d0d653b6e76d86b49e0b3ba477ccef90ebd3c0e2f486269dab3b5435a4f01853a3bfe3088efd85763bee3a686a38eba1a8a324c74f0c921b2c1a947018e023be6327874b0c213bde2fb83a308fd3bd615482ce9de703c415d42ff8c0218bc17f86169de317a43084eef835600a2776c64f0d8d3bae22e8ee49dd317d43134ee783360d52772c10108d53b8e32786c706a93b861aa82dd1dbf1b1c355c7610d551a9635283550c921b2a76ec75f1db71d843504ed985360aea76bc11105b93b563b0874a888b11142804ed38c921abc16e4ed18ec21c02767c7510d493b3608884809d97099c11346d384fe06641ab4639871e002c36987590c713b2631185b308a31d7c3b08736888f111c05084509d8f17d419782da847306a411c8226892b0dfc24a4ec586063b0e18b82cc9d830a0c75fc67d0eb21a6a75ec3190c3d3aee02f83b30c060ec275cc3b30a86152c2f241ad814e02b401441ab835606b42f24eb780be10641d84eb5884602d2759c415089d3ac63ac86f29d5f098c2d6449580fa10641f8448f892a176c24741e380fa0de40f144db8826017c1eb83770765135e26d80b109ad0f8e02c80d507c601aa0f1c41107e1073e0f181cf00513ab6190861e9d570c6c30f4ea9835e089a753c60f0a423a963a6871d8eba1c72751c5e30bb6060c0c282f09d4310f422180b49d3f17a42a785911d3b183c3128e9b8e963a663b0875e9d2f17b425186109d2b17bc3084e9388be11840144e9184f616da747c2a3064e0c3a746c1af04ca0802745ce8b15aa12945794e8b8936127c56b4e8984f608ca743c42d08663102742c3a307a1) (q (ReplayFast.packedGroup 6 0x349c29a8d1c99d342746744ccb80ba016c02c8cf91b0e049c6e54cbf80ba016c02c8cbf199604c46a74cbf80ba01640958125197d35f602f805b1ffd33a66be805b1b5e33a466d81271bcd35f667490a1213e336c02d805f1b4a0f1c6be85712115427e184909ea14333a40958cdb80be016c02c8d2519b611e468f4ce980b24284692805b00b2336c0948ce8a143427c184805b00be123c44788372142016c0cd8d7ca143016c02f848f106e223c0cd812b1bcd427e02c909d1a12427484f4e7b8be242826d5c05b00be123c056809b089e3a046d58e7b078e11e442b50a18b263b2284fc05b00be123c72c8e4d1b260f1c23c857110ad427605680a909b9426e6838129199d425e6a890971982016c02c90998242333a84bc05b1aa2016466f4d51a12e049c0968d50a12f356c0918d76a12b049c6eb5093815a026c2244e5d9c9a14d472e5091865e3ba4847c353211b1b3c3b5508b90be066c419508980ba016c15482f2a10f016c02c8d8f1a0a049c6e94ee184961cb231dc63b03dd05e60bb81791dc1421676f8354a107067c840c25903dd00ee01d80cd00d541fe00a801b0042009c83ece9308d941ee0d683b285d310841d9426b84d60ba283cc37907e10cfe0c0825b067d044e0bb80dd0225199e029817f0ccd07d612881f4a0ef05740a050759f5e184a7b2c3211eca05a2839c01b001a3f1c1cd50718e9a41be38e851ea0db17ac306506b88ba41a630385e49d7b18d475e50678c020c0430b5065a07a0aea831c38b0a3d41862e7860ea0bf18747c8c1691f22059a7efc50d1f0e3f7c2bd505d8c0e123282dc2ad01fa0b4a82cc32f06a93e3603e807b1f19415e1b1905584e216d2685ce471a160f0472750538de21cea451c8a30e49414603b807b0b1e077c122504f83a20b52826ced10901412e21685b2a093176c30b4791a06240fc3c3c79109721e1a823ce990c4941162c085830b0a16b2821c5910c4935666ad8d59029a34aa820c74d0d463d5a81fc4c1097621c281ec70d0d4d203e18c807700f60a3c407503b853603d415d503980ee01e40b55037866a1aca81ac74d0d463d32819c5fb1dad40c618d901e8a8315042f2502f8f5212ec455502d863a40b2428c64b0b65203e2c682428feb2144407832d0fe92146193833510a1409e16e90270c1d40b60e88244a05317bc8144ed39da61d92815d02705b940a616e8611204f19343ab50259f1e15fa6e0cdc11bb605346a45023863605a2810c5ef05460aec3a882dca03f01dc03c8168a03b007405181189fcb0c647f2501b872a3e6a80ccd47029a375280bc5ff0c5e185a40dc4c9103540560d881b30bc9023e0488321011d404e26f809d08993e561bb8f94a023095c0c08662a01f17c4312500d88420eda805c1a9044d40267498ff6807f00fc035475f8ebe1d2a803c5271d4a183a7fec05b1ff940162da90038c961d4a800cfaf1d293ffe22e84929ffb017c2474ffb89660fb27fcc3cf0796367a09dc17701ba04ea329c30d0ca53fde28a86050bc9068612481a10456087a7fac41f076d3f6e20c8fda9fe70aa418f82ce847708ec0678f289fe33b3c3654f05866a3c127f6cfed06d53fbe74c86229fdb09842804feb8a0a14827f4c53b1fcf1c2c38d4fe585160daa7f1c1d105993f86317861e8283038c0a04fdf84d208e27eec5850c3d3f6e1bf83b29fb318ac30f4fd78d261ce2451c6a9057112d626684b490fb228c43e4fd5865a0c4a451c4b911453f4e0ef82d29fa3181c1784fcf872a11ba7e6c31703b20b527e5c63509f13f26318861e9f8f18c422085009f8b0a6c19782dc9f8711742354fc185520b427dfc317059d3ef635c8ecf1ead3eee286857a9f7318cc149836a84cf099c1a44fb78c66187a7dac3870a3d3ece07f846c9f63144428780289f5f3b8c1aa4fad82020b4a11ac27b04693eae0ec82cc9f530a7418a4fa785160d8a7a5c2671e953dc60688045011d0e9e1d38f7100c53e96289857a9f47060c08c4fa186ee122c7be4f878b0e3e1a34ec22b03421a727cfc0451e513e0628d8f809f3b0e0c1c085e49f37117423442538cde094a7ccc2a905993e5e20f83b89f2b0f641d94f938806197a7c8c0431e510d761ae861e8b93062c08c45c38b92170c30f45258a0a1492130c261031a3de2137c18d04dd1d260d0821f0e9207127c7c5ad1f1b144c2c04f8b89e610d27c4c36f07493ad62118eb884df09bc75a4f878a1a16027c2c5850b013df620f83b09ed30a741874f4587f2020a7a0c4130761171615c86a30d920d4a2e0c5c50b82187a79ac02707353cc625b813c9e571084787c37707653ae613785ac8ec3162411f424181c2046211ec2410c3a08f234ec2490d3a087a3aec58904851d6e367835486f70df41bd85e48eb305ec32f47518d561a823a4c6790d151d161258733817a00cc118873285eb046c30382ee85db0bb42ee82f48e7f3cd41d347358cde0cf2399c06f1e611cc60378f7c8e5b01547b4467d80aa19f2395c5ef1e891c9e12c8f408e43017c75c417d82ee05f231dc0570c751c7e2008f0e8e330944795406380a2018a09dc071027507b602a81ec810b01bc042421f80e6087a09ec07102790e9e02b83a6874b015c1d243a980ae0ea20f8c05503e107d602a81f483e701540f9411380a6044a1f6c07507d9020e0378082810f) (ReplayFast.packedGroup 6 0x436e3548ed883c3078429750d98e9e3d2286bc593201d1f5e00d87d6a1ab0a2c1b0501380361e12808c3351e8e3d843124f058bea3c123bbc5f10eed3f7e02a90109e8b1054809408580660212693c0551a4d12d630e8fde817f02fc7a243ff88aa12d21b8c3ff06e13fa60c38fe899df00c467750ad8c6642b2135c18904d5434e1978ee89f4703a47d14fcd86063f327ddc5871f75414618e90509d5318b47c1426584ca3aa2868c4b7097a21ba440c5af1101433e8658824a19b0e6c23440038a6a000a865c07100e63ea2864c1bd046d43163a7860e9103161444050c18c3242e682484688fcf1f9c25e87dca13b1bc429050818b6e400c309463b8bc60bca001c0030c7507d60d281f4a0e717dc2f685f3196541c628b80289b5717a46d5506f86ee3d021f6c6330b950dc61b883f307d93fbe2a382e881df03bc74e4fe9883613727b6c3211a3f18c468f4f1986f211a2170c0e105c2046278bc5930c4a1d94357871705b6174c29d4ef98a0a3fac2c98fe89d0301041f2806a9cfb17ac28290710c1d379629a90809bc304b46bd4ddf825e33226d5cef90c4507be33f81ee9b4b19243094d9fa13a123a6cec5df08d535ae078846e9ad312b409e4d4f84f60d5a380c5ed0e0211fa677c15519dd349e03981a5061933be05d8082999f176c23546458bbe11b2042c23101090d761af835c8873191421c4873833e07b23bbc5930a711dce2c9832f201d1c5638a83d08edf33046b483c51ad5199e3338d03079a38fa333c3c7077e34021d4c5ed0c21006e00d84c51ffa017402d805910e61ddc3b98d4f1b3a102c6678cfd1a42336467c80cb049611f43b7820f0cce33bc78c819f03da0b5c16c8d130752349c27c4ccf9b3a13147fe8059078611d427d8ccf111d367602f8059098a3ff402d8d1b1a3a3354275847709f6223a6a7c05f00b6353c86583cf025636826a7c3c7078a41ba693c0ab015218d41a54777a172006c26287771a4b186c27e4d238c6a13f2667c4ed19c921ce02d8059042621cc6678d070252337a439c05f00b621cc725812b1b1921ce02d83c721891dce02f88730ee60f1c670c3c51ca51dce72584d9879e39221d4c4c51ffa016c02c8ce71a423364277847d111d023e00c800d063a0c84082401b811e13641d48501011e1dcc1e383c100b6006c6f081271b3d1cb60d2872c99af06f415f8cd3a07a149a3bbc3bb0b8302b404d85c08ee7136404783a90a02023c02d805f0ee61dd66d181271bc51dce04783cd09b21dcc3ba805f00b6377c0938d9c8eeb158c839477381360eec056844a8edb236413d884a89ef086c74743a98c620eec056809b07520f141e384f708963a0227bc05b09ee37921d4c76d00be049c1d4476d80be016c6d18da5079e13dc6d043a98256378a047c4d900be016c02c808f0eda0ea468e476d90e601646698d210802083c677850100ba016467c819f00b6336405580a9009e18d4318862d0426339c67e81710192092c3b68d1306960b5c0f686810cc61dd43bb87730b623c223b6c24b02e2013c16c835103da1db478b4cd380b2016c1e18cd70252339265cc75f1e9121ce02f80591a06341c1e18d04811f1364439808f0036016c02c8cb919a604a46704cb980b2017c02d83bf075333540948ce2811f026c1dd80ad089613dc054805f00ba016c02c804f1a3a336467c8ce702e2023c65c806f0176006c68c836f0b8e16ec67e8d4f1a4e092c20686630dba3db41d4401b81360eec056844b00360034860408f8136003404780911a3f163430f4873877602b404d805f00b2349468f83c31a4613f4318844a8a6f374c1e28dd089eb0b2430f44d989b213d41dd80ad015221cc1e283c70a6e22e486484df0ab236aa29bc3bb015a026c02e8537219d21ce26c84f5015a02a402e8059219a349467c85371172432426f453799d222fc29b85350c1a1d2c7f788c289b321cc05680a900be433473e846908ba1362439c4f519d221cc45f50cd89ea33a425588bea1471d343518ed890e70eec00d800d073621cc2b18555117622e421685eb0c1e1d4c32585b30b26230a6aacd55025635ca44bc0ad015213822e0c5c1089513d627184f52146129c1dd8059212634823aac5df0bb2124a38ac6eb0ea913d685183bb219a0f1c44b86130eaa1c5427a80ad0136112402d81271b51225e86683c721460eec056809b112e113c837c05b1bcb36a40938de4912f43341e090a319d2156446a83a321a2225c2b188cd0a0a35f446e85e70c4641bc3b150d1878e0eec056809b00ba14d4867c4491c3d433625390cb80be378c02f805b024e368a864c6031af9431e35182bea18b36440938dd4a1870f0472050b98776424a851d0b907960f3c851842b08660eec02f8e750036003443f90c18ac60e6a85fc5d50b9e11fa6abc1271aad42f68388612a17717a431150b9a146017c02c90b909e6338a85cd0a300b2017c68e4ee1833e3b8285bc32d1e05428e1e1909d214542d6164831b061542ce35182b8a163141428f5041a082184a857c1bd0a4d0e9e8558d0280131a947ab40038012000c1d350ad86320a3c1b5509780b6016484b50ab878a0f2c71f50a98ca21b641d250a7878a3932852c58f0c3d428e02f80591a4a0f1473e50a18b2621aa2e2c29b0b89427e2ff8d7ca11740f428f4dcb91463faa6a7c05f00b2))) (q (q (ReplayFast.packedGroup 6 0x1b143614ce78246378466c41238242048c673520b85e60bbc0c4811aa35714349055069a0d248dc8d546a58d4a0ae28f1c09d23c5491635b874709620c42921c41f076504fe09f81669f8b17d47e2524197120c9c590523f865a0d52834c2a920d10bd617a82ec8a6f14dc66f523d9c7239643108e5a8ea344943a88fc4a05717a48158ef0a447488c6b8522f8c0a48c42f2521fa43e48ba91dc32d155948e61bb92329cdb12a473640ed85e603b42f252378c0e43aa91ac5810b4e089a919c2ab055a00a2918c2af2461482e905857ca4630ac401450959a1242546c9522f96660cd4568522d89963172457d05b05a60aac0144899918622bc2638898a457181c23282b10bc93bde22a84cd1ded3276749802901f611aa314c629201e323c2648c9ca453178c1774ab1865a0cbc5585223a4463662742c42d1d09489e71c8e2b06a23752912c32d061d488e0918d12a44318242f2521f865e0cb455e521d8d5e1d9290dcb29099a2c9a90cc32d102548563009214a42f039407385e4a42b0ac41775213853a0a6c55a5211a06a3d22905c50d0b12160420e832103aa08fc2de920aa41f0cb486b4f65816a02247b2520d8bd631ca905c321047e155475750d9a1b242ea904c5891d79481e1848ea8a40b109428052038bc611a2669ccd30571480625c8beca3ff124c2e4848c93c3277425c89e0a3fb298425c8a5ca2d706f48b551fb952212e453c51f9952a12e453e40d181a23e7a8fbc62d20cd0d2e04f809d069547d60358218a3e707e417951f186ee0ed242dc4b910b52a9e2668aa6a3df46643064fb986063ee28f6c1111b2147ae26290d2a3d347441664ecd865e0d4a553c4551d99286e50d81bd154d479e13d908ea3cb423431251e3814213828f0c4c521cd477e2518c60a3bb12f453a51db896e47028eccf2902d1228e4518520a0e3180c2f2851520e1475e25c8c429eb73d6c240475f8bd21d7a897c633225d4136826874aa3ab09ec74884f106ad474e1c3846ea3a307240eb8028a39f3a9c0db8ec4a39b1a4c36451cb88c614548a54c478972311a7aecf5d0869472606585b1049e3c422fdc5f50bf631a2823d0470e6d1bf633286fd09a1471e2668c24a38b2bf41978c82a36306f48d851c3826a059a8e0c4bd13d946fe26484cb18b50f8e26483e2a37b434c76e9124a1db06f487682369edf3dbc2db51bb84f63a448dcd1af06a53b9e77391b79fe20aea8dac4bd17cd46ce1bd839aa3630a6c6e551af8c961b328d6c0b1089146ae23181cea35303b408e51a788c617920b5c04502d546962f88bf6a34709ec2da51a18e161cda8a3c175228d41b68bd900320d9467e14d82dca33b09ec3244f178bea3c5a8cdc29b0bde0b6a8ccc5e90bde17ac58d519782360bb28cac01b10a612f442f5191820211ba53fca7f152a131c5444a7f8996132453f4a73a32229ca8c9cf2902d9464625e84b714e139b625184ab17e537666ec8e6d09e637726ecc4ed09d637628c7cddb1cd613bc73745118a2206d28c6c5ef0bda2b123b6c76d0f95462e25e84b715c9462613d8352a30f12e463f51858bda17bc5795183897a314a8c0c4bd189d45de25e8c229fb3114c2ea91768b17162c7ec508fa11e1892428c753085a21428bfc4cd217545f68028f48a2f7164c2d95179845616d28bbcef308d945d650084b913dd45ce57e84b915cd43b68768694a2e342bc8298e90a2df0e8c3bb4ec9886617c42c984cb1d9145b60de85e922d73d24859cea70e9a174c85948a38b9e228a886c4c9221945a625e84b7186143c607a819321e1459e54984b914f545968b284b9096e31028b2cc81097a30da8b1c4cd0992319a539ca7309722a2a8b0d159096e457e25e8c38a2bb12dc57f515b897a2bba8accc430972320a5d0d159174212e45db5159896e12f45cf4c3b987612e463d515786f245561c28468a2a73a4c2345151977212dc5e1514f899a3182752cea50c194536024839aa297180c2f25149a292257425e897ea293130425f8c40a28f031c77051459d323ba289fd13f097a12fc4ab5143a2822e842608934a28312f425f892ea27f30ec2608978a27b44f462184c1130144f625e84bf12bd44ee64d84bd189144e689c8a73098223f289cc4bd097e23e2324c6490c1d44d62c882710b95171619785c4893f0e8c24f91350c2144de385874aa26b1d4c3898538a26714142f58ea6a2630a6c2fc85d6a25f0a4c1b1512da07a0afa895c60505e53d467a88e9485130a5414451298bd6183a893c1bd224b0a6c15c5123881e3c42890c271047d43c619790f0a23f147c7528ef0a23b17b45da475b8eb61daa88dc01b10bd3d4614d8f50a233180c2a750e18632438288bc139129144568638610a22701f4749846908d60de407d8028a223065449b510f81620d2a886c4cb18ad442e17e82ec9fc30c647f05109864e4002883c01b10cd20ce00d8832a20b065c881c32f200144060118e9ca1ff18b430f4f679ece184287ec5f5065e189287dc5ef0c1d3b6e76d8f68a1f30cb47a48ed51ed13bee7ab8efb1e9143de87790d9a1b21d9287acedd0c4943ce2c98f08a1e31a9476c50ef8be2164c31150ed9d9e0afa863d0c70e9943ae23285e4a1d33b8c30750e78c6213fa872c32d0c49438e7d48edb1e991d7e3af8610a1c30a2c12350df9d32435a86ed0a31d29) (ReplayFast.packedGroup 6 0x8624fbc58d13ed4136070811c914741342e688a2a09b42cc30750038eae0ea27f9c04b03c93f660788fc29e2712a48004ea782023fca4bfc41b07e11c3e268813d0cda1c3a49ac593206d23f62c98feb1dba1c74192873920ad23ae216838b0f2716cc829851e8a572dc419a8b08873b24d41ce88fd0a5625fc2b6897d0c3218744bd879304e2164c184858712f214142da87390e3a147c1c390c08f270c241b1832521ae1d9c3c9856712f114ae1ce8587126a0e7429589790c1623aa47ec935073a14ac2ae88eb0aaa25e2475c8fd0b1223aa47ec97f1e921d3435b85e922d623f43cc892112220cd47a38cb9095a25b2295c935036e14ac4bc8ea712f615744bf85e9200e25541c5855f128d3a9e30e86191d4e25f4789856d12fd3a9e28285f10b263fac76e871d064a3a9c39c897f0b6a0c2492f4f139fd61c343a98f489da7086c7b44de78b223c226b4c32503ce0bba685c7130ecd33a6216917a8e2b1c543064799862e33a23c9c5930a0a1c34389864b0a3e1ddc2d983bd0ae2251a1cec935073a1d343a9874b0e3a192c74c87930aba0c24317897b0ace25e42b6897d0b26435c7f585b5064a09c41b1831920051e4e490879912f225fc3c986b30ac6342c4be47938f3225e42b1897d0f26342e2c9855512f51e4e49a879912f20e743a686a3066a244468588fd1e9a158c4be829d12fe3bec19b83390e963a643a9864b0f2e1e4c85d8d690b66339c8be4d698d6e16cc8be840304fa08ac33083150cda03646b44d0b862e07646744799926a25fc2f4839d0e963a643a9864b1a1625f43cc88eb22d623f41818de70c4a16d4192827106c1379e4bf85e91a1625f4475916b11fa379c181839d0e9a1adc2c8859312f6144c2be8921043609941878325066a2444154860505dd379e2e98299239d1e6649a8d0b12fa25fc2f4839d0e961aac74c874d0d6e1a8c3cc81a306320a2c6f390e1047e086c11289211da61acc86b8f690b2225ec47e85131f4a0c0c7f18f9905aa0a642ee82ad1222010c16d802903ce0dfc2a74ed3926a0c9419a89111d5f0bf41b04de7836e07447ec433b83020cec6734d0b873a1d3438e856f0ab2251c4bd850520c625521cecde712fa3d244bf855d0612159c2b8897b12f2251c28285931da609c410a85b50e721cec38e87170a3e1ddc1c3839d07820ef46858d05082e3aba769cf4912fe15744bd856712f2141431783091da6400c7898521062e1c9449088fd0d523d32801c8eb037a23f418b836a9bcf15b46f34fd992423d3447e4f7788ca124a789c55d061218bc4bd8363064a3b742b6897c9dbb435c7998fea9da70a2c18c8f4912fe0c24762c62f06d5379e7a4897e9b5f0be477a4ce985f23e62673c0cb08063c4a66dc04b04611d462fa8750918717d47698ee8886f032c21b48bf81aa01640c68f76880f101c1ba83a48367089c0d9857a917714342be48b99c1e0b6471c48b58bda3c02194c32906a5217e2f98ed31e9d207e0d1885f103e33a405680a909be1e540d1849b00b636bc66d81270346126c6f34899865e32e2447cedd1ead223625b88388e7f10340cf873e8f1b12dc25f878c90db0a74188485f897a21b241ed04d0751207e0d18899099613244464795834612f444341a3a23622fc0d1888f0f2a22e440f88bb1186164c86c84c51ff9207e00d856f10bd2006801860e8fcb04841aa41a3834622e43cac01b0abe217a0d1c1a31002446c45f85ed0036183c42f874d0ad21c7445a8feb036e207c3ca87e4903f02ac054805d00b60bec15482ed1d8a0d223cad11b117e183c3a6871d0a0a147c1c3874b103e1dc6351829d1fb2175a0d1c111034512061c3842507d1068e88d88bf00be016c0d184a31b45068e932911b117e016c02c84a31af61b0c0d18303107a064c08087948347016c02c911b117e128c66c92631af60304673801b0bda1dc43f28e971dfe44543a585d5034600b476880630902194432a840b11863c847ef8de51e11499602d8471015a02a46c8847509be364a931c05b00ba446c45f84a31b0d194e3298062a23715c488d526185460c9c16d525f84e20d8a77cc5f11df138862c28e209f730c5c7dc4085817a0212804c027201105e60b781788e7f14d439f8de4807b00f40354fe3863a3f8a92ec31d0c3d3d4e7a98f56a4b73ebc3075259853a495e07a8efea36f46dc91f525589923ba2929c32d211d494608a8754a49f0454926c4932486124291bd231246d492e2568f02a4930a7419686a4a4830cb451c42f18bc21764178522d83f206d2906c4b91155469e18d816ca2c7131427e4d9585b23652640d163245a320287ad24117bd41ce30391a69a7b41cc90640f9863e05b40b480f91a7942661548ff69aa30cb487a8f4c9983354466f9099198144061158352a1d70e4c83f4e479c8e2d9425c8b4c9c8f12dc25e8b4a938726f425e89c29c4316942be4df384563da26f8c9d1097a275269fc60321d534f603c80289a6f44041134cc79c6639143108e46846301f4663422f8462388469f822f1be508c669b822b046234f269bcd37045a37c2923c32f065a26928d6c32d0621378620a84de84c70c9c51a425d84ba098c2be4d5f84ba089a6abc09d2359060e0c1811a9a8338946a082311be902fe01a80be998f0de401446c58166089a361cce71abe355c66345a18b42)) (q (ReplayFast.packedGroup 6 0xd8a801c4c718ed3d7e63f91bf19293cfe25b84bb073914fe1d1853e9e0318d418d83649dcb34641e58d1c9da7144c28685728f2714143c94cfd8b0a3eec931857a8cd709443354cdf99fa337a667c29b24ad2d967af82b89123163c29745fd8b2222ea0bec5fd200605240d186030bce17642ee85db16ca22445ac82a3066a3b9466780f1020203fc540902102fa11a41c88c9d1e023d5c0fd81b70d4206d479e8ed29e033d3479f86a101ba3a647818625081e12b43874ee59e0239b4778874d0d463d347728a809e0306dc7d68a8108d639b40788f009f5b0c7c7d64b658bfa400c2f3902b09463a5c3a58ed1154e2d92815c5fd1006400a745c0c71e2122d67108f47043e0da409e4803866a0a8c08884a3205517f680186051e921d3438e8e8b161217f44d79275145a0c7c2ee85db256517f6302860315e6176c25185fd070e200a2fec6050c062bcc2ed921309463a2c58490031e921d4c325874d0d6e1c742fe880388da03c40808a2d116a2ad22fec5891d5a0c8430283970722147c2e98527036e17f43198b0d1006162493d823f0b224152401c8030346089464e45fd8c0a17f456486371a5e086c55a91a5061d484e30290030c062bcc2c48ead242618cc56491a51972133457e52138c0a162458685db242603fc23552138c0a2b5c8018f490ea6192c90985910b6610b45735213834649ec7d2822522253a2e30292b50c06179c2ed8e8b08d603c40808a2d24263bfa95ac5db1e0d400e2aa8c9b0c0631a474b874d0e3a176c2ee86030c0a2c448018a9d063e4ace08082d3036e11b41c38526a00711ac14d8c69094603c415d86a920054ac60c684dea55f100c0c0865e9f6f0c6c7db52ad86360d9a7c9c0c91f254aae18b8daea55316b420e8580a51300bc1e5872ca0ff08a41414f89878a1cb2031d289005a018a7a0c50d0a5d0e0e2a38f951fde15cc1c185870a5d34861bb8d20887705d421d4663880a096c3314f1b8c621402696c37720fd34a600a806a996f0ef47c445459a52151465b4d299a5a04cc69440639e36018a21dc40308753afe02c80d3016939de1ee8f409a57062c08d472d818a018a335c0730e5907ce75f81f28a8b085c695413b9f7a21b2089c1130cd604ea2a0c5450a8134861ec8fee9a33348468c83c51ced34861de83c11a41487e25d8c308c5318942f48628a1eb261c25d8c8a9fa31634146928c9ab344a489b8fd082a305446ac4b83a43e491c3348e7d21e919a63348b83064e2c6a923cb1517a60c9c5be521fa43e276c73e8d779aee2b2c19a8b2c9aef0cbc1968ab693b719a4197832d1571269e6bb89a713720cd44ed4d77a48e26dc19389cc99bf375466f812b1aed4a9e67e8dcea54b487c87a52a395920cd45954fd18a0a14f26a6c12b026204cc6a64d65a4623f426adcd6502a2356a6b2c35102a235921c0c38108d14a76063869ca4774a7412251a5865a0cbc55a514b81aa00f25dac32f24752d8e5b18afb064e2ed28a0cc11097a2fba81fca631eae2cf2816c5f32349242e56984c112153b568a08b90914311748a548778d9e3d8a3efc07d00f63e123c3ce951daa3a3a07cc07700f640b200bc01700ee0084007801f207e1f7c07c878690e3228443b84b710e1228625c84bd11411f7e3f184b90fbd4a76007801f25394a862f1846aa0730c7c08090389a6b34d4869529f80ee01ec3ae529d851a079294dc3871f354a6630d901ea52f01dc03d86190c36091294ac5891f1946de14e91b6a52702940518348a08b029c052807d00f64112948c021001e0e6a0b9c6e102e53e9e18c8fa6924324845b284bf123d248625d84b712414a3e03d807d1f0d07862c7839903c14a3618e81d1047d479619691e5247d4a2e0f38218834f067c0d382b8a513067c0f84f398bde3ce489252878ba60ae21cec39d13014a162008434a507141489852818402086293fc4d509f949f62f7925a8a5714ac64d40978196025a93dc5890a2615f2890c3271d1e0d4c10d9120a4f30e1c3b8527785de0bcc0c480ed20d6046a93ac1bd11453cd693a84688027004c79a5237a46e00a293ac3bb08ba39b266ac05100a6015c66a419d89de0672939c051018609243324f5b8be63d6c313527188ba3f0c2348049239d49be7e1909b809211a2710c33505460c3a697c5131c41054684d81511a5d48a626080849f330bec7cc509b82aa34ba12bc25703e53bb623485db245119a65ec8b2f066a2b32001c40d000502e605c806282e705cc06486689b67104c1db4d899d1e0c9c7764d35a11a4162697cd35029634ba0a8c1511b65200640085b699fb426c09981271b2133366668133024e3622666cccd025233f2936c4b911d149ae31a926987c21402933c0dd0279499680a8226830b06140a1441b883641e2116c22d04920a02931c37d0735497e2968ff28b87170c06b844aa0df0f5c83751cf81c204128c7c09d0162112a88dc011223545ae1518310812f093c04b41ef84a207ba88dc02507354306013802505660dea85dc90f09722432859ce0905b238d282bc3210b1243fa4bdc97b033624e26ecc951128e13244a244198c5a14020c1cdd9231d03a60748182877310641bf83b8832b132c0cd819512613e2e7c58bcb032a24fa7c5c19b03262602693c3c31f1522ee2c388ba85bf014c02a82de83df349c0f750538076) (ReplayFast.packedGroup 6 0x45ac91491b702523f126a9c4db173e349430d8321063a34cc2f783270c1e1d343a584fd0d6e3a64262916b216e241409c8a949a6717bc6a94d2589b6186c7718b9f06420c747ec8d251a6613f426288989a4b2e2452388f19db2150e35084fd1d3247aa26dcb9f063a150c1908ee309b6122469284c511e23f644478915922a12ec5824ee38bfe0c8418e861b08ba3e6c27e92710926134c2ae8f9491e328ac25d88f09aa70a8c77e4cc3998604ac6a94cbb825232ea11ec07704790d1e30d8413068d36d61aa8ee31e91150e190831d0a85240e54984bb1205150e303845d1e423f0c7cd810501c248ac7ff849109a6150a6bdc21b24f535960c98d4d197934ce5b784bb12552e7e18c83211233246449984b9125d246625d84c1173d23d648c84bb1651142e2d58fa482af0294918815689b72acc25d890689132c1c25d891684bf3dd40a1d2f5028624fa0abc6071e4635920a1c3351211023e190831d0c36023c7908fc31f36041407181430a023dc469981571b69050e190831d011e0c647e18f21020a3e6c30d84fd0a02050c24484db242e142c79241439f3614047b88fc31e420414070845d24de3ffc303830b2031044e25d8bc0811f0c8418e8319011e241447988f502264c7c48141138c36491a047cfc31a4a13541908319063a023c1a480ab014a0d1430384d320aa11742348f21246204142f2854324a1023e1908d2509aa050c269861b06320c74990850108ba11a47908fc3050a03c40478105003a038407281131eae1aa435187570d923bc412f893d0bfe49bc2a1921684bf0cb4991923e822711c448c825f1bb636d40898d7a84bf097c991cd13024e366212fc351065e33344838f790c0e097c17b4113865e044a990c92b053a13f4269845d08d23c847e180f1020a0aec07080e50d521d5c99085e51ffe150e2a18f94a643179c2ff8611131d4c7e2ff927108ba3e6c7e1926f1e42124482a83d9020a107c0728720a48f458c9234faf83263eba131c263149135662f58d5892fb12f4260897ca63b0c9c8b552f5865a0c9c48b4e3d832e48fa712ce371c4a16c471e52db86023e0a939d2f51de13d867a38f611dd149be2ff9271092509b692c892e84033a34100826d1175223e44790b68297052c91f5247865a1d7a6bbcd77248d498e196886c88ff1154266847e9e9f0cd47a75235866a3ba28e4c5ef0bd22bea841c4b917c941fe6408c96a01310cc931422d83364b6a05ec0bd04593e260399272886f101421b4cb7880232da4fbc28f13ed02e601580b89a7b182c69e4f2188ba49ba777c021201103b615880ec9dcb161491a4e75880a472224fc5ed093d2a9e2f98aa6824704940914d3d8bd234f25f8cbf11812132c5ff4e73808e3bba175c025004e0bac08c811d015e0ebc10042eb85ce0bac7ce4d1b808e00a40f2839322a51b8668d86e11a8d346e0cf8de51e4219440198f891a0e020468cc2151c551b860cf8de50d021a7c12c81b703ce1b847158219019616c483f8f7a9a2f01141bc839a8dc314d48418f210ca21b840028f891a2d1b8629a90830d0e1b8438f8d17842a341a1adc35906b6187a31dc5db0c75345668a8d19078e0f0c1df8d169a2b39d468a83cd0792346a68ace73079e345273acee51ce90e9e1d38e489e4b0ddc79252dba47e3b8c96d531b85c23e0a98cc58d1d594c5e193930aa62b1abc16d531386364b4a879c33521e54c46344830e9d673acc20a809d09bd4c3e2c890d8a61b18b430b530b854640ca846c5f3065a3d8c84686268ce319c408d4fed8c6a0c6c7f68f00a6130e442345005a00a183a983c0f123854c162c986b287d70fac1fe530383fe442a980c5930be2411a97fc10f02163c7a8f6c4a323d94bf62829062a5f7498497cc7191d1d4bde0c98e9725eb3b8c91f4ee59dca39e23b8c5eb1cfa0e1c894874d0ee21d2a979c1bd1b950af6290903d057948a664b8139131d020633f865924520202978c6030925342e28290ef1a161dda977c5810af609a42d65047a08e16ca976c5930f251a260398688a5d7124c07091fea5d30bfc4e742bd853a0af2973c9e3097a2772896d12d1fd54b966e38d83024e33c2971c62f25c507be0d281eea5c70c5c18282cd21bf177430b44f58bb613d430b448da1be1c6a170c45d1f8611a4024839b004a0df41bb848d0926062c08c82e120d541a615490689dbf3b7c16d4f418b0e3d02970c33513954ade19292b6a5bf0a8c3a352dd837a4a1e38e86a3250e1482821c5030b9a410c2be52d9865a3bc43af875709d24b6296dc4a91de14b66367923ea5af40d477852d5865a3d3a969c29106d54b4600d91070d6621aa669c29d19a548e602f9238a59f3e741d852cd967a066c5914ffb864e0cd45cd441188220fc2204c4091ff542a67c4840121514b2e0b4804302cd4b2626984fb0826123a963c5891fc14b163158f8291233ec40ef8890a58718c47ee4ac595622b12960c581083a41e295fc5850b120a5a95ecc8119493a967528526a5770c9c95cc19324f936be18b8799008e36ba95bc21b061d41d60c99074a56b0c840b350bda56e17a495a8c8b0bda317c2e6929b21794ade2f485eb192212ac2af8c08a56b17a42f5855519213f4e18e8fd2a37346e42da52b3863a07447cc5263885a30ba909c96d098230ba82ac025002a0412815c6190c3a)))) (q (q (ReplayFast.packedGroup 6 0x43e6a68cbb10c1042e7d680c18bc611b2031c58f1d5900b600d80ad01360bdc1a4810b00c6218c027844b0059018e419884d00360bdc1a4810b0ae2083c2af887d11aa00b421280c1112a17b474b84a310021d4c3a5827704fe192c74c85b300c6332c46b8cb90b2e434c199867c80c7017c02d805900c6347423e8cd880c7017c02e805b021e38746d18dfd0222018a087c05d00b6000c23e8d8681833ff426288d7018220ca085c8650abe234a027c55d0abe219a016c01b05ee013c016810b062a043c2af886a862b157c42b410f80be016c7fe8755098a39ea085c833112a3ff426288d7018332e41968826809f15542b48862805b20cc305801b018200b4968921910d500b6060805f00b20fa41c3855f0bda183c3a9864b0e9a1c7417b801b00be017402d805910fa23146cb84a30a3e16d42d985090a0e032c0168d1d19f23364200810f1dc100b602f805b009e00b439686530ca2042c36c871f1b45030642685ed0c1e1d5c367821300be01642c8848107d20e1c251885b1c621644419860f0e9a1adc38e82f70036017402d8059009e157c43e88c50f92365c28f85890a06174c28485070afa209c39f821b062a33e46c380c101ba00b432944818c160d2400d805f00ba15cc289886b0a9e181440988030ff10d2617b801b0ab215bc43142f789020bdc426883300be016c02c87bb105a23342b782130a0a23641a487cb0eda1f3a1a4c83305ee20b43dd856f11b2213410782130a6202b405580a900b6016443f8193199a40641a88589047e224c2d688dd0692164c73848938152016c02c81330252099c668487f8f7615bc29880ad0156017c43f8ccb1bc614d42d68de890ff14c405680ab00be017402d887f1aea35e429a85ad1afd21fe29880ad0156017c02e80590256338c66e85350b5a33aa430c05b00b235346648125197920b62b887ba8f9f216c6668f6f0d92109438e8fb507d11eee24082f7109a006c8838861060e0c043eb87f90536372c0de87bb213e207c82b87d71066016c02c8019001a1f3a240c2f70ad2159c88342f785ee20b4240887f003617ac419860f0e963a64409920f10d521fe2b482f7105a20dc240485b9066016c02c827b199a353a41bc531015a02ac46785ad21ee164c41b84c51ffa224a416c2f7003615bc2b188608903006c432856911910bde17b848090170c9c8808e8e8903006c240880b0ade216a405c4b9114d120600d848110a51f3e809810501ea359436144818ade21fa17bc833109a44a43a9864b0e9a1c74282851d0c1614c402f80590b5e3fac28f81b7070e0bdc185848104f615cc1f4842522f61d5c367874d0d6e20cc40587cf063a1624890882c890344a43a9864b0bd6006c2da848121410bde894874d0e3a141428f838705ed1136056809b08990bde05580a900ba016c23485db0bc60d2417b483780be016c86c883708ea11dc6d34db1864208fa6cfce691b35365e80388c49173017c02d8d9f103d120602f80591cfa12044004805900a39f440347ed9cfa1fb2060c0c101863d9a446c8b91b21213602d805919bd212e080831f08da178c16748478a0a0e8c28f8fe70eed210e8598d969073163492e48339066213241bc05f00b6210a419c88d108e20cc88c8836906720e442385af015a02ac02f805b109620cc29885930b5a210e73f847d1b6120ce421855f106536667348d98909720e44239329109617a4308874b1d3220cc877930ea65315c4419530f8abe210a41cc847223220e441b51199066017c02d8ffd0eaa131488c85711095446673d90f7108539ee02f805d261e446241cc84710664ca441c84a3109520e6316855b09f2210c2128e7b099a20e2994c471112d211e9948846911b22340d153298ade20ca0b5c04902d549962f685ef0ff909a62bd858104d24992545c4bd166d2a06151829d145926064b68963099a260253fca7f15022a2a04bc405012d34c603780751a614c9e7518140a64b181c24987550bc64262718ce790b6238c28e4c5ed239148de19a8b30a13341cc91b4e699cd211f423b8e669cd339a423c8e6e9b1b11d46c64385870a4262991c50d0a164bba1cec4bd09820e72990c4a320814c7e01b8748a6370694128821ea5eb162428d82250af9413e18e904e92fb25f44ad84bf187d1d660388758a29f2b5c58583a315e5097e04e80b1089d050e12f814312552a0654e84cd1501326e8a78c9aa4e313242638bfc9d373a5474d90fc92932f9c2608948a4df3f6c3018490a4a3035c227524788e239b424e8c0e8dc3396c6fc8e531c961b84707522d8bc6117c23091d11f591d6e3ad90d6a45339b45fd84a718cd47ae23a84771b2d4066190895d09720c844ba4f75844a146c9164b9f897225d226dc51b0369023e190808f09b62e7c8a44edf9dbe0d52771c301121d2e7e190831d1dc611747e18f9b24de2e7c82a83d924852e7e2ff845d173d3dc62ff931a9dc7136c04783210aba45225cfd27109211ad619386b52639136e19084db120712fc5cf44db9dc6136c14e8fd9011e0c8477e90bd0976240a792c4bb17fd3c8e5da8b469dc7023c190831d2271354e91880290a3641aa692c32d1b692e7e25b84bd12a5240e25c895489b70c84490808f9fb2023a20ec41d07e1023e26d8b9f1a4a0c9c151808f1dc60c8418e8d5312060aec35086ab1e7a) (q (ReplayFast.packedGroup 6 0x251260ac951097630225f3cbe51012235c46e8be711ba3d2465c874d0d6e45ac256894525762e3a602ccb909ca3c946ec4be797ce300e3a6894097d7253409c8c0497cf1adc8b589511736053c93e4be59012242a46bc897155a17bc46b8b3e97c70a2c82990e097c318d49564bb59e921d2c74c85891d7a2cf492a8b3a91af0404284846f036e235a56ac21b20852a2e38c919a8cd70cd415185e91d363a54884874d0e961d5c78281750d6e1aac367840f1c420b6c7b180c70cd527a613d88768fd340c43f48d228ca7194c65c494fa22e30024a0c60f1e9217bc57048dd91ba2b0446e8ffb164523767918327176a2b82226c44d1f4923662608be0918b043c46247718a0a1dc246aca2513522ab446a81bd2069235e1c3900691ab2b7c74b8ad491a711743e748cf89fe11aa466cc170952302a464c1931a9d23164a284b9128122e648d84bf167922be45384c1097e2f92453c947097a25020eec31d08da1944230845f03ba073401448979236130459b489597da13044a74893925a13045c548918136160a443c46b08de117c1cd804502d921fe78e92ac90f33a74811486b94d6128c52f486797da12e4603486597d212e46014863980a12e45f5486189462f820d1c1a317cd216e56b84bd15a5215e5458b3c90a72e2c25e8b9090a30c9c0cd9085261502a60548c0c909b2fb425e8c0e906f298c25e8a5c906741047234813902629aa1aecb3f182e30545c98ad906ba2992416ce81043120ae0748166904f117c234481fa266299a409c1bd13d1202681c81010fdb1fb42354807a36a302a3cdc2910f350036006907c900b003499247fd801a42623fcc00d1aa51fc60068e728fdb00349164157801a055a3f4c00d1fd91f860068d1a8513003414447d7801a22423e7c00d20e11f2e0068f2e8f93003466d47bb801a48ba3d3c00d1f611e6e0068f728f2b00348a94231801a08c23c6c00d20d11e260068c9c8f0b0034919476d801a22ba39fc00d24611c7e0068f648bfb00348e845c3801a444a2e0c00d1ddd09be006826e84c30034130454f801a3de20e7c00d039d02d600680b48a8b00347504029801a00a227fc00d1d25113675b854e871f0c7c7ee4009832603d40044363a31e13fa1aec3270bde0a7477e872b0c9203c409a827b256a279211dc21b0af9068e25c8c00821f130425d8be2815b1ce48d140ab81361792054c4bd17d1026e0068f80811b00348f4407f9a9e46bc8d1405da48e48a202dc21b0bf901662c4861e809f0c844dd402d90a2183200dc0e10235003645c802d001a481c44b88b91a4600b200cc3c11c31003601680ad015200347cd881f09c2348a006c00d005a0f8439688b8801b00b400c800d0c6a0c6c02780ad0b861402006c019220e00b418d804f001a068c02c830305fa0d7400d87d70ff212a42f7829b1dfe03c411d816c80b3006c02780ad005a0a4c92881a310ca421c2178852803300b400c8303062e01640278d7d0bba08341664019801a00640828fc300b3016400680190156041484b405980fe00b417e9265001a0064055810500b201743fe405980b6016402e87890fc2333c07a810e80bb128c02e407f801a006405581050136013c016828b011a1f2c3d387f101ea151403f888685ef0dbc1c740ab805a0c0c426405d80b60164361404f80ba013c1f0856f089a00b405680a91a46017e7cd84e0809f00b4027831b0b820172027c0ab00ba1094016805f00b6016400c800d06c61e9c3f88105198203d417e801b220e0bdc404804f0ade40ec46a88d90d4e192c2d985351aaa33121b1c0ab00ba006400681051f86207c1b183e987c211ba055c0ab005a0c5c181863506d502ae016830300ba068c84983e110961e3202ec7850e3e02ac39f802d00ba0164181856904321db40db802d0cfa017c02c83e9070e401c43c84c10f351e1638f80ab0e7e00b402f805d00b2068c1f48387060615a410c81b70eda12a4306874d0e3a149c25e88788edb179c84485ef0bd6157c403471f81561cfc38f805f00b20fa41c385690abe1fb43f4471f81561cfc38f802d00ba016c02c876d05fa442c10c856f064a15a42af81b711462324467930511891db602f805907d20e1c2b4855f10091c7e055873f0ad2016402f855f0ade0fa41c385ef0c1e1d3435187850e3e1db23c2c589005a3af445c476d919220dc462471fa24e39f43e443a99c96383c29a8e5a81571cfc02f80590e3e0fa4466855f11aa141401680ab05fa20241d487f1070e42c438d87250d5220ac7ab91310eab03c4229846a8e3f15a439f40ab815a02ac02e805b00b208642b785690abe06dc46c88cd11aa3fac38d8e990eaa202446e85ad0e3e435a3aac02d00ba016c3aa43a98ade15a42af83a911991d5688583251dba23721d4c8d50752236238fc5931b2a3be21d4c02d062e0c0c3ca805d00b208640db802d0c6a23f446e43639f860d8c38f802d00ba016400d87d710ae0ea43fc82fd043221ac40981b725ad0ea61d4874b0d5617b400d802d0c6a0a6c66790330f0a0c949564363805a18d405580a9062e4aac181834d06c51cfe8ca802d0e5b18d4280471f8956128c42b46d9a5420b3a33ec63506360daa329c4c51a45194606082d282170404085450982024a847d64481821a060481443498996396218ad2a105a50bde02e8cbf1ac5) (ReplayFast.packedGroup 6 0xa693c4011a4d06760ba819c9dfb16248d547d7a0a21f5a777c0f1110f0c8444349798712141c28f4937926e066c4bc4ed5885a3a42755c4bb14e13a86826811d055a3efa74dc3930f09396e2f1846108be17f4168493f9cb611a2089c113127d3a561969074821740e40858da71f593a4e0eb804905a939ee45c85fd05a9365601283af1b2939ce13d8f629ce30c0c18b85e308c239a622f808c9cb70e5c1c888b9119d38f68d380e3204530ee8b48c3a9c6312a48ef4e1d88ae1d1a70cc11d209a118423548a7914e130490f4955896e25526fecc45098226126bacd7514e937ce260892683bb07741cb839103a21db20c7c345031d37a66b387889bb3041401483910019359e1c88794980b443460249db99fe373c0968d668cd3276c334484b82020c7c42582cf1b4f0e5c1c88784942327d425e8a1092232dd425e8b568757180c1d5845d122130b6616931716ad365e0128d9588c647fa574c5e3055a47fa486cae9121924469758fc2921b243425e89109b0f12e425e8c7c8a131adc367880a839f0404875850908d611840e74d7f9f8641544a3410f8c16043a61acc3512b612e44b94c35898212ec61a4d7d87260aac45c4d7b91f212e447d4d79898212ec5724ae9897e13045734acb8c0611747e18947075e4baa55bcae909722bfa116cacb16122c541168ab69aeb12e45464b71993a2dc26b2c5e90c49358e74a87570d9e3a6c20791031d9a05d47454d558242440a6a9c3930f1134ce1cc83930e7e41ac22e8cc50f4d11962328cc498b330a425c8c589a3713044a54cf983b6072c3ca4ceb8c6a3aaa66ec1d91f31336e145867c8ed3076c0e5802884c30d9427e82610a011c1e38387690c4d333e18f8fc889f3108c27c4ccd897613046194ccb898223da664c50d245525164a28950998b181c927497b832625ea65fcef10eae1b3c3a686b7065a4b5c6f98f62993b12f45a74c9b87221e2260ac4bd1851301e0088f28892f117424b4c05993631ea601d2cb1e52408a5ffc1b30afd2a7653e84bd15392fae27f87ba930303d44c04be78086091a5f2c08f0489170600a85c09173040c45c4b918bbe14548668b3da13611aa274cef10eae1b3c1aa84e90ebd2b66235846920aa453256bc4ab17f92b062c890e492c7258c25d8c548827104c9674a978d3e0a0a535d1dd152d15162a2850094c7038c0a24957899a42da4a7c3971f65251e790839b1f3522e607e8028914f25bc25c8956912b24dc25d8bb8911f3d347f88f6290bf322c42dc4b91891213625e8c269027038417940ed81da482a24dc4cb093636aa3e7d0fd226a3b32327c4630f9d0b8630182e084a3043c44a885f032d06963198fdc832f043c426810f112a065c0878a6b034a18c46108b99168a2b7c1518c17066a094498c881310b509460878c2115be2d1419a8345032e0c2c71c4197821e2254128810f821e06943278197111e22e448d88a7066a18cc64e48b98c9e3052447c64f1215065e32781a511ba242c60a894f111e22e476a89471b6a065c5318f470d6e300a531c13917fd251e4a38db509da32e2447cef10ebe223c3a687570d6e1b3c8b58dd902722e3c71e8bfe929f23743188c9c928b12fc60848d58c6213f2447cb231236441459e464f8c9e217e0d287ed8c660c6c7ee4653802611a2327c8dd0ca6217c447864f0fda2e442548f0509922e3a3f6c8d50fd925065f884c9099a2fca46ac05d1f8603c4080822d14c6408409491b68fdb0a8c74a927320521d34090822d0d461adc81f91ad063e04048e1464f8ca6223c15181a511ba217c2f786310fda200c5c68eeb1f86292c078864f09f91fb631882a30fda13f426288c3025234d2447c1a511ba194c42f8b23111e2cf49668f12911f17bc318888f09462ce47758fc3147203c427e829b0c9f0aec262864f0d41223e31891630ebd217e42f8b9a90d312a40cd910890bf2d1c42f84a317fa3bac7e18a6d01e234ca42fc2a30bde40a4884811102422ff477f8eeb14d9216e3a881290d491fb631891631e091cae937848e8ca706945708ad9155a2b04329822d15ad194e5708aad158218c44048a251eda23547e180f109fa1314447435d8222217a0d2c1a5180e06949004251820221a43f641a584a2194c44b835d1216305419a89410e9a1adc8b58beb066a25043a686b722d61a8c15181a50976054c15d8a6086bb306456c8a65066a253c39542518292194c128835d128a216c5da8863034b0cd415185ef128240dc65c874d0e96166435b86ab1c423d1c16e82db02f603740d28be6976b2fbc25c8c0890b72b845da8325144a45b44d4828b17c2216a5daca2515c225048b687710d661d344d48adb0b221adc6bd8f68928b0c6c60c8ad914ca235e19a872b260e3bea1aecb3f155a28e45a3916d13762ed4145832517c2215a128c1490ca623741ae89410e9a1d2c35b86ab11ae25142f782a322d60c3c16e82db026a09440bb80dd034a2f945f3ccb922d612b4530916d11692f962f78a6d1dfa49d407892b513d525164a0874d0d6e2b84512916d1df621b44d480f1026a4ad246bc9410e961aac74c88dd168620545568a39168e2c8c35985ef1146466c65c90d724fa19242cb91468ca72f9440488d717ce194c19a8c148ca730544a28653180932768b18cb8928b17bc306875f0e9a1adc8b584ad021e))) (q (q (ReplayFast.packedGroup 6 0xebe2f18e68875b02bc7548acb258615ca174d18f089602cc11387ca815f0c0c0578099252600fc144d01d014e028c26e92a7212a1fd4411881b106108be80e8cc0815f02bc144822e855b193c689428983a215647b2422f815e3f8c2f182ab209e040c70d81d10bba0ba415685e10b1208bc14442e9807e00ec0698e64845f4bac1bf83ad075e4bba072c3b305d23f6c0598bfe815f039410880e50392075c70d8025051208bc96280e50392075c70d81d90606065c0578cde85ab1614772857a823308c47728cfc815f14640128119015e027405882271f0a34bc2248ce11a2908be07281c903ae386c1178211004a0a2608e8cde845f0c0c07281c903ae076470d822f059e0a24660803f013e0274050822709ba39ea144ce1b0126009408c8fa3015e027414b803f068a276c0a18d5b228508be70d851909fe0b1c1f685e50bfe15ca0c7cd130782399a0a2c2972501039616682d501ca35f47a040e5859a0b5407282ab1172051408185e10bba178c18187d70b0a09a41f78497209a135c0c78289045e027c2d3803f0afa099410c422f81260d14113856d045d125e16685e30bc217742c28269092a0b5407292c5032e125c04e8cf2892f046426e849699e70b3415585e30bc217742c2826919c200fc22483a68faf0b3416a80e5055622e42f085dd19e6027c04e80a1044e046426e8e7b0206024c1138303068a337c75f822f0aba185c30c8bf0845f017411792270fad39ee2f085dd092e0dfc1d785ad0b0533ce16a82cd055622e473d803f05aa413466f46c5876e1b146794e7b859a17842ee85e31cf60dfc1d782690ae618647c14e7b9ee60b324c7cc530982263a640c22717e10c5e4ae84bb186d0c0e1818c81062e1b62738c4d71ce11ff682287fc835b14642bf81ad0b5939c62638e5899031e4475081c90606023418b8e7101fa4c2473d44c799024af483f84c718f13a861818ec30f2202346d392029d2725f48a48f23227a24848798c329ccb16241234e619f360dec4a34465804a1192574cf9b01fa3ffc1bd907a8a2b3e6c1bb8946811b0c0c04690170a2a0c5c66e8fb90ae60aa45f6808c8a2b0c0c28a90170119228692183b30b83170424845158a2a3ee418187911f6a15ca28ac7910606023418b8ae9075e145445082ad055639ea574c3170f22023418185151142180c5744d2f9a5e3f6a70bc3a7115d34fe20a844a8c9f39ac1e58e62841b193c10683c107963992327ce611a1a0f1472f43ed8a26193a137c26f07d9193e69f864f005134467ed82e91f75303e83c92ee97db144c45045c181620902217cda91ff23362182cc1d17da10bc607408d86060232169c5e308be22e4169420d9a1e0ef4688408d862e083401f80991ce211ac07e8305004e0aac0464305862e083401f809d052202641b08065013e386c1a68317041a00fc14880991ce20c1423483931f720aa42e08572841b0c5c0d2820c99c33a4c03e83791c35083610687991d42337a2a4c549043108363c88e7108d60c5c70b8e9303a233840ec87910392386c1bc8e710ae6083476982c70a823e942c18ecb20553386971820d0609136626c8ce099e73adc6794ec59d6e40347dd4e1788d21e44738405d9c2e017270dc7852005385e7368ff09b27328c8048433238d33de707812b1b05199e3338fbe99eb162487048919e8208c47c347cb8896105c3e580a7112133ce806858299c3392c6708d0697e34aa42be457f8afa15fc03e809a860b0c5c1828ec485b338ec6c982d91c21006600c8bf08e7b1cf422548bf917e13f22a5c54b1f3a06b49674bf199e633da4a0c94117e249c46084cf399e60ef467a401980320f2c1e28e168033006470d5013882a13f201fc03f00d6040c16a4fed8c6a4b4a1d3c3a71fda430c6824ff1894e128463344d989b234141e18d0289b30f1c26c4fcd894e32827dace711f9a3ed42344ca39fe2328a28bc4cb1c9914562f085150a2e400e45c82ce9f7f3efc7214ffd82222c3a7fdc42b189d3d7e2238e529947319465184cd1ebd3fc68df90031ebd3fb685583bd1a013cee0598f3a9fbb063495880b306993f4e8538e549f7f341c1e08e4a9f6b14b46be8ec28f4f1e9c39f906a9b0f44dc30740919f3e02448f184fa9867361c61984b718793336666895892db25b44a9c953097e12ec6174fb3895630627c9cf93098249b27c9c8e7097627b2471c8e309823e4a471cb4b097624723ebc7d711c5052e931814b1ead3ec60db82369f5b3d345594eab836e228a3b6c33521ad091603d80770489090e2c6807b00ee48ec1214651a1d619441cc876c92db130425c84bd12d935ee7558d7a9f2712e448f4b59969212f45ac4eab89823aaa3ebc4bb13a5077e82881df0fae3f4c87583990f09236646c89429f0317bc307874b0d560a8c19382dd025249f24aad29b1cf924264aa89089e47462c8b9436f86de3c8a7bccf591f893dce2ee8ae89ecb0a342c68f649af335e485d4931926213045ce4f679a5a0ed27b2c23f048e3a34829413f823a04fc08f495589822b0a4a9c95512a51f5e18e905b0fae040c3284937926e064c8888bc287030e041da447f8be611fa693c0c91a4d0676064819c909740e442541cfa072073a698c0711a613cbe02992fe9e4b4b042be438388420e0a387c17b0e1d3c8e1e290a89e2705d47c9400384b2) (ReplayFast.packedGroup 6 0x344a057c00d041e0c0c1838809015d039648884bd17560c9c57740afa0b6111c1a28197015e004c94882d305c20174182846b167a0ebc161854a815f065c1a2844708220c1415640659fb6039401fc0270e890036006856f00ca00fc0068563252207ea032c46f007f00342b7800d0ada00fc30d800d045e02bc2b18065058a0c7400980fd009208c414a860923650a5693f824115d2176416a4065815e012401f82c5045e003430d861d01fa119c032828500d6026404e80a1052a09047ca85cb07ae13742474065860600fc18e80af001a004c03280fd009222e4106c2310e8902be057803f001a15bc30d8831045e00fc27a83030c3a0c7c006856f0ac6065c1a2831d089211a4049845f01c902be01f800d0ade15b4208830305960c7c0818345063a0f9c952820d0c8e082410a806b013a0504057420d860600342b6803f07ce4a942b784110596158c0cb810301fa08bc1a2831d0c3a019404d820c88233e6c02e43e7860600342b6803f0ac615bc0cb831f0c36187479a83e7229608542e58591060a3c2489e43e7860600fc006856d0596158c2b781971e6a040c07e822f068a0c7430e806501360f9c106c4110afe15ec1328fdb0432171c10644118b760ab21f3c10301fa0c0c01f8065013608bc006856d0596158c2b781971e6a47bc3a9871323320c7430e86691aee14141f3857f0af609947ed82190b8e0e9a1f3c5910b7a4a2c29d4383808201aa117c5590019060e0a2846a801b00342b88183001a0e0c1f2822f03f50e0e181803f03060e1c1c1800d072a2e0c1cb861d01fa0d1c0c1800d06060d141f292a6868f4074120809b0162303a0c1c00d0ae20e0c0c1800d007e187430d84690bbe117c280843d08224bba144c103058d060e1c181830183030423681c903ae05120c1c03f0596003430e8303068a0c7418f8f9b08d241342ef8a6319be01a41a383050c8e135c1f38209030602bc14484a312c515d628d85748707157c006434784ba0a5a168c1030f29063e1a383b681271b141c1818e801b00340ec803f0596024c30d857303674124235400d801a0b4404981b3007e186c30b85d90c36187428084fd082a078c97747cb8746128472541b385a200fc30d81b3007e13d416846c59cbe34341e38e6289eb186c30e84f508d10b4616886c48f0b0e6474d4489a55207dc0da42d18126003401f831d0c3a0c0c7698573208a0e641c9878505a212245b188b88d8b024c3fa85728913186c41840c181820b42049c55501250e0e1e683bf1a1d024e01f80930c3a3e340fdce5b08d5024e01f861d063a0b1416583030206024c1a281fb0706004c7194383807e0c0c2ae8ab1063e050c260848883f700fc30e82cb02060c74162809303f60c0c2ae8ab1032e0c7c453904d0a260d141c584891e5a176c2268d790706210c1df888c89134a942d38e970e961aac2858489185a044a285c50b066a0cbc592450b955e0cb456140938a263e3427f85410afa09941138d5f013e47d2006c03f063a024c0ec81d703920b2c30e800d04720aae0a2846c84730e6c88d82310a321f2a006c1d903ae0724165861d1f1a144c006911b0462160428582388367437c1684093807e0c74049855d0c3a06cc16885e30bc20aac64080b3181e11b20d9c03f058a0c0c30e831f063a024c2b3855d13b60c141a288af0206111c36280270a36004c1da820d041201ac0da809f014215dc1f881b28d8b03f408185750d8a320404f80b300d6303c1064575813615d403d857e93b700fc049861b1f050c160a19143227a12fc8d2409381264a841684093860a00fc18e8303068a0c7c081805d209a024c5318cdf00d6034c1048449015d0c1656289db088e0c0c01f8345063a0c7c30e8103012615cc2868f41251e0e4c45c8bff16c601ac10a8209013a05040578e37060a3a1c7e64bff8ae63d042868093068a2d8c0358215041202740a080af095622ba5b1cc0f035f02cc0508bf1052e06bc10c4ac5807e2ac61628bec93b700fc162831f06062fb495288dd09563a4a49fc16d1e52027474e4831a2961402411c0b3221d206e28285391fce14823fac1d91e811f5e5ba8bcb064e2c423e5d2ef016632022bbc09f014216b22bac09b0aee15d405281ac807f202401f47458a320b522d3c5a716c51b661088d148c9f17d431293150ec9169e562833515622c9a24bcb7b19522f44656920f194d0b3e7438304859b3d042c3823104d10b1e27f893e828b177c82284fe807f00fc0a281c903ae0b1c16782b5002e0b321ebc09b0b4a48821d6cc0522750b366b388b8858f178c163846a828b00fc166905b0bc617741558145075a11a449f80a3014e4a5c27e850109c20f5c8ff4145859a0aac2f1803f06060eb4234893f013202947e3855f07ca05121d6c03f059a480c4388da68513135c63384c71ffa366a057d2271bf6352470a8e2f1b821d12032c345051100fe05783ad007e035427d80a100ca027404c8211059a416c2f185dd08d248e48ff84e08893238c48c83271af10eb61d6901d19bd0eb61d6904f1fc6178c2ee810308d248e497583ef9c32337a1d6c3ad0db10fb62c0861909f90ebe7358d13078a399a1d6c0af01fa0ebc234810307da0e6c1bc837d00260eb496183ef0c5a0ba21f7c57305d218642c0850b044d0ba628084fd23c60ba21f6cd7d1f55)) (q (ReplayFast.packedGroup 6 0x229c08991290a0a1d3481b8cb925be491420780df0e1d044e10e866a821b044c08689068227161431881131b6a064c49291290e9a1d2c3ab871d1d321b3c3e78441123a4bf40cb4113924604360c98db4812703940018585199e0434181800d060e024a086c0e500060c0c2c28ccf0226000c07283030b0a333c4848303000603942c28ccf021a049c8b58153126612b465c41538606003400180e50b0a0434093916b068a053c0a992c305923572093c5e91e85043666788f481cb0c0c0728003024e3f4410d8229001a0c1c18185af039e07746528b73161e22f45e488c10bea3a3c1518d890d721afc35b86af0ed61b2493082dd1dd243f41aa8259021a103c74541dd839e000c0938fd104360c0c0ee81df16ea2c442f7822f0f0d077e1818003024e3f4410d81cf03ba08a42d7822d03bd08be74782a30d721adc35786c905ba04a41aa422d800600341838303043b12ac2b7819683bf1d7c7848ef1081e1d343ab86b70d9e0d541a980c7049e0a0c34d81df0f0e0c4c3ff875883bf2ad440e88211ac507765e58b2b159217a47a18e20839f003418381cf001a0c1c18181dd094a065c2b7800283bb2e84274915b03364002072c0e503a31f5c8d292a281cb039425e850a839f12f425b8c36824f202409341c381ba1c3a0a1d1c5176d049e00683070606000c2b7855922924664093860f0e9a1d5c8a188e3121a30cc7c986b70d9e202c8994127926e049c6bb822d20022252093c4ab119903161188468812f0034183898e81272ea4260893c8007024c181800d060e15540018097195e2f6c58e8cb5170a17c40628193038503e628681b51121031691f91e50d92164435b84f71175025e0018303068a003404981d9042e15a42aa91990c1e1d343ab86b70d9e025c60f8b8717ba2c7c255832724fa3a3c1518353033240a434e812719d9025e181800d012615548cc860f0e9a1adc00183450ad21fd42868587052a084c1c3809705d21acc2c888bb0436073c1748db5075e3a3c56e8913095641d204bc60f0e961aac74c87530dd22e5c5ea8acf166221144249037066a3ba415184ab09020b6c29a83d1012e38b2001c303068a024c2b485550fea14342c38295001a085c1038213070e0c1c0a192a5018a30845c48cb317be2c8415185f90006287c117821b061e1ae435b86af0dce1b2416e8355024e04a41ea842d18a50316181800d060e050c9528345012615a42aa87f50a1a161c14a8217040e084c94781dd039e0e643c281d103be03e4001c27b23760d4c7018cfb1c5a1b3406283c50c96000c8d140f9942e23b42c980f883bb4a945cc8bd70b26435c3b3864b20962ea20a1c093039e08740ee8303001a0c1c04985552332183c3ab86cf251e14342c385690fea0e643c281d103be050a10ec1dd0606003418380930aaa07642b487f5039e466430787570d9e1d2c74c87530c964a3c286858707321e140e881df0ca2186c10e89a71972435c6da84c509fa25ea10ec27b23463d8c76685931571074614a82c901fa07420eec3030126073c48c41d188ce0d1c2f2861f0c1218dc24784d3181d070e0e7898a81f3070c07c89b483870cbc0c9875a81f3064c03f4093858a024c181800d060e074407c83bb056a070c0ee88091315077625d8c9283874a940e18b891966237c6568a1f11b62f7c590850504f646ec2fc8d8906a60874364871d0d6e4b7c7f590b122d60dcc0df83f701be18e20e1d2a50512077416182d30be2164c86b85051dba1d8c3b28767208e1c7438b864b216214ec29c91a300720fdc0cf82f7038619ec36b42d39632285c151827b1ec6424436486b7062212b464742c39702272c2c990d708a2468a0eec49716f60774509428997ae2f4456889d91666164c86b8edd05461d8c3b386b70c9645e418741dd93d21daa0e8c2c50126003416980f983a20c742c4905b01f2077416181030512026c97a822509110b4e162919906060b4c170830519562e1c5ee8b1f1cfa4aec1c3919113190c1618182c523320b4c170831505d20c1489491331cfa36d43a68757070e1adc367919106a6031c34e83af1c423f540a78912875f064c4934315959e2cc45e788031cfa4a6c5d942e18606183c3a687530e961d5c38e864b1d321b3c18a82e10a0a147c1c391910226050e1d789a71192050a1d7c35306aa09ec0c988ee85c335dc1704315860645ec86b8d771cfa0fdc2854305901237f2169d1990cd20b4c1828b7f162e0c545ea42d3a33243a41694305860a183c3ab86cf06a609ec4d889c7062b3e04335430590122462174c32d065e2aea170cbd323122852169cbd9143232c43349188858f072416342c58abe024a160c92909822d52156c3911171024e0068307012615ca14acfdb1e5615ea117c5892519024e00682171012024a0fdcc47191102be0fd8c7881270034103820f01263f0c18a846b08de187418e85db0bbe004c22685ab0b52089c83c8f8e81270034103820f015e0c1c18182c305922e445658197068a0a541178027002606d4234821b0bb60ab495280930a8e39dc22686190a010ab62558d7911c61e1c48c429580f601f405180a709c20fb2117c10320b60b4c45c82d10a820de42bd86190b120ba20fdc111164102be00683070ae6003410b800d060e0c0c05782c1063e0b241a28bed00ba0c146b88ddb025a) (ReplayFast.packedGroup 6 0x1cb406b8d3e845f137c6f084230b9508b67b5872c83bb3f0c790845d20aa331408241b59c7a21e20c1c0930a1a060c7a0839307324a3c39f81b5072a41ac73641b58aaa024c2868f4107264a3c1cc873f20d60e540c185870ac6303c0ee80b3014202c4138828b17e23e7c0da8d37204506d669e860d0ea6192c4be85b7045a06d44a241dd81260bf42868f41251e161c11781dd0b0e158c2868f41181e02840ec882c845f024c2868f4107264a3c1cc873f20d6158c0c18395227a08b6116897d0b2630ca116cd3d0c1a1d4c3258dab194625042d9802d1b2507de26b8e591c96394c68383c51281077e2558860833f26244c6895112d6257c21683a30e29060e2c385550ac6067c7a04093812607dc79140939e82024c0c1928f04590776081821c8393476c8ba418383ba3d0428685870bde024c2b1860f03be428c2aa81c901e2303c0c181190166028405885111f3e34dc0b241dd812607747a0850d0b0e15540e48c0f0306046405980a10162144469b8f9f204507de0fb8093251e3d04116c50d02a7054c10ec1e11aa5083625589ea83ef024c2c38ceb0a1a3d042b180030c1615540e48c0f0166028414b830b1059077e2f7860f0e963a643a9864b0e9a1adc00185690aaa08340ef81f714b6268c53e8ed514d9083655481f7148908065928b23164e3a1459741f7a06e016c71041df9492290c3b98a3683bb161c7db41d78b1e3af20dac433036907262c3850d1d1a08040fb8bf0836b30442168c42812725b42b18f41012615542c3819f87261434607819f1f76078c4bf8fca833f105c2118fca832f169c46e83a30cd1024e2aa85630125060e6078119016606c45f840939e8214342c391990c1e1d3435b8c0f01662fc410d809282f348147484081833e02046f24153844a3bf20a2cde71175049e08d8cde8207089479240fd8bda20f2072cf150dbe4c6a060c513089900362f782a3204d000e00182fb0552049c006404582da01140b34017813201aa006c80901ca030400b80fd0ae240bc7cd800d08ba11ac15681c90ade065a07ec0e5001a030430392b3055205e473040c1818215bc072800d028a040c07e8303036a026c06082c701fa039400692b302f20aa41818f990c3a054a0a2c0e5001a3f040e481d70305046664080b3181d0306072800d06060aa406080fd020606d404d811924ee17940fc81448233039400692b302f207740608103060603f40da809b0bb6194c08c846883bb0304081830301ca003407e81b501364acc0bc82a903be07240a281dd0bc9077e00682a925663e6430e81d901da0776300857283b307e40fe8c808183039400692b302f23bd47e0861d0392075c06081df047106be18b84c1173d005e00b92b30005005e00b8555002e000c0bcc1d905f63f0466e87f50ad214340248563251e187418183931172303c050806b035d024e6bc88e31d1e246200bc0930ab2005c0e481d700060394753820d043a024c2c282a9060608b403281df05560b2c07e8fc91cda23140ee86d90b22355c0bc857e845b000c0728303002e07240eb8145041a08740c180fd036a0ab4234421d83ae072415483030c0e1ff417982ef0a32045494985fc841b080c00b41df8736446c1064017800603947e082a9056a077c08180fd20d6005c04d41df800603947e080fd02060c0c0da809b0552024c0ef802703f249dc2ed84690ade0e6a0efc00301ca3f0407e8103060606d404d8093028a00a478c82d483bb34f4305860d0e963a64490916112320cb4314409381ca000c15481270125065e22e846b01fa040c1548f990c3a15d4835409380060aa40728303032e024c00e80a32526080c17a4093832e075c0e480930006039475384ff08d611a415681cf895623120dac0a32526411408d82f0832f000c7cc861d01ca3f0407e810305520c0c2ba815382a607e493b81b50bb611a460780b102f3099c17a4153820603f42ba904505a20ab411c41399dba35a477c4137865a4672049c0030552039404981278c0a07fc289927681270394001813703920c0c0eb81b71d4e0aa409c80fd012641ac04d8099014a4a4c48c8297244d024e48c8d3d0c1a1d2c74c87530c961d3438e8093024e43d2049c5271fd630d47c98093199904e60db8ea705560e1c7e18d3d0c1a1d343a9874b0e3a192c74c852721ea2254093c139024e2de474a89848273260c5bb92f718d504de0018f990c3a03947e080fd02063a9c15483030aea41ac69e860d0ea6192c2ba8c3512323e4c8d18e910b2210942bf857b04ca0ee43704127a41e164c8d189c48227108c977410d8b26468a072c2fb00050116022893e812f0a8c193902881270fdc74840038006158c1818093000603942c28ccf0891024e086800301ca18c4049838f012d024e404800d060e043448a8093001a043400180e5060e16141608113173e2572089c2a30bea138c0c983550d6a34d48f286c90d961b1c0bc81370272103c38e86b70d5e3a64710930b0436134482187111912147c96f837308b5043600180e50c6220e400180e50b0a333c0498559021a044c58d89171f5e44a2089c113024e4aec4778989225244cc3a685090ead049e4c38193200215bc7d94113a57224aa086c00301ca16146678d7906060034183800301ca024c2c28ccf0ab204348cc84e30546049c401916b2576))))) (q (q (q (ReplayFast.packedGroup 6 0xec6a3834f0ae618cc14990ad06b608bc72c81751c5601947258057081608241088e0f1bf2092c398425385fa0174129857305260d8212bc2ff00ba0bf412b85730c660a4c1b083431fca0d6c1178e5900ca25047df8cdf2236046a12bc25306860bf46838dd5025a35b400d8cde84a70bf40ff8e0f0c0a008c298834f05ae38e4981836104ae03a41458d5f0d0636fc1298e2283c3177c0f084fe816b02d421f826f21cd0fae108852e87cf180498643d78ace06ba1eac58719d50ee68bd84e721dd0ebe60c84c918010e7625f8f3081df3a8c077436ba0aa34b21adc6190c3a0daa0e3c2af038d038e18d828b05220d6c0778f1d01c6253c8c9416b81fe05ac236435b85160a4482f835a852b48548cb41578006055c7e18f21052a041219bc3370672339a1b2c31b06860d920d5c2af03f206ac80a84da871f460465042898c6a3c04989828882af1fa40ab81dc86cf1804076c5df0bc603b21b1c48d21610d1e59e8de8852b0ac407082948647004459e85e324150c5e28282bc862b27ac0de8a6c860f3ccc85843058c6210fc27c85ca860718742be42cf859e32847fd8c1c838f071c7ba42fba306329214ac1ff22550a0602381e4847b17a488e408b81160a520f9c5890181074e0f9828080cf01ec11e404d8116074c033839701fe0132011c023055e07e490542f58ec608fe35186b70471044e089857a80bf000c02f40939a461cb420a844304ca061c049823e85d318cc98c423f8f360d9a11ccf57260e21b202fc05f22c208fc254823905ea08a411f84bd096e2b941748b4a85eb08fc25e8a2714760bec78242e99e921d2c355874d0d6e0c1a11fc23900be0ba42f4851d047e12ac08742e980be3d243a586ab0e9a1adc11c822905d20bd4573830716990bd617a805f04720c141814307866a1dc45458f68860b3d243a9864b0e9a1b4438e85e9069e0b4c0a4851d0b1208fc087838b20c610b48258ea50a0620042c885990e660fac2bd423f8f220b4c11f81b703a6071c8038387060908fe16985890f220a2c18d8cf5047e022c1128c9b060b13fc305846d1f3603ec04d82b30bca05f43044303a30e30fa174c05f05ea08e41148a99145a3d243a586ab0e9a1adc2f48a3f066a0a8c17442fb899212f4538423980be072653992750391017e169863504720a2c5f082fb00be13f217dc23905160bd41698be11e760bec0c6834d013e112c396423985a608e41488265036a061c691423984720b4c31a8be109fa1cb40c68443012508e617a8239060506d613281b51d390c0e16982f517c20bec0c6834d013e024a17dcf3b0c6a3f2c1b1873c85eb1fb416942f38a0a127a177d125132d0ba671089350e320b6a169c00305a50b86197919c85a70b0c6bd42d180263fca161ceab0289059610d82d0828b02444538003028a05944af84bb187105960a2816509763d243ab86cf0e9a1adc35182ab123235ec0a58b4a82cb3d243a58e990e9a1c742f482ab125e23e41618589123a059493c851e85870b0c47c414580060512165c0f5264105166bd82cb028a130425c88e30ee225dc4b890f9065a086c35982d18b2249ea136c5130f75059687c832d15a905160a29275098209b4477414585960aac19182d102ca17a4260832d227205148ce92c312010b4626088f285970aac48c42c98b22412a163c21b24490b16930877125f10aae155834f073a254a161d27511cd0b06282916e82af18d47cd927f1e423f0c1c88105003a03840ab8544855702444538283241249d47c94283800635ea136cf490e9a3e4c96e8d7a80bf18d40c6850124d210f402f41c38b0e070a100c0c90875070e05993228307103c0e14173a07a42ba0b2c4c11209054e0b983a4828b2384260899881270a0c13240918aaa018e2b481450306182c04885630c6e024c0018587251e3d04286819f00c60e641c98e6d0f12008c6078a73014202c47cf8e9d02ca03c441941199a5613f2048cf410a1a4a3c0a281530a1a158c7a085870122008c08c4091828a158c7a08093033e14342c38399181e02440588e9d02d2186c0e7d0130a01067e9478f4119920a5a0a2c1451e820e540e74145812614349478f4107260e6439f906b1a7a158c30787530dd20e541c38003028a067c100826d098249645ab426d94fa29b45528e85151108065549259170d0516049850d251e3d041c983990e7e41ac69e81830ac6183c3ab86cf0e963a643a686b70d460e541c38003028a080413682ab05822cdc9078be88583183c3a58e990982346c907891a85572d0c0a5894c84db29a451c920f14cd08065258b2324b224b20a2c2ab0c1e1d5c367874b1d321d4c38986e90e9a1adc3518145040209b41608b5114ee052c4ac42c18746483c3bb8a3b123a174c92b426d96a629e40a5895a84032c9413682c2828b0aac30787530dd21d3435b820105821304492814511fd0b0674282c11be6051614e81448583291497b890084030b0c1608e850402496449c42c19276496459842ab8c1e1d2c74c87530c960b1415588931672483c5fb42ab85820aac21684c120da259a162cb5f12d2496454342c394ae29347428a5485832ecc5d88ce917390ab62518ad6855730a49078b48828b4894196821b02890a5e1cc83930f4d0a5607f816c851309941a182839e3a06d660381b484cb0c6c60142399a46) (q (ReplayFast.packedGroup 6 0x5340a0c1411b6d054606a814799e2371c092c1331c1d046e0a38d8281df125470540e399de358205acdc719e24b9409682411ac1028e64784b9189501de0778d98804b0b5c08880211b46085c8268d1d1bc604b46b94021877602d48f883b51b66009408e842e803b29ec25e8a9a802b4a3c001806519924a3c2b4800300ca067c3b48003251e01942aa8cc90b0e1434947860705fa000c013801508c641cc00e82e701c60b3429687e108d9007600a8563251e119430382fd0042009c00e880505da0ddc092402180521cfc8f9401d8682161c28682fd004e41cc64082e301c5003e17e8003001e01943f48156801f028c31a8003001e00740109031251e041403b8151023615bc3ef839b0c89054618c929e823718d40519031251e003c001801d020a01dc03e807b003e0d040f2811b1b3a160a08dc0a705fa16b42af80170a9101de03b807905fa000c149828b06b205443cf87a50efe1dec3d681bd22da23f43d4855d0f41028e17582fd0006019400e80a302360bc4981904485d70bf4780815684b7096c207833f0c421682163cedb1ead0aae088916311850a562fa82db243a3ba2140c29b065e3b9a130c45d0bfe3e6c235839311424baa129c25304c109ae12b8f3884a709ac5fa856304d62fd42b388d917f22ff45fd825317ee3d243a58e990ea6192c2c986b3064a40b41408b8d200a0ee41388be117e50a061408bfc8513075404842819672094c816826b17ea0a7419682811aa218940db87630ed61adc367814b244a3d8c4a1821b04e208ac4ef858f1b610a061358bf504a62fdc2c8859317f222ec10d856121f22fea135c25317ee2ff48168b3904d60a241408bf885130cb414e850521ae1d6c98087630ed613c438e86a30d6e1d1c0a5851f1eae498c06d837307ee12bc32084c28503215442c825317ee2ff48168b3904d609bc2b68bfa84df0cb469290f924ea1acc65c8649018e05d412a8593224509ae59c829d04a614745fe902d17ee216442a8b8d04d62fec128860f242245b43a68753036e277c17e86b70c960c641378bf9225e4adc4fb426fa1ee164c2d986b3066e45f2135cb39053a094c5fb8dcb037a4b1c4ef4267837a3d34353870d1fd502b696e80ac84a7157412942618006297a129cbfd04d62fe4130822904a6164442c885517f617a48be86b321b2183c12681810ea6192c2d9826719cd09ae2d2825284cf0cb459c426193be000c52f855517ea2ff48b6855d17f5094e2ae8bfb0006297c12989df0aaa49d45fa4257836e0242129c5890aaa15745fd810f0c0a07fc0604017801e005a0a5c6cf0d521afc0a5422f8c1e3d242f58c1a840b490452541fda5c226d20fcc24b10e50116235846f08c201120c4c189003507de242872083eb06a400181e483b30c1c87741d78ba60b1c82141c39f0e070c80541d390ee1d0a0c5c1bd031506560de85248317000c5194131a1b61c92093c547201904961018f4082471b0c6a681250246377a092cd4d197632f2077d1eb1b3d03b67fa8db309f502ee9118cc30262049466840b5876e0ed40508d2880bb0dac1da40238046157402e4023816a02ec02e80b500ca18042b683670046180430b8619064611a407487890b860df460785810162099c14a40e9a0aa041439f8812817701741b3846a816b02d4736820903fe07e405d80ed01fe03ec3ca91f101d103b6237846b23e21184074c1f71aae049a05dc203028902d605a856d00bb017473840b5816a07e403281ff0ae6082405d80e901f603fc01487950c020dec1738cde81d30c844158cc08177082422381ff01d241541da80ba81d303a41da82eb198103a622384d701d225046848d6f025a375a074c4d70a6e1dbc7c580e914fe06544c040e99fa6342205ac1ff0ae607e405a84ff12da03fc30080ef02ce186c30b40bba29a385a05ac96d03fe15cc300846b01fe03ec04d81d90c32185a032c2fd0022019405a8f0705fa004405d8065016a1554031852d08d1038e0ea8be280cb00442b4801103fe019405dc01105fa02ec0eb828907ae004205dc56705fa01742b182cf1ebd0196101806280230bf4032863500221fa405d80e3016a2cf408280e105da0d0407440e380ca00440fe863501c603a61a1854481c70bf43f480bb0c6a3e9c0fc82810ae20aac0d740bb88d611bc2ed8461072e008c6ec406585fa004403280bb016a3cda05dc20900cb00442af8065002202ec17e80b508d603a41a180e312d903a617e829105160bb407480e101da0c6c07f91d881db15c48a48105008e0aaa05dc20500cb00442b882fd00ca08640db8eaf068602d423580f10036135c05d90951a7a183c8638a7e816b176c076406583f2004405a806512d902f693a8a9c8177135c2639094816b3abc13582fd1981019607f8de88023004405e80650c6a0d0445f850080230bf405a80650c6a02f41a1801106b20982008c2fd0c6a3f94302802303fe08640f2925f0022011c0c540b5817a019417f834306820bf405d863506b615cc22280b48317046c31d846c817b019431a82ff05fa0d8414982870a0213f42a7818b260615ca05dc2930ae5019617f805d05fa0d3c16b82570076351c12983410686375405d80650a6218140ff80231c1e02f4114828b1c56092c0e940bd85fa0d3c16b82271c4607d4340869f017a3462032c05d1baa) (ReplayFast.packedGroup 6 0x3d5c72341f7800629ca0f2c20f1e81075e6c285351b4106c622e92ea835b3d3472341a9a5ba1b2439c91d48047182c2b883010ace008a0cfc32100b10676001830a831717bc86241898216435a0c2c56d10c505562b28f9b02aa09820c0c5ef233d022e190808a811317ac044417782ee499a0abc513035905561ca8d328233038408c41038b12040a0a9c5130ae905460218d8a829b0cb40eb41478bde0cbc3244141834604942b38867002a02440ea85550ac6218c117874d0d4604fc5a38b23137609ec05f8555168104fe12b8f4c825b024425a81db0396170a093c56310c504960d18ae115a6159c56f8f490ea6192c2b188630aaa2b6c2c986b321ee06043fd87f7012202fc8bd81b703aa09342188427242226a433291a30e69047608e8b9305ae043c60b862f024a13141d784fd181504964a4811d172602345328c1906362cfc19a82f52469047659f880710c63064196811d13ca09ec7b191b90d96164c3a78c131e92157460b411d98320cb44318229023a305c00186b314ca166490890f9263e3bea08ed0571291046e5858c9f065e2f12085c5050b261d8c3b287670e3a1c5c32590b10eee0ef42d940ef8bf2164c19791e681d7183c3a687530d26192c02dce8900b6468a074c45d068d039e05983f081c70c84069c63700b1033e858871d0e721c6c74c859321ae4bb48778773067616d205fc59322f901a603489b4817306dc0a240b7836e042a05ad0c12299011e2c982c1234216ca00dc3951f9e011c00d40a19c7238d41e38cfe813f17c484740898be217dc63c40878a1e14ba042c9cb143e0cb44ec406983162c4a028c1810679012e289823a8087413409f40358bd6361c29d4033865a1aca017c3d923e100ae9528dce800b00146e3401b820a039c2344005809600146b0812f1c1d00160928cf1000a3a040708f9b03123bb408e40058132027400285dd1b8e006c69c80cd19e200ac0a4812d016a3584154804301d100ae002801b1a72033467880cf1c020544706802f1c22100c6e38175005619dc7c48dff036200d4075809d013e04b405a8d610552010c1138089020900ae00d8d39006a033c70080cd005e38446e381511c1a001404e819d06a2381417280b4803700bc7088dc702a238342778403052602dc037801b086a1bd437986f90cb219dc028819d01060004019802b1e2637ac678820b1c0209cc043405180a235846e3809d02ad01460a88e0d005e38446e384ef08060a4c05b803102aa014470380691eba020a034c1511c1a02841fa90791c1501461fc8f5d017d00d606692e4805f478c0178dc7006a3824245804b85d6383a01ac04b1c0e033469c803502a238341fc8471196e1b6c32c8050805f11c40258e0702a2383467880691c1200bc1b74069891633da025c1511c1a012c2028401033e384a025ce0f00d2012c00285dd0bc60264020808509260ddc39f8f0a810b00141728f0a80d3371c702812519e20104707812519e2034c700824d059a34e40378471000a0a4c0a88e0d013a026409781291ac2360c24582411c121cfc02b836d02a5012e67881331b8d00160028dc6803705441fd8e0c800b021404e80cd1a72371c002814902aa05340a08d60800b033469c81511c1a006c70383f9000a38247078dc701a638040258293017e197437d84371c2604a41ef81270916360a00dc0051c12012c050837707b607dc1d84005819a34e4707804b02a2383405c8e07000a0fd4034400582a238342008dc7019a34e47078293013a349c37b86f50dba19646778d6100a200141d2847108f2006c6c14051819a34e40288dc68173371c0668d390526054470683f9006a349c37b86d505ed01a620d8e0a80a302dc04e8cef05ce020a025c1511c1a384402584eb1c1d012e708804b1c120b3469c8dc700a201bc02b81511c1a100c14980b702ea01a478986610de60494342843519e20fd41fc80d31c16381c700804107ca0792034c05102a238342018293024a33c40698e01049237fc03486f70dea1b7437785791c160dd41fa8407081211f408d8db680d30a4c0a88e0d016e10d41fa85791c15014670980b900de015c0a88e0d0526093c2d882011b8d012e708805101de0544706840300d21bdc37a86550dde196402580b99c02034c0a34085824a33c2025c29302a23834126824f049238147098dff05c634e41fa80851bd606a40c28e07009602e467882ed01c6371a0c2c371017e12cc0a481851b6d0bb6050809906ee0f6c01483b31d76153490b42e3819a33c470981511c1a34849448e0680d30a4c0a88e0d016e10d41fa83f31a72381c0678e01049e01a2028c0511a720b36066814680a301446e340699a42384a028ce1102ea01bc0a88e0d08060a4c05b80510cbe1bcc166843480a30a4c0a8805119e201a427d885c8527054470680a10776383c1e783c9078633c47038e0901a603341bb8d211c0234e46e383b11c2616c4279824f05da384414981750e420b8c24380531b050bb60a88e0d1c1e0f0c70483c91c0e0eec6e38fa105d704a46c142e782ae3582149c1511c1a383c1e48e07079e33c402083c31c120ddc04c873f1b8e13cc06984fb05260d840e88e0485c70544706840300de02dc21c82cd87ea03ba149c09d013e026439f834c83cb0de42bc839b1bfe14b40d08dea833f348470441578292))) (q (q (ReplayFast.packedGroup 6 0x28430580cd01c6003455789bd0642067402191ec801b44a43a586ab0e9a14142f582d30292028400680030ee2289a006c6b7064e3a3c98e926125be003498d845506d205da066c0bd019a038e6128ae310d22d22066c0a10bda183c3a6874b0d6e1aac06689ab25f626f2066c60b00be0b4c071855916a22bac4288c3c817b033416980a100563bac7cd83ab017a3f0c1c380f11cfa28644d88281133d033602f82d3014200ac7cd83ab070e39f44eb40bd8142255450640a1800602f4001916d14e5023e96c84e5216d008670c80211b4501f61008a7280f701ec03e80a5014e409203cd2c30b12012407d815300f24a5482240798092009c3c4405980b202ac0ce40599f8600ac00f80ab1f3600f40d782d303460d146bb8e35014238e41e1914b1c6d00f61bb914c80571174235803d011e02ac00f8059020211740b5807908d203342c480fb02a600ac0748791004e08742b940e98202117423480fb01562fb407482b2805700ac14485730c0602d2015c19d068a4a9471c8cff026600aa066c45d08d2023c00f803d02d601e408080fb00b202ac2b182e92632067404782430b1a026c128914d06f20ddc2bd85bf09b101e603580cd02d101667cd8fc3015617fc775801f01a64a6405a855102a900f6055845d00f23e8c7e180ff01f6057401e85ff1f36124c1bb80d300521fc430c8114807b00f47e1815d011e162402c81570c6e040c1af8f5482af3f0c07d807901fe026c2c4803d020202ac7d18f9b2592055c11282b30052472c607415781563e8c7e192c901f601e407f809b011e16240ae801f08ba1d742c0825d0e56135438f41039f8603ec03c80ff013616240558fa3003e117408185811fd21caa081c08f00b200f431b80ab1e96435201ec28d1f8603ec081858d02ba03fc00f80ab011e088c12380590c6218ac2b1819d02ae1f2403c802906fe094474e809d1aae00f41d341579f86163404780ff01f601e402c809b0b7215ea081c633051e21fa074c51b0205034e047801f214a3dc200fc5710156034c00f805f01d2459200fc0d31f360e5c1c8808f08ba055c23580fb034a007a111ceb1048d055e7cd8395227e03a6069926b1f35034e069822301d2055a111c0d30ae2088c074c08f1a3e3f0c7cd8397072203ec00fc01f01d1088e16981ae82af3e6c1ca88a681a73e6c1ca80d3044644fc7cd83950006023c121839101d3055c07442238ae2034c111916480570d1401542239f360e54001808f04860b4c01380e881a715c404780d2804f009c0abc5890a36088a00fc589003e01ec05281570495093603d824a84470894125411780060aca08ad01517c9031608a81048157117405582af05623c8406280030156178415782b11f863c842c4860708ba15ec2c0807b044600a47cd837720ba124c0828423022e1c7a125c57d083a1602061c0c304963b040fc40ab9f86181c001906b057a02ac2c4828d1e42054a055c08f08ba4a7c05580ff04990af622e80fb022a11a2126c589253e41543f88be70209045612681150c0e0f647bb424d800607742aa911a8477389c71a83511ba1089e3018d9484333df42ad8f9682e705cc8934061861201820d9c1b30361079e81e90b083b33d5c76c89a4836741541d9924308ba170208ec5130a8e12542bd40618ada000c03082ff0366089c08e806105fe06cc51a824d0c5e3e0c5148a730ae228941d180470476342a0d9c57103660184539851d059906ce2b88061049a06cc317855d1f060bfc2b38a83034604c608881d8823b000c0988061049a06cc2ae862f1f060bfc5188111023a07661d184a10042368c8268d72826301843178f8300062a1a030c06105c504762b8886280c315b408e8061049a18bc2ae8f830ae2159c8f881a30f9631b208ec38700c206cc17f811d0ada04c466b89b2826318bc7f2411d8536093428283870366422c15d4061849a06cc171838703b2018409890b080c318bc7c180610ace04741d68c570fd212ec4b2411d8c5e3e0c17185710ace07642d7811d0aba47c43e5824c80c3079c126806121de1d9c32581d90b2616bc3178f830ae2159c08e904b184d079e126806121de1d9438b870503b2164c17185af0c5e185c2f3855d1f0615c42b391f1023a14fc1d181e70eee174424190b31c9e3ad472641d98ae201841718387049a086415e81d904764bb215ec62f1f06157417191f1049a0bfc09285670f962bd210cc56700c20b8c1c3824d0c5e15747c182ff0432141485881d925da1c6c385877709ce453a10cc14115ea3b2458440618ae20184171824d036615743178f8305fe47c410c82bd05ca1f2c63442e585fe18bc7c181b30b5e018410c82bd0866129c7af42bd84a63044088849d1b2241346b642939cf23a0c29a8e1e843318bc30b85db056a159c14940618ace093417f8b150a0a0b8c1c3862f0a3e1c6c38586170bce3e0c57d857115c20e8c29e81e70e461bac10c824d0c5e3e0c17f8afb0746018425083d284330bfc58a82bd036e06f410c828b136d0af617f824d162a14140d982bd157d0b8e31790b8849b09342ae8c32849b18bc30b85db0fd2093415a85710ace2b62126c0030aba09342b381f707760b3631786170bb60a4e3f48ad884c3000c542424d8ae2299a11dc4c5084a3f2a0d9c0f10c5e06ca113c567145d082e30280c08403) (ReplayFast.packedGroup 6 0x4564e9819b1401040e2ae8a8e81ef128466c8d1d02220e8c58040e39522281c93a8c8681bb44947d640d3923e13045a5407992de1304618402d94e2130447d4021805a325c0108571181100b603c802d1416034c93a8c8a81a7008460483951ad6095c0108c09057e1aa43ab860f0bd6154c648402d805a008460488b3114606dc0a2804d019f009c6f440bd805e0e02016c289191500860108c97000602f485e86110e9a1a8c54a802d191602440db8f4d16dd00b60148003152a033c07980f70042325c05e90bd0c221d3438e88ad1872228c97e838b12f206ec648863d0ab21cbc64a842d005a420438a824f081a168a067c021192e000c05e90bd0c221d3438e8a95222a3bfc0db85d30122322c8318c388043033c069855d23ee317c64883a3017a2c1c088802081a7000c54a85671916037431692db0aba2c1c648829b25e6034c50540dd990601845e0819b0ada32542198f6f04f6282c015913c819f457c64140bd817a322c2558567192d02f61dd851d0956129c2508c971906058462f407980062a5203ac00302a901ce2ea8f5a80e317d4808406f81e20112036c0cf005301cc03880bd00521d34037860f0bd621f428985ed0b9e3d24036889b012206dc3c6811716ca1fca039c071017a00a43a68f4911a249d40b54071817a00a43a68f490fa202f4014874d00de183c2f68f490156226a037c06f101a02f4014874d21f501be014874d1e9202f2014c06f0d6e00a4038807300061f4c7ea87f280df1adc86580bd056a03743db806f11460a24081406f8d6e432c40b80dd0f6e02f415a86d100da01d403781b70122051408180e9064211a41c38e7d07fa21f42ac8e47105210b440a839100f211aa06ec2b50d6e1a4c05e806f00e6432408b8257020500a605e80290c1e02f42f4816b01ba02f42f4882e81bb02f42f485ed01ba3f6444d402981c600a408a80bd00be055c90488b7097a21ea0abc0bd0512045208bc06f00e608da08ac1150f661d3435b80730fa238843db4115822e000c08a41178e9a1a4c039806f046e06dc35b90cb017a017c0488824822b02f402f874d0d2601bc03987eb1f62024405e4029817a038c08a8029001e0282014c74d01c6045435b81170e9a1adc01490cb2412391a014c74d0e3a045401492090fcd05560558010805301b4038807500de36bc17c82a90f324aac0e681b71fd6148443e85030c0a17940148dbb1a86057499340298c0a485c1c28028822f1474038806f00e61edc86587af1b5e0be43cc92ab03ea34ec6dc907702ba3c3208ac74d002a1adc0018103a19e1faa071c0bd01c61d347a4884e81c71adc0018176817b045408180e30179040e0ab81170206000c3d74103822e055c05e8103097e1f1a081c117017a055c081807100de064c07a815b0cea3b3c81d91f70f65045e0b480bd020601bc039819301ea045c876815482d3000c05e81030ada1fbc0c98116817b02f40b480bd02fa05e43d1417d817a01bc08a878302ae1de403982350d223cf4865878082f3055c05e8779020601bc03985630aae1e7443e90c9037a141484e869482af02f40ab88b109761eaa0bbc7d5219620420abc157097613044374157817a05dc3cb81790e12055a0bcc1030c5a02f43c7807100ea0ffc069878a82af1af40ab4177817a12fc25b878e82d7000c3f9416980061df20abc0bd022a01c403987811faa1e0a071c4c1106902f605e88a901c602f60ab80bc822f01bc0398116817b434405e415f81d211aa0abd057022a000c2b881570faa1f643d787dd02be15b43f7415f80de01cc216823504f63f5c2db415782be43fc0ab81690a523e6a0b4c15702c318b47b8415782be05a487f8157102a20440b086950d321bc43a181631052162c4408557104a4bf443e41638c5a05e20b0c06f00e6432441282350ac620a20afc1610c5a3f0c7cd816302be14040f18d3082c305a40ab81611032128440a416980e201d43de87b721961af438487c107fe1f420b0c1570aba205440c807100de21f40c783a31a9605846e1415780e201bc03990cb21c61aec0de869702aa08d42b3883e82ab15b42b388ca822f08d48e68d4e822b0184081c8a901c712e444440dd9f7a432a05ec89f097221d204bc80f00f5003604b84bd0a3a182c02f80bd05a60164190901f01d211a41c38e7d0b124614723860f0e9a1d5c38e86b70d9e149c0db800d178a4484585400d812e1474006860b00be02f416980590642407c07484690026446c12891850c1e1d3438e90630a0605f408b85e4817b025c050805f001a02f44ea89af13c617bc1c5860f1cfa1d343a586b70d564bec72340bd897a025e050805f017a00344ee89ab13de17bc307874d0d6e1d2c35584a50bde27444de878724c24c748848097263605bc06e868d1e4e0e7205ec00d0a3a182c12882d30642407c0748b3d05a6182c006805f0a3a0164190901f01d211a41c380bd094a004c88d85890462026c2bd85810b22086c081849b05e62eac0718b510f0e2baa071c2d3033e017c30580e282072e745a4878715c503a6230845f004e022c01440bd9cfa017c169860b033e038c61e400d80be2e8405e80e916b2003425e80e9017a0b4c02f80a10c1627e42c48ead033a212c539877101c6318a074ce47019a3c8a071c5590c6d03362518111012d003616980bd00be)) (q (ReplayFast.packedGroup 6 0x4e6018862d115e00c4317862d0c36215c0568852819714142c9900f0eb646e498087630eca1d9c06380cb09e21c7438b868721621ddc37d83f72509020e0b1812510c6020c018814125e606f414c829d155a1804180813882c7000c09288630b26020c2f88031144a28e407282ff1495039613d92528107039406c81a3000600c48d8808282970fdc10041258ada00c2072c03101de061206cc567006102a6018800301070184525404f8b12020c01880031472265c536856d009e020c0018a4b065a00c4431827b06a61b1c74c920f0aba299a041c0830b0e068a041c031030a162404189eb009e2e6c01881a925ba304439c81628107013c0418b8b00620614041858901522772056c32d05ea483a054c0ad0106164c018855d17d1020e0188185010612f42c4803101520c042ae80d901ca043e2c980ac81cb00c41f38c0c81b300c41f389e2815316244f0827b037a223c2e28aac8107162402786190062273c0de855d20ce2e5446e8edc809f0184018c8670106068c02780030062028441b88a3036e02a431b8145033e4b9a054d141021e0bf40d18863000601443a68837114606dc0dd80a10d6e1a8c16b8035028a215c05481491eae07fc00280e503e23da47d4867f06720364336813d073a420a018c8670106043c007800323fa2ed443380830346043c028874d24ea052c35b86a302ca00c44e7812521f200cc0938513043616441814165821e05945c584b9171d059619080510e9a1adc3518127166e12e459d414b90ce020c027810f0006218c0d1814b0466254447b892d123600d487c803302ca252a119c0030982297416181a28297219c041810f00a21d5c0d18003006208cc2608235132e27ac0a589ce846b49d452e423391ca49d447b404f8106219c087804f1189049600181a310ce1ee44cb89eb13ce00c44e785e90051013e43380830ab2013c09280510e9a1a8c0018233110e03c403e42338006068c433899713ce1dc4018404f809e068a093c32d047104960d1804f0141020e4338003024a08d409380510ea6192c3a68693010602440db805b046508d609282d70a3a050443380030512265a119c015149504962b1800310ce218c11a81250bde08cc04881b701d508de3b98176824b1474092423590ce000c28e8125046a1d343518237012206dc8928836846f14740928091036e44945258a5d07aa332a11ac8670006147487d81248467219c28e8003024a17bc307851d000604943a686a3046606dc0ea82ee8467024443341db83b60242117c0c7031d075e0eb8dac844732a48fd8b8514360c5a110c58707d5080e723930b18c107e60018a6a835b0a6c4614179835a29ca092c125144905de87e90d3081e0cbc14d86cf0d5219341a98355224a3b1c063817502f1018e130806318d627f40de8177176207e4638827b18e6223c5ae41f98ada018c63589fd0146000c93a8a8480c7159c031417780c2028c0318c6b00be30540078c6280c7028c0018a8504d62bdc028874d0d46018c7a68b5c80c706dc03140cb8be2164c282870d0e263fac0fc853a806b164c28282d700a200d487b80bf22661acc3a981f90e26192c340877722f61004065817682b3202c89240878726021a028c15900a23d2430785ed0bd6157c639415980a23d2415686128107006404840519f360e1c7e180f10156183c2e785cd1e9201440418a150a3e1c94354800301560aec4d140839e920144010800323f249d442d40519e92406c010805109722fba028c4ab0c2500c64dd8003168a068c5a3916d147100660db82230d2a1cec02d928f24ea16bc1148019043608cc11b827504fa020c21280310ed208840e14031802a06dc1118765199208f4307874d0d460ae415f85d3053e05640188050810700540e5928f036e088c39d85b30b2215547dd80830ed21f248aa408384461cec664823d0c1e1d343518f4d165e45ec59a4051802a332411e860f0ea61c4c16b85b107f6020c32d86570d0207b429d855517b221046b281e321b100660db82230d2a1cec02d8015251e49d416b88bb1f0e16442da85b304ea09f421282210ed2332411e860f0e9a1a8c15c82bf053e014411b83fb02b200c4041865b0d0207b4296801880a306dc11186950e76016c93a8f87117616442d98425044216d413a8050803315a40a08fef0422080c00c422185ae0dfc1bc8569041e08441d3814080a300540ed81cb0a1a4a3c0db82230eca0b5c3b48cc9047a183c3a687530d461c4c7a682b90ba60a7c110868b0d1a1a043378f150a7608bc6b2805121b108be5f58bd884473b3c3a79061057100a6014826e840300a431c41f580523cba0f1c029255d073601486fc834b00a4331418f80523c7a0bec0291ce905e60148ee082ef00a47ef416b805218fa0b4c02906190586014866482bb00a4330400b8052002a0adc0290c79055e014872682ab00a4788404f82ae05543188003009e0c540559319168e094c1658950809f16147e4815502ae06f42ac800f02b618c40a280290bd2067c02787b913ce09bc4e741578ab208bc3a58e99001e000c5338a4b1cfa0e1c7cd825314c229b44ab8a3882ab228c00192c302ae15640aa415b8ab206dc00185851f92055445181578c16000c53689970642482405588f7149621ac102907482ab49d440f40c59e42031208bd23717b9) (ReplayFast.packedGroup 6 0x5402d8bbd1606162400c8c87002200842f78003152222945b580290096323202dc0150022006c06e80211e921d343a586b70d56016c93a80c113a6036456380e7260a32e48cd871900563da490d40e7802a1b0456340d98036005400880dd00b649d406089d3107600840e38b291df603c404588ce8183004406e805b24ea008406c81bb01821efc4e080e59e921d5c367874b1d321d3435b926321f2349485b8f63006605ec12a80c7081e1a22060c0dd0022008402d8f490ea6192c3a686b70d46006c1908589024e039401a8b4b16d207fc302802b0abe00c416480c081cb00440108f490e9a1adc351805b00360c8409387570e963a6411b8ab280b700440108f490eae1b3c3a686b700b6000c00a801b14a20394190858901ce28ac8908a3c81cf037401080e50b12000c00a8a51002200d451e8a8f065a144c0ff8605023a3a7a072c015000629440088f490eae1b3c4cd827b1ec628f206ec0210032000c5468015177200445b38083865a020c87c405b836e016c06cc01100323ce44518aff00a21d343518f4d16cd016e0db8021000600645468011002a29442f48f49200e1d4c325838714e21f8c00d83f71d2211a4074899a8033000c00a80110512016c5de8a5113a603740db80191e722b1a02dc0110122004406c805b160601443a686a300062a440db8f4d16d5016e06e81b70022036402d80210bd203ac00882892422270206ec0910021016e14480031456266c028874d0ea61a4c325825700b50366010801100060cbc06c8a9103161b2c1aa82570ea204a47a840d98022051c0088289000609ec135899a80f314342c3824b0ac6402c07381c2802b005403c80d918f601e400a80dd001e2bfa06ec01b002a01e45b38003151a0044010831b11ad036600a807922d1012e7a4874d0d6e40dc0258e2080f3004400d831b00be0bf403c863519b63fb41b281b480f3004405080792382280203cc0790022017c00a807480f340c400d4015803600541ea81f6802b005401080111e921d34351825701b9004603c8b0516da008419a801b002200ac62e832100062a4c14e8039047e1ab203cc021002201e4018801b005603b438580d901ea028a06cc01b00563174190916501ca322416080d881eb2db4008801b005601e40768e9918ba17cc8b2860503fe162400780c115822efa076c031186e0394644871b0e6e4bf4051855903fe324c21685b30b22162410540798036004404588ab019d00460018a9316da0a7461b84bd01ca322400d8149141206f401082b90d423a643558f3d00f2004458240798bea0cd491a80391e8e18940c182dc802303b4010803100062a4c0728c89141206f45b688ab01ea0e1c2b78f9b1926004403c40f580062a4c0728c89141206f45b6829d22ca0ae4353870d00420654051800f0ab201e464940ed986e0394644838b00062a4c50481bd19a62db2072c00316da1554051856319262a4c072801b064245949048bbf015a0082072cb6d0042006c8b283d5177e28242b18c93186e03b421680310aa6028c2c985f101c903b650485631926006c8b283d5177e09ec0108b6d03a63a4203cca93177e09ec447402d885a00c2012c7570d9e1d3435b923f1ec64a74912401b80060094018802d028a006c03c40b9837a44b202ecaff0ac22c0a016c1af01a6009601281af005a0a0c07a90bd095602e488a402d805a00944ba800311f61554161896e805b00944ba84ab005a25844ba897100ba0b5c1d1813909c642f4308874d0d461c7400188fb01da25bc282906305e6356412c81a703da190c33f40ed80ba000c47d856312e602440ea801911d1017600188fb024a01e2016c02512ea42f400184ab0c221d3435188fb07763f0c0ee80f11db2243a012c139005a0174499855d12e20094754856712de00842b6830112e6042c487402580ba258425081390776157407689710746392c0128ee280bb052c09c814f00ba18b423585db0c2e3f0c1dd855d06023d9c8d480f680bb053c09c814b0c5a0eec001855d02c6046402e80f7a3ee18b407b802121e22bc458084a10746185472540f781ea185c2b682170ace04c401090f115e22c0458180f7108e0f2c023413195fe315c0988c8482c717fc96d81b2829f00b448c414b829647dc09c414b8ada000c515802d14a22a442b3855d151a2a3c010810b82161dca0a0c0c702a9034e2b88030805b00b403081af004205140db921101a500b6001802c8273240c909404b8b22012a092c26b121d01e6169807881bf315c2b08c5a81b34b0c64940cb80062a82054c2d3114d020e2f486b31df648443248599006e08ac3a44071818e05d40aa406d879200c201cc5f3066a3b5a018c03100722192027c00300c900c62ae803080732ed401c81250106013c0188003132e15b406c886303463f845258205019500e609c81250106013c01880390ac2218c2c9876d00e21d8c3b580030d6e1b3c4cb80a9247e0754890814f064223da01cc031034615b42828335010617c443185930eda3b7478b930100e21d8c02a81e925be01b41b980df0072052a092c0310ada049409c88630eda1d8c38e86a31eae03c4018846f0ace0e1c85881a28273020c4dd889710ae415c0184125827204944314139810600c409c89a925d2020c09c89bb065a032c0a041398272067c48590670061)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc009407980f249d44dc85590ee2275a03fc0a11be101e600180398ab247e401c80790ade1474018801309560e2c0288e7d223e1d343a58a430b0a1adc74c814c80f316bc4cc87db147629dc1969129226639f4692807919721acc0df81b903220664220840f0b3a00c4012815d07120a9c0b4402785a6000c8fc802700a247ec3a9864b006a01fc018808d007201443ab86cf065a46240198998811b264c51b8ed5147501fe01c8029006628ea01cc033149900a602887570d9e0cb48c4855f133d009e40491fb00fe17a40138991144204dc51140278bd247ec013899305c228da013cf490e961aac151806300722654013802880ff292452d89a3146a09ec1318f811b49009e00884b90a3a004c7758f9b07560e1c73e802680f3478465c4063865e00440c586b90eca492c8b5405d83760392025c63505162f8401584fd031a08b2023c0f1058d01160198b9c805324c41149275149e0c7c080804480430e4c03c40198042004c29680188043004c9478cf900330244009c0030052004c7a4874d0bd200640068033008e012c44c832f098a00844cc919d00b723548fd404b944e4b744d54047806600a40098f490e961aac3a686b70d460064169802b0642077c0238a27024e2aba023c0471f8a355476c404794de033451d403389720042013c9f124ea29da009c0190022004c15686130e961aac25c8c2d15dd004e014860b05a600ac7e18f2101f6004a00cc011005200c416980190c16016c08080ff01f6009c2558013231a4134306874d0e3a1a8c01992fd20c6174c02e804b08ce00f4023405da31a18343a586ab0ab2316456686692065004e7cd8515128e365c00982310a32180c16a8572808f00a400c860b0ae64bc48c6804680970b4c0808f9b0095009e01482d300b6182c00685891eda01ec07480ff01f6054c015802702020acc2f2860908d208c42a0857a80b7000c01880190052004400682d300b616247b6807b02bd016e7e1804ba31a12ac023c60d0e9a1a8c25c80339586293489389d080530064018860b068a35dc0ce84ab1c7100867a4829b065e1d343a587570d461aac36781811eb20d5200dc4cd0021006601884ab00be004442d801900be3bc400d90dd01e200443a58ed11f8612e45538c268037017c55b4019811a017c6ba4015896e00460088567003602dc0188019002200542128419176e10cc2b68bbc802b006c00c8021002a2ef2010c01b00322ee401080c117750086010801b016e00c400c804725da4a6c5d6401b80c2004200cc0030032004400d85671519006e00180190022040c00c80110ada2a44010801b0312034a00dc019065a28f200cc0110aba006c0148019033600840de9249006600545b540338032006c0d480298032066c00d822900420044014829b065e0a0482c835d01e21b1c7e18e9900c6435c06f4029806600640cd801b0042004402e8b010b2601fa00cc01b0042004400c803300b600a457e805d0c5a1544580804b0e6e3a648b190ee80b7006400d82290042004414d832f0182016c316854305563b640788fc300c603bc06f405b802231ec63e856101de31fa025c01100ba0434580401980b60054010801b002218b402580190aba006c0108b03021e2c0202dc01b037a008400a8c7f04f6223c723402980662bfa00dc05b003600ac014404385360cbc352402980520ad400d805b0642407c00880230052036444e8c550036016c1908021069e2bf40a1829b022240cc46186ad0c9a1abc02184cf0d461dac3658ed921fa0d4c1aa80f102fa04bc2378123050a36a206cc02101b245dc0cd84cb1a6a462a06cc029056a006c02d8321203e008c008405b8052008415a834f00221f0c500811500b60f8c69a80231359016e014834f022a00847e180f1236e2702014c02900b6280c00880210182281400a8a0701a6164c28288eb13d903062ae8010816f15c4008405b802218b40cf801a8067006461d80298ace004200cd1f7002100562b680118042006400880150ac602dc7a440158032004400a80330b0a17a400d800d1eda333c02d89d30f7e27044cd80290ab2281202dc05b003600640088015006616140068ccf018228ac1518a510b5e15645479129004a44ca060d2750021016e00880150066006400d800d0b0a333c3188ab3165228f4025c543224d00ce060804b00320054008801b0b0a00cc4e9916d0142333c528403380321614008801b0182156402585e9002a00cc3df89c1140a3494014899b199e0452019c0190b0a004400d80c10ab201443ab86cf0e963a643a987130e9a1adc16b85e90b5e05248b680a1199e28f45478d251ec600cc85b859b2266066434e817504e6016a060c0c1002202dc02840c18ac6006205bc74d0d4600642d780151772000c5b38a8d1e9a0a74012404b802201443a58e990032005400d8321009600ac05b8bb918ae4b0c63d92d516cd02de00c801b06424b0c060801b00560044028874d0e3a03640088019003615642f48c2f1c8e31f444e802925fa44cc53980b700610366028874b1d3212f45a592d51845030600c801b064200549618ba080b70cb491283130ba60a9c152813d0ce63c9c37f815702c2167c02b853c80970a2400840198022000c00c805b01c6000c02d8a91002a2ef4008804b00a21d345b586a3053a0ae401280208097) (ReplayFast.packedGroup 6 0x1443a686a30016000c6bd813f11c5002e014801900a2002c015845d0c0e06ac010800d1f363c844a3911b046200fc0134021801600a400c800fa51e332414b8f9a801700a4018800b05120244286855500423b140f282210ccd002e005805b004a0042005c00b00b6003c9618029003201443a686a301962df40318eef1ead003e02d800b064204b4013885f005200642ac803109560c84028874b1da2019401a805f00520064007800300162f3401c8a9e806b003c001800b150600d44fd4065805200642ac8031001612ac028874b1da22d6c5bb805f9dee0042013c00b001e00a400c80510ea6192c018806300be01940138b2d138a3b545bc4065803201443a9864b0062003c001800b23f6267476a8a52804f00a400c8039004d017e014801900a21d2c74c874d0d6e1a8c007800300162e8c53a8079169d0096014801900a21d2c74c874d0d6e1a8c00780030016009425c8ba300f229d202dc0290032014402d861d06420034048928f0a1a158c2aa81db0396320427f80b3181e11a202dc05b00520064006805080b7003c30585630b0e3dfa006c74b1d321d3435b800b2276016c5b8800d00bd018e00c80510ea6192c018800f001632ac6248a151daa2f4a014c0290ade0136026858900f6033a02fc00f0016454202dc00b03f100a62b7800b000615a4013805b148247ec065800b0006267413d80bf0052018c517405b802215a4005802709722d3c62280831891009e007800b00662e8a007c02700b6003c02f831b00a21d34351800300de01f202fc011001e0d3c79f400f801e016a02ec5690151016e00c879100b615a431a802701520c6c049405b803215a40058c3a804f002c02d80190512007c8e4805d009638c4308874b1d321aac02f802700ca44ec7a7915c80cb002c426405f801614ac1018b0880bb002c14488a680b702ac0018589012e019201cc0510e9a1a8c3a58e990d6e01e201ac00b175e32fc5ad402780163272012c00b09722d3a009c45f0bbe162412680e8801700cc00580130b12025c02f851d00e9004e169851d0c16002c02c80250b5e0c8401380130b1201ec8e480e90c1e253c23487531bd20e1c32592f5044a401c2c881b70b6a09c43b040278016182c0128589004e0aa42f085e300a21d2c74c874d0d460c8428e8059002200e45ce8bab149a2c948bf80351eae16445d280f10af6157c2368d1702d900e601285af0016162403d802701161cfc1b680110bc6182c15480510eae1b3c3a58e990e9a1adc35183210a3a016401c805b169228ec8bf84cd08aa228c0e081bb09461b4c2cb859903ea03f202dc957024e29ba01cc05b14f9009e028874b1d321474305800b00b200942d78027006a162403d80e90022022c01c8b511852255c5d240399fee09b2013c0510e9a002c190800314fa228c0db80390d46009a02dcf5316ad00e604c80a5048a4afc033402796ae03a47a94025804a002c1698321004e16341748fc91741009e00580250a3a220c5d3807500bd0096013802516ad009e012802718a215643b88c4c804f00940018a7c804b3d243a58e99004e42dc262802503ee000c02d40259e920a740129210804f3d243a6800b16a6391c68f8f6d063a051451d81b7250d002e005805f0006003c0e4400da4c642dc25680108017002c01c8026801749d4005803313a1002e01c802700ba01443ab86cf0ea6192c01c800d143a002c13f8357019216da005c03900ba01443a686b70eae1b3c00689cd053a023c3518f5701e61c7403f88a3038206ec3e68a1d011a056c3a9864b031e028405b800b0b66109c4fa400b80720b4c028874d0d4627347ab80f30f9a228c0e081bb0e3a01fc005868f02d63c9c0788a1d0d6e05242078595081a28640d08fa90abe04f410684af0e023f0c4ff40b78b6a06942db40a1811a1f3414e800b0d1e087c187408f86560d540b78310811b09dc194407f81e2141c8e9851e801b00e402e88a30376070402887570d9e1d2c74c874d0d6e1a8c38e800d05a617a403c89c90f6a00d44e3808d0c920d5c8be880106660cc42cb80c900fd023601c800d05a60174028874d0d461adc3a58e99114601e40dd89c90f6a00d44e385e903821c7413f8277011a3c0c31183330b2e01fa046c039001a0b4c02e80510e9a1a8c35b874b1d321d5c36788a300f2272413b827f03761ed401a89c70bd2070438e808d0d660d542cb817500ff05742af807f00620aec4bc82a1031d023601c800d09c60b4c02e80510e9a1a8c35b874b1d32228c03c89c904ee09fc3da85e9037607043a9864b0e3a0ccc31085b303c6100c379815d00fe0aec2e982a10a3e05a41fb8979086901fe3da81bb038203c415b80f302d23f0c2838e1d137d01e609390b70c36458a02ec05d0072009c4d388a30376183c92d86490e9a1d2c3ab80c70d461adc74c81d9056e01e465c86b302ea103c127807f134a1ec4988407f846e018c4e4407980720174307874b0d561d3435b8027139a0b144db405d8bd217bc4db400d801a01443a58e990e9a1a8c0018a111c8e023c53987c500ba05e201cc2d3007202844e18039014201fc0468051016e03040fb40399f8e00c42c28ccf011a014405b871d00724b7403c80c1137a4bf42ac89c681831a8c2d7829d1e9a00943b885591431023628e808c816f14743a68051011b)) (q (ReplayFast.packedGroup 6 0x1a4005800f065a00cc03f806f00f203f42f98049015a028c00f8387021a00dc823859124f6004c10d804708d900de196812d0b6200dc312401f80d20cb401e801f0dca1d8c01885b10c4900d6190803d0016003c01a803f0096014407e80df005a00c437286eb0e3a1d0485885b30146164430281ff03e501d62d9859101d101a6015805a80c7003c01a832d011d017e01e800b001e028c044881a809f017c005403d807a025a025c02b001e02841a280a9033a054201ec05d00c602cc0278321005600f40a4800b001e004405284b900f201fc03d80ad019e0cb40254067806601fa027c033009e00a2031c0330051013e027805d806600fa027c03d0016013c0de8f4d0d461b243508e990d4e1c34007805d065a39cc00d80910ab2017e7f580a280bb013c02e803d001606f40158cd301be01ea02ec03d001606f4015805900b700cc03d40599e9a1a8c36486a11d32003c1968e73003615bc048401b8be6006a027c0330115012e02485f300ae04dc09c80370037006c31340498036423201bc7630ed61a8c35b86cf1e9a3d5c7b4886d247e06ec01b80f3049205bc117403d8006032201cc05d001606f407340198056000c00c80eb00cd00ae01c8096803f0c8411f401d853617d476f400f807a021c007804b003a3e6c00182d0801f000c01e801d0092007c0078039015d003e025803d00b23f0c007803d033a3e6c025801f00921094005801d08ba02841a285731bea38e430180b702024bac67f82151a42389200fc02b0fda007a015c00f007a0674025800300921094005801d01420d146fa8099005601a478d80d901be034c539817300bd0126001803d012e012401e804b0016003c7cd803900b20344027801900ce018c006819d068a46ec6a08df50b8e02da027c03d00963e6c1c38fc301e200744a3800b001e089c06e81e701450126001803d001e007c0248fc309f603ec39685c9009d012604d803d0096002c007845d009203c4236838700ea12f4539805b00bd0126025803d0136002c0078049024612f403ac08d010605cc0454049809600f400f88710136002c00e800f08ba0e1c08680df021611bc04680d900ea038c07d80ff1bee0c6c051804911a6081c3018d81056637b4084901503de37ba04dc03d010d0266025801d1afd021e01580b280973f0c7cd852d0095013e0ce804e809700f4059804b003a00f422e856301f603fc2868587010e026c1ea8447015e026410b82070aaa028c9268d110bba123c07c81130af20a4c0eb81290256339204dc03d001e06741a280a11b1638e40948dce8133111c057804f9b1e394c0948dd28097012c30e80870132186c070801d007a003c7d182410b9202c493f801107e2158c02740998096003c01e90b5003d012e7cd83990095012600780e11f460904082809d0091012e0078fa30482027400191cf009300ac7c8401f807a02ca00ec56f003e00f4007845d1f8603c400e901b0016157c05180390006028406680e5009500762af901b00061174796803d0016028c7e180f1003e003c00e80bf01960d8c05c80c0807b3f0c2b385ff001e15c40d8803d1f35003e007804881270264049404980063f0c0778f9b018a012494c92da80933f0c0778f9b018a03ec0248607015611743fc809b22ae0e4413486191ee1048e02f8cd714e503be0558fc3001603c47cd8387002212e40458cd7010501d6041802900ea01ec0cd91b7007d018e031832f00cd03b627e81cf09c101960f080ec809f111c05781431ca100e601c8d228097048c00c403980c2000c02784c502960bf4059804b17c20c9478580ef026a00e400c80631ec2019201cc0dd02761a8401c91450041052e02780610cfa02ca06ec0dd0575013e0308d2304260a1c14880b301de3c040c3804f0699048e05c805c8097018402580b280e701cc461404b9a4603c418d8167030e012c027d03105fa19f43cd84d3009d012e078831b02ce012c8d38fa31ef6048a0a3d1fb005a020a0a2c4b9007d050e72a84b31b7904fe1978076827b0d2c411844e80630f440184139873e00c209bc3a1006104c61de8030825b10a40184127878600c2092c3c1006104761e2803082330f1c0184115879600c2087c3cd006104361c4803082170e340184103877e00c2080c3cf006103f6250803081ef0e8c01840f5893200c2077c04b04c903b610e846881d70cb403240e983fe157c10540e780060062072cf2d06c5038e014808304ce022a02dc17300b5037e1c5803081bb0a7414d8020814b029468f40d9810606f404540d3885600c2067c55f0145002e00581fa819b002c111401d80160072034c00b00d1032e005838e8193002c8b3408580160212060c00b03f9028e00580a2817f002c17d40b78016286a059c00b035d02be00582ce8153002c05740a580164062050c00b25490266005920c812f002c8b240938016222a048c00b18e9023e0058b60811b002c576408b801627ca041c00b14f501fe0058c2a80f7002c5d440798016313a03ac00b188101be005888480cf002c52c40658016291a031c00b1465017e0058a0e80bb002c50f405b80162c3a028c00b196900fe0058c528073002c5c44035801631e2014c00b16a9009e00589ca804b002c5c2402180162af200cc00b155500364d0800b8016003402e8018801b003400580a8801b) (ReplayFast.packedGroup 6 0x16742f8832f0076014c0008007012a0b7c3a886af038a1b2c33c8a9706a500ee2c9803f00760184197829b0b3616742f880371d8e3f1429981070082131401c86c90e8e114c248403986aa00e41a9403f8536166c2c9859d0be2004c01f40419a6a00e4848403f805a0cbc4638037206500ee009802d18d9002602285f1065e141414d800906a61b2435187470eaa0aea004c0450be216742c9859b065e46c400e8055006e3f140f48505053600e41aa8d350d9205fc35186b70e8e0aec06d801316be491400488b4807305c40a040378c9a1abc3b586cb0c4e0d540388352803b141414d832f0be2007416d829502ea1ac435787130d9614f41a98057028100d614d87630eca1dac35186af0d9e00ce15d87e51f89001610b80048053018c0024027896e475a011c033000900660f5824f0c9d005e2828017003206f414d85f50046015402b82df0d621c4c29e4023818e005c0ba829b02aa1dcc3b187650d461abc7bc4019881e43f43b187650d461abc76c81211f89005e197829b21a6230c69a87630d463d62002c031002e00dc0098089001e001400b8037003e004c022802704be378400c805d007e03d41a44019802e00dc0098027000a011400f8db3004600b400180f70032164c0148cdf01aa113c20b80391cfd00a60098017006e009c01a4019804e005c01b8005008a007c6d9801922b1009e00b80370026463c338802719be082400b803701aa001400f8013009a00842258f3b082a0b62013ccdf0412005c01b80d5000a011400f8db30026112c20b8415004d0086262802a800b004c0028f0b002e00dc79d844a800b00140098017006e01a42234005802e00dc1f780d5002634fc00b803707de035400f8db3005208ec9138021004600b400980030056113c01d8209006e105c6d98005002100ee23c80f508ea03dc8ac8a73229e02040d6400598b2001429a8e5d0f2600ea01ac25f023d00ae03284fc8053005c01b801301ae111c2258065039d008e00b8037002600ac12f80290046007c0078035023e010458b8af900922c32020c017006e004c12f8de1008e007c020832f22b231dc024c0f501ee392a023c0131c72373c03b8e3b09da3192020cc59027e32c2015c023003e004c00180650096176c0158cb115462c5c14d846b0a863bca015c017006e007c0348db3002601040158af88083019402585db08d603c403480230026000c02080f7150e23c463b404180ca012c2ed8469002e00dc00f80691b6637447258133050a340a011c017006e007c009804f004601a46d98045005703dc07e8e4a8047004c023801f009e005c01b825f0092003c01a80451bc203dc28b4017801e00c400b8425005a007c009800300460e1c03791f101160104093810109e6340c10a82091c4e001402a803904763f74726817500563cec75c8e4e805716c4015817c807300e40224041803e008c8f884250026392c047804104220824370857700d5008e00b8425003e008c7218dd50262392c1db8ff508423cec72c84fb247a13bc8ac4023802e109400f806d024e38fc1db8ff51e7613ec0484017801e01fc018801f0006008c0538017011902460938e3f0842107c7228cc709d64562047c127023a341a046c08d1a0e045408e8e431e1e392a046c06d0202049c6808f0f1a05022e6ea81271ba1022603f8446805300a409e40878052065a005c5610015021601481168107086400540238046002a040c029023501fe1f3800a80f700a40e840798052169a03ac0290cd101be20c800a80d33aa400540678aae002a032c62d0015018e30a800a80c317fc005405f8ad6002a02ec02917890116014804480b700a41a2405980522f3a028c02914ad013e0148bd4809b00a4566404b8c2e002a024c029178d011e0148bdc807f00a45ec403d80522cc201dcc6f0992318201cc02901ea29cc5e38bc322b22b245e28d0b0bea164c14d850508e61ca201bc00b0ae2002c729801f006e392408c81031a0a390401d8383042a35142b68209042215dc71480051bee020472b4037803e00d600780bc80670c0400540318ae2002a016c567001500ae5398b0d02e63262014c0610015009e00283a91cba11dc6c64025804a009c687810f1ccd009e08181251a2500967318d0d0232397a010c23b0206489a00fc55d0015006607a8e4a801b0034009c56d00150036005862d0832463c076400b801a02cc049800b0a1a3bf41128064801b00ac02d8011028a12e404584b9005212e4005800f00fe158c010400b801601a4006805d0022004c00184b901b2022c01480590105004e059800d009a15bc006c097001a006405280130b1a00ac05082d70b5e01a401e800f051a156418283b70452064c6e88dcd041e081c10b8dc51b92030c67140198056004c05082d7003201a40318003001a16bc01e800b010a06f407e85590146013c02f80e325ba1c9406f87030d52334c15c825b217d004e02e800f00ce00f42f980fd00221334383847e801b000c009800d003e0094005803f0072037c669400d80d2003400c8147237647ea012c01300d2003c00f803300fe022c010c07904f6012200fc0690016009c014802501be00b48b8401380d200f4005800f019202cc01a8013011e00a401280fd01be00b4976803101461b8c37686eb0b123a640bb874100ea0082009c3210192))) (q (q (ReplayFast.packedGroup 4 0xa4010846908de178c20980108043003c00d805b20de38640098eb300ed006e00d800d801e0f84006401d87c2000c014802d0169006e02d802b001211bc0188011a2960092004c00f20de209c041400780de07dc037805b056a001c0088027099a006c7378ddd0ec61a8c097807c800f003c26b400581ee03f468e400180060014000859300260142002c00f0002000c018832f0b26004c5438a73022203f401080728003166c2c9859d0be20a6c0008505000e00a4002832f003a015401b8fc5020e010401c84c50d921d1c229847b09220022002c0010a0a0a6c16b85930be200bc94187470d421ab4009808505ba00140838ed900b603c405d402f800e000414d82d70b2614c4229800f008a11ac234845708b203c48268387005e419407885050be2148c01881c1037603dc0028ed919aa1a9c350815b0e263cf4345853d26363884009803c800f46c4000c593000e00b4000829b0b2600cc763803b008500ce197829b007e1ae435b8ecf0d5e1b24019403f8be216742cd800100aa14cc01f832f0b2600d48698043065e0a6c40586c9248a0042021c01316f100fe14d82b900861d448de85c50d4205d413c8f3d0bae11ec0cd81cd09623d1c0078b5a80771ab435786a30d6e1b2c0ac40018b260004003c02d00260162000c29b0b26) (ReplayFast.packedGroup 2 0x1c02d8c591b660004001800d803a0042001c00d08dd000600180451c8e2bcc6348a73150231842fd8001013e47946a88019002d004e03780130037003c003800314e6391c00f8c6518d22bcc0228c59006a483a003c05b001e001c00d8021004a41341f44025801e0f7402f8f4500ed0086003805b001e)) (q (ReplayFast.packedGroup 1 0x403d806f005600240188003209a452c03c801f00ea021c07e877500090006018805b0026000400d802b0006002400640018016019c009800f0062) (ReplayFast.packedGroup 0 0x118015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25545 : (runProg 6 (evenMask 217) (s25545,get4 s25545 0) p25545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4342,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R Z5285 u109 109),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z5681 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),(R Z7578 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z268,(R Z4543 u102 102),Z268,Z268⟩,⟨(R Z1203 u20 20),Z5383,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R Z5821 u109 109),Z2212,Z2212⟩,⟨Z3501,(R Z7843 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u106 Z485 106),Z4949,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1429 84),(R Z5483 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6840 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3716⟩,⟨⟨(R u7 Z725 7),(R Z5041 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5579 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7210,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4395 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),(R Z5313 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2022 71),(R Z5707 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,(R Z7639 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),(R Z4624 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5407 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2251 12),Z5850,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3563⟩,⟨⟨(R u12 Z547 12),(R Z4972 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1546 126),(R Z5508 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6874 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),Z5206,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z5601 u102 102),Z1770,Z1770⟩,⟨(R Z2849 u53 53),Z7273,(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4449,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R Z5334 u93 93),Z1125,Z1125⟩,⟨Z2073,(R Z5736 u102 102),Z2073,Z2073⟩,⟨Z3323,(R Z7743 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z339 7),Z4667,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1315,Z5431,Z1315,Z1315⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6738 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3610⟩,⟨⟨(R Z646 u93 93),(R Z4991 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1584,(R Z5527 u93 93),Z1584,Z1584⟩,⟨(R u116 Z2640 116),(R Z6992 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3831⟩,⟨⟨Z884,(R (R Z5227 u93 93) u109 109),Z884,Z884⟩,⟨Z1822,(R (R Z5631 u109 109) u127 127),Z1822,Z1822⟩,⟨(R u116 Z2916 116),(R Z7366 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨(R u71 Z1163 71),(R Z5355 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5796,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3384,Z7771,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),Z4921,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5453 u127 127),Z1370,Z1370⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6785 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3651⟩,⟨⟨Z686,(R Z5021 u109 109),Z686,Z686⟩,⟨(R Z1653 u80 80),(R Z5557 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2703 116),(R Z7097 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3881⟩,⟨⟨Z909,(R Z5250 u109 109),Z909,Z909⟩,⟨(R u116 Z1856 116),(R Z5654 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2962 121),(R (R Z7464 u80 80) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4362,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5290 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1992 7),(R (R Z5686 u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u127 127),(R Z7590 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z287,(R Z4547 u102 102),Z287,Z287⟩,⟨(R u84 Z1215 84),(R Z5389 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2232,(R Z5826 u109 109),Z2232,Z2232⟩,Z3519⟩,⟨⟨(R u12 Z496 12),Z4953,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u84 Z1438 84),Z5488,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2516 57),(R Z6845 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3739⟩,⟨⟨(R u71 Z748 71),(R Z5050 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,(R (R Z5586 u93 93) u127 127),Z1715,Z1715⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7244 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4411 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z5318,Z1076,Z1076⟩,⟨Z2036,(R Z5720 u102 102),Z2036,Z2036⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4643 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1265 121),(R Z5416 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2261 12),Z5860,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3570⟩,⟨⟨(R u12 Z553 12),(R Z4977 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1555,(R (R Z5513 u93 93) u109 109),Z1555,Z1555⟩,⟨(R u116 Z2598 116),(R Z6886 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3786⟩,⟨⟨(R u65 Z843 65),Z5210,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z5606 u102 102),Z1791,Z1791⟩,⟨(R u117 Z2863 117),(R Z7283 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4459,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),(R (R Z5742 u102 102) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z343 7),Z4682,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1326,Z5436,Z1326,Z1326⟩,⟨Z2404,(R Z6749 u80 80),Z2404,Z2404⟩,Z3615⟩,⟨⟨Z652,Z4996,Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5533 u93 93) u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2646 116),(R Z7005 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨(R u84 Z892 84),(R Z5232 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,Z5636,Z1829,Z1829⟩,⟨Z2924,(R Z7416 u80 80),Z2924,Z2924⟩,Z4234⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4508,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1171 71),Z5360,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5801 u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3390,Z7779,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4929 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5458 u102 102),Z1384,Z1384⟩,⟨(R u46 Z2458 46),(R Z6790 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3656⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5026,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),(R (R Z5561 u93 93) u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7130 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3885⟩,⟨⟨Z932,Z5256,Z932,Z932⟩,⟨(R Z1866 u108 108),(R Z5658 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3019 57),(R (R Z7485 u80 80) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4371 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5297 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2007 71),(R Z5692 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4596,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1225 84),(R Z5394 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2238 u108 108),(R (R Z5831 u109 109) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3527⟩,⟨⟨(R u12 Z503 12),Z4959,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5493 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6851,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨(R u12 Z764 12),Z5193,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u106 Z1740 106),Z5591,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2825,(R (R Z7253 u28 28) u108 108),Z2825,Z2825⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4420 u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5324,Z1088,Z1088⟩,⟨Z2046,(R (R Z5726 u102 102) u109 109),Z2046,Z2046⟩,⟨(R u126 Z3304 126),(R Z7714 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4647 u109 109) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5422 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,(R Z5867 u127 127),Z2308,Z2308⟩,Z3577⟩,⟨⟨(R u12 Z561 12),Z4982,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1562,(R Z5518 u93 93),Z1562,Z1562⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u65 Z854 65),Z5217,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z5620,Z1813,Z1813⟩,⟨Z2888,(R Z7289 u108 108),Z2888,Z2888⟩,Z4193⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4468 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5344 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u102 102),(R (R Z5751 u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R Z4691 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1338 u122 122),Z5441,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2423,Z6755,Z2423,Z2423⟩,Z3620⟩,⟨⟨Z657,(R Z5001 u127 127),Z657,Z657⟩,⟨Z1614,(R (R Z5537 u93 93) u102 102),Z1614,Z1614⟩,⟨(R u116 Z2694 116),(R Z7043 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861⟩,⟨⟨(R u84 Z901 84),(R Z5236 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1839 u52 52),Z5641,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2945 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4524 u102 102) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5365 u102 102) u109 109),Z1182,Z1182⟩,⟨Z2189,Z5808,Z2189,Z2189⟩,⟨Z3446,(R Z7793 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z440,Z4937,Z440,Z440⟩,⟨Z1390,(R Z5473 u109 109),Z1390,Z1390⟩,⟨(R u46 Z2469 46),(R Z6808 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3672⟩,⟨⟨(R u7 Z710 7),(R Z5031 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5566 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7141 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3947⟩,⟨⟨(R Z941 u20 20),(R Z5263 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5672 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3029 57),(R Z7508 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4387 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z5306 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),(R Z5697 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),Z7607,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4618 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨Z2247,Z5840,Z2247,Z2247⟩,Z3534⟩,⟨⟨(R Z540 u76 76),(R Z4966 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6859 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨(R u12 Z775 12),(R Z5197 u102 102),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u106 Z1758 106),Z5596,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2834,(R Z7261 u108 108),Z2834,Z2834⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4438 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R Z5328 u93 93),Z1107,Z1107⟩,⟨Z2054,(R (R (R Z5731 u102 102) u109 109) u127 127),Z2054,Z2054⟩,⟨Z3317,(R (R Z7737 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z335 7),Z4654,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5426 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6727 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3593⟩,⟨⟨Z609,Z4986,Z609,Z609⟩,⟨Z1569,(R Z5523 u93 93),Z1569,Z1569⟩,⟨(R Z2634 u52 52),(R Z6961 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3827⟩,⟨⟨Z871,(R Z5222 u93 93),Z871,Z871⟩,⟨Z1817,(R Z5626 u109 109),Z1817,Z1817⟩,⟨(R u116 Z2909 116),(R Z7333 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4205⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4479,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),Z5350,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R Z5791 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,(R (R Z7763 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),Z4722,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5448,Z1358,Z1358⟩,⟨(R Z2449 u109 109),(R Z6760 u108 108),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3642⟩,⟨⟨(R u46 Z670 46),(R Z5007 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1634,(R Z5552 u93 93),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7058 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3866⟩,⟨⟨(R u84 Z905 84),Z5245,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1847 116),(R Z5646 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),(R Z7456 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4267⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4530 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R Z5370 u102 102),Z1196,Z1196⟩,⟨Z2198,(R Z5816 u127 127),Z2198,Z2198⟩,⟨Z3491,(R Z7823 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z472,(R Z4941 u102 102),Z472,Z472⟩,⟨Z1421,Z5478,Z1421,Z1421⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6814 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3692⟩,⟨⟨(R u7 Z719 7),Z5036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5574 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2761 117),(R Z7195 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4055⟩,⟨⟨(R u84 Z945 84),Z5278,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,Z5677,Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4344,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5286 u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5682 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),Z7579,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z269,(R Z4544 u102 102),Z269,Z269⟩,⟨(R Z1205 u20 20),Z5384,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2215,(R (R Z5822 u109 109) u127 127),Z2215,Z2215⟩,⟨Z3503,(R Z7845 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u106 Z486 106),Z4950,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1431 84),(R Z5485 u109 109),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,(R Z6841 u28 28),Z2507,Z2507⟩,Z3718⟩,⟨⟨(R u71 Z742 71),Z5042,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7217 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4396 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5314,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2023 71),(R (R Z5717 u102 102) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7648 u28 28) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4631 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2252 12),(R Z5851 u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3564⟩,⟨⟨(R u12 Z548 12),(R Z4973 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1547 u93 93),(R Z5509 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6875,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3782⟩,⟨⟨(R u1 Z819 1),(R Z5207 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R Z5602 u102 102),Z1773,Z1773⟩,⟨(R Z2851 u53 53),(R Z7274 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4450,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,(R Z5335 u93 93),Z1126,Z1126⟩,⟨Z2074,(R (R Z5737 u102 102) u127 127),Z2074,Z2074⟩,⟨Z3325,(R (R Z7744 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z340 7),(R Z4670 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1317,(R Z5432 u102 102),Z1317,Z1317⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6739,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3612⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4993,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1585,(R Z5529 u93 93),Z1585,Z1585⟩,⟨(R u116 Z2642 116),(R Z6995 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3832⟩,⟨⟨(R Z885 u20 20),(R Z5228 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,Z5632,Z1823,Z1823⟩,⟨Z2920,(R Z7379 u108 108),Z2920,Z2920⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4494,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),Z5356,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,(R Z7772 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),Z4924,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R Z5455 u102 102),Z1378,Z1378⟩,⟨Z2454,(R Z6786 u80 80),Z2454,Z2454⟩,Z3652⟩,⟨⟨Z695,Z5022,Z695,Z695⟩,⟨Z1654,(R (R Z5558 u93 93) u127 127),Z1654,Z1654⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7103 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3882⟩,⟨⟨Z910,Z5251,Z910,Z910⟩,⟨Z1857,(R (R Z5655 u102 102) u109 109),Z1857,Z1857⟩,⟨(R u121 Z2963 121),(R (R Z7470 u80 80) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4366 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R (R Z5291 u109 109) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z5687,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z290,(R Z4548 u102 102),Z290,Z290⟩,⟨(R u84 Z1219 84),(R Z5390 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,(R (R Z5827 u109 109) u127 127),Z2233,Z2233⟩,Z3521⟩,⟨⟨(R u12 Z497 12),Z4954,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1443 u76 76),Z5489,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3742⟩,⟨⟨(R u71 Z749 71),Z5054,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5587 u102 102),Z1724,Z1724⟩,⟨(R u126 Z2809 126),(R Z7248 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4087⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4414 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5319 u109 109),Z1077,Z1077⟩,⟨Z2041,(R Z5723 u102 102),Z2041,Z2041⟩,⟨(R u126 Z3301 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4644 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z5417 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2262 12),(R Z5861 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3572⟩,⟨⟨(R u12 Z555 12),(R (R Z4978 u93 93) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1556,(R Z5514 u93 93),Z1556,Z1556⟩,⟨(R u116 Z2599 116),(R Z6891 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3787⟩,⟨⟨(R u65 Z845 65),(R Z5211 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R (R Z5607 u102 102) u127 127),Z1799,Z1799⟩,⟨(R u117 Z2864 117),Z7284,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5340,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),(R Z5745 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3335,(R (R Z7750 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z344 7),Z4683,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1331,Z5437,Z1331,Z1331⟩,⟨Z2407,Z6751,Z2407,Z2407⟩,Z3616⟩,⟨⟨Z653,Z4997,Z653,Z653⟩,⟨(R Z1604 u127 127),(R (R (R Z5534 u93 93) u102 102) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2647 116),(R Z7018 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨(R u84 Z894 84),(R Z5233 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z5637 u127 127),Z1831,Z1831⟩,⟨Z2928,(R (R Z7419 u80 80) u108 108),Z2928,Z2928⟩,Z4246⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4510 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),Z5361,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5802,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3425,(R Z7787 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),Z4930,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R Z5459 u102 102),Z1387,Z1387⟩,⟨Z2459,(R Z6792 u80 80),Z2459,Z2459⟩,Z3658⟩,⟨⟨(R Z703 u110 110),(R Z5028 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1658 u80 80),(R (R Z5563 u93 93) u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2709 116),(R Z7132 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3886⟩,⟨⟨Z935,(R Z5257 u127 127),Z935,Z935⟩,⟨Z1871,(R Z5660 u102 102),Z1871,Z1871⟩,⟨(R u57 Z3020 57),(R Z7491 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4374 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5301,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2010 71),Z5693,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7596 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4598,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1226 84),(R Z5395 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2239 u108 108),(R Z5835 u109 109),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3528⟩,⟨⟨Z519,Z4963,Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5497,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6852 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3754⟩,⟨⟨(R u12 Z770 12),(R Z5194 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1746 106),Z5592,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2830,(R Z7254 u28 28),Z2830,Z2830⟩,Z4093⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5325,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,(R (R Z5727 u102 102) u109 109),Z2047,Z2047⟩,⟨(R u126 Z3305 126),(R Z7733 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4648 u109 109) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u93 93),(R (R Z5423 u93 93) u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2310,(R Z5868 u127 127),Z2310,Z2310⟩,Z3579⟩,⟨⟨(R u12 Z564 12),(R Z4983 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1563,(R Z5519 u93 93),Z1563,Z1563⟩,⟨Z2626,(R Z6928 u108 108),Z2626,Z2626⟩,Z3824⟩,⟨⟨(R u65 Z856 65),Z5219,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z5622,Z1814,Z1814⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7297 u28 28) u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4470 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5346,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R (R Z5752 u102 102) u127 127),Z2083,Z2083⟩,⟨Z3352,(R (R Z7759 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),Z4698,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1339 u122 122),(R Z5443 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2432,Z6756,Z2432,Z2432⟩,Z3632⟩,⟨⟨(R u46 Z659 46),(R (R Z5004 u102 102) u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5539 u93 93) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2695 116),Z7044,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3862⟩,⟨⟨(R u84 Z902 84),(R Z5239 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1842 u52 52),(R Z5642 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2946 57),(R (R Z7448 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4526 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R Z5366 u102 102),Z1184,Z1184⟩,⟨Z2190,(R Z5810 u127 127),Z2190,Z2190⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z443 12),(R Z4938 u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1391,Z5474,Z1391,Z1391⟩,⟨Z2472,Z6810,Z2472,Z2472⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5033 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5570 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2713 116),(R Z7154 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3963⟩,⟨⟨(R Z942 u20 20),(R Z5266 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z5673,Z1925,Z1925⟩,⟨(R u57 Z3030 57),(R Z7518 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4392 u93 93) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5701 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z7613,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4619 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z5842 u127 127),Z2248,Z2248⟩,Z3545⟩,⟨⟨(R Z541 u76 76),(R Z4967 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u126 Z1542 126),(R Z5502 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6864,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3775⟩,⟨⟨(R u12 Z777 12),(R Z5200 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1761 u102 102),(R Z5597 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2842,Z7262,Z2842,Z2842⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4440 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z5329 u93 93) u102 102),Z1118,Z1118⟩,⟨Z2055,(R Z5732 u102 102),Z2055,Z2055⟩,⟨Z3318,(R Z7738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z336 7),Z4662,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5428 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6731,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3594⟩,⟨⟨Z620,Z4988,Z620,Z620⟩,⟨Z1571,(R (R Z5524 u93 93) u109 109),Z1571,Z1571⟩,⟨(R Z2635 u52 52),(R Z6972 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3828⟩,⟨⟨Z873,(R Z5223 u93 93),Z873,Z873⟩,⟨Z1818,(R Z5627 u109 109),Z1818,Z1818⟩,⟨(R u116 Z2910 116),(R Z7356 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4482 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5351 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2105 u42 42),(R Z5793 u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3375,(R (R Z7765 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),(R Z4729 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),Z5449,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6761,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3644⟩,⟨⟨(R Z673 u30 30),(R Z5009 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1641,(R Z5553 u93 93),Z1641,Z1641⟩,⟨(R u116 Z2700 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3868⟩,⟨⟨(R u84 Z906 84),(R Z5246 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1848,Z5650,Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R (R Z7457 u80 80) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4269 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4531 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R Z5371 u102 102),Z1197,Z1197⟩,⟨Z2202,(R Z5817 u109 109),Z2202,Z2202⟩,⟨Z3495,Z7824,Z3495,Z3495⟩⟩,⟨⟨(R u106 Z473 106),(R Z4944 u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1422 84),(R Z5480 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6830,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3696⟩,⟨⟨(R u7 Z720 7),Z5037,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7198 u80 80) u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4056⟩,⟨⟨(R u84 Z947 84),Z5279,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1939 46),Z5678,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3034 57),(R Z7535 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4346,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5287 u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1987 7),(R Z5684 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,(R Z4545 u102 102),Z270,Z270⟩,⟨(R Z1207 u20 20),Z5385,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2226,(R Z5823 u109 109),Z2226,Z2226⟩,Z3505⟩,⟨⟨(R Z487 u76 76),(R Z4951 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1433,(R Z5486 u109 109),Z1433,Z1433⟩,⟨(R u57 Z2509 57),(R Z6843 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨(R u71 Z745 71),Z5044,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5584 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7222,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4399 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5315,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,(R Z5718 u102 102),Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7688 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4637 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R Z5411 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,(R Z5852 u127 127),Z2259,Z2259⟩,Z3566⟩,⟨⟨(R u12 Z550 12),(R Z4974 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,(R (R Z5510 u93 93) u102 102),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6878 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u1 Z823 1),(R Z5208 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5603 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2852 117),Z7275,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4457,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z5337 u93 93),Z1127,Z1127⟩,⟨Z2076,(R Z5740 u102 102),Z2076,Z2076⟩,⟨Z3326,(R Z7745 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),Z4674,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1320,Z5434,Z1320,Z1320⟩,⟨Z2401,Z6741,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4994 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5530 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2644 116),(R Z6996 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3833⟩,⟨⟨(R Z887 u20 20),(R Z5229 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨(R u116 Z2921 116),(R Z7404 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4225⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4502,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1167 71),Z5357,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,Z7777,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),Z4925,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5456 u102 102) u109 109),Z1379,Z1379⟩,⟨(R u46 Z2455 46),(R Z6788 u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3653⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5023,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1655 u80 80),(R (R Z5559 u93 93) u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2706 116),(R Z7118 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3883⟩,⟨⟨Z915,Z5252,Z915,Z915⟩,⟨(R u116 Z1860 116),(R Z5656 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7479 u80 80) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4367 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5293,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),Z5688,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7592 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,(R Z4590 u109 109),Z294,Z294⟩,⟨(R u84 Z1221 84),(R Z5391 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u108 108),(R Z5829 u109 109),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3522⟩,⟨⟨(R u12 Z499 12),(R Z4955 u102 102),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1461,Z5491,Z1461,Z1461⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6848,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3743⟩,⟨⟨(R u71 Z751 71),(R Z5055 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1728,Z5589,Z1728,Z1728⟩,⟨(R u126 Z2813 126),(R Z7250 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4418 u93 93) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z5320,Z1079,Z1079⟩,⟨Z2042,(R (R Z5724 u102 102) u127 127),Z2042,Z2042⟩,⟨(R u126 Z3302 126),Z7698,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4645 u109 109) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R Z5419 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),(R Z5862 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3574⟩,⟨⟨(R u12 Z557 12),Z4979,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1557,(R Z5515 u93 93),Z1557,Z1557⟩,⟨(R u116 Z2602 116),(R Z6897 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3789⟩,⟨⟨(R u65 Z847 65),(R Z5214 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1802,(R Z5617 u109 109),Z1802,Z1802⟩,⟨(R Z2876 u127 127),Z7286,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4466 u127 127),Z87,Z87⟩,⟨(R u7 Z1137 7),(R Z5341 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u102 102),(R (R Z5746 u102 102) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3339,(R Z7751 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z361 71),Z4686,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1336 u122 122),Z5438,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2413,Z6753,Z2413,Z2413⟩,Z3617⟩,⟨⟨Z654,Z4999,Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5535 u93 93) u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2651,(R Z7038 u80 80),Z2651,Z2651⟩,Z3859⟩,⟨⟨Z895,(R (R Z5234 u93 93) u127 127),Z895,Z895⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z7437 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4518 u102 102),Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5362 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5804,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3443,Z7788,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5462 u102 102),Z1388,Z1388⟩,⟨Z2461,Z6797,Z2461,Z2461⟩,Z3660⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5029 u109 109),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1659,(R (R Z5564 u93 93) u109 109),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7133 u28 28) u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3923⟩,⟨⟨(R Z938 u20 20),(R (R Z5260 u102 102) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,(R Z5661 u102 102),Z1893,Z1893⟩,⟨(R u57 Z3021 57),Z7496,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4375 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5302 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2012 71),Z5695,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z3106 116),(R Z7601 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4602,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1227 84),(R (R Z5396 u109 109) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2240 u108 108),(R (R Z5836 u109 109) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3530⟩,⟨⟨Z535,Z4964,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5498 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6856,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u12 Z771 12),Z5195,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u106 Z1752 106),Z5593,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2831,(R Z7256 u28 28),Z2831,Z2831⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4427 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,(R (R Z5729 u102 102) u109 109),Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R Z7734 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1288,(R Z5424 u93 93),Z1288,Z1288⟩,⟨(R Z2321 u61 61),(R Z5872 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3589⟩,⟨⟨Z599,Z4984,Z599,Z599⟩,⟨Z1566,(R (R Z5520 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2632,(R (R Z6936 u28 28) u80 80),Z2632,Z2632⟩,Z3825⟩,⟨⟨Z859,Z5220,Z859,Z859⟩,⟨Z1815,(R Z5624 u127 127),Z1815,Z1815⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7303 u80 80) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4477,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5347,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5789 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z7760 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z367 71),Z4702,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1340 u122 122),Z5445,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2434,Z6757,Z2434,Z2434⟩,Z3635⟩,⟨⟨Z663,(R Z5005 u102 102),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5540 u93 93) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7046,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3863⟩,⟨⟨(R u84 Z903 84),Z5240,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1844 u52 52),Z5644,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2947 57),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1186,(R Z5367 u102 102),Z1186,Z1186⟩,⟨Z2194,Z5814,Z2194,Z2194⟩,⟨Z3454,(R Z7799 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z452 12),Z4939,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1392,Z5475,Z1392,Z1392⟩,⟨(R Z2479 u64 64),Z6811,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3690⟩,⟨⟨(R u7 Z714 7),(R Z5034 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5571 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2746 117),(R Z7189 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3967⟩,⟨⟨Z943,(R (R Z5267 u102 102) u127 127),Z943,Z943⟩,⟨Z1928,Z5674,Z1928,Z1928⟩,⟨(R u57 Z3031 57),(R Z7522 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4393 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,(R Z5311 u127 127),Z1028,Z1028⟩,⟨(R u71 Z2019 71),Z5705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),(R Z7614 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4621 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5402 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2249 12),Z5845,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3546⟩,⟨⟨(R Z543 u76 76),(R (R Z4968 u93 93) u102 102),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1544 126),Z5506,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,(R Z6865 u108 108),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z782,Z5202,Z782,Z782⟩,⟨Z1765,(R Z5599 u102 102),Z1765,Z1765⟩,⟨Z2843,Z7265,Z2843,Z2843⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4442,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R (R Z5332 u93 93) u109 109),Z1123,Z1123⟩,⟨Z2061,(R Z5733 u102 102),Z2061,Z2061⟩,⟨Z3319,(R Z7740 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),Z4665,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5429 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6733 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3595⟩,⟨⟨Z621,Z4989,Z621,Z621⟩,⟨Z1574,(R Z5525 u93 93),Z1574,Z1574⟩,⟨(R Z2637 u52 52),(R Z6978 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3829⟩,⟨⟨Z882,(R (R Z5224 u93 93) u102 102),Z882,Z882⟩,⟨Z1819,(R Z5629 u109 109),Z1819,Z1819⟩,⟨(R u116 Z2911 116),(R Z7357 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4219⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4485,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5352 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5794 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3380,(R Z7767 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R Z4730 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5451,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6780 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3645⟩,⟨⟨Z683,(R Z5010 u102 102),Z683,Z683⟩,⟨Z1643,(R Z5554 u93 93),Z1643,Z1643⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7073 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3875⟩,⟨⟨Z907,(R Z5247 u102 102),Z907,Z907⟩,⟨(R u116 Z1850 116),(R Z5651 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2957 121),(R Z7458 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1198,(R (R Z5372 u102 102) u127 127),Z1198,Z1198⟩,⟨Z2207,(R Z5818 u109 109),Z2207,Z2207⟩,⟨Z3498,(R Z7827 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u106 Z476 106),Z4945,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1425 84),(R Z5481 u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6835 u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3697⟩,⟨⟨(R u7 Z722 7),Z5039,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7199 u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4059⟩,⟨⟨(R u84 Z948 84),Z5280,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1947 u54 54),(R Z5679 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3046 121),(R Z7548 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4350,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5289 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5685 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),(R Z7589 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z271,(R Z4546 u102 102),Z271,Z271⟩,⟨(R u84 Z1213 84),Z5387,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2230,(R Z5825 u109 109),Z2230,Z2230⟩,Z3506⟩,⟨⟨Z493,(R Z4952 u93 93),Z493,Z493⟩,⟨(R u84 Z1435 84),(R (R Z5487 u109 109) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2515 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3722⟩,⟨⟨(R u71 Z746 71),(R Z5046 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5585 u93 93) u127 127),Z1712,Z1712⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7223 u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4402 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5316 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2033,(R Z5719 u102 102),Z2033,Z2033⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7690 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4638 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),Z5415,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u12 Z2260 12),Z5855,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3568⟩,⟨⟨(R u12 Z551 12),(R Z4976 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1554,(R Z5512 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6880 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u1 Z825 1),Z5209,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z5605 u102 102),Z1788,Z1788⟩,⟨(R u117 Z2855 117),Z7277,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z5338 u93 93),Z1128,Z1128⟩,⟨(R Z2077 u102 102),(R Z5741 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3328,(R Z7747 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z342 7),Z4681,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R Z5435 u109 109),Z1322,Z1322⟩,⟨Z2402,(R Z6744 u108 108),Z2402,Z2402⟩,Z3614⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4995,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5531 u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2645 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3835⟩,⟨⟨(R u84 Z891 84),(R Z5230 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z5635,Z1827,Z1827⟩,⟨(R u116 Z2923 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4227⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4506,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1169 71),Z5358,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2171 106),Z5800,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3388,(R Z7778 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R Z4926 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R Z5457 u102 102),Z1381,Z1381⟩,⟨(R u46 Z2456 46),(R (R Z6789 u80 80) u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3654⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5024,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1656 u80 80),(R (R Z5560 u93 93) u109 109),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7128 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3884⟩,⟨⟨Z917,Z5253,Z917,Z917⟩,⟨(R u116 Z1863 116),(R Z5657 u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z3018,(R (R Z7483 u80 80) u108 108),Z3018,Z3018⟩,Z4287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4368 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5296,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7593 u28 28) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4594,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1223,(R Z5392 u109 109),Z1223,Z1223⟩,⟨(R Z2237 u108 108),(R Z5830 u109 109),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3524⟩,⟨⟨(R u12 Z500 12),(R Z4958 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5492,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3752⟩,⟨⟨(R Z754 u80 80),(R Z5056 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1734 u42 42),(R Z5590 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2816 126),(R Z7252 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4419 u93 93) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5321,Z1082,Z1082⟩,⟨Z2044,(R (R Z5725 u102 102) u109 109),Z2044,Z2044⟩,⟨(R u126 Z3303 126),(R Z7701 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4646 u109 109) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R Z5420 u93 93) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2302 46),Z5866,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3575⟩,⟨⟨(R u12 Z559 12),(R Z4980 u102 102),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1560,(R Z5516 u93 93),Z1560,Z1560⟩,⟨(R Z2611 u122 122),(R Z6922 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3821⟩,⟨⟨(R u65 Z849 65),Z5215,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5619,Z1805,Z1805⟩,⟨Z2878,(R Z7287 u108 108),Z2878,Z2878⟩,Z4191⟩⟩,⟨⟨⟨Z88,(R Z4467 u127 127),Z88,Z88⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2081,(R Z5750 u102 102),Z2081,Z2081⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R Z4690 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1337 u122 122),Z5440,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2420,(R Z6754 u28 28),Z2420,Z2420⟩,Z3619⟩,⟨⟨(R u46 Z656 46),Z5000,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1606,(R (R Z5536 u93 93) u102 102),Z1606,Z1606⟩,⟨Z2665,Z7040,Z2665,Z2665⟩,Z3860⟩,⟨⟨Z899,Z5235,Z899,Z899⟩,⟨Z1836,Z5640,Z1836,Z1836⟩,⟨(R u57 Z2941 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4523 u102 102) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5364 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5806 u127 127),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3445,(R Z7791 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R Z4936 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R Z5463 u102 102) u127 127),Z1389,Z1389⟩,⟨Z2463,(R Z6802 u108 108),Z2463,Z2463⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R Z5030 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7134 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3939⟩,⟨⟨(R Z940 u20 20),(R Z5261 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),(R (R Z5662 u102 102) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3022 57),Z7507,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4379 u93 93) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5305,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2013 71),Z5696,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7605,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4614,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1232,Z5397,Z1232,Z1232⟩,⟨Z2241,(R (R Z5837 u109 109) u127 127),Z2241,Z2241⟩,Z3531⟩,⟨⟨Z538,(R Z4965 u127 127),Z538,Z538⟩,⟨(R u126 Z1539 126),Z5500,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨Z774,Z5196,Z774,Z774⟩,⟨(R u106 Z1753 106),Z5595,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2833,Z7258,Z2833,Z2833⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5327 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,(R (R Z5730 u102 102) u109 109),Z2053,Z2053⟩,⟨(R Z3315 u127 127),(R Z7736 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z334,Z4651,Z334,Z334⟩,⟨Z1296,(R Z5425 u93 93),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6713,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3591⟩,⟨⟨Z605,Z4985,Z605,Z605⟩,⟨Z1568,(R (R Z5521 u93 93) u102 102),Z1568,Z1568⟩,⟨Z2633,(R Z6955 u108 108),Z2633,Z2633⟩,Z3826⟩,⟨⟨Z864,(R Z5221 u127 127),Z864,Z864⟩,⟨Z1816,(R Z5625 u109 109),Z1816,Z1816⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7322 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4478,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5349,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),(R Z5790 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,(R Z7762 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),(R Z4706 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨(R (R Z2448 u109 109) u127 127),Z6759,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3639⟩,⟨⟨(R u46 Z667 46),(R Z5006 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2697 116),(R Z7049 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3864⟩,⟨⟨(R u84 Z904 84),Z5242,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1845,Z5645,Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7450 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4528 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1191,(R Z5368 u102 102),Z1191,Z1191⟩,⟨Z2196,(R Z5815 u127 127),Z2196,Z2196⟩,⟨Z3472,(R Z7808 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z454 12),Z4940,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨Z2488,Z6813,Z2488,Z2488⟩,Z3691⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u109 109) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5572 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2758 117),(R (R Z7192 u28 28) u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3971 u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z5277 u109 109),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u46 Z1935 46),Z5675,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3032 57),(R Z7526 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4394 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u53 53),(R Z5312 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2021 71),(R Z5706 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7623 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4623 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),Z5403,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,(R Z5846 u127 127),Z2250,Z2250⟩,Z3547⟩,⟨⟨(R Z544 u76 76),(R (R Z4971 u93 93) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u126 Z1545 126),(R Z5507 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),Z5203,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,(R (R Z5600 u102 102) u109 109),Z1767,Z1767⟩,⟨(R Z2848 u53 53),(R Z7268 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4447,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z5333 u93 93),Z1124,Z1124⟩,⟨Z2064,(R Z5735 u102 102),Z2064,Z2064⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5430 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6735,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3596⟩,⟨⟨Z626,(R Z4990 u127 127),Z626,Z626⟩,⟨Z1579,(R Z5526 u93 93),Z1579,Z1579⟩,⟨(R Z2638 u52 52),(R Z6988 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3830⟩,⟨⟨Z883,(R Z5226 u93 93),Z883,Z883⟩,⟨Z1820,(R Z5630 u109 109),Z1820,Z1820⟩,⟨Z2912,(R (R Z7358 u28 28) u108 108),Z2912,Z2912⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4486,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z5354,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5795 u109 109) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3382,Z7769,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z405 1),(R Z4731 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),Z5452,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),(R (R Z6783 u28 28) u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩,⟨⟨Z684,(R (R Z5011 u102 102) u127 127),Z684,Z684⟩,⟨Z1650,(R Z5556 u93 93),Z1650,Z1650⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7078 u80 80) u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3880⟩,⟨⟨Z908,Z5249,Z908,Z908⟩,⟨(R u116 Z1854 116),(R Z5652 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2961 121),(R Z7461 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4272 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z4542 u102 102),Z267,Z267⟩,⟨Z1202,(R Z5382 u109 109),Z1202,Z1202⟩,⟨Z2210,(R Z5820 u109 109),Z2210,Z2210⟩,⟨Z3500,(R Z7829 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u106 Z484 106),Z4947,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1427,(R Z5482 u109 109),Z1427,Z1427⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6839 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3701⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5578 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7201 u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4060⟩,⟨⟨(R u84 Z952 84),(R Z5284 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),(R Z5680 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),(R Z7568 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25545 ok25545)
