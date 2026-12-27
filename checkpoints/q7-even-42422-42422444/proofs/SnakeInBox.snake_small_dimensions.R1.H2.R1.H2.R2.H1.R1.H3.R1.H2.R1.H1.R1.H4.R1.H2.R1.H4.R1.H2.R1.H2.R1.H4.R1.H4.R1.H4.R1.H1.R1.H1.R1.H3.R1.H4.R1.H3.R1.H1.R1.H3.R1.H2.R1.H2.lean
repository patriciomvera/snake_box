import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 7453367388276404027404) (lf 57349)) (node (lf 10773132750418740527108) (lf 1035953267949748324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 1008906378532044854) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 1130494775062216712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269899) (lf 94564040146951) (lf 999903580947988502) (lf 1269899)) (node (lf 26941055131661) (lf 85767947239452) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 109959619084346) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 1130496976098770982) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 1035927978913873974) (lf 891800693055733792) (lf 5570256915)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 9150611986836148224064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 7305577260705321746440) (lf 3350935) (lf 3350935))) (node (node (lf 2214830101) (lf 1035937874786959432) (lf 909823887658270768) (lf 2214830101)) (node (lf 175926222913568) (lf 900818886352912436) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 9150621006130030886998) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 891787498916200456) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3359103) (lf 693635712381304852) (lf 1335431)) (node (lf 125906229502117) (lf 1117019159478976523) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 8265042165009354391606) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 1130500272888872972) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 94566456066055) (lf 7305631313796454940698) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 900805693421453340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 1080987063388209210) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 117657073008698) (lf 909831589339938852) (lf 10537312403)) (node (lf 103915996995733) (lf 7896107278036934131756) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909905947) (lf 8634040106774604464200) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 8191029983444245594120) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413228684) (lf 1035945571099918422) (lf 999910180702109770) (lf 846764701413228684)) (node (lf 5033730115) (lf 9150449850652492824628) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 125352782102618) (lf 125909249589412) (lf 125909249589412)) (node (lf 3547567) (lf 855765302456254476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 900805696441352220) (lf 104463537471508) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 131950724497520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 100064014581814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090831) (lf 1130500273559961622) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433739) (lf 98965375369268) (lf 792718202718519322) (lf 1433739)) (node (lf 11745452199) (lf 1026906483659063324) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 131949851967546) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 138004682752110) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675913) (lf 8456192011) (lf 1071961176059789350) (lf 1543675913)) (node (lf 12953510069) (lf 1026915279752085548) (lf 12953510069) (lf 12953510069)) (node (lf 105784551419033653416149022) (lf 1008916276150272072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 6272631650169745866760) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 125353654517850) (lf 8781650087062056714310) (lf 4362346513)) (node (lf 15369543875) (lf 9150548929844295155764) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 8855473106447699329120) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 6051225687487578062860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 1080949681804935196) (lf 6272631657866327261206) (lf 1122439)) (node (lf 32438747488291) (lf 8855247889082935050268) (lf 32438747488291) (lf 32438747488291)) (node (lf 129756332376204) (lf 9150666024534118629430) (lf 129756332376204) (lf 129756332376204)) (node (lf 7583965233) (lf 1130494776672829472) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 855777398426517536) (lf 5436219409)) (node (lf 132503030849709) (lf 9150620974244193681436) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 9150548936441364922432) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 1130534362313244752) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1116998270033264704) (lf 999903582290165802) (lf 50031738740763)) (node (lf 12953559221) (lf 8634112148975479734316) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 1035945568885227606) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 855780695350837256) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 1026943867054456843) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 8634103146174271488052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098341) (lf 9150666049822886068324) (lf 8121098341) (lf 8121098341)) (node (lf 3539297) (lf 738667310608580620) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 909804096448970764) (lf 286727)) (node (lf 11611185315) (lf 1080989262411497483) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 1116992771199549494) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234498218) (lf 1130512367248523272) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 80999653353768227677749252) (lf 1008900883859898412) (lf 882787996242837526) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 1116978477548388380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1035945568885194810) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130514568285077542) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1080963975187660854) (lf 8781587015776552484896) (lf 14161191059)) (node (lf 12282405043) (lf 94564040261676) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 9150620994035402981440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 8191020976244990836744) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 1117002667811340360) (lf 1071953475720118320) (lf 88521223397525)) (node (lf 17248559295) (lf 1035926877187293236) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 9150666042126304673878) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 8191264170624869285896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3473791) (lf 7453205263087864905748) (lf 1597579)) (node (lf 56628540203047) (lf 126453166358630) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 9150485880549023481910) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 1130517865075179532) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647185) (lf 819754097556504628) (lf 6272631660065350516762) (lf 647185)) (node (lf 8707709976289488437388) (lf 8633977032190565351452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 1053967664244621370) (lf 15101206729) (lf 15101206729)) (node (lf 8523800663) (lf 1130512369932877872) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925125) (lf 123151745237003) (lf 891802892078989348) (lf 12147925125)) (node (lf 846776247694688404) (lf 8486403088396713525292) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794715) (lf 1008916274136957000) (lf 794715) (lf 794715)) (node (lf 3293455) (lf 7305604282303086018568) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 1080981567642140758) (lf 122058542137432) (lf 2214846487)) (node (lf 13624713411) (lf 8412616116499787612212) (lf 13624713411) (lf 13624713411)) (node (lf 7449927779) (lf 126452293746778) (lf 7449927779) (lf 7449927779)) (node (lf 3227975) (lf 7674512144379207122956) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 85767946993675) (lf 909808494495481876) (lf 10000375941)) (node (lf 1450151) (lf 774704903854850076) (lf 1450151) (lf 1450151)) (node (lf 15772278987) (lf 9150593966940080570422) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994831) (lf 137998776336406) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 1026919677798285323) (lf 104463940124698) (lf 1695919)) (node (lf 16040452263) (lf 85770363420700) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 1130525565414785092) (lf 2105595) (lf 2105595))) (node (node (lf 5972877321) (lf 963875882702389312) (lf 8191246172719034187814) (lf 5972877321)) (node (lf 16711688375) (lf 1116987273641672748) (lf 16711688375) (lf 16711688375)) (node (lf 15034212558) (lf 9150611991234194735176) (lf 15034212558) (lf 15034212558)) (node (lf 3211559) (lf 738665111585325064) (lf 3211559) (lf 3211559))) (node (node (lf 106113677893777) (lf 128651921014874) (lf 1071971067906162768) (lf 106113677893777)) (node (lf 13490495621) (lf 1035926877187555380) (lf 13490495621) (lf 13490495621)) (node (lf 1108016365720846534) (lf 9150639026026098540640) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490135) (lf 855768600991186956) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 855775198732140566) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 105559156588602) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 1130512368859136032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 100059450884107) (lf 7453277327278972731424) (lf 14026940557)) (node (lf 12953460909) (lf 1080949680932519964) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 1035933474257322048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 5534653800828964536328) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897477251082) (lf 963880280480464968) (lf 8781541985277836836906) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 8855491092258906521644) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 8412724221582542372950) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 882809989696618504) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 1053965465221333003) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 8634112153373526245428) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621357445350457416) (lf 9150639029324633423974) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3539301) (lf 855777397084340236) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 6272568606372032331796) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1117018061242564708) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528713) (lf 8412580088802280210486) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 1130525561388253192) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652997285959254020) (lf 1053936877918584843) (lf 8191246163922941165590) (lf 9887652997285959254020)) (node (lf 97318390292621) (lf 864776896402423836) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 125351037190202) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 7453232293481722200100) (lf 12013756563)) (node (lf 12282388627) (lf 1053936877918699564) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 1053947874377547840) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186389) (lf 117656804606038) (lf 107764890927172) (lf 103914386186389)) (node (lf 106115557105825) (lf 7379562419573154644020) (lf 106115557105825) (lf 106115557105825)) (node (lf 8634112179769926238370) (lf 1035951066443415642) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 1071931485487562760) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 774704900767711243) (lf 7453223277486374420500) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1117021359777448042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699792580) (lf 8412679167994082541622) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438324327) (lf 1130500273425743892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 864790093830291508) (lf 855775199000576026) (lf 385055)) (node (lf 7449485359) (lf 963856088204754972) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 1053968763756265530) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 1130525564072607792) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 126450682773515) (lf 855777398829170726) (lf 5838921751)) (node (lf 11437512780695877238806) (lf 963864884297777196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1080973869248626760) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6051252706886319079432) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 117656804900950) (lf 891820484265033796) (lf 6375596055)) (node (lf 14161600707) (lf 9150485879449511854132) (lf 14161600707) (lf 14161600707)) (node (lf 7449927719) (lf 1117024657037197402) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 5682272791614206427148) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 1026906483658555403) (lf 7453178242589612261398) (lf 13221666949)) (node (lf 11879620745) (lf 7084360458003596869660) (lf 11879620745) (lf 11879620745)) (node (lf 14027415693) (lf 8855464076158700388406) (lf 14027415693) (lf 14027415693)) (node (lf 8855513644349823500462) (lf 1130494776270176282) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731789) (lf 1035926879670681652) (lf 7674755346455666966554) (lf 2214731789)) (node (lf 35737416605713) (lf 9150593952646429409308) (lf 35737416605713) (lf 35737416605713)) (node (lf 14161584277) (lf 8855337980866691924032) (lf 14161584277) (lf 14161584277)) (node (lf 2105533) (lf 1130525565549002822) (lf 2105533) (lf 2105533))) (node (node (lf 5972959241) (lf 1026926274868150283) (lf 8781650069469870669862) (lf 5972959241)) (node (lf 2040001) (lf 8855446056262632734764) (lf 2040001) (lf 2040001)) (node (lf 6510338137) (lf 1035937873914544200) (lf 6510338137) (lf 6510338137)) (node (lf 3326247) (lf 7453232278088559411208) (lf 3326247) (lf 3326247))) (node (node (lf 123156108116112) (lf 131950724382810) (lf 123156108116112) (lf 123156108116112)) (node (lf 1876165) (lf 98964502954036) (lf 1876165) (lf 1876165)) (node (lf 1108016365720617126) (lf 1117015861346893920) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293533) (lf 8191048000041778364428) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13490069641) (lf 819749693805658123) (lf 6494019608349008805910) (lf 13490069641)) (node (lf 129204361715875) (lf 8412535038512355262492) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 1116998268757737530) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837104) (lf 1130525562998865952) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 909831589071503392) (lf 11879587985)) (node (lf 132504104607917) (lf 8264952087519248678956) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068487) (lf 8412724209487914467392) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1008916274136809479) (lf 891817191635730480) (lf 1286173)) (node (lf 105565935550638) (lf 1080958477025542188) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589553824) (lf 9150593984532266614870) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326257) (lf 104462732165128) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 1117015860944044039) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 8855491096656953032756) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098570) (lf 9150666053121420951658) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 8781415867995595816972) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 6051225691885624573972) (lf 1335429)) (node (lf 12148056197) (lf 1080990363466727526) (lf 12148056197) (lf 12148056197)) (node (lf 5973286981) (lf 9150449851752004452406) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 1130491476795719692) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 1080958477897957420) (lf 936831191771381782) (lf 11611021453)) (node (lf 103915728511117) (lf 8855301932278463594524) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078771728) (lf 136347495645242) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 1130512369530224682) (lf 1728691) (lf 1728691))) (node (node (lf 3556941843) (lf 105562444922938) (lf 855780697229885476) (lf 3556941843)) (node (lf 169328347856916) (lf 864785692495446060) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087627) (lf 963880277460566088) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 7305586267904576503816) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638221) (lf 1026938371845161046) (lf 999907981678854214) (lf 103914654638221)) (node (lf 141300197630113) (lf 8412580087702768582708) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603336999258325028) (lf 1035953265466703962) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408193) (lf 6051198665889813790732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 819740903416971292) (lf 765693306419363860) (lf 4630585349)) (node (lf 12282355879) (lf 1117024657037197323) (lf 12282355879) (lf 12282355879)) (node (lf 114362699792520) (lf 1026920777310224438) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438291503) (lf 1130488178931875862) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 963869285364187188) (lf 7453250302382673575962) (lf 1187979)) (node (lf 11879702699) (lf 8855401011470265925660) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 1080992560946430010) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781975) (lf 138002266832970) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657878806662) (lf 131948912001035) (lf 891817190964641830) (lf 117657878806662)) (node (lf 12282290327) (lf 8855401020266358947884) (lf 12282290327) (lf 12282290327)) (node (lf 69825498701911) (lf 8486511190180933402696) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 7453205256490795139080) (lf 3195163) (lf 3195163))) (node (node (lf 2214830097) (lf 123151745499147) (lf 909835982286176326) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 8412679166894570913844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 8634103170363527299168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 855766401967898636) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 1035913685531148316) (lf 7453205264187376533526) (lf 73735)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 9150620988537844842550) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 1130512368456482842) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 1080962875676033076) (lf 7453223284083444187168) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 8855464061865049227292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14094467220) (lf 8265105220901695832128) (lf 14094467220) (lf 14094467220)) (node (lf 210015244697710) (lf 1130525565817438282) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 32437673631771) (lf 1080969471201902603) (lf 8781442906086034505770) (lf 32437673631771)) (node (lf 172627285393434) (lf 8634103141776224976940) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332689952801) (lf 1080973870188331080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 855777396815904776) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 9060728922) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 6913040457) (lf 1035953267077333092) (lf 6913040457) (lf 6913040457)) (node (lf 3318163) (lf 7453205258689818394636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 7453277321781414592534) (lf 221195)) (node (lf 1053936882281627786) (lf 819740902544556060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449731143) (lf 1008916274136809530) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011597390000) (lf 1130500274499485732) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1204243) (lf 100064886997046) (lf 7305793446681575456800) (lf 1204243)) (node (lf 16174686353) (lf 810742499382820908) (lf 16174686353) (lf 16174686353)) (node (lf 999917328870719638) (lf 1008911878103760960) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3285391) (lf 630578720528236552) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1026930675263766600) (lf 7453367408067613327408) (lf 15944730714125)) (node (lf 12819284142) (lf 8264961099116549947444) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 9150611998930776129622) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7674728314962298044424) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 123154363039840) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 1080962875072053300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13355938164155175485482) (lf 1130485978969063432) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3162479) (lf 891817189219811340) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 7453376395475658784780) (lf 90117)) (node (lf 10773348927599370608674) (lf 1053967664244621323) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4899528773) (lf 1026920777309962294) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 1130496974085505032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 94564040146955) (lf 1071961174986047510) (lf 1400971)) (node (lf 24741897609229) (lf 1008892084880883740) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 117653784674362) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 1130500274633703462) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1035927979182309430) (lf 8191246169420499304480) (lf 10134659219)) (node (lf 3959857203) (lf 8633895976193365557292) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 1026926276613275712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 7453151213295266594824) (lf 3416479) (lf 3416479))) (node (node (lf 2214830093) (lf 1053952273028038728) (lf 8191264192615101841456) (lf 2214830093)) (node (lf 12953575613) (lf 98962086772788) (lf 12953575613) (lf 12953575613)) (node (lf 15369789635) (lf 1035945570495938646) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 8191246156226359771144) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3383707) (lf 6051252713483388846100) (lf 1597575)) (node (lf 125905692565637) (lf 1117019160754192486) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416009) (lf 8412616117599299239990) (lf 5436416009) (lf 5436416009)) (node (lf 1941677) (lf 138001461116940) (lf 1941677) (lf 1941677))) (node (node (lf 139275) (lf 94566456066059) (lf 7453205266386399789082) (lf 139275)) (node (lf 8707655931444491223180) (lf 8265042150715703230492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948559) (lf 1117015860944044090) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 6040272907) (lf 104464611213348) (lf 12147925139)) (node (lf 12685058213) (lf 900814489514475564) (lf 12685058213) (lf 12685058213)) (node (lf 52232909840411) (lf 8855401035659521736776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 8781325793804024987656) (lf 3211535) (lf 3211535))) (node (node (lf 846763051944411276) (lf 1035945568885194763) (lf 1071967774740168778) (lf 846763051944411276)) (node (lf 5033746499) (lf 7896107282434980642868) (lf 5033746499) (lf 5033746499)) (node (lf 1062975421309026468) (lf 1053968763756265562) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195205) (lf 7231790286609372577804) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 900805696709787676) (lf 7453376399873705295892) (lf 9463472261)) (node (lf 11879637157) (lf 136347898544139) (lf 11879637157) (lf 11879637157)) (node (lf 12175328513094792527882) (lf 8412724203990356328502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090799) (lf 138001461198870) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695883) (lf 1008905279020367879) (lf 8191147086930162090010) (lf 1695883)) (node (lf 12819226795) (lf 1035913683048022044) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 136347898544186) (lf 5839151123) (lf 5839151123)) (node (lf 17249018103) (lf 1130514570298343492) (lf 17249018103) (lf 17249018103))) (node (node (lf 5972877333) (lf 9329164346) (lf 7453367402570055188518) (lf 5972877333)) (node (lf 1499317) (lf 1035922479141044268) (lf 1499317) (lf 1499317)) (node (lf 123710025162959) (lf 8486529204579442917448) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 6493992579054663139336) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 126452897726554) (lf 936859779073704010) (lf 6510092321)) (node (lf 15369543875) (lf 963869284760207412) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 9150621011627589025888) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 6125012663782550487052) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 1116978477548142599) (lf 6493992586751244533782) (lf 1237127)) (node (lf 58827831894059) (lf 9150395794262824747036) (lf 58827831894059) (lf 58827831894059)) (node (lf 129755929673868) (lf 1080963974583681078) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192107217) (lf 1130496975696117792) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 1116991672963498036) (lf 7453250305681208459296) (lf 9731940489)) (node (lf 12953460911) (lf 1035913684658733084) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 963875881829974080) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 138004682096728) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 105562176995392) (lf 1071961176328224810) (lf 50031738707987)) (node (lf 12953559213) (lf 8855473077860397006892) (lf 12953559213) (lf 12953559213)) (node (lf 123710025113761) (lf 1080981565830021206) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 7305703361494888349704) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1026943869671735392) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8855464075059188760628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129097) (lf 1080989263351119972) (lf 7584129097) (lf 7584129097)) (node (lf 3391845) (lf 6272640659568023879692) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 5682272796012252938260) (lf 286731)) (node (lf 12148056227) (lf 1080989264223535204) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 1130514566271811592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 1026915279751708679) (lf 7453376400973216923670) (lf 9887580933094851559428)) (node (lf 1351104630041640972) (lf 85770363158556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 1080981565829988410) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1130517866820010022) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1080963973643681803) (lf 999887084515426336) (lf 10403111059)) (node (lf 12148170915) (lf 1008900880973905964) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 1035933475868033088) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 5682272789415183171592) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 1117002668079775816) (lf 8781650074967428808752) (lf 88521223397517)) (node (lf 106115691323553) (lf 1080962874132086836) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1080981566769725526) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 8781559980984648679432) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3506559) (lf 7674566191972782178324) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1080992560946429959) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 900819989488533558) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 1130525561656688652) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 98959939239947) (lf 6493992588950267789338) (lf 253963)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1080989262411497530) (lf 16174948553) (lf 16174948553)) (node (lf 8523800631) (lf 1130514568956166192) (lf 8523800631) (lf 8523800631))) (node (node (lf 810733704834072708) (lf 123154631229498) (lf 7674755351953225105444) (lf 810733704834072708)) (node (lf 1499191) (lf 8633977040986658373676) (lf 1499191) (lf 1499191)) (node (lf 745501) (lf 1026930672914874440) (lf 745501) (lf 745501)) (node (lf 3326223) (lf 7453178234893030866952) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1117010364392734806) (lf 130854635290712) (lf 6375612447)) (node (lf 14161584323) (lf 8486403092794760036404) (lf 14161584323) (lf 14161584323)) (node (lf 6913024071) (lf 1080992560946430042) (lf 6913024071) (lf 6913024071)) (node (lf 3260743) (lf 666609716570521612) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 85771235835932) (lf 999880487445659668) (lf 11074117765)) (node (lf 11879637129) (lf 8486276978811053899804) (lf 11879637129) (lf 11879637129)) (node (lf 15772246211) (lf 1008906380545622070) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994799) (lf 1130525562327777302) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 927837190414745734) (lf 1026919680415924276) (lf 1071961175254482970) (lf 927837190414745734)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 8412616123096857378880) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 2214764553) (lf 105559156588555) (lf 7674755353052736733222) (lf 2214764553)) (node (lf 2039991) (lf 94566456442924) (lf 2039991) (lf 2039991)) (node (lf 123160269340878) (lf 1026930674659786824) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227943) (lf 6272640657369000624136) (lf 3227943) (lf 3227943))) (node (node (lf 123705863938193) (lf 128649974726667) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369576645) (lf 1053941275965472820) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720846502) (lf 1053965466563592288) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 7453178237092054122508) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899086345) (lf 85770362912779) (lf 7305658333195195957270) (lf 4899086345)) (node (lf 90068884532267569981440010) (lf 7896026204447548293148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1008911876090232890) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 1130514567882424352) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715081) (lf 100064886734902) (lf 7674638256163890004000) (lf 10805715081)) (node (lf 11879686289) (lf 1116978477951549468) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 1080969471202115648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1157561459784024256) (lf 5903588682303826657288) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10470252682) (lf 963880280748900424) (lf 7674755355251759988778) (lf 10470252682)) (node (lf 12684992669) (lf 9150638997438796218412) (lf 12684992669) (lf 12684992669)) (node (lf 123709957996704) (lf 8486511197877514797142) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244337) (lf 891817188951375880) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 1053965467436007520) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 8855473082258443518004) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068073544) (lf 9150666050922397696102) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3342697) (lf 7305676342096147333132) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 855766402504769556) (lf 1106053)) (node (lf 12148121765) (lf 125353386295396) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 8486367065097252634678) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 1130534357481406472) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940485) (lf 1053936880133685292) (lf 8781541974282720559126) (lf 9731940485)) (node (lf 130304007577771) (lf 8265006121918684200988) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716473473078771784) (lf 126450683035706) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056371) (lf 1130500274902138922) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 100064014286859) (lf 855777398694952996) (lf 14161240211)) (node (lf 819754100241744018) (lf 1116987273641410604) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120967257) (lf 9150666030031676768320) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 6272568599774962565128) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 117653784674315) (lf 909835989131280454) (lf 103914386186381)) (node (lf 12953460897) (lf 7896071253637961613364) (lf 12953460897) (lf 12953460897)) (node (lf 1876069) (lf 1080987063388209242) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 7453232284685629177876) (lf 1089541)) (node (lf 11745419427) (lf 128651317035019) (lf 11745419427) (lf 11745419427)) (node (lf 936859236700815496) (lf 8486466144289054965814) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324303) (lf 138001461182484) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 900818890580885556) (lf 7453232287984164061210) (lf 647199)) (node (lf 3154468903) (lf 8265105201110486532124) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 1080990361923141690) (lf 16174948497) (lf 16174948497)) (node (lf 16712130791) (lf 1130534360165761072) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 126453166161978) (lf 7453250308979743342630) (lf 84023517546408279781031942)) (node (lf 12282388631) (lf 8265105209906579554348) (lf 12282388631) (lf 12282388631)) (node (lf 53332690034775) (lf 1117002666804461640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 855771899257683976) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 117656200593419) (lf 8191246189211708604484) (lf 1318945)) (node (lf 15235342531) (lf 900818889976905780) (lf 15235342531) (lf 15235342531)) (node (lf 7986798663) (lf 131949851967578) (lf 7986798663) (lf 7986798663)) (node (lf 3195211) (lf 6051207673089068548108) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 1026906486276390940) (lf 6051252714582900473878) (lf 13221798021)) (node (lf 1351817) (lf 7379508363183486566428) (lf 1351817) (lf 1351817)) (node (lf 13624713357) (lf 9150611981338590085174) (lf 13624713357) (lf 13624713357)) (node (lf 1080995317913600174) (lf 1130496975293464602) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473613) (lf 1053941277911760948) (lf 936833390794637338) (lf 3288473613)) (node (lf 62126769446957) (lf 1008892086894460956) (lf 62126769446957) (lf 62126769446957)) (node (lf 1720516) (lf 9150485886046581620800) (lf 1720516) (lf 1720516)) (node (lf 1941693) (lf 1130534361642156102) (lf 1941693) (lf 1941693))) (node (node (lf 1261056276323024916) (lf 1026926277485690944) (lf 855780697632538666) (lf 1261056276323024916)) (node (lf 136352328237236) (lf 9150593961442522431532) (lf 136352328237236) (lf 136352328237236)) (node (lf 6510338081) (lf 8855491107652069310536) (lf 6510338081) (lf 6510338081)) (node (lf 3162411) (lf 747672310840082440) (lf 3162411) (lf 3162411))) (node (node (lf 123158188531868) (lf 136348502523994) (lf 123158188531868) (lf 123158188531868)) (node (lf 1613957) (lf 8412724202890844700724) (lf 1613957) (lf 1613957)) (node (lf 9076870067985174806694) (lf 8634112179761805312100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211615) (lf 8781343810401557757964) (lf 3211615) (lf 3211615)))) (node (node (node (lf 900799099506311300) (lf 819749699509993516) (lf 7453250300183650320406) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 8486322014807327686684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 105561572507706) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 1130534359092019232) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027071633) (lf 963870384875814966) (lf 936853186835775520) (lf 14027071633)) (node (lf 132503030833297) (lf 8412526040109193527340) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 8486511185782886891584) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 855760904141242376) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 1008916276754251848) (lf 909831590145245232) (lf 18143888236565)) (node (lf 12886466742) (lf 1116987274044571692) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 1008923972731666518) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 999903580008464392) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 9150639001836842729524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545429098538) (lf 1117021358905032810) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 855780695619272716) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 6272586620770541846548) (lf 1597573)) (node (lf 15369412773) (lf 1080990361923141643) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 864791192469504054) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974509) (lf 1130493675819008012) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 1116987274648551468) (lf 6051252716781923729434) (lf 10537246853)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 8456454202) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1126035161941164210) (lf 1130514568553513002) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3557007381) (lf 109955995090955) (lf 7453277329477995986980) (lf 3557007381)) (node (lf 1387137825643986964) (lf 8412580083304722071596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087579) (lf 8265105225299742343240) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 7453160220494521352200) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 1026938369496236043) (lf 1071965575716913222) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 8486367063997741006900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 1053967664244621402) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 85765799510027) (lf 855780696156143636) (lf 1409392645)) (node (lf 15503581351) (lf 1117024658312331376) (lf 15503581351) (lf 15503581351)) (node (lf 114362699776136) (lf 1035927976699183158) (lf 114362699776136) (lf 114362699776136)) (node (lf 110621361578709332567834670) (lf 1130491477466808342) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1187975) (lf 963869282075574283) (lf 8781415875692177211418) (lf 1187975)) (node (lf 11879702695) (lf 9150548916650155622428) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906933904) (lf 1117021358502264890) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 138002669486160) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 131950724382778) (lf 909831589474156582) (lf 963870385950048390)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 8634085142770878251080) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7674566185375712411656) (lf 3277083) (lf 3277083))) (node (node (lf 4362346525) (lf 123154631229530) (lf 936857580050448454) (lf 4362346525)) (node (lf 13490495683) (lf 8486466143189543338036) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526599) (lf 8855464099248444571744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 7453160222693544607756) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 1053928081825431563) (lf 7674566193072293806102) (lf 188423)) (node (lf 32438747504683) (lf 8412526031313100505116) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906414733) (lf 1035927978309894198) (lf 15906414733) (lf 15906414733)) (node (lf 7584211025) (lf 1130514567479771162) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957257) (lf 1080962874132037643) (lf 738678305724858400) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 9150611967044938924060) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1605780) (lf 8412679173491640680512) (lf 1605780) (lf 1605780)) (node (lf 210015244697694) (lf 1130534361910591562) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 50029859676187) (lf 1080969473014235200) (lf 891817191233077290) (lf 50029859676187)) (node (lf 172627285327898) (lf 8855464070661142249516) (lf 172627285327898) (lf 172627285327898)) (node (lf 6510288929) (lf 1117002667207360584) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 7305676339897124077576) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 8456454155) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 9150593965840568942644) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098343) (lf 8855491123045232099428) (lf 8121098343) (lf 8121098343)) (node (lf 3375457) (lf 720652912099065868) (lf 3375457) (lf 3375457)))) (node (node (node (lf 352267) (lf 864785695783780396) (lf 891817189890899990) (lf 352267)) (node (lf 1053937981793255562) (lf 864776894657544220) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449862223) (lf 1026930672914726970) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 138001461313572) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1008906378532012039) (lf 7453367399271520305184) (lf 1812111379)) (node (lf 132504104607889) (lf 7379517379178834346028) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553951382) (lf 8486529200181396406336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 5534689829625983565832) (lf 3293443) (lf 3293443))) (node (node (lf 1946378261) (lf 1026930675532202056) (lf 7453376415266868084784) (lf 1946378261)) (node (lf 1581121) (lf 8486322028001467220020) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 1026938371241181270) (lf 7181459523) (lf 7181459523)) (node (lf 3506485) (lf 882780299661443080) (lf 3506485) (lf 3506485))) (node (node (lf 29140078338053) (lf 123153758814219) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486466157489704943750) (lf 1116991672091082804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407546245347) (lf 1130488177992351752) (lf 131407546245347) (lf 131407546245347)) (node (lf 3244399) (lf 909831587729326092) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 891789697939456012) (lf 286725)) (node (lf 10773348923200854310916) (lf 1080989262411497479) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 1053942375476838454) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 1130500272620437512) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 94567328858156) (lf 7305793441184017317910) (lf 1663115)) (node (lf 26941055082509) (lf 1035913683047759900) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1008923970718318650) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 138001461329958) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 1053942375476805643) (lf 7674755349754201849888) (lf 10403094675)) (node (lf 3557187619) (lf 8855256905078282829868) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 8634112159970596012096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 7674512142180183867400) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 1080973870792310856) (lf 8781560002974881234992) (lf 1946329101)) (node (lf 12953575601) (lf 1008905279020417076) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 8855491115348650704982) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 8781541966586139164680) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3408255) (lf 6272613642368306118676) (lf 1204363)) (node (lf 8412526040113556504708) (lf 126452897923174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286921) (lf 8486403093894271664182) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 1130512367516958732) (lf 1957999) (lf 1957999))) (node (node (lf 139271) (lf 94567329153068) (lf 7674566195271317061658) (lf 139271)) (node (lf 8707709976289488486540) (lf 8412616103305648078876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 123153758814266) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 138001461411888) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 9328869434) (lf 1071961175925571620) (lf 10537312389)) (node (lf 12685058197) (lf 8265042159511796252716) (lf 12685058197) (lf 12685058197)) (node (lf 50033349713947) (lf 9150548940839411433544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 5903651732698609958920) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413179532) (lf 1035945571368353878) (lf 114361960693840) (lf 846764701413179532)) (node (lf 5570650179) (lf 900818887560986676) (lf 5570650179) (lf 5570650179)) (node (lf 129757741613220) (lf 1080990361923141722) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162439) (lf 7305577262904345001996) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 963856091224653852) (lf 891794095985967124) (lf 10000343173)) (node (lf 1368229) (lf 136348771008632) (lf 1368229) (lf 1368229)) (node (lf 12175328519692063694858) (lf 8486511180285328752694) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192058063) (lf 1130512368188047382) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433735) (lf 1008905279020367883) (lf 891817190159335450) (lf 1433735)) (node (lf 16040452267) (lf 1080949679992815644) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 7896107289032050409536) (lf 6107586627) (lf 6107586627)) (node (lf 17181909238) (lf 1130517868833275972) (lf 17181909238) (lf 17181909238))) (node (node (lf 2214780937) (lf 900825487650652224) (lf 7453376409769309945894) (lf 2214780937)) (node (lf 16711606453) (lf 1053936877918961708) (lf 16711606453) (lf 16711606453)) (node (lf 123160269340878) (lf 8634103157169387765832) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227941) (lf 855774098280972296) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293649) (lf 126450683035659) (lf 8781587038866296668234) (lf 53330676293649)) (node (lf 1646789) (lf 1008905279020679220) (lf 1646789) (lf 1646789)) (node (lf 131407143297191) (lf 1035951068054077536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 6272586616372495335436) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 7453223278585886048278) (lf 1368199)) (node (lf 58827831861283) (lf 810733703289798684) (lf 58827831861283) (lf 58827831861283)) (node (lf 129756332327052) (lf 1116992771602710582) (lf 129756332327052) (lf 129756332327052)) (node (lf 141303419363537) (lf 1130500274231050272) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805715085) (lf 98964502642699) (lf 765699903489130528) (lf 10805715085)) (node (lf 16174686383) (lf 9150638988642703196188) (lf 16174686383) (lf 16174686383)) (node (lf 52232641470487) (lf 1008911876090445888) (lf 52232641470487) (lf 52232641470487)) (node (lf 17248952545) (lf 1130534363252768862) (lf 17248952545) (lf 17248952545))) (node (node (lf 85231410240267290920763402) (lf 105561572507659) (lf 7453367404769078444074) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 9150620983040286703660) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490593) (lf 1117010363385856086) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522861) (lf 7453277314084833198088) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1035951068658057312) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 9150611980239078457396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121000009) (lf 1117018060370149476) (lf 8121000009) (lf 8121000009)) (node (lf 3424613) (lf 855775198061051916) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 5903633724897170210836) (lf 548875)) (node (lf 15369281699) (lf 1117018060974129252) (lf 15369281699) (lf 15369281699)) (node (lf 5973286983) (lf 864791190053584950) (lf 5973286983) (lf 5973286983)) (node (lf 9224435015574619766954) (lf 1130517864806744072) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 9887652990688889487364) (lf 1026915279751708683) (lf 7674737329858134196246) (lf 9887652990688889487364)) (node (lf 1351106279510409228) (lf 7379562406379015110684) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 1117010363385823290) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 137999850078246) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 1071944679627096096) (lf 12013723795)) (node (lf 12148170899) (lf 1026915279751823404) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 8855491103254022799424) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 5903633718300100444168) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 109960223506504) (lf 891820491110137924) (lf 103914654638235)) (node (lf 12953559217) (lf 1116991671687921716) (lf 12953559217) (lf 12953559217)) (node (lf 15772442819) (lf 1117010363788755030) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 936823495189987336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3539327) (lf 720657310145576980) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1080992562758418538) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 963870381855916086) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897103) (lf 1130534357749841932) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385035) (lf 98965375107124) (lf 855774099488931866) (lf 385035)) (node (lf 3288719403) (lf 9150485866255372320796) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 1117018059967332410) (lf 14027399313) (lf 14027399313)) (node (lf 7986798679) (lf 1130517867491098672) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 125351036928011) (lf 909817290588504100) (lf 1237015)) (node (lf 1396180759362289702) (lf 9150485875051465343020) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 794653) (lf 1035937872303833160) (lf 794653) (lf 794653)) (node (lf 3227927) (lf 693629115311538184) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1117010363385823243) (lf 1071978769856446558) (lf 2080595991)) (node (lf 15235326147) (lf 8633977045384704884788) (lf 15235326147) (lf 15235326147)) (node (lf 6913024039) (lf 1117021358502264922) (lf 6913024039) (lf 6913024039)) (node (lf 3293511) (lf 8191020978444014092300) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 1008892084880637963) (lf 6051225692985136201750) (lf 13221601413)) (node (lf 1368201) (lf 9150359765465805717532) (lf 1368201) (lf 1368201)) (node (lf 1053955576127045770) (lf 8486529194683838267446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 1130534358420930582) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 1035926879402246196) (lf 7453376403172240179226) (lf 1187857)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8486403099391829803072) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 1130517868967493702) (lf 2056381) (lf 2056381))) (node (node (lf 5972959253) (lf 1008911876090232843) (lf 909818390100131878) (lf 5972959253)) (node (lf 1581237) (lf 8412724198492798189612) (lf 1581237) (lf 1581237)) (node (lf 14967029966) (lf 8855473093253559795784) (lf 14967029966) (lf 14967029966)) (node (lf 3260711) (lf 855775197792616456) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454621) (lf 128652189450330) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 1080962874132348980) (lf 13490495621) (lf 13490495621)) (node (lf 1071983720075411622) (lf 9150666047623862812768) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 7674539165976971395084) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 810742494416699403) (lf 7453232285785140805654) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 819740900128636956) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 1026926274868150330) (lf 6376005711) (lf 6376005711)) (node (lf 141303419117745) (lf 1130517866417356832) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456905) (lf 864791188308672523) (lf 792721501253402656) (lf 11879456905)) (node (lf 16174686381) (lf 7379508371979579588652) (lf 16174686381) (lf 16174686381)) (node (lf 103367511405016791359471638) (lf 1116998268757950528) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 85772310036618) (lf 109960223211592) (lf 909820589123387434) (lf 85772310036618)) (node (lf 864795044384964764) (lf 1053936879261270060) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589668512) (lf 8634085150467459645526) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260721) (lf 909831587460890632) (lf 3260721) (lf 3260721))) (node (node (lf 15235080355) (lf 1080987063388209163) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 9150620987438333214772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1080990362862747750) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 7453250294686092181516) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7453160227091591118868) (lf 1138821)) (node (lf 11611185285) (lf 125352782102539) (lf 11611185285) (lf 11611185285)) (node (lf 5436416069) (lf 8633941017687197483062) (lf 5436416069) (lf 5436416069)) (node (lf 1941739) (lf 1130484879725854732) (lf 1941739) (lf 1941739))) (node (node (lf 95118293082253) (lf 1080958476085460999) (lf 7674755344256643710998) (lf 95118293082253)) (node (lf 95119232770189) (lf 8412580074508629049372) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 128649974726714) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 138001461362730) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 100064887291958) (lf 7453250307880231714852) (lf 7748434236364146507923)) (node (lf 1482805) (lf 94566456180780) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 1080969472141819968) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 855766401699463176) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 1008923973335646294) (lf 936857586895552582) (lf 88521223348365)) (node (lf 17248559281) (lf 864790090541957172) (lf 17248559281) (lf 17248559281)) (node (lf 6778806309) (lf 1117015860944044122) (lf 6778806309) (lf 6778806309)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 810733698323546123) (lf 855777397621211156) (lf 872488965)) (node (lf 12282290339) (lf 128652189614186) (lf 12282290339) (lf 12282290339)) (node (lf 936859236700815496) (lf 8855401025763917086774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324271) (lf 1130514567077117972) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647215) (lf 900818886352863243) (lf 6494019610548032061466) (lf 647215)) (node (lf 7449468971) (lf 8412679153700431380508) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353737) (lf 1117019159478976570) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130775) (lf 138001864179780) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 128649974464523) (lf 8781415882289246978086) (lf 118209782145171)) (node (lf 12819292327) (lf 8412679162496524402732) (lf 12819292327) (lf 12819292327)) (node (lf 69825498701915) (lf 109959619231816) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 7231844327605877866504) (lf 3490073) (lf 3490073))) (node (node (lf 53328528793629) (lf 117657073336406) (lf 936856480538820676) (lf 53328528793629)) (node (lf 15235375299) (lf 963869282344288308) (lf 15235375299) (lf 15235375299)) (node (lf 6912794663) (lf 136347898544218) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 6272568601973985820684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 1035913685262712860) (lf 6272613643467817746454) (lf 7231862348606289805445)) (node (lf 1450121) (lf 7896017197248293535772) (lf 1450121) (lf 1450121)) (node (lf 15906513093) (lf 1026920779055136822) (lf 15906513093) (lf 15906513093)) (node (lf 1080995317645164718) (lf 1130500273828397082) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 1053941275965161483) (lf 8191291202118238208026) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 8486529180390187106332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1720468) (lf 900825487046672448) (lf 1720468) (lf 1720468)) (node (lf 140754267504828) (lf 1130517869235929162) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1261056276323008520) (lf 1035933476740448320) (lf 7453277332776530870314) (lf 1261056276323008520)) (node (lf 32439015923739) (lf 1008900882987483180) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 9150639012831959007304) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 8781397851398063046664) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 136347495645195) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369543813) (lf 8486511179185817124916) (lf 15369543813) (lf 15369543813)) (node (lf 7584145509) (lf 8855473108646722584676) (lf 7584145509) (lf 7584145509)) (node (lf 3244383) (lf 6272613637970259607564) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1138699) (lf 94561892663307) (lf 765694405930991638) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8855256896282189807644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 963880277192015930) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107209818288) (lf 1130494776941264932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027202705) (lf 963870385144250422) (lf 104464342777888) (lf 14027202705)) (node (lf 12953460881) (lf 8633886968994110799916) (lf 12953460881) (lf 12953460881)) (node (lf 135804116066455) (lf 8855446067257749012544) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 7305541231908302716936) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1008916274136809483) (lf 104465416519728) (lf 18143888236557)) (node (lf 12886466734) (lf 7379517383576880857140) (lf 12886466734) (lf 12886466734)) (node (lf 6913040483) (lf 8486529212276024311894) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 1071961174046523400) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1053941277307781172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545428901930) (lf 1117024657439916144) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506539) (lf 7453277316283856453644) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 6493947549655459119124) (lf 1138823)) (node (lf 15369281669) (lf 1080990363735162982) (lf 15369281669) (lf 15369281669)) (node (lf 4899512329) (lf 7896107283534492270646) (lf 4899512329) (lf 4899512329)) (node (lf 16175177901) (lf 1130494775330652172) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988677) (lf 1116987273641295883) (lf 6272613645666841002010) (lf 11610988677)) (node (lf 103915460010125) (lf 864776898818342940) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078722576) (lf 1026943867054456890) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023543) (lf 1130517867088445482) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 109960491499578) (lf 792723700276658212) (lf 3556941829)) (node (lf 169328347742228) (lf 8633941012189639344172) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107586635) (lf 8412679177889687191624) (lf 6107586635) (lf 6107586635)) (node (lf 3293453) (lf 7674521149379438624776) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 1026938372113596502) (lf 936859785918808138) (lf 720662262378037388)) (node (lf 1597507) (lf 8633941016587685855284) (lf 1597507) (lf 1597507)) (node (lf 129757741859012) (lf 1080989262411497562) (lf 129757741859012) (lf 129757741859012)) (node (lf 3473729) (lf 6272559594774731063308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 85771235573788) (lf 7453277320681902964756) (lf 2483134469)) (node (lf 15503646887) (lf 131950456062064) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1080963973643976758) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 1130494776001740822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 963869285632622644) (lf 855780696558796826) (lf 1433745)) (node (lf 12819243183) (lf 963856090620674076) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 128651317035066) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 16845881432) (lf 16577650871) (lf 16577650871))) (node (node (lf 117659959222406) (lf 136347495383051) (lf 104464745431078) (lf 117659959222406)) (node (lf 135802505322647) (lf 963864886713696300) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364418639) (lf 8855446071655795523656) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 720650713075810312) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 125351037190151) (lf 8191291226307494019142) (lf 6509830173)) (node (lf 125907571876035) (lf 8634040095779488186420) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 675616915825278988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1053928084040663068) (lf 720658409657204758) (lf 319495)) (node (lf 32438613270563) (lf 8486313007608072929308) (lf 32438613270563) (lf 32438613270563)) (node (lf 129756332376260) (lf 8855491097756464660534) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584210993) (lf 1130517866014703642) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288604689) (lf 1080962875944468532) (lf 7453232291282698944544) (lf 3288604689)) (node (lf 11216124835161333661712) (lf 1026906485403975708) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1761367) (lf 8486466149786613104704) (lf 1761367) (lf 1761367)) (node (lf 210015244632158) (lf 138002668650576) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 50029725442067) (lf 1116998269764829248) (lf 909831589742592042) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 9150611975841031946284) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 1008923970718351446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 7453250292487068925960) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 9329164378) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1008905281033994292) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584145481) (lf 9150639028225121796196) (lf 7584145481) (lf 7584145481)) (node (lf 3490145) (lf 855774098549407756) (lf 3490145) (lf 3490145)))) (node (node (node (lf 614411) (lf 900814492534374444) (lf 909831588400414742) (lf 614411)) (node (lf 1417261) (lf 900805692213379100) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1080973869248479290) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 1130514568150859812) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 1008906378532012043) (lf 7453376406470775062560) (lf 5570207763)) (node (lf 8855301943827497320592) (lf 819749696221659180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108003719927611542) (lf 8634103152771341254720) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 5903624711100845686792) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 1035937874518523976) (lf 891809489148756016) (lf 1946378253)) (node (lf 21475369008) (lf 8633895980591412068404) (lf 21475369008) (lf 21475369008)) (node (lf 7181459491) (lf 8634112172065223917654) (lf 7181459491) (lf 7181459491)) (node (lf 3522869) (lf 7453376393276635529224) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 123154631475296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 900819985864540214) (lf 1646665) (lf 1646665)) (node (lf 130307900137643) (lf 1130491476527284232) (lf 130307900137643) (lf 130307900137643)) (node (lf 3285391) (lf 104463000600588) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 7674755338759085572108) (lf 548869)) (node (lf 10773348927599370608644) (lf 1080989263955099748) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933703852103) (lf 1080963973643714614) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234498250) (lf 138001461084168) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1155085) (lf 1008900880973791243) (lf 7674728322658879438870) (lf 1155085)) (node (lf 1351106279510458404) (lf 1080949679992553500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 1026938369496236090) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 1053942377691824182) (lf 909815091565248544) (lf 12013707411)) (node (lf 3959873587) (lf 900814488306401324) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 8855473088855513284672) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 666607517547266056) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 1080973871060746312) (lf 936845485422542896) (lf 10477894764999764770828)) (node (lf 12953575585) (lf 1026919677798334516) (lf 12953575585) (lf 12953575585)) (node (lf 15772475619) (lf 9150639020528540401750) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 909801897425715208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3441023) (lf 855771900062990356) (lf 1335435)) (node (lf 1368103) (lf 126452293746699) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 8855337975369133785142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856929895) (lf 1130514566540247052) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 819754091852234763) (lf 720660608680460314) (lf 253969)) (node (lf 8707709974640019669132) (lf 8486403079600620503068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353743) (lf 1035953265466703930) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800679) (lf 1130511270421233712) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147990677) (lf 123151745236999) (lf 7453376408669798318116) (lf 12147990677)) (node (lf 12148056213) (lf 8412616112101741101100) (lf 12148056213) (lf 12148056213)) (node (lf 12765570287405265141786) (lf 963880279876485192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 855768600722751496) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 1080981567373705302) (lf 999913479236993104) (lf 2214846491)) (node (lf 13356277955) (lf 8265042163909842763828) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1117019159478976602) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7453151215494289850380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 963856087935844363) (lf 7674755343157132083220) (lf 13221568645)) (node (lf 11208532105) (lf 7379472334386467536924) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 8855446061760190873654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 1130514567211335702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695879) (lf 1008905281906409524) (lf 909831588668850202) (lf 1695879)) (node (lf 12819226791) (lf 1116978477548650524) (lf 12819226791) (lf 12819226791)) (node (lf 1761491) (lf 900825484630753344) (lf 1761491) (lf 1761491)) (node (lf 2056427) (lf 138001863344196) (lf 2056427) (lf 2056427))) (node (node (lf 5972959255) (lf 963875882433953856) (lf 891803991590617126) (lf 5972959255)) (node (lf 1581239) (lf 1080958476085837868) (lf 1581239) (lf 1581239)) (node (lf 15034212566) (lf 8855464086054305038408) (lf 15034212566) (lf 15034212566)) (node (lf 3162407) (lf 7453223270889304653832) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 126453166162010) (lf 1071967769371279434) (lf 87046201075363972919820304)) (node (lf 15369576645) (lf 1026919677798596660) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 8855491120846208843872) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424599) (lf 6493947545257412608012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 1116978477548142603) (lf 738672808166719510) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 819740897981153308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 900825483422728250) (lf 1695823) (lf 1695823)) (node (lf 141303419363505) (lf 138001461280800) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 98965375664180) (lf 8781415878990712094752) (lf 11879456909)) (node (lf 132504104607919) (lf 9150666010240467468316) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 1026926274868363328) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 5460866824533992112136) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590831888008332066826) (lf 105562445430848) (lf 7453376411968333201450) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 1035922480751755308) (lf 12685058221) (lf 12685058221)) (node (lf 141302345375905) (lf 117656200626262) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178801) (lf 792708307113869320) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 1035951066443415563) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1026919679543509044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098313) (lf 8855491124144743727206) (lf 8121098313) (lf 8121098313)) (node (lf 3457381) (lf 7453232280287582666764) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 6051207677487115059220) (lf 548899)) (node (lf 99517413499043) (lf 1117018059967332363) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 8265006136212335362102) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444022773874507946) (lf 137997836812296) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 9887652997286160605194) (lf 1035922481624170540) (lf 891795195497594902) (lf 9887652997286160605194)) (node (lf 97318390292645) (lf 7896071240443822080028) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 123151745499194) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130525563401519142) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1116992771199516683) (lf 855775199671664676) (lf 14161207443)) (node (lf 12282388643) (lf 1035922479140782124) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 9150639008433912496192) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 6051207670890045292552) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 109960491941960) (lf 909834889619652676) (lf 86322065875085)) (node (lf 12953559201) (lf 98964502691892) (lf 12953559201) (lf 12953559201)) (node (lf 15772442787) (lf 1026943867054456922) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 999873890375893000) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 94567060045835) (lf 855774099086278676) (lf 1597603)) (node (lf 10847144912193109417990) (lf 1117021358502264843) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 1130496974890811412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647179) (lf 864790088797028363) (lf 7453223280784909303834) (lf 647179)) (node (lf 3288719399) (lf 900805695837372444) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 125352782102586) (lf 16175079633) (lf 16175079633)) (node (lf 7986798647) (lf 138000521166896) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691241495) (lf 125353654517818) (lf 8781559996377811468324) (lf 3691241495)) (node (lf 1396180759362289686) (lf 900814491930394668) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 191321466421276) (lf 1053952271081750600) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277079) (lf 8191047997842755108872) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1117010364661170262) (lf 7674737355146901635140) (lf 6375596059)) (node (lf 13624729795) (lf 8855337974269622157364) (lf 13624729795) (lf 13624729795)) (node (lf 7449927751) (lf 128651317035098) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 8781316788803793485836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 1008892087766876188) (lf 6272586621870053474326) (lf 11074183301)) (node (lf 1450149) (lf 6715425576528734748700) (lf 1450149) (lf 1450149)) (node (lf 14027415749) (lf 8634103147273783115830) (lf 14027415749) (lf 14027415749)) (node (lf 1080995317913796782) (lf 1130491477735243802) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 1035926877187244043) (lf 891797394520850458) (lf 1140957193)) (node (lf 35737416622125) (lf 8855446047466539712540) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 8633977051981774651456) (lf 14430134419) (lf 14430134419)) (node (lf 2105581) (lf 138001997561926) (lf 2105581) (lf 2105581))) (node (node (lf 5972860937) (lf 1026926274868150279) (lf 8781559997477323096102) (lf 5972860937)) (node (lf 2039989) (lf 8486511174787770613804) (lf 2039989) (lf 2039989)) (node (lf 1843297) (lf 9150620998433449492552) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7305658325498614562824) (lf 3309863) (lf 3309863))) (node (node (lf 105563922071696) (lf 131948912263179) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907571875973) (lf 1116991671688183860) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 1080987064327864416) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178845) (lf 693631314334793740) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13490004101) (lf 810742500255236140) (lf 747680007421476886) (lf 13490004101)) (node (lf 129204227498147) (lf 8264961085922410414108) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 1035933474257109050) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837136) (lf 137999447425056) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026940553) (lf 864791193341919286) (lf 8781442900588476366880) (lf 14026940553)) (node (lf 106114751766673) (lf 810742496966901804) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 105561572720704) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 6272523563778688778248) (lf 3187075) (lf 3187075))) (node (node (lf 10403070090) (lf 109960491647048) (lf 8781559999676346351658) (lf 10403070090)) (node (lf 106115691372719) (lf 9150666019036560490540) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564843680) (lf 8855446079352376918102) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309873) (lf 936853185225162760) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1080987065200279648) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1035926878798266420) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 1117019159881777254) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 765688908372852748) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 675621313871790100) (lf 1204357)) (node (lf 15369347237) (lf 1053968765970890854) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 1130488178260787212) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537279629) (lf 1080958476085461003) (lf 909809594007109654) (lf 10537279629)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 131948912263226) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 1130511270018580522) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 105557411708939) (lf 765702102512386084) (lf 1220629)) (node (lf 169328347856932) (lf 7379562415175108132908) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087635) (lf 1116998269160849472) (lf 6376087635) (lf 6376087635)) (node (lf 3178765) (lf 7231799291609604079624) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638229) (lf 1008923970718318603) (lf 108864402554950) (lf 103914654638229)) (node (lf 17248559265) (lf 8265006135112823734324) (lf 17248559265) (lf 17248559265)) (node (lf 6778560549) (lf 123153758814298) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 5903624713299868942348) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 810733704162213916) (lf 7453250299084138692628) (lf 2483101701)) (node (lf 15503515811) (lf 1117024658043895920) (lf 15503515811) (lf 15503515811)) (node (lf 110514207752328) (lf 1008906378532306998) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291535) (lf 1130534358286712852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 900818890849321012) (lf 855777398023864346) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8486466129995403804700) (lf 7449468967) (lf 7449468967)) (node (lf 132505178546321) (lf 126452293746746) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130743) (lf 138001998397510) (lf 16712130743) (lf 16712130743))) (node (node (lf 100065692762246) (lf 128652189450298) (lf 7453277330577507614758) (lf 100065692762246)) (node (lf 12819292311) (lf 8486466138791496826924) (lf 12819292311) (lf 12819292311)) (node (lf 53332690001999) (lf 8412724213885960978504) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 7305631303900850290696) (lf 3162395) (lf 3162395))) (node (node (lf 4362346527) (lf 123151745499143) (lf 7674755370644922777670) (lf 4362346527)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 8486529217773582450784) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342667) (lf 6493929530858903093260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 1035913683047514123) (lf 855771900197208086) (lf 1105927)) (node (lf 96768164659336) (lf 810733700873879580) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027366541) (lf 8855473083357955145782) (lf 14027366541) (lf 14027366541)) (node (lf 1076488969238724782) (lf 138001461231642) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731785) (lf 1053941278180196404) (lf 8781650062872800903194) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 8634103132980131954716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14094467220) (lf 963875879414054976) (lf 14094467220) (lf 14094467220)) (node (lf 1720444884563640414) (lf 138002265997386) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1053947875249963072) (lf 792726998811541546) (lf 1269787)) (node (lf 172627285393450) (lf 8486529189186280128556) (lf 172627285393450) (lf 172627285393450)) (node (lf 53332690018337) (lf 9150666034429723279432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 6494019600652427411464) (lf 3244331) (lf 3244331))) (node (node (lf 123158188531856) (lf 136348770959450) (lf 123158188531856) (lf 123158188531856)) (node (lf 15369543813) (lf 8634085131775761973300) (lf 15369543813) (lf 15369543813)) (node (lf 8121016421) (lf 9150621013826612281444) (lf 8121016421) (lf 8121016421)) (node (lf 3277151) (lf 855771899526119436) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 94567328596012) (lf 855780696290361366) (lf 106507)) (node (lf 1053937981860438154) (lf 9150404801462079504412) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6375989319) (lf 109957203165242) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731607728) (lf 1130496975964553252) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674638256168252833928) (lf 100061598367755) (lf 999903581619077152) (lf 7674638256168252833928)) (node (lf 16174817457) (lf 9150395803058917769260) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951430) (lf 9150593972437638709312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3252619) (lf 7453115184498247565320) (lf 3252619) (lf 3252619))) (node (node (lf 2214830107) (lf 1008916277022687304) (lf 999903582692818992) (lf 2214830107)) (node (lf 105565935550638) (lf 819754094268170292) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181475939) (lf 8855464093750886432854) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 7305793433487435923464) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338083) (lf 1117015862219309152) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630361895557480490) (lf 1130480481410842632) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539307) (lf 792710506137124876) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 7453178241490100633620) (lf 1204359)) (node (lf 99517413499013) (lf 1117019160485757030) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352521) (lf 900819987072614454) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 1130496974353940492) (lf 1941733) (lf 1941733))) (node (node (lf 11611119757) (lf 1116987274916986924) (lf 6493974574551758274586) (lf 11611119757)) (node (lf 6936768500368374268044) (lf 7896107269240841109532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 1035951066443415610) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 138000118513706) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626131) (lf 117653516009483) (lf 891817190830424100) (lf 99516339626131)) (node (lf 12148170901) (lf 9150449846254446313516) (lf 12148170901) (lf 12148170901)) (node (lf 6107521051) (lf 8486466154184659615816) (lf 6107521051) (lf 6107521051)) (node (lf 3326221) (lf 675614716802023432) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413228692) (lf 1035945568885194759) (lf 111063425810506) (lf 846764701413228692)) (node (lf 4765294659) (lf 8855301945472603127860) (lf 4765294659) (lf 4765294659)) (node (lf 129757741858980) (lf 1117018059967332442) (lf 129757741858980) (lf 129757741858980)) (node (lf 3522881) (lf 6493920523659648335884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 909831588266197012) (lf 2483200005)) (node (lf 127005875298467) (lf 131949851967499) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174300739) (lf 1116992771199811638) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507192090855) (lf 1130496975025029142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 98962086723595) (lf 7453277323980437848090) (lf 1695889)) (node (lf 16040468655) (lf 1008892084881145884) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1117024657037197370) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 138003609010270) (lf 2039929) (lf 2039929))) (node (node (lf 2214780949) (lf 136348770959418) (lf 999903582021730342) (lf 2214780949)) (node (lf 9076653868811560468630) (lf 1008900880974168108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418591) (lf 9150593976835685220424) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 8191075019440519381000) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 125351037190155) (lf 999907975236354118) (lf 53330676293661)) (node (lf 1614019) (lf 8855401024664405458996) (lf 1614019) (lf 1614019)) (node (lf 127008828350631) (lf 1026943868799320160) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293521) (lf 5903651734897633214476) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 1080949679992307723) (lf 8191075027137100775446) (lf 581639)) (node (lf 58827831877675) (lf 8633886960198017777692) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362766885004) (lf 9150639002936354357302) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856716849) (lf 1130534358689366042) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1116991672695062580) (lf 747685504979615776) (lf 5436088337)) (node (lf 11879702701) (lf 8855473069064303984668) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 8855401031261475225664) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018097) (lf 1130525566220091472) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 1116998268757737483) (lf 104465013866538) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 1026915281496997932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738332016672) (lf 1026938369496268886) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391789) (lf 8781415865796572561416) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 8486529193584326639668) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 1053967665586847844) (lf 8121016393) (lf 8121016393)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155211) (lf 963864887586111532) (lf 104463671689238) (lf 1155211)) (node (lf 26941055131685) (lf 963856087936090140) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1117002666804314170) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 1130534359360454692) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1026920777309929483) (lf 7674737335355692335136) (lf 1812127763)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 8855464081656258527296) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326211) (lf 855765302187819016) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 1035937872303685643) (lf 7674755358550294872112) (lf 18143888187405)) (node (lf 21475368992) (lf 8855256909476329340980) (lf 21475368992) (lf 21475368992)) (node (lf 15504023779) (lf 8855473100950141190230) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7674737322161552801800) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275589) (lf 1035953267681312868) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 100061598400566) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 1130493675550572552) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 999903580276899852) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p35282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1e1c38e728e0b0dcc19b928f1d461be41b986c716da2c5405587870e0a3934398834b068612fc5b98af90d46474c18191db101e208c402528f8d8e49e6041928e8df34a7c1bd9279015601ec37c8ee5250202f406080c905560b1c15e8e911d66017494d46f980f64a7c1bd927901561be4940c33706f11be694080c105560b1c15e928b1d223acc72f805d0eda148c37c80d325223b6a94fd29324f14a4677084511c5949e60558e4d25223b9494f837501920b0c2a68ea309ba1cc639880f901fe49e294fd2911dca393402d80ab06f64a8405e80c101920aac15e82c31d663a8c03d929b838e1be473991f11dc1485e0429216a523393402d80ab250214ec94d807d0a46397c040816f252203e4751873106f64a7c950c34706f14a7e040816b015602f406482ab057a3acc0e3876d1ce6034c0c58e2c8e63016c1b9837506560aac16381331d221cc40ef822b253b1bf43a7529b8a6a14ec29886c90d8e1a443438edb010a48bc2808b330a36397c0b5816f005a1134064847d06ea4a660e6856ea52f20943f7c81f0fdd4a563a780b70dfa1ca2949c33706e54a46363928f858609da055d2891ce602ac72f81ad1c9a4a3619b8159870e0dca055d2891ce602ac053808102d606240b8818b1c6e38b401d80890e321bcc3b492891ce602c4053815906ea0dec1c582d51d654a260d381a91cbe3934942c08125153b8e0ef822a82b3030406482c7057a0b0c9468e911d663a8c77281df0a9205641b992851cbe05bc08581051c9a38dc0a18ee2a50b06b4524c3371c99056605880ab014e0dec94782d51cbe1d9c0d386ef1ce61d4c0e6826702c2056452447878f0e0dcc1bd927d2512030406482ab058e0af41618e911d663a8c02e81df00f64a1405382d50ece1bbc3a98267251a3b942a4928f1cbe05840d381591ce60734524528f82d605bc0e6810b1ce606a4726528d836206bc7268e5f2517042c0b7528586f61b2c34781c71ce61be477091f11dca4a043b680d31c5a115c2ce476d85aa1cfe05b876710361c8237cc6c701c20b543b386ef0e4202dc234846b24fd071e06e82d50ece1db437786f90e421cfc05b92811dca15242a781c702e24a140b58e5ea5131e1c1bc528787521672942c17102e605d471b8e2d2507012405052818d8e11dc239927f9da648bc76d527d817a0de293dc3d10b394926347868724f51e1e36586c90d1e1a1c7718787249216743628b2d083e10347708ed323e649ee11e85caa4f32c9c72f4787866e1e1a924c691169b0f2c2694b27810205ba3c3c3351d223b8c36586910d1e1a1c726859f0b3a172c3c384fb09fa122c03383a7078e0fd23c3c78709c2138c7728ed3161b122c2a647878d961b2459b85df0bb616d45908b391da610a412786748e17122c2b447058f0e1c143858b5d066a1b2c364868f0d0e172c5ab85df0bb62c9c5ad8b01895219ba385cb5f0e0a2c0436e88210e161e5c1a48ee316360cdc1bf81471c992c065a08b5f0d221a1c298853b166a0cdc27d478796822d7c5a685351dca1e1c06485488e0b0dcc5808b5f0d561b6458683071dc6209c3828783070e0cbc0a38e7295e70b2c1ba478795e60de2384c7090f0d07b6924878883d707ac0f6869aa4ef496c927d24f10412bce5798b5d169a144c93b926116bd025e04b8464a4ef14c4407870b10422d7c93ac69f0db5490e9218788a4e70c0c938c6c1063249be408926d903e1dd2935c79b06f9493e385880f0d812bce5798349249e0dd2934c3c509a5499e08b831895e72d341a48b1b0386131c586834506fe2bcc3cc83030e061dd418c9265822e1352931c6df0d89498634f86c0a4bf0794018525d8e161e5a92bc4c724ad496e35586daa4b3070c1bf5257824e135292ac70b0f2e0dfa929c37f065e49463cb877f90461dfa927c0c90a9549360df837e8eef1ddc1bf87050f35492e410924990461dca923c30106312026098832e8e6b202434247078e0e1cd2922c7cd0fbe1e42921c823101d49060e68570a47f1c143c1832e8f87208c3e142fb902a1dda173c2fb05ce032a91ec6b10a0e48ee09884eaa4731a3c8f15237858609ca13ac2c104e948d630f83d108b948ce37086c4a4631aac196411589e613bc08a522f810a12141d7844ca45b040c095522ba4563e342048f80a457107c2068f7ea4530b5c913c747244b206c3b3522386c61b52910c06707ea1ae41f9521f80c203ac03947ab8f561cbe3fe872ea43b030c063803083cb07940f3869a89f31ae427c8067090a0fd290dc067090a0fca90cc0850d8e384490bc48708994856193812aa427019c36286b30d6a0fea908c0eb039d483e24780caa41b1a2434a84faa41747c48fd5209890212ea903c3e1092a48163d2920390361ee227fc4ff0d1613e2900c6c90ae147fe2b386d4a3fb158436a51fb9c16148c70851f9839e07448fbc6e90da947d627d84f90d7247ce23f806708520e9c1fa51f18ac612042a451ef80c211fc21683f4a3db0184077842f00e547ae23f842d07e547a635285130d81479e1b586d4a3cb1a448f1c3650da947861628276a3bf07a413947e3903e1f8a8eec6230da9476e2bb8684a3b31b648ebc80f23ab208c41051d38d46143436051d18d4a1b028e7c4c9099600c28d6c30706ad44fe8d691990b7244fa8e6c1e9058209028e5c2d3050d) (ReplayFast.packedGroup 6 0x15321b7c0dd06de38c69468e7086df037405282b106de1c149468e608e0b077c116436f81c2037405480a50e9e1bf43d6836f251a39a21b7c3fd07c60f941cf84df1dba10bc76340d5910202ac741805d056e1c1406a807f06de028c0668e3100c64a149638e551d26077c96580431d4e3ab403983fd25863ac42d8822d0e9e1bf43d692cd1d520f94757c4df1d5d4b3674185b10d8e1a3c343922f1d56172c2f785231b454b0e9428063056e017434992c30f5a1bf43a78e21045a0cac2dc8137027a3aa40818114a5871c1402e92c30916121c7548eab0b724b061d183e29d4f077c9428e5525821d243a786f30dfa3a9c3d68eb109021c1402e84511d56153496484dd1d5216e41d183e6a5830adc02e92c0a597381406b928d1cc93a9e38287b308a23aac2f78523088938c61b780cd01aa39047538e0501ae39940a08e31070e4b160ca81ce9d4f220405580d5258e3a0c74981df0e0a0adc02e86cd0d961b24347868704a619c42e58e790b3e0a842d8822d0e961bdc3fd8ea71d5a196c5b1863d2517097c6594ea78d8e115c2288ea71d56165c2f78dd29d670e8c27383e686df035403f88811d0602ac96292c71d264a94064928b06de3aca945c1df056e017496092851caa1c1415b805d0e961d3c37b86fd0e4a1eb405b928b035e399475891f125863ab2963c2c325494b16363807900f639547498b27058600ac13d4eb38e0a0adc02e80b70e4a1bdc3a58e2106560de41618e9303be4b02710c05d0d8e08ac77181d91d260b0c13d436f80fe4a2c75988a11cc90356055870511023a0c15b805d1d46388494780771d2603541b9836f258e02dc1bc80c101924a2c73292c51c823acc0d886f91d6207342a452c583be0adc02e92852596395475481af0b723ac411691f1258a3ab2945c1a7035239549458e40a5974a1472a81af1d624b26279854ca58f077c15b805d0e4a1bdc3a592c18b6208b21b7c0d506e6388406883871cc9035644080ab0d1e1a1c2e580d51d5a3a0c751928f1d26077c15b805d065608ac3a586f70e4a1d2437987b31c4201dc38286910d0e4b0405b80d1019e399470291f106de3ac472082531cf20a0c2d88eaf09f6138459b47058d8e11d423c8eab245e3aa21b7d2851caa018c751928f1d26388403b86910d0e47c40798eb108f602dc0678e05258e1c141b780cb004a00a409c91ef09ed1c168f8928500c61b3434886872422068c0818045243e1c1409c52c788f611f423f8eab1d5217bc1d18523088d4b0696092851caa06bc0d38eb123e2399206ace831d464a3c74981df056e0174195822b0e961bdc3928e2100ee035423780b725824a1472a81af1d624b1603b846f0e9e1bf43d687490de61ecc961848709163aac75485ef0746110a961c46f00ba153426e84f31d5e3aa420385b907c94b067208eb3164e041471881431d5d4afe3638b6316d218c45b852bd816e1c8437787670cba0b5a95dd22f1da14ae607c80ff164e394a16cc2d9016d4ade16a8719256b20743b452b388fa032a68ac6c71a2a34343188d06a5631b2c3648670a55f1cb4956c80d0e490b6639482d90edf1bf43b752ab8b5e18f2954c1ad035e392a94dc00707c5391615886c705aa1db43b3800900b6017c3778e3f1c8a1d4c91782690bde391a944c07900f6394a706c0e101b23832941c3c10b393ace72a81ad1c813a4672981ad1c7d39fe03f819525051cc63fe873a81571b3436586c701564a6c03f873105de0b1c95182a103d209ea71bc3851c270cd41b942ef8e6239fc74881db00ba02ac13e86cd0d960bbc05380b1251239cc57c8eb305420b0c1bc837506560dec91342ef81560bbc75982bd05d20dd2177c7311cfe3a440ed929b00fe02ac13e86cd0d961b1c16682a1058609ec0158b271cbe01e41778a4901ba2c5473942ef85861b1c94d807f04f60084177846701952926157805d016e1db4392837b0dee0dcc3a5832b045522061638787866a0de20e3c1c70e8d1cc6440929b04a6384c3988e7305de1e1c0e781951c6e050452447878e621e1a450c18b0df1220639881591ce51cc644092a5018a2284398522785aa489c11552a790361d1a952c379068e0dd2951c2bd25430e141ba529f903a1ce294dc0ab1d460af41ba80ab070a3a8e36686cb0d8e0a9415480830586476a177c0ab0d9a1b2c36380b9017a0dd41778ea3054a4a4615491db83c609ea751c0990155393640d87a49c5b11ac02f81af016e1c8439286ef0dee1ee43d484950a660f825a2c81d0e452be615e838b06e91be6040816a815702ac03080c51c262c5457c8e7281571be458a8e7301563acc1c28373066e393412a81451c252c561c3837481574a3c75180ab04fe39fc37c8e7304a6384c57cc37911430cdc0a28e4c8df302ac9478ea3057a3acc13f8e7f0df20dcc1c38e730e6222061298e128e63052c0a28e371c9a040c09b46f9817a03049478ea301560af4759827f1cfe0a04716804b01420cdc72682531c26051473981951c6e094c0a08e12838f206c38640ab838e0dcc19b86f91696071c1b980ab251e3a8c726873106961aa45a486d923ae474a382c42d09ed071e950837b251e3a8c37c8b090d8e2d141318885110202ac03d81c68df302ac9478ea300f61b1c37c88a1114a2c545b682630e0a0dec95081c7817a032415e8eb3038e)) (q (ReplayFast.packedGroup 6 0x9f40158b271ca206b458a8e611d97037495e41b5a5b206d270bce890b723b2a0dac1b51102385c95692cf1d114b6e40e87188e7f1cfc16b52cf910202ac363922f259d4b4607080d31d16114470e52b188a219d270bd285036a22040558e170b62394270bc0ab1c2e06d444092ad0bde4ac47478a4b259f16bc74352b18d961b2436385231b5e18ac3388daaa55b02ac2d881b49dbb0edc2694e17a50a4a240da80ab01aa0ac444086c71d02394c02e85b91d3248bc5258e171d363a8423a81af0a4602dc39087230e4a1bbc37986f70ece1ecc3a58edd04560cac1b9837b05b618ac3138dae9dbb1b1c2dc8e99245e3a6c23a8e5c8dfb012c05041b5a50a02ac06a82b111021b1c0da922f14961bf496c8e811d42394c74d847b00fa385c02e8a4b1d4206bc76e80b70eda1c941bd86f706e61d2c195822e9c2f018c06680e101b2034c74e8e031c2e387a76eca4b1d42148c0d7807d00ba4a1413e8edd016e033407080d901a63a747018e1f25c610b49674edd80fa017439187250de61bdc3d9874b045a397600784408dfb06d452592850156035415888810dfa39742f7928b1ca23b74747528b80f601740ef870504d21d24905c81d0ea93b76055888101aa06d437e8e5d0bde1b1c34786870a4639a62e58da29cbb01ec52586c7245e4a140318e5b1d123b640d781df08f6292406680e101b2034c76a8e0b1c4e385e021842d00e51bf632e86fc8ff74ab43a546fd94964a1415886fd08ea17bc31e87fb0dee1d2c70b8e8f1c6b01743824e178d961b2433886c7145636ac38285231ca11bf6140827f04fa01ec52586c7245e4a141588e271cb63a2473e8ed900ba1c14025847b035e1d243a586f30dee1ce439287fb016e18f4070825f0dfa3b52525c48b25911bf603f86c7245e4a1472d82b101d211fc05092c902e23b6423d81af016e059406e80fb1cd639fc71a41b58156035444086cb0d921a3c34385d30dfa06d432e867106df1b1c9458de6836b06d437e807b110239a4343868f0ba64a1405580d505621b2c364836f1ca2077c38287470e921bbc37987670eaa09a42f78e5b08a219d472e80e10cbe3b721b7c6cb149606d444086870d1e174c05580d50d920dbc33a865d16c12d9e3148da896c3027c968436f8dfa06d41b788811cd21a1c34785d3250a02ac06a82b101d211449588b610cba4b449678b0e96c31b1c2f7851f1b452c3e7448e0b0e0a03649144a4b836a1bf403d836f11021a1c34785d3250a035405586cb0d921b1c5a18b0f16c22d9c74f82650bde18cc33a80e908a23a2472d816102be292452580dd01b24b3c9058e6a836b1bf403d88811cd21a1c34785d3250a02ac06a82b10d9a1b2c36486c71d464a340d092e71c2e0a040698b43161e2d8474f8a4b04ca19d40af92db1ca2393c5a781b51491385e03d8e1d1c2e386438280dd034e4a52973c46708de11ec23c8e251d9a3b44140854925b712bc74fc6c716c22d9c31492be8dfb220473480ab01aa0ac437e92d91d023a64701847901b24b6c70f8ea7081e3a7a972c72110361c5a96dc6fd25b2380c74c92db0816101474e84571d2d1bf696c836f11021a1c34785d3250a02ac06a86cb0d92394c37e80ef259e197433892d0a5c701fc02180a0a5c31b1c65b862919614b466d28cb302be2b7a967c06300e648063668043008a068a37ec0ab1d320dbc44086870d1e174c06a86cb0d9219d474e865f1a9a101c74f436f910239a4343868f0ba64a1405580d505621b3436586c907fa1bf4751928f06de387c7408e531d32034c23c8ea71c064b4433a8e9d0cbe3694659815f15be4a340d04ea7806a4a6c036822d0e1a003c37787a507c50dbe94286fd1d460ff444086870d1e174c05580d505621b1c753836f259e12ac900828116c22d9c3148b62a40339a470e8e251bee1c1423c929a86df037406c80d31c3237dc8f8836e9d4f3a9c07080d31c511bf61fe88810d0e1a3c2e9928501aa02ac90092d925124b6c37e8e0d1d4d1bf622882b10d8e4b0437e80dd01b237f46fd8e0b241617bc6d152c188ea11e476546fd9cd21b1c37e8e871cb23b2c38285ef0e9632c46d186f702c24b7237ed2e10e0a1d3c94d86fd1c161eb496052e18d8e394474485ef074632c46d183e302c24b7e3d78701816e1c04395529b8e8e1d3c37786fd0e1a1eb494d52db91024b6473486870d1e174c94280ab01aa0ac47408e991c0611e406c92db08a23a6c1d183e30f4a1eb437786fd0e1a1d3c036800504594b7639280b6a5b71b2c364867525ad4b661619280a5af383415892891ca63a6474e8e0308f2197c6d28cb302c24b5605b87210e4a1bbc37b870d0f524a6e94d806ca4034b4490052d3901a1ea2900c0630d221a1c19b928d06f204f490080c90a9213da968c42f0d22134a967c3fd0d223a9c966c42f09a54b2e1cf870507c64b0e3a787d90f593a9e03d8e690d0e1a3c2e982b10d961b2433a8e551d4e1c143a3874b0dde1bdc3b387251dba197c7668e5d1dbe11e40d780b69dbb1b1c6f38cb304be0b5a753c07b05621b1c7458e511d1e11bc32f81af1bce32cc05b825f0e521dbc16b4e6980ba017c7434e5580f60ac43638e5508de197c6f38da51966097c16b87670dde1c843a380b70e0a05847284e559d163b3438284790e9e1bf43d683e307ca0e8c26e8ed5090e) (q (ReplayFast.packedGroup 6 0x92419f86c90d8e2c745888b03189e0bb462e85e10d8a317a588cb11059a0c1c5b48358963b1b1c347824f0d96167c5ac82490d0e2c7467e82ed05be34342ea8c151a092da61be925d0f112d66174835105ee2da45ac85e116d52c463638b1105da0b7c3638cb90d1e1a1c3658249049e167c65485d5196230562e585cf091a194a602d2a5258a30546028e56a5db12042438460980b4a1434986870d8e092419f92ed18094b1695292f3258a3a92967d26f062d4b1613e92eb250a390c74a827f050239ec7118253258a4b3c70352f3a54a395a977c4af0ce94b8e32c864ea57f1aa429c86da982b4a9497792e30f12208c3cb92bf1d4a093c73d837d18294afe9778e5704fa4bac74a92e30f12208c3b9827f257e4bc61818316a5df4bbc976c32b25da09f49758e9525e609fc1418ea51c4609549788e06a5eb3ae423a8ec0a5d7020436392eaa5e7020413e86c71cf6094c1278e071d4a4bc471182811d2a078c13c52f1a50a390c96292cea5df0cac72b92eda55e0de2975c27925d300ac59352e783b209e295cc41d007201b260ac68f0d961b1c2cf92e7182a313c0fe92b8a5cf0d1c1a18b9d03fa33f2971c35906b60c1c18192bfa57e4a9413e8e571c0e4a1472192e71c46038c97192c5031638cc09f8e66a5cf0a0c1408e7b04a23a9295fd2bf25a3395c04092851c8605bc08292cf828238ca963c1451c854b160408105031e05b295fd2af06ea1b1c95cc347069a2df2952d2a5255f0b2c15e80d4a43f0c1c1ac4e7f81ca39fa410c823104249d28fdd1fb1bf5484633c86529daf03fc0da4ec38d1e1a1c3638ea78b9e195a751c48301953a7e15682af1d013a5e24785489d23038c9714e77820a2c9a71cc0631c710b66363864f0cae196423382d89c9f38fc722c2cb254938fe16680d49c730cdc09b4e0d870e4842701c3031c9d34569738e39034e38ea5b6ce63034e06a472992851c7d1bbe3778d151c3d292604182c30d8e09dc13d827d03b229225b0c37b05b52c3e01a808a8e5b1fec77146f7901a1d2a379ce0d1cf91bbe14282811ced0dbe4068710836b016c05b92af0265035644080ab0d8e1a3c34380d5056206d437986ef1d1238f49688085245e016c2e98e8708f24b1c740807b161e0dcc195836f1cc22c54064844d005a2c9c72881ad01fe02dc39286f70e5a04cc26e84e70a9a3a3a1b7c07b08f2016c15886cb0d9206a4338865d0b5e0dbc39f4b0f8dde22043798e89015603540da92c71d0201ec363922f1d0e11e4343868f0ba64b4471e8b610d961b241bd83871cc206a4722867104be19742d78cb29437038405b46ef80ba2d8437981b50156035415888810d961b2434786870dde094c33885cb1436391c705865d0b6205147358b1505863a6c1b78b0e9437094c0fa805d05622db42d88e031d3e084c32e8ded143636946598beb0c661cfc18181611c9f0c5c0f683589c5f208c3c44e038d8e48bc2d892c716da0ac432e805d1bda0dbc3198e031d3238fc0a281410822398c7178ea7162a0e1c70f80bd25891bbe37980d5110202ac36686cb0d921a3c34386710b961bbc963865d0b620a8473b836f1d3d1bbe34786cb0b3e095c3668e4f0dde4b1c150865d257e09fc1428e991c3e16e46ea859708a63a5a377c1db00ba0ac436686cb1c2e38341168e9f0cba1d1c15086ef05861d9c58a82d701ba39aa727c0610d8e48bc706865d0b624afc6ea8ea30b2e038c0218ec3085601ca706c27d04fe4a3c74d4df7881e3b5a6f3c3a908c92db606c80d31c1a11446fb4b618de6035444080ab0d961b2434786870ce2172c90f86c71d1248bc32e8e870b5e379a381c0dd01b237f2379c0ab0de617bc38180d51102487a379d2cf0e060174055847500fa03541588b61251e393c3798e63035202dc39286f70e96051470182531cee16c40ed822c8de702ac06a81b500fa11d438192cf16c2393c5b6928f257201741588b15070e02f406483730656073c0b886f31142062470f8e2f050a39dc12981411c051bce03e8e911ca602dc39187250de61bdc39c872d02ce04cc29184dd0a9a3a82727d28f019a037407080d901a6398c74e8e031c3e0e1c030804300e612a40eb4b6da51e393c0d48e9116da398a727c05d05624af25b6d28f164e041471786f902e2017415886c7070e22841b98e1f065600ec04487170e321bbc37987470ed208bc16b86270c562db25b0d2cf0e060174055847500fa06d406a82b10d9a1b2c13e8ea316c20a841298e030cba036439f81a91d2222847314b619d4601fc13e92cf0e0602ac23a807d01aa220436586c90d8e1a3c34382c304f62c5401581d9164e4b9c52480dd1c9e19c42e5865d0b622d82973c1a9035a393a967c703015611d403e81b501aa220436392cf1c7e020c161827704f62c5413e802b03b238ec59380dd1c72069c52452cf8bde487a95ac755255b4ad416b521f8d961b24363868f0d0e19c42e5865d0b62379a68ac27f1c351dd6022921e8e0702ac44080d5036a4ab474085ef259e39841c3837306960d0c36586c90d8e1a3c34386710b9619746f38cb91be22fc468a85d706060dfc6ed87990b3e1c0c0fa8775062d4b3e055888101aa06d49568e811c7a016c23a807d056203740d4865d0e7e09fc73a8253028a3802956ce3d00b611d403e82b10d8e020c161827704f6) (ReplayFast.packedGroup 6 0x39f470d83a3006a05760ae80889c6301641d185b907ce4cb426e8e9d090215323a3c2c5260d1ca636486cb0d8e0b1432982610cf1058e36381630a363b649178ed10e524bdc75f87472552069c71847479dca1d1c15a847900f201640ef93378b724a5297bc0cf01b64cda725c6c90d961b1c248865f0cea33043188cb88e53058c28d8ee50d8e3b649178ed108f23a8472587291d7d392e28d8ea11db2036472582b91d614a3e2e98e718b7232c26fec2b925ed1d1e4408e8e8e5301e402c86c7010637f4161928f1d1e09ec1bc837504fa0adc0ec832b06f608ac3a787470fb2206c3948767016e0b540d38eb115f239c20aec15d00214d061408e2aa67338dc75d4e6d9c5a2be47365335a5423ada98dd2a11d093b7e19583789c5b02143638e2c9d93039c2324e2d88fa03d4716844c9d8302ac7604e4b810a1b1c06680d9019e036c99a827b0042032c23e8ead25ee38a2715c0350119099e02c8ee282c701e402c86c702c6146c76c8085245e122499f844d1da23a841ce83a91d9200e4202931b1dbe114471580cf1c960aac15f82c91d623a3c14081df04ce01b41b787569c97021424486c7089a008c7258652a6374c6c23580db0d8e194c32b86590b4e125c90293389db3146c28f8ed8a65b11a402c83a326594ce602c932d88160f8a994cee30e8e4a6c682c81b0b4e1d9c682864ea5b31b1c96c42618d8e020c13d802104c1392e042934484c31b3436586c7010609dc13d80cb03c64d020b1c16304c2392c98dc2cb1d7d392e7258ebf028a2c547384d058cb20b6a130c15f02c201e402c8d050922098415582bf05960b1498d8e95262a3a94067803505024b9404442619a0a120c363865304c24b66042844d096638b601180ca84c3148c0b1932d04c23ae2682c0790d961b1c96c8085091211341ce83a908ca021c68282ab05964c6c71693289a0b1b2c36392d9010a122422683a908ca008c06580e71a094b662918163265a3ae41658261828a2c54735416382c64d0c75f416382c64d0c99441638a46058c0af816100f2016436383d908ee4b6499c849109064d1c98d8eb9019e00d4042844d073a022c38d8719101a207437a87230022098405b534789061a3c34386c705960de432b833b0b9d4ce629186cb0d8e4d1c0428489089a0e741d48465010e4d2415582cb26724c6a9a4c6cb0d8e148c9a38085091211341d4846500c61b2432980cb01ce19e29a3d3431d714d1625980caa5b34b6499f8e9526870b2c94052d99d364b6475c534181d20aa299fc0830d8e0b1413d802f0912113299ec5a725294cee241868f0d0e1b1c0418dfd058a3a9a99cc0791c5b036c2058e2ca64b02dc01b9324a66f38ac2288edea6373afc75d8e230a464c6a99acea11c3e3a7429184511d354cce9178eb9266317bc222532f8e5602da996ce4b0a46391a995d2bd1d2949fe363927ea6531b1c75b8ebf245e148c75c53279d2a0ad476053258e42206c386806ca64717bc223532190361ee424b53038d8e4c0a96ac41100b24b52960d2c11da611c476d531f84fe3a5298ec721016d4c6e2288eb8a6334c1474a53178e7e3a5413f8e7aa62b1b1c23984771d724c4e9178eb6a6233b0415b8e84a5774aec76c530f8b721c1294ad29504594c362f78e94a617189406a4807903e201c342530989ba153c2a353078b4e195a982c2ad1d494c0e2e28656a60310441f152ff88220f823fdc7fb045d2d1600880b7168a1bc28edc7d90eb539e63638e791d26020c8ed52fd866e0e12147c1e3051d4bee0f182a4a5f3040c71c47af8f2a1eba97bc07f0d8e0a4413b52e5a5ca02da979c723016d480e24a92030e414b1615f866ea57b020c6fe52af9c760e02147c6c701060a3c13c4c159a1a3052956c2bd06e9497603d8266a4ab0ae413d4dfd8d8e37f2912c1b124ea0d64765c8250f17207c3c54e6f8ffa1d62724c26901121bf63ad87d90e390a5e03f80e7052e1bf271dc8130f351c0638087c09bfb07a4160827a8df71f6437d4d0d989e38ec0a88df8989f05240a38dfc982b392473781451c1d301633486528f97207c3e54789a4aa1e22409c81510252c0e39480b69127395c9428e428f931f243ef882a8ea704fc18c416f86060c620b5cc0516064a9497992851c861d4c73381a900b63a9444986cd0d8e05bc0b5801f005a04140d28c151d2a313c6868ec11d96119c23a844d1d713b2e156807b1d9534367338e430d0e1b2436386911a0a120c247848d1d763afc2b78eb70a0215642738d6c9a0b1b2436586c70196194c0748678989f3a9474a82ad00f6037444986c70192113475c8c4f05923a1494581df0b4e09a432687550cb24ab2627cea51d2a0ab403d80dd1d8211d495e4c15813e4baa3a9c893250a390c02d8ea50d8e05bc0b588a1005600b408281711c4638cc03b80d30076022438c8717103a206c39187690ea6305413d80c905560b1422682d71d823ae432f84751d7602dc8f881b11d7d305671180771d4a3a54156826903be077474282451cf52d6675286cd0d921b1c1bd839b02de05ac450802b020a05c47118e3300ee034c01d80890e3220743b482d505560ab413d8e94963b1d4c91282d491271b3436586c7010601fc1528892870b0e141b94b03980a2c0c1c28c0516062c4695783749607395c347824f0d96167c94286930d0e)))) (q (q (ReplayFast.packedGroup 6 0x1b2c3638719859648420adc15b02c6113675b8a4b1c86052475e415d89221b2c3638e7d057e019c9178e2500fe11820adc1630e56056c4408ebd02a232c20adc72b02b605740b1807900b2113476084790e322db43d4880d0e4a02dc0d380d51961113639583d902ba1b1c65e8cb908e2291c20784051bee3af4042844d05960ea432992d91d89291e0ae83d902b61cac65e8cb908e2058c2a481570d9a1b2c68a82cb058a3aec7528eb91d2a11448f88e23054a068473384a902ea0a045234d1587b23b0a65ec68f0d0e1b1c1558ea699730f640ae868f0d0e1b1c65c840f1d7a0b2c7534cb98e560f640b1815d0a9a137403c8059197202dc39087251036203438687a925ee0f8265cc163034e3b0c1658cb19d7647c4733472b82b6058c0ae85490a9e153426e807900b211ac2058cb1257a32e476088811d2a3a9415a865f09361ef43e0880d0f2a1ea439583e5016e05847254cb9859232e2658c40b08d6056c0b1815d0a92153c2a684dd00f201645878ec116da32f40b08cb1016d32f634383d90d1e174c70d8cbc961f102c235805919720aac16582c51d2a3a140ef828f07c20e741d18e371d710a3e36387a50f5a206c3ec87b90e9e126c11686590b4e19320adc3d902c605742a6807900b21a1c348815b1d920aec1478b0f1c3a3b049608e47056a345405b8e551c523ae268ac157034e34547338e6186760de272ac3a309ba0164392880d0f524bfa723d2bd0a9a1a1c3488e951c530de419d84fc9c3b0aec36386530cd24ce2147c15b0576058c0ae85491d924af42a7854d09ba01e402c846b081632e4760828f1d723a6c57c8379056a39ac195833b034e3b5c723428f80b205740b1854d09ba15242a7840b08d60a3a65cc46b0d8e194c32b86590463169c65c415b87b205740b1807900b239f476084790462387438c87a9101a1c9405b81a702b62c3c7358e67057a39b2587d1f115f23aea0adc3d902ba39f4760847900f208c470e805902c61c643d4880d0e4a02dc0ad8161034e1e9440d8717087a39c45878e288e3311e41ec854d09ba016438c839d074638dc70b8df707c938de3638e31810a113270ec2ab25424c4238cc4790a9a137402c83e107ce103c2dc8e8c84630f640ae8e7d1d8211e40b185490a9e01e402c840b0e3232c411885b91c3a3a1415a8af9016e069c730423180b205740b1854d09ba15242a783d91cfa3b042058cb108f21a1c34785d300f208c465e4e1d87b21b1c70b85b9010a1134740802f24a932f623c92e119730f94902849a996311e4901471988160f640ae8e7d1d8211e40b185490a9e153426e8059051f0e8c903423182c202dc15582b7263505760b1848b091e057475b80d50192058c245933502bb058c247848102ba3aec06a80c902c612040ae92a11d7505760b1848702ba220428f8eb882bb058c24784810d921b2c11886751d82057415a840b090e122c233807902ae016434786870d8e174c38c85ef051e02dc0b08e19197a18ac65c471980b23aac70b8e54851f1c9440687a90e42206c3dc840b00b20e8c99683e10b72137474185470cbe3b92118c23102c6121c064851f1d720de457c833b1cd60514723423182c6057424380c904620a3c9508eb8851f058c247868709161a3c2e98ec101921b1c2f78cb10b724c6a118c163091e3b040ae82b5090e119c064807900b2058405b8725101a1ea43a5931b03be16e499682311dbe3ae20aec15d257a220474a415d82c6123c24086c90d96057433a840b1d82121c24584670192030c0ab868f0d0e1b1c2e9871904ee09f414781611c32386e2dc8e4b1d0538669708cb2851f2db403c8059051e3aac32f873e96db0ac415b8e828e3301640348e931d0216e496b415d82ba4af471b8e9482bb058c2478ec1090e122c24084670192030c03c80590d1e1a1c2e987191c3638740ae8dfd1d2a3a0457c82b71c622db496f415d9c46057457c81a71c313876365808708c1386e3638e9b1c2e3ae413b92e106ea0bc4659471982c6119c064807902c2057c70d871902ba37f49508e9482bb058c2478ec1090e119c70f815d1c39386e0b1848f1d82121c2338e9b1d12057615b815c8e3300d41d1808b0e361c64406881d0f521eec70d4e7187b21a3c34386c71cfa174c74591f11cd639cc73085ef1ce13a2e76a8ee10bde3a2a731ce6523e23ab2714ce2923e2398c6fe8e189c5338a46fe8e9c9cfb1a3c34386c71cf93a2e1ec868f0d0e1b1c9478e8aa6931b2436586c7092211bc93f934785924842764c0850d8e11341d480230d960aec7168ec901953b1e20784051d8d4c0e1649302a68b12bc33c534380b24cf299bc65f092d4c2602c92f7800e01b2772c54f09353b662da87049cfb0afc7534e1b80b2102c1f0930909290a3e03c8059016e1c9440687a907460a3c73e80c90a9a137470d83e09cfb020c390881b0e1a0164363827b03c639d401b806d1c37103c746428f8746020c02c80b70e4a20343d486c70b720f9c26e854d019209ec0ec929482bb020c03c8059016e058c36382b9051e37f413b827b04fa00840ec815d1c363896364848b0a92032c07a80f10ae1386e390881b0e2e01e47158e2482bb01e402c80b70e462074378872110361c5c70d80371cfa3a2470e83a302b939f602c93369c371c8c40e86f10e42206c38b807900b2) (ReplayFast.packedGroup 6 0x1e402c8ec11d72197c6d5873f0bde09f413b8e9484cf1a3c3438ed30ba61e920b4c231092205a41658379066a0574133872b05960de4195807900b2123c2468e871da20abc0d78a49016e1cb474c42679d5212343954169846212440ae816904ce1ea20b4c23104ce05a40d68c051d6e0bbe9648e4282d308c416e826702ba056c03c80590d8e3adc742922f0e520abc75c8e95016e077c3919343103a195c32687390f66030405e86590e7e09f4140827f1c4639ec02580a102e2111412f816884cf123475b4231892205740ad868f0d0e1b2436586c707b21c6433a823111020bbc2e987a50e223a0c2dc8b671b4508c6248815d0d921b2c38c867504ce102c0ad80591d4a1e1c6028ec10a9a152432f87a509ba153c11847878e32270c95e932702ba1e1c75249c38922057436486cb0e3219d41ec815b0d1e1a1c2e98ec11d4a1e9632f87108e33099c248815d0d921b2c363871902ba124413387a90f4a30142a6854909ba153c58747a98d921b2c36393468f4b099c205815d00f2016436387a5260a02dc39087251036203438687a90e963a1470e8ee300da169c19580070cae0f8406284dd026204f472147a585ba1e941578e848f4b099c03c80590d8e02dc74a933f058a4c1c4e142dd82ba3a92133c49102ba056c36486cb0d8e099c95e82dd110219d475287a5180a3b0474a84870cbe2db675c85ef1b551e960ae8267257a0b744408ea5264e1e1e205807900b202dc390881b0f724cdc76042dd84ce032424782dd180a398495442dd84ce03243c384890192102c0ae807900b21b1c723932b04cd0b661d18cb884cf102c1ec849102ba056c34786870d921b2c13386750ba60b6476087110cbe0b7475247118d8e36cc6d586311b490b7602c8e831c4216e494d42d9a6222db417742678192102c0ae80590d8e123c13380b1035e30147478eb106ea0de41bd832b05b24ca475042d98192030c363827b04ee076413e922684cf123c064815d00f2016472583790656099c7478eb1055e02dc3968e6284cf057416e825904ce3a7c1598e8284cf0b740648e4b06f20cac1ba837b0912102c0ae807900b202dc392880d0f521d2c38882d904ce3a2216cc07900b202dc392880d0f521c8c40e87b30e42206c3dc840b02b61b1c1d1932d088e0f842d384dd0c9e0b6432c825f0936153c64147118192016475583a307c2139c9408e4085bb0324725837506f61224061840b02ba01e402c86c71a0a09ec13b81e304fa398c73582af1d1239d401b806d0e1a1c4440d880d0f4a1dac99682dd0b4e4b8a735c0c902ba01647558e79074600dc036870d10361e9475783e09cc71b1c06480c308160dd41bd8d0504ee09f402c80b70e4a20343a5876d1c4303241bc832b018638847414d0580b21b1c7498e81055e02dc70e8d050e41392e06480c30816057403c80590d8e392c74a827b03c63a147528e7b055e4c9272ac6790c9d392e24480c90816057403c80590d8e391e98280b70e42270c40d85a70f72193c32c849696873aec76080f51c5a2d0c0654e459d7611fc75b4e25890612347664cb9816e32e43914e1b89fa15325a1cb431d71385e03f808508c134561d193229907326c6478539190532f675b93331d8130160d78ebe82bb09240ae49c38e4a20343d4932d1d710576951815c8ff71fec05b439d85663b8a0aec15b0d8e057475d80f5073a119c22692f513864c4a1cec15d1d7603d40ad839d1d7e32c4240844d13863adc52592c6873b057475d80f502b601e402c86c7035e0e7422693111d8202dc391881d0f66270c75b8067245e3ae45a180cb0572385a5a1c6c701064c344e649c39d823a1434786870d8e0f642dc85d31386271c6d18c931b52032c31482b91b4a3a54170825f1685113636382bf18090e760ae8ebb1d0a01e402c847d08fe120c75c8eb726223b041d185b9016e1c9440687a9260105761ce844d08ce11ac237846902ba49fa226ce85073a056c65e854d0a92057426e854f1d82113434786870d8e0f642058d150b72174c3d28da91b46206c31487b9093532f60ad80790916123c2438eb71d823ae42dc83a3197a4cb26fec7a71bef20743d94d1580b2102c6fb439d82b601e402c86c71a2a37f47228ebf1d0a3adc0d78067245e3ae470d9311016e1c84391881b103a1c343d98441073a003c98483fd1c49386e36382bf0ca6195c70d85a71d2a108c1598e1c9c8b1b1c2368469257538a607880ca9c4b4cf41fa4e1d80b202dc390881b0e1a01b400292949c371b1c041827705e70bcc0654dfd9a2a056c03c80590d8e030c06484671d7e3adc0d7922f091a3ae49888ec1016e1c84391881b103a1c5c3d98441000e37f470bd3311d2937f63638dfd04ee388c13e808c9a2b056c03c80590d1e1a1c36383d908d6102c68a8e7d2622174c75f8e851d8206bc2dc80b71b52368c39087250c52206c40687b90f52126c29c8df787b20f841f2839d074638dc70b8eda9a2b102c23583d902b601e402c868f0d0e1b1c75f8e85035e345476093110ba616e405b8da91b461c843928629103620343dc87a9093614e41f24d1588d6056c03c84891d720e8c65e85b5265932f63d38cb9903a1ecc22041639c4637f474a415b82c6056c06b80d901b632c49518e6282b732e40ad930b2546056a65cc15b148f3914760472b8d92)) (q (ReplayFast.packedGroup 6 0x16d48c949c9808603ac0ef82af00c2094c890807304fe4a2c2da826923261d54216881d233a1da433082d693870b5c2ea82049127452c21691449103188c22e47b78b6a422a3d2c25322211d1e7b6874720f91d3e8fc874b86c6073a3a3c149233d1cee0a4914c87f7019c1fd4737829245b2396ce6f0e751c8629c8b308e231e543db46efa5460982226c4ab08b910fe40d873684c311341308eb9250a020436686930d0e1b2c118824d04a60cfc21f88a10df20aa40c492eb06523a943778b590d0e1b243628352845b203440e87450e961da4102822d0df7175416b443fa50a1c44118815711263a147338ea51cf606a406e8b2703b60abc03e815702d600b407c81051c6600fc3909295045a10fc37d472180fa169c2d885b51d823adc24691ef0e423aea37dc0110df61d3a388c05b00ba38f2130c26102b60934703470587da13f2130c2611cad0a3e04191e084c3113436486cb00f23ae47428ea504c206cc1478ec125ea1c148f88cb10cea03843888ec11d0a1a3c34381ad1c86292c2e98eb70f4a16e40b08e188e23056c70382531cf6076c157805d11011c16388828f83663a14752815b1c0e1c146588ebd051e094c73d428f891e153426e85490a9e038423482af00ba01e40ed8721035a390c5258eb70746101c14783e08e43076c0708469055e0174363872d252a1c842d3881b0c9a195c3b38659058a4c7c16b47059d0a01e46028ebf08e6148c0ad8e0701d6018434786cb0d8e094c38287251d6a168c3a38083058a4cec13d842d003201ca3a3ce7b1d4a1b343658e95054209fc2cb8b408e4b011c8f647059d4a056c70382531cf6076c157805d0d921b2c3638ebb01c24a542d38705058a3952382cea501c239ec74a827f0cc21cfa130c44d1d72098428f87048e233afc29187059d823a9434786870d921b2c33885cb0cba1c42130cea51cce3a14130870508e21c9475b470582b6381c1298e7b03b6123c06e81a7055e017403c86c7252a1d1c38247259d7a292c0a38e428e0b3a5406e81a7055e017403c80b70e0a0374157805d02b6272470347058e4a20343a5848f0e09098673381a700f23afc23989c3090609840ad8e0709063a9406e805d055e02dc392880d0e963a5438289c984a64c5a382c2af00ba1b1c32c864d0b4e1c124e1ce67034e01e475280dd00ba0abc75f8473016e1c8440d87cf0a463aec2ac81770a5d22062d892948f67378c2eb8dec8f5330ec61e85d518711e1e02e822c8e73020c36686cb0d8e4a4413b446d81c211b405b47278e4e02da396c46914351cae24080ca8e534b9404647198d0e1a4470d444d84aa08c21d0c2e301950b7617280ca8463381c0adc2dd02b60354118815a85bb4a8c0ad42bb9b5214e46b0415b82b64b42133c0b726421c820b1ce4d0e190576241844c82b7057406b80d902b6058c73280d505962c520b1d2a302b7057406c8ea502c6056c0ae80db04ce3aec34786870d8e0b7403282bb1c5a3b045a18eb908fe39142f785c90b5e368a16ec16302b6057406780db04ce3aec066868f0d0e1b1c7118ec100fe114475c85ef1b5e272416e847f01960b946d5862b1cd10b767428ec10d1e1a1c36385d31d6e16e46d1416382ba0364752815d019e058a133c15d01b2099c241844d1d49099e0ae80db1d7505a62e78c9282bb05740b480d5046205a616e826708ce01a40b493151d7e3adc2a691f109e63052177c171039d05a616e826708ce05a40ad81570d9a11c423b8ebf1d72152465891f108a2113c25481a11c463b1c0ba8aa084c30b14130426782ba099c06a823104cf05a40ae815b00f20164363871905de4af498c80b70e4620743d983a10e5232f439483a102d21c6403c805904ce057417792bd263202dc391881d0f661c8440d871702b63aec7608d151d7211449a08e228e534cac17743a182d21c6403c815d05de4af498c86c705923aec24186572606169c96a8eb685df1ca40b4871900f201641779311016e1c8c40e87b302b61b1c75d8eb71d0a48bc75c872b23e63ad41d084408e5702dc391881d0f66169c72e92948e5305a438c807900b20bbc98880b70e4a20343a587291d0a4c3c76047298d0e0bbc34783d90ba64c440b4871904ce056c03c80590d8e3a1474a8ec1010616e46d192951b520764314827904fa1cfa177c1690e32057403c805905de1ca498280b70e42206c38682dd1d6e3a140ef934323e64ae475a472982d21c641778e2502ba1ca474a4719834e32c460242ef85de0574982807900b202dc7428725101a1d2c02c8ed885df0f6416e933b1d290b760b48eba84cf057416e80d505ba08c63128a4682d3057436486cb092205a4233846b08de11a493f93490e5619e423486c7046248bc75c423188d211ac237927f0d8e119c326868f0d0e173a0b4c15d02d20354248815d0d921b2c0b486750462056c16e87390e320b74248815d0d921b2c0b486750462056c133872d035a0bbc602472d82d24c4416e849102ba1b2436586750462056c03c80590d8e3b04742872d0cbe1e9404185a70e7e4a5413e92e68e330b74248815d0d921b2c0b486750462056c38c8739a57a1cb63638ec11d6e3a5432f922f16d91c6616e849102ba1b2436581690cea08c40ad826709163014363815b046205a4248815d0d921b2c33a82dd04ce48bc98880c90186) (q (ReplayFast.packedGroup 6 0x2dc3798e459bf20a7478183871c4a4a4c78d4e2582863e1a710c1df055a09fc01f822d04d11bce05b83ad04a60394021807303be0ab470686f3032a1fe41348e2d0e46389471042ef80860bbc0394e4388fe0fea411c823225538ae30a8cb1895232c26d1c617054120364068e2a85473bdc6d182a31e0539060ef8a4b1c5a0ab413487f91c42205411686610082401c39290009c7b0b2c24680ca854700ec044429f85461b4c14f4e33895619e2716c2ad256a09a2715c25321b1389601f822c9c471bdc3de4cb98c2a1b52411c45709b51bce02180e504fa3a440cc827f03be0ab41c382530de6075c0398cb90a9e0ff48958661093a1ef437b822b1c6a0cac2d88823225d388633085b5225610b489347238cc216d4823842d20850eb61d690dd016e1c8c7a8814b20664be40a2906c9c371c2434247a587120dca391c3ad21ba037415680b70e463f9c1408175102a1e926f6c6170549205601e81dd0dfb022437e82688e47437402180e301ba069c03988150e4640ca236c07b04fe0774236472381c601fc156807b04a64be4888906d04fe077402d826924161c8c979481581ba0ab4129911104fe077401f82690eae482c3a28769040a0b5c2cb8814875b02dc1d68fe71bda444470d903304a62db47a848158cc2205270dcfe71bda444497c825320da1cec7a84ded81a60a04156880d807a077413491db0e3a20323aac79f06fd0eb640f8755016d0eae1d683ab0d35291e0d787de8eab3a2419b829d20da40cc3aa81411ea1208e1658376903f056405b481d8efe1dca3aac06101ca01fc1568253222209fc0ee803f0eaa09a43ab920b0e8a1da410282d70b2e038440ad1430e4a452a05bd173016e4572406c17d011102de89d8815016e0cac0ef82af101a09a41408ffa902b45cc40a915c853b01240ca829c902b44ec40a80b7103a3db409bc13721e120760ef82af06563db41ce8749241609a413e8e7f103737b481f4815a2e644ec05b832b22ba077c157839d0e92482c5238268901b1d5c37b822a90174b0c1f1446d855a11b2394c0770e51201602e92948ff701743fd4803835a4892400c05f253513e627c84fa8fff11cc75947fd80ee38aa3fcc2b325151fce0ad91fa8de71bcc130406d80b201b20b2c07902c908ae02e822a811b01dc046409180ee0242134c07b04d1059e03c816687c7017c1f1408980ee0222221c07d08850f8602f83e087cf017c1f343e580be0f92117c05d045d04ce02d8132888301f4220444580fa1112045c0770115023e03b808e84d701ec135444780fa111a39ac8150e691f1e40a87c68f0720543c147e5902a1f923afc81f0ebd1bd640686f48e8b20343a247df90364c72376c81b0dd91e8640d87f88f3f1e843cf47938f421e4a3bec7a10ef91d963d087648fbb1f7c3ee47cd8fbe1f323f6c8030fe51ec640187b08fcf200c3f347cf90461f3a3f5c8230fd91e563ca88008fb31e543f547c18f2a1f023ebc7d90ffd1f463fe87d68de3207437847a3903a1e8a3a1c81d0e851a1640586848f9f2014342452f8f9e14ba37fc7d10a5d004637f80108deb1bd400846f18de20042376c6ed00210e7602e839c9ac3069c6b04e198d661b1213ac08304e9384604192369c1f019c8f546098d8e1822120c065048109ee041827a84e7020c1394277810609da705c08323bd09e604182788c1b1b1c30643f580ce0fd209ec063027901ce0308072814301fc050413b80c604ea09cc0630271182e363860a8c1f1b1c30746078d8e181a0b6c08102d90fde03383f687f3019c1fc43f380ce0fca704c43d0ddd381e35992629c0b0ebc90d4e0180ca47326ffc15b1c2137ee0ad8e0e9bf3056c7054b1d82b63822524c15b1c09286e0ad8e009393056c6ff489382b637e23adc15b1bf51d5632e8661229e452c3a3c2cb1d451c8e030846701960b2c8a7846f08f2224a05bc747227645cc863915d055e01e40ef89c921e2037405b8ffb050205d4134875b0fb21c740448035007a29247b640b7939243c405b8f6d0296341481f446d963a09a209bc151233d02de4e48d050086018c0718073026e04f408690f122ba45cc52390c701ba069c0ef8079055e0174134928b0eaa207439180b72342045450d40b7816e11b423b919d085a464a4e4d15d03be431c03c9173055e341481f89c91ff6034c140803b02f239224e4cd05207e431c4e48f6d1bdb053c8cf4dab8c3e1b524e4c0e500f245748b98063008601cc4e483fd055e017405480e1233a1c94216918f232616d49654da5829e45b26d1cf0302f23bda6b0c07901f605cc0b24d158b1a00c2682c10316cd32f614587790ec7200c3b14cb988b247fa658c6e50cf10e5e1cb86d50c3e0d34112429d81ca01fc05081cf053a188c641c36305413016374922296db053c8a6429d81ca01fc05081d1039e188c14e91f696cf018c09b4b598dc22d0e35a86c4845b01743ab822d0ea92c3e1298fde85df10b42da90fc85ab09a43aa875b103a1f643b4871d05aa02241bd82ee94970a0413f8fde93871ba41b191dc8e8f1d1c89d917322ba41f486389c321e2051c8cf4a4784fe29224e1c079148e3fec4e18a4984a644824e1c2af00f2077c14082690eaa20743b48757101a1d14069803d13864a2a523c0eb055e018402182531392448403980e104fe4674945842d1437) (ReplayFast.packedGroup 6 0x2dc07d8033226e455401d90e901220a747b240919fea44dc15990bf21d205d4068808904a6446a044c283102900ee01d8f65011240f497c907902924602044c14f230100ee8aa81df05663fd41298e0d223605c401e828304d2476c38e8090806703ec05b8165055e02a401990b91f96077c01d901f25f2414404481451e55022606e90b903be0abc7e5828104d2094c857803d045900ee06e817f0076099a019c0330112052c0a2903725f241ca177c30306ad022615781df011200d437d408982963e9c97c81451f7500ce06e80331fda3d740ba8253011200f488a4089855e094c88a81db050a0222019c46d03be037415780330e363bda019c03303be037415782ef0e370a040ba826923b61c74047446d83be0abc37d8ef708da3eec97c8fa7029a4022236c2af03be1bec09f8fa7008a0bbe58781df01ba0abc0fa827f08da09a41bd81bb0eae0bbc37b80bd103e0e7237ec5b520051bee06e817504cf0a0437e40a982ca0abc07d80b7015242e47e590a303be0a04069826923b61c7413387fd1e55099e1298e0d215e05c440a40a982ca03ec05b80a91fda438c1338f5d0e6e41cc97c83ad9b4a40da133c0d3055e094c706911502e2076c142803d0113022438d871d0e8a1bdc3b782050df61e1a0b2d0b3075a44ca07dc0b701f637e40b28f6504ce0a7487446f388fe0fca316c3170b5b49b43cc837c853b052c0a2903d25f241e2133d28d053a41e40a0903c82cb03ec6fc80b702ca3d74133903725f241cc14e814521c5099e133814b21c50e7e05e837484cf4a340a0907282cb03ec05b8165073e099c0b2438987121b52133c0b70de6099c97c84c582a2051484b439f9e56052c80f92f9028a4142133c14b04570544824416581f637e405b80a91e56428c1c3829d203e4a4c0a0905081f703ec0b2913722aa0acc02180e300e61c9412983fd085a45e488d917b0b2e01042da839f045638d20b2c0fb0086038c0b29133055e099a249c2af0b6219741dcd2290f0d099e039872504a60ff42169165222a459c020859703b616d41cf878704571d243d183b882cb03ec02180e302ca1c8c0398253085a42bc866827f0b6a1fe20b2c3ad216503ee05b8165226e45fc03f806101c6099c85f807922aa0acc0ef80fb21d2069c06f822b100903ee071804300e60ff48aa82b3217e018403f83871c1a075c0ca854f252640f483c80fb035a08ac71a874d0ea21cbc3e082670926196c8c282cb01960dc4247848d0656460c8bd849d89ce04ca133c46708de032c1659184845716c42da91851c7a45ea0b2c0b70e6244cc8b580e1217201e4157805d0086038c030807f00e6094c1fe91150cc218b413e80a102ca438c0d3826708ce11bc06582cb22dd05960b881db0cc2038485c8079055e01741c381d71cfe153c9499037093a41cc07d803f0f7a1eec0d686f50dee4a7c0b2822b0f0e059c18386af0b5a13148d687930d0918b60ed82af05ae1dac3a286f70f0e16d48b3842b22ca010431647318e4642cc86881df01c2094c85786610e611c8e03486f381520eb405b87230de6038c3dbd2f90f6d1bce05b83ad01521c8c97c86f30f6f3c6c3acc1471f0d1bce97c804900e6094c379842d0f6e1fe413f87588f6f391c0a387b68de70ff40ef86f301ba0ab43a48751254e482c3e0876704d209fc8958661093a070c16d46f381ba077c156822b06561bcc3acd065028e44b2379c6f308d91cc613f8e2c8e471c8c07187588e4706cc0ef82ad0e4609a413e827f0e623c0c7a3813f00963c6c0508337033e0d941b9473184a61cc2391c7230eb33c0c0a68f868e47010c03982530e461cc6818814d22591c8e15687570dee38d40ef822b0d5e1d64398874501ba069c02e807b04fe11b471681bb0e4603ec09f8d61007e059c1aa82050dea0cbc2ba84c51c35390630685810b1e0892379c37b06e50b561d383fa836b0cac0da40a9875a077c15680a901b21bcc16a8e451fb10b5637980a9075a02dc16a80bd1c813916140826923b61c743fe4e419c960364156838725f2391438b8e491c81392e15683871c8a392c7d3814f2011392e38b80d91c930a043fe4e4583be4a9c115881f86560dc216ac6f301520eb405b881f03be0b5497c8e419f7638860a49008903f02dc37980a9075a077c16a8fa7103e050419b8fba85ab0364156807b050200d416a46f38de602dc054880d20524be4525d05910470524883480d829e441a379c0a90de602da405c1e504491bce0728387039e065494982a3854605040a79096854740540a4904881530eb415680b701520a8c7ec8f390502034c40642a3854603840698ef7200e1c9480081df055a094c5258fdf04d201043ab87450c5b165c10242a383be0174156807b0de63bdc14087f904d238b42d387572416476c32c86f70e3a08ac151832b1a0a3c6c0d692f308ce18b47c582cb0ca91bce07581df055a094c7068a4b02e209a48ed871d05de00cc02280891f4e38847ef42ef9c8201ca054c3ad055a1bcc79c80e3008601cc1fe82ef015203848828725085a43ec87e839f0b6a202c71a42ef81c6077c12990d904fe1fe471682ef0cc24412379c3ad016e1bcc72280b704a6208a723c5b52371208e0708e0d032a391c13f88229c8f03941c381d7008601cc03080e100fe1fe425485b50b6246dc71e91c48de7))))) (q (q (q (ReplayFast.packedGroup 6 0x407603f80811f2a0a04141901d049e4062821c28304fe3fca81ec81124da4bc281bc07f01020a0c13f8fc6a0673f7414091189faf021403f84af08c13f5612f817981063f5c7ea817502f240927eacfd700fe020c7ce81731fa940c6060808506f209827ddcfbb10b940a60e681a0a03f045c0d150099dfe052482050078d622022800c93f2002401c434815f13ad401e1b28ed9039a400e4fb852913ad400603f8081200221a41b2834d11c64024803889f2006021403f808301023f040fe8a11015228c412f8fc5050a42d27e0c07f010602047e090a9050242aa804c34d11c624441838085002a020c01381f525e21dcc717835d1f16227c112825f015228c2803c36500fe020c040829f20070e4c0d05001a002400c0b8807f004a00540418081069a04ac471811b1f2a4064141901aa00705c403f8025002a020c040824f069a04ac471811b1f2a4074140901aa003227c03f80832002227c1b1807f0106093c31182a4a0030ba414f4f6586ce3d927c5c62306c601fc0418f8a9feb18741524fdf84be0d742f98fd98fda1e3a7ebc07f010602047e2909d02fe406a3acc4710eb13eee0af89cc9f170ba41524f6584260a9a769ced3204e05e47eb4f5d8f161e027a8d23f104d3d1e197870910313cae1e882249e4712ec2304f03804a2d9a772c6a5060e0c64771c81d065d3b8625485709db71a9418392529db301fc04081a08e6b1cd44134ed78796207a76ac52b12493b4e0b981751f413b460bc8fda9d9b14d449241ef83de07c434d4ec988e20e8c1f38dfd088d3b1e03e84730fbd3b1606980dd1dd53af635386d89d7712341fc4d4d8bca17846a64eb98bb6177c2eb8d46904320844074eaf80c63aba75bc5770b313ad671291d09d67131c27e4eb19f5605247c94eaf80ce13fa756c0f301ca3ea2755d0930b6241aa0b1c46b0816058c1f24ea98842105c8444ea7855a0abc7f14ea5817a0dda750c5c504813a7e30f859c9d3b020c16180ca9d331854304411182222c9a74ac69909a93a4e378870e9d1f3c8c2f78f1a9d1b1624745c6bb0d353a0e05f80bd0ca53a06085813a9b4b12147414a278cf61b5a510c2fb0f35279e12f862922c5271604f81a4934718a436c47cb9d02279c3e58a210dc22714513807900fa2d0c4d184bf0a76149c9228da49d13134c743c6950b3917de36f871c8ae715cc2fb4e858c221b52741c3af07e93a0629489c49cfb1b7c36a4e7b8c3219e273cc6c50d12167a4bfc77d062d215e0d9856c8f97215c3e584d51cf2131c4bf8509134539e642b8e75878a136a3e5ca270f96204493047cb8f96215c26a8a2700f201f425e84c7138a268c739c53b0a4d39c637382f70ce139be26384d69cdb1b9436a4e6b8dca12d42b84e6986020cba733c4c709a939961e884da92630f1c26d436186c21b5242bc8571389233e1e885a290af045c2958857024e233c4988e559caa398e3c682fb02dd397631485f49caf16043034e5580f201ec1ad4e4d8da61b443374e4b85860dd2724c8110d81391e37386d485e70bcc18c4e45824a1362716c5850b0600c2179c67d0d810b8617082f29c4b38ec1bf41cb8396032a710c0f1039d386e093832885130b4c1444e0d8ec61e3a3b2c7650515379e1e884d29b4b01e403d835b12613586181835c9a2b01f403d8a4a96db204c36044b9890212e40654a4b8aee17da1afc30706bd208e1618378903701743d692d3253a4b740058786901b01fc07280ca8f6f379c718472381e61c8a3acc3a308221d1e1f1816382c601b21c5c38b1ec11cee079872a8e6f016c27387ff0f5604ca01cc03901b2107403643ad8b0e181a1c5c2b11ee90a8e0858b66853b188c23142998b0e194a09bc65b255500ee1d384f3007502a630980a8811309fc0ee8e2c806700cc0448137053241cc97c915c8533095439b8f5c826f09541d68f5c811300cc044813701ae036c0678299053a208c82c92f921e10a76406902885330a6414e429b8716075a14cc15b05460a647108fbb25f23fea14cce7f032a0a6c14c8d6085470a8c946881a853b0a7484a814923850a76946919c826f04dc019829d04aa3ce439d8f1b25f23db239dc2550eb10a7612a8746826f00cc1c9829d255a3db2044c0890e7604da262c09f034108ae2c78d14826f04dc11592f9098917062dd85c10d3513162628a4a845708ac0a5880c845708ac814473b80661cec0448b6d15f21eda2c8c5910d351ede1c980f10566073c0b881950f6d2db640d92fd05451ede1278b6c811300cc044829d1e721d1c3db8f6c8e8f3ce4781813f0e8e3db2044c03301e21cec1598da5053a38340e78171032a3bdc044824f1e8d38361c58f6c9b4b00cc12a8f031eda4bf47128f1a96db3fec044912087670ecc1d8869a8e770a747a88b6d206644ec97c873b20d9071e0e387869ac30e4c8ff81d287230e641c886d4961f11fc1fa481f898e134a40ac56303ad1eee1c686d48f47013c08192148ccf0afc17e861b0cce1b523abc6150c191d36928837c8e8f4bf478d47318b021672336c063019519ae336866b0da91cbe2ba85988e47158c0ea471d8c361b5238dc6550ca61bee2c3860c88db131c934429d84aa00ca133c7950ea108b6081813a82cb018c3a340fb855e16c432e863c816f0b2c90740a98b021832048c5870b9d00ee24583f28067) (ReplayFast.packedGroup 6 0xd94095438d80ce01843b691fd071a20be7b1840d1ecd1db603089e5149102361bd82cd011a0d8c154408da156018476280c500c60084139882f0eda3a9c0468ee99e1e3d240a38f30811b00f495b808c9d4f019403082af055a3d2a3b6c0611d8a019c032806300ae3bd47758ef71dd23a9c0d484710ed942ae0628061004209f413990ab1dda09fc77750ab85020a147a04e0980ce01847c7840d1f0527ce22a86d493cb031c03080231c6e277e7048df88a8b151420890ab211227cc4ef85df13c9277e06390d9132a152c859454593be019c03085451f02442e20c8f768a8b277c0638067084a46fc26984c70a89277e855908913e60f442f289dea0972044784d26d248d3c16211842523751746782806100ce17447804f059e0a103c733904b018e1532782ce6700c23c241fe8f05213e3c1a782c06100c63bec7828efd028e3c1a782c5631e0e101c78250ab8a9e1444855510588063de2795c36b1e5542ae8558061215e3e3a87dc57f0b3d43a634a868909f9437e4d590d98d724242855d0df07fa436406380bb00ce104421290ab2376440425d90a31c8d42ae212806700c605148474e47a156391c0eb50e58822019c2e8c425208917362e886890b99437e21190dea02f051480b50e38d3e1b5a86fc511081201840338f80a1bb188c04f846483b7076c83a4dfd9bfa110286cc0c700c215246ff489b9136237c0fe8a0ca1a31ddc0b74747801e00143a350cd8c321672316c3010c5942fe35a90909f23019c0308f910b723e02844d0af211142d6032806300c23d4c837814521bd427e84f89950a2225a284fc5070a1625ca848c06700c63aca844c351211203141a583772351422684f90b506a242cc03180672122103c05d81d720be4224033806121730f1421b50b586a2427c271834b00ce03141bb9198a167019c03180611f1e3c842718f82a13f018c03384ff00c226548598f8f213e251c05d80610386075c79f509f80c601847908147213e0e1c79f50b386a242ca14cc5cf05321742859c06300ce13fc4ca8947216602ec03181c303ae417a859c06300ce13fc4a389950176075c0e18149221542be0638548a15702ec0eb836503a1428e06380bb0c3612ea84fc0611ee5427684e91490b5e454284ec5b50b62470284dd25b212f0df484ac79f1059424e00980210c3e188c11249c586d62712845c2cd04ad42264b981c3128941f62bf85cea0f30abc40d5075855e2012400c8010f0d41ce0d69252a0db49441bf506b8d2a1a640f95065956a1414565505983b6415615b8786a0a3010c0718072a09f006c0118029005e41368e784d6a09348741fa50478b0e183a81dc6490b0e1722730c2c71cc119de05f80bd0cad19ce33986cf0ced40e61b59037834239dc0d250358fd61dca814c6e5204b12bc2b8502380c604e401280caa03f131c35e869a9c8710dc721843aa03b1af427d501b8afe167280cc30d02460ca24bfc031239e135409081ce879f0dac311809f05490ef61de83cf00611bee04280830df51fa64bf87e8a02b033c01a8728844301fc041862104420a9a808c3cb086d071e0e3806c90e7030c060808501061a243598872a01721742958868a00327442f089c0925f03041bc49078c321b5243fc2f70cf121ce306860f0c221952437c63f0ce120ce10d859e872f3c0c1cb892f1f1621cc442883310ba14a44444833910a0d3443780811066241c08d815f201604c4733887e9faf186c7eb4fc58fce1de2497c39706a2400403f808310ee3eec49d85e105d224bc7e0c217053d3eee1b1807f01060bc47fa4fb18602046c18c4907804a0054456c34d025520e603f808103450e5e1a890011e060e5c41c88ea90bb0d9403f808120511c1635c870490731a940428025002a020c1a688ad060220e4095883d02360c643b987c3124a399c490850d026212fc2759011202a148c80e4839915a0c0403f808106ca3b640e6892b23d22044936901f06310e5e1a89001206220e41a683651db20e4c1c381cd10ba0e5c03f808322a60a147f44397869a0d9476c8393070e073442e8083222609f400a802706ca0e5c76c485d84fa021403f80150106009c12f904320660894054890711ae27ac978926f23d120e61a6827d206200540138fb107260e1c1c788391f76217481b83971f8121760128015025601fc0af885d1f420a0481d4fbb870e009400a812b0106020485b815f206a217608d88c0907301fc0418081107220dc1838fbb10ba0d747e290b50f1a0a147dfc2fb25e1217613e8085002a020c013825f206e21747e080a904493eee042808310963eec054885d04be147c8ae4fbb906e09f403f80150106009c112885303fa40cc8894fb1804a00541a6812b06a240047818085010602047d88839106e1a941838fbb1f7e097c42e80a910a607f497887730efe0cb411380330a3e212a7dfc025002a04ac0418fbf204a40440a390389f7f020c7df9055028643927dfc13f029a41d27ddc085010602047dd80a910ba097c827901b027e42727ddc83704fa00540138081044a214c0fe9019213604fc8264fb1804a00541a6812b1e0601fc04081791f7640748238fb1027e3efa7ddc34d02be23040af8025002a04ac0bc825f04fa021403f8083004e3eec054811b044a27040fe902302ea3e62823c281050605fc84f824f2135)) (q (ReplayFast.packedGroup 6 0x55c6b0516d895a032a8b5c6e10da9459e34a85c8a2cb13340185155a55e1b028a8c6e50ad1453e35586d8a29b045c0ab81a2a2971ad427b41ed83da0bba1dac3b5250d07c60f881e30b3d452634a868909ed451e92586d8a28b0f1c80d514381e612ea89fc777248d44de2448652a26715fc897c6b30b9144b617d831ca257133c34d51298a6a44fa882d1d524b541e66b081ed25e1208641086c08bf315e431885f8a0970ba415443c9895a0f242325043a0964742819ce5d0c5220a63f688290db13bde0df8eb49d430f5411185a29ce7177c6db48b380ae22ca72fc2170b49396e55685e115550b0610b859e83d307a4160827a9cb30bac1544e57a43e394e76586d89ca30b143294e338d5649da6ffc0db20f137e6821903282c7036c0b1473783621cda09bc479026d0a6e078829a8de3017437847bb88221eea6a6c4111ded2c562eb8d4c943712fc73947ff8c3638ca3fec05f0ffd1db61648ea08e07033c3fe470182b648620dac0790d8e01f472d922f1cb201ec72992bd1ca24cfc72f868f0d0e4412011c0210d8e031413d801f164e4a24031806111261d6c07f8067163a008c0638e311bf211c43b6806514360abc3808dff0a9a13740d68261162a1c0c0da83789c17184c72b422186ce088242dc2c11c15214603b807b10b620c43b28850a24f4444496511b84aa19ca88cc5b90e8d444603c807b1ac1442e16280caa20b16e42e987caa1cb07f414548d591aa2234309889091ab188430b8a028ecb34540fe87650fed149e29388b50c36236c30f85e311911fd635486d68a4f439446288bf0d9e01e403e861f0c2a49a425488c911aa12f42b48d150a621fd43e68526a1cb14a445f50b38206399a855c6970b9d428e2c086130b3d200606c87478e8e2002768c5e10bb6329a0bfc17f1da2429a356c6ad0d461aa46f7509f8bc617742f38dd69e0b48ac2088f049a9f17542f185e11a9d422e6a48eb91a852c362778b0ca0f310842ae849aa0ab1a6c1d58f8f8b1600c27b1c3a70de509d60f482748227044c5934f2d890e1522780c6150b1a112c3034e0986d6193e3728e0883c30784120464d8c9a03243274e47809a02824f2c07901fe06b45a2408b8b72415202bc08b00ae10440318061081a3c7a2a2c1171ccd063692786d682ff05fc0b98fce80af022c20880570286015c08b818d09b50e3e3458699067d06361fe808b00c2015c09f8f3d13ca01846fd80bb089e11547c38e470ac647fc7578f8f071e139c0e7818d0a8a3cb2723c455018e02ec72384ba8117015c780814100ce018c0454f3185a60e02795c24f0b3d06660cc86d49e03019c03080571e023e02378c07b03be1bc278ec61b0b3d3c06030806700c6050c78c4ef58c460282775c68b09a93b1e34a84d893631b3c23247f387fe3c723ddc40922091c0629880c700ce018c0308023003e1a4434388931c6e2c9c28084e70fe626421cac3950f7512663808498932b097c8d6482f8c563af238bc533136115162918990811b1a8c36040579dea20bc208882f00ce018c02b808b884a423a02bc08d0a8a20bc02b815b0a62019c0a48145208a440477591ff08aa3bda02bc411084a0ff406380bb09761964033806500c6015c00f8013208a45f484791471dee03640d882af089e115c8dc900500fa11cc76380350e7e1c5c045828502e24854894482f8a8a02342988eaf07fa20bc84f806700ca018c03080571ece3e0478f8f5308ee06c420185b51ef6113c22b8f871df21ffc0699078905f02340338061105e3e040318f1f09ce01947a98dfb0a6226547758eaf080616d47bd89a108aa173436a86650dc2422a417c08d0a6226547758eaf105e1154206806700c6018458e8f190daa138437086e51e6138fe71f8a489dd71b44775856c932b019c0308f00871f1ba436a838f0ad9151603380610a8a2654780cf01081a3c1a4cad0e50a8b02342a28ef5132a3bac2088f2a932b1b442988eaf07fa031c05d806700c60184775856d097619a47b18f811e323cdc270855713293d8e03280670b9a14c4757806300c2103478f8f531f22139c4d045458a8a3bd24f2c06700c210449154545811a15144f283fd018e02ec33584bb0dc2159c7b18411211702342988eaf00c601842068f1f09ce3cc27b1c5311d5e019c03180611e563e0478c84e11e63269c2f389aa9e57019c03184251e613bde20e8425236115164f2853107fa1b542a2856d21463bd677a84111ded3bd60338061245515164f286d5018a02ec1c981d70ad219ac31182fc811b023420885449d4f007c00983671d4d17460ef88048a8b02340338f050ba215140468ef500ce018c2b18f2b1e63423c0a291009c6b0acc71a4f2b884a023277acef502b6019c8df841b084246cc8de856d1dd627ca77bc0671e093bd62088067084a46fc2b08f04811b019c030808d24553bae00f8013064a065c09547698e861da2704c61d0da902360338061011a3824762cf8108063dea704c08d105f019c0308719881a442a1c6c3711ed502362a285d11c121c6422a91fd064a023400f801300423cac095408d8ba21514704844f08ae1154046871923fa0c9425780c50176007c009838d105e0bf4753c36b025520be0338061105d0e360328061211502362b18719071a3a9c0464719818e019c03187189d4f0c9c00f801323fa) (q (ReplayFast.packedGroup 6 0x43c34d53dd971a097c5f953db9be6097c66153d98d7a44aa9ebc60d0c8609ca9eac30b061a00c29e9c30f062200c29e8c6570ce54f3e5798260a3b31a7c8ec418d8d3e06329e6c5391ac927e680c8329061600c238bc9f90e2e27629e5c6bd099e0c4434d53c9a39e00c409084d4a78f027c2304e539ca60d6a9e2d07f02823dc29e1c783104d4f0608381090d354efe05f81d6a77b07b497853bb86060c046004095812a06829dcc6a11b054ede30b86c718094ed62458438a72b4e542305087897a4992842c6b90b953c5e8438f17081642129d9cb6709f94ec634f86a31b154ebe34f86a518c54eb62eb85e117d54eae1e284a924d2136c26493ab0d9e119422e8195242e15aa9d5c5710ad2065490b845e90fb015c43e53a98d4e36029d3cb6503fa2fb29d2c3a707ed4e8e5fb85e317614e862bb85f0a73f17646f5537f8d524dfa9cec4b5087148ee29d923aa73714c492d523b897e48ea9cccb6f03fa2fda9cbc5310ad51a160fe86ab24a64d8c180877d0a2e1a129cac4870f6d4e4e84a86d8a72347e48a7538f8d6648ca9c6c0bf0a994e2e25884a101954e262868d68a43707f490d8eb6a70f17945c853858d2a4e0e26492fca7031ae434d8f8f8b123e3a226c61b078a11329a0c58b26814dfe8ea853b0db549561be84ab24a92db6354813124b61f263e484ea90431a7c410487f8c3612ac43f47e9a57e2db441347e58fd23ada340c7e505f60c7418b81170d0216662cc84d8a6530c04994537d899213529bdd1cf26f30efc26c53778416086401853758d7608f42c483e90b9d4dce1668286a6e31d7c3cc536f81c2197c158873e9c931a94724536d85f212dc339536b86fe38ec8e953698d561ac46b947d18c524a3a393c7270fa2150284bc2d3212d4d9e0ab819ea52f4d6c94b86dc944f289c2f95365822e054a2ccc3b70b311c8629a8720a6c7496c925924ea6c307f418d532983fa4ca29afc3bf09a54c0e29a9302a6bb1b3c362518b8c520b4c8c5482990524d6e2bb85f2a6b30c04510535785a6426a9aac529179544b60fe912d05154d4e2948d9ca6a3499c403534f8a522e52510d25914420c628b6c49f22d93f167e28598a69b13ec27e934b891615229a4c0bf0a9547668ec86c0809b01340d1523d897e14cc91e53478c52453a9a1c6a71a3d4cc635c9330a68308dc2e7533d8afe168299dc3ed24094ce635d9330a66b186487d53338c321692998c3ed0b9d0e060e18380a65b186491b532b808e095a745c57f1d15087610e85a4a65332f418b5327a45e13da04dc61f0036026c1ea9192a64b0c04352832ca64734148fa4f2380fe021405c80c31e454c8634f86a50d42316a98fc585041a168a98ec12109b14c6e2bc86270be54c662e785c90476194a743c5110a0e2e8a5e1c4d30d9e3a1a5dacbb517a214cc5e14bb58a7214d45da53178a2614345db53158bce2eaa989cbf10bce2eb2988c0b903ae3b628d3c50d0a2a346a879d0f3234e157487b50f38aae1554879530fa1ea46942ac91a8a327464c231530d81d212ea985c2d306f94c2634f9270a60f18a487153058d7608f42bf85caa4cf12f43419266a60714e466b53018c3239f297fd0970db11fd629d87f4a5fb173c2e5848d07e54be630f9144a5ef045c9385267a4ce136297ac4c71bcd452e30f901b87a2406a896d12d0ec110d674884349aa7131c8a54d459aa617842f38d449aa7376c2f28d52a5470b4c95152e780920282972c69509a5460e29a9182a5c7046c0dd913ea5c3092c2e652df88a6136a96cc6bb0b161a6a96bcd9f0a5236f2968c53b0a6a35c2967d2cf1b2a14ac56852cf8a5214b456352cb978e14a45e94a5794ae29642958bc494af14a42968a569527310c2948c3895232a442948a92a593154c1bf52c7a39e134a962c41f083210348d7455b8a7635a218dc2fb0fca0c6c2ad8598a58333dc2968a9aa57b1614106859ea577186480d52b98d721a6a95bc5e51a814a4e9498eb6a20b08dc2c581f28ab70edc08b84d88aa344142ad8551256b0dfc84a925aa20b474475a880f0aa64412955c053009e1362913c631244e4a5c75e52a98c32491243fc6e710fd4a8e0fe862ca2cf459c27b527f859a49fa724c301100e392294dd29123f51b5e29c86d6a4571b3c9155295895e454292ac62524a94a4e7e2831ca5234b1433c528fa12e453a946c6b524c54a2e2bf92118d764842944c1fd23c347848e85287895e15ba93fc1b3070149de257866e85bb0be416e526f895619ba92ac2cd0ce5494e0fe924f86020c5a922c6df0cdd48fe87d85cd048619ca91bc1f521f548ae25a8568a45307f418e52278af218c42f85225849219c2907c301241d488e11e85d2a4373f1418d521985da0a8290ac2cd0541484611e85cea41f07d418b52078c621b6233ac47d091219d2902c6b90b91480e2188047087147ee2448656a3f31d5441651ef8a5233ba8f6c69f0d4e375a8f5c05712e5478618092cea3bf113c23e84d323b7132471851cd88fa12ea8e2c6b30ba547060b783190602300a8dec2e9237301cc12b504b86c6412a8dbc15f154946ce0908030a33b17842f28baea32738c423e8464a31f06f454a51858a26145469b51838a72357a8bfc5e10bc63552722c3d31c892db634f8b6ca2fb015c4c4517b80ae25128bcc02b005a09ec0648e309ac3) (ReplayFast.packedGroup 6 0x8f49e68697067e3db47ac8f4d204611c41d18e3509ba4b0a01ec5a7071a3d041a980851eda0e8c23880831eb201fc7798911062a3c0c78a813107ce1e9c3d68743253a38d47a6824504923d146fc803d03ba08027a0c347072d3ca644c8a2d04be24ea777ceef1e820a147ab438d871a275c0408f291f063dac060893f06ea057c42e8868a957021403f84ab0c3611827c1c0c30a92020479480851f06275aa54cf850b623d3a1c6c0c106a20d2c1c654a7818603043298e070cad3df605480831eb602147be8f850bde28c48998a168cff1b4436982ed0cf1166625e867f0b31529630e8e7c9d8f0f4476388cea947528c647852d1501528e295852915055286564852d1b2d527e548852d0a563392a4ed269078a13248c940a981060214054549b87a243748ef829ca9330d9c10982a0a7274e4c1bf5441a8820dfaa4bd3ad17be176c5f15495839a15b2961d2c307cd48e691c866ea927191c338435d8606097c1ae54918c2e523e2c38608a42b46b41be82592429523610b86210b3d48e62479238a9171b4c0d054898bc22b52871c53521c51f2635487c90db5521e9f783a904c152162638e6709a6014491654839cce520602884d2a8ff123c7a453b98b0e4ee2a3ec61f0b4951ee31f83aca23311e488c5479858a09eaa3bc47f07f12da65b491ac8f8f1e0c3e39475865e1a0c276502d8ad203cc2b640918ca6024432a50219f5640840ba902ca0cf284444f81fd11c53d2616586529e1f3c3c0a890669e1f3d240a38f0ea8e700ac0955471a78204aaa37c64b04e218224f9c9f30ae151b61b281a0a8d707bc1394f839f06148c7be475b8df21d6aa34c4291ec5519e35286a3183951962cd9454a8c70dac30b916aa8c32abc55185351541517e3708570a61f43cc9874291852e0a440f9545d808a48b282cc0eb03ad206e24283af07f517a62d890590ea21f642f4400d90360f8c006800f1009516ea2d8cf9037a2a72a2dc1c303762b4aa2cc6191ce15136309944ca8af016c02e83309907187464141e185920782a2ac05304491fa628287e8a8a712d48a8529f8b120fbc2e747358e6a1b6a3e9c54102ce4a7c3e953d78b3a113c9eb5451847a1aec9e2c5870b9519de17b86e7266a19e4338859f0b4a120c2c086570cee0b2412b8047085e01ca993c4cf09f94bce90b9326a5b71aac9e24801855e20027a8c6ab1ea2496a959c08101e64aca92ec391039d023e1d1847100be01f40d6932f25e61c4490592db088249740af808ea66f038499b40118f5e0042a27cc1f0a523082395c0ef00c21caa24ec47107460f8201dc429007506c60d8849c9ca3180c72842c18c2e1604160544d8b021822a20d4410f31419e0a29066a897089412b5443878a499a4e9c6a324e526463548f51257d1c5e4e9944313221c5c41049919322274ea2189d3289626aa4e9c9730a72422429489d2a887510c4b9544b8e2e4222784cf091049512684486b50e2d511e925816ea88b051484054438a5227624c8c9730a0a2642a20c78b287950fe3459268932314a44c8543d86060d62a1dc3c509b11c5e4b987170a7214d44c8508380ce0194031908320d216e483d54398796433238ec6e70e3950de0338061095610e2a1ac3030f9d42e6936830324ce1f3a4b9c06700c2015c85c89729d273a4c0365433860e0cb2a18c61d0dce0bc4338542f80ce01942e6542d8c423b1c2d1540383de09ea9dcc61128050a7604f829ca5331ba494c4ea18c463a82467c61f119d41ce31093b8a013069c839414182824022a15c04500e550a62ce92bd0779509e1b391dca84b0d9c36a542381e63a8aa10c36b23b9507e08d9270a4730afc71448338afe20ca8fdc53524b50f5e30c83d706d2086c2cf86971c350f5e1eb91eb87a2186437284af252219bc95d859d08ba16048fd43d787ae186495e923907a24a0c2d2859d03ea1a5434b868909b20484a0e803100c603141ba941723d5507603f808508c53b166a68ec4a83704d48745419826a13f41fa84faa82f091419f527b8a5234fa321c30327d90b9617286430ce548e630c86e7247249eaa0ac6bb047a4bf2941c5832505504e12f82ee9713177c5c443d78c320f5c10e4af995f209824b5c50d0a2a25aa9d4c69f275150462e1869aa81f0d940e681a4a81b14c42b653cd8d76173a8f5c8b322f645f402b898d11e247ac9b1830123c2155c9f653b98b0a08442cf5157a5a24f346ca46ad8d5a4ee208fc369034a068408f9156a28f451c97850358a2a3202143c25f050d393e81a85f29493393c524540b87be3632a04c25902ae0d6aa03c27f06f950161e1904ea80718fc304512b8d7244aa8abc0810061447642d93fca22f1b440d250179bf2454c7f4828522253fde04290169fc33f848ab8ff7050644727f0cfe104fe0a147f74fe19fc20a0488b54019492393c13053ff8902152a9fec5cd210a38129fdc2b904ed4fe615c82bf0c114fde029859ca02f0ea40184f07a7e640b480b8f06a7eb0bc415453f3a7e23c7c0a5905ca7e304fc0a08f3ca7bb4f7457b53ef9c6e09829f6c777062d4fae3c588070a420d629d4c6ad275142be8578eaea7d30b2c32b43f589160fd29edd3db16e54f9e3558e68a78b493c40e8e689e8f1a7c7a39260a0834f1482053e584be4ef29f1c6bb27a61a6a9f0c3a727a9469e28991a6a7bf)))) (q (q (ReplayFast.packedGroup 6 0x1e8c32b438d91122074019867711c6020c44f838d0d7608f49dc907d1462419c9f2893e871b00cc33b889f14460e340198677113e22244718085002a020c0138a1120ce08942ec8575117a28c43088a450c16189449f86a706f60164060808500fe01d4041808106060dd475e91131fba447c8569121104a097406780350746201c0808e92917b00cc33b889f010a020c040893f04be42a488a88b18a3e275a1c6c0330cee288c0548a3106f6030c060838c91130dec40e80330cee01a406180c10172020c51d88b1113e0bf416988bd1446175450880a914621944313888922b122f600a80270d7608f483e944a916300cc33b8a3b06f620742178a110baa178c511898b047a4f3434a9268885f188410b80d121f610ba454c623054d22967179412910b01fc0418ff490ef1c6c305481d806619dc7a083528ffb43142da90b08cef3d04060807f010219dc43b819d022e0d2c1b887fd1aa62074442891511ce26d44a1830702de1ac40988ee2910b22940128b6711d624844428924914b00945b388a5115223e447a90d10a765112452c8a51182221445e48a58d5605bc8688773028a1dfc734481d916223bc48c8967060605bc40e86ab0ffa0cbc6a98131129121de7a0815b018602e40eb8b590dc21b14345854d0ad21354269819708aa47fa33bcf410172073c012867710ee0d2c5b3487780d2053c9f94677802a009409580c106a20d2c5b38377204e05148094657817205c40dd811b039e409a128c5b10b6a4e4c0a2907a811f0164042807f00ea020c040913121623f9489d90692272443c0ee80cf006a03fc20883a31d2500ce047834b006508061e3941c806700cc12880d1040202a406180c11462288c44f8677071b24fc12f86570182020c5228375071919de1a3808e84c7186433b42518402023c01980a901860304041825106920bdc1748a31144624fc3288a3b113e097c3138f5f22d2092c2da913484a321dc019808f0696080421782ed113e288c0548a310106090c12882631113097c49f487b8b6a3e1243bc033011e0804217861907a21692217c34b1446030405c82fd1476188410b85dd0b4a0f1c4c5426586d63b62100c08f251600ca047c033011e08041cb857f291a030405c82fd049e4cd2131cf5b0b6a3d2a100c92f0066023c12a80a90186030432b887b04023df2047c92f011d034e77780d31dda09fc77840d385020a0c7a1408f806602a4042807f01060204217887714623c0c49f8f6b1e4e3d647798f6d1ec23c54131825f04ca034c0474877806610bc05480c3018221dc32b887b11121b7c30c867090f7030401980a90186195c013824110f652a2444c0c10186195c50e8a29142e18a47ba48778152030c06091330ca6186443b4201806602a41008a1710f716d44d748778afe1acc2e7824521f51ed630f90fa885f1ed443d8877085e187c4814885826214ec840442f8152030c060807f0106009c36786d10dc21b7c15285490ca644cc12088851482229451a82d3085d22164aa89371112223c894888492ab020c7948a1d071a28b249bc08305a6279c8bb89eb0a6a273243bc87b0152030c060807f010624dc4aa86cf0da21b8436f82a50a9224ac4a18653127621dc766918a92ab034443d88771206186449d82d311d63c0c03f808304a62d0c490813120c641c41418fb690f70e5c48c839701a2187c43d80a912ae030c06080850106240c36f896712b61c6c4f3490384a639e2217c25f22a5034603f80831f8100ce01980d1085e095449787b580fe020c129829f202e227a292c68d215510be00a80b900e61494931868b10e6134ca53842f223516ce098900e8b573e642cb8fa28a4b149400a80b9287e01ca292c0c1018602e4042807f002a020c362824d0d9e01cc048860b293903461a580d087cf278c29489c081a328440688a3b0baa288c35d8355847a0f9a068c03314222914042808301a218449dc860b0c1a288c31286950bb21a9c4c5835512c23f5c4fb81c327250d5617b86e7259a19e2068c033146200f4068834306a90e36318916286ab24fc129807f01060d54176829e86ab020c44f906704be444a068c37b01820dd201ec34712c100ce019803d01a20d2c51140d180660e342d985af0b5603442ec85d50696262c51d887f148a24fc0608085010602041ba8f591eda3c9c75e8355104a201c29289d681a30d2c5084033807a0e344d785b50066034450b80c106f20802068c08501061ed2019ca2912061aac06080270482030c042807f00ea020c04086250cae17b4019847106f20e5c4aa93931de63c9c7ac81a701a20acc2e849af8182009c12083791e991ed630a860a88833a3c78942018182030c04185ed0cae08047ac85ef1ee908060428f6c807b030401e82010d760de21f3c0c301820a62100c3e7040204b401e838d0182110434a850106f20d2c042808113ae26bc2738f890a3e3cba220c5cf007a030411e8378840308041f3c0c30a921ff45088fd71476178c4c584a908710806100803d01824a02100c5a7071a02140408f0b1e423c6c2918477074611043da92d307ce137c78f403d871a00f41a58f0304011ff6061854916b21532100c5a7010a02047b68f270ffa3c541008f728ffb1acc91980c30a9108061d184710a4637f43fe403d8b4e0e3406180c101720214041803d0d76) (ReplayFast.packedGroup 6 0x16c474e8f9d03be38d424992a704fe1c347cc844f1f4600e41298ee6838f02cc7d480071f4a0ebc242865d1c6217b424b80fb0fae1efa001c0030016071a123c2cb1f4104de1338786800f16bc204846b000e0f8c9698136800f10242358007026f1ef499b4007801e001c32f82b101c2214c16b827d0b5e1024235836f0dee01b43c38ee71f36091c7cc827f1f3a09d42f681370f421ee499b4853881211ac429877090b33e7c15880e1081644647cd82451f3e102c23580e11f3200dc036871510a71f0499b440d881a3eaa427c40f1f5505664278f9702b23e82427c1a705463e52425ce6328790ffe1ff8f7b081646d21ffc3ff080a3e32421c06f087520e630e82ed293120de82d855520bd20ce8e88c54850705240a7815120190a06140828304fe3eda140cfb30502418a27ac4f50d3520761b686d48abb11ac2ae840709351e8e15b8e1c8cef1acc32bc63f2789152e5bc8aff03fa310a217c75306fd0e362c391c484bb03bca15417f8dbe1b140bf84af04b90dc60dd939084bb1ad49ff417f82fe184436f866f0c824a4433c86c510e638a435a945f0a95088635493428403070c86841d1882a46ea0bfc057131a184436f817f0cf2074436382cd0d8a1adc1ca88f1213625120bfc4af02fd07460bf8b5900ae26344b4853b12d905fe844897300ae263429a896c82f3131c95c411f88521672019c1fd27c900760bf801d1182007412e82010066195c4e885e70bb625bc1b889c6803b007412e8201006624ec2f385db123a4be4499401d803a08040bf838c803b007412e81d1044200cc10080a902f2176c08f861f1065047e03f8081033a216450b8fd5111d0076100817f03a2007403f8029002a009c295842f11ba047c430442f8a5609740bf81d10066179c2ed842e8caf086c12e442f80fe0204217883711a222dca459144885f049c421885904360dc61e5933c84cb187c132425d840200cc1b8842f0bc20972217c42f03a2007403f8029002a009c32b811f10a5195e100852b06e110be100817f006623742f088ca82f301fc040819d10c23ca40bc420183a205fc10043e7a3a2490c8d6435580fe020c7b24201803a01fc0148015004e08041aa811f109614a41f34355918214a47eb88c682ff05fca55835487cf3f5c427435582fe0d544b785291fae25da1aac17f062a0744019807f004a005404085e506aa04aca458fd704ca0f9a1aac07f0102067410088530c320992100c52d0a563f5c4dd417f862a074401982010bce176c1aa842f00fe020432b867702fe1e8a32bc07f0102195a3fec3cb1d111e8e03f8025002a020409590210cef210c97c8858885f00cc10085e70bc207444bd837100fe0204295885329160f14a0e4355806608042ed85e70bc20c540e88025085e25ec500850d133a131c35c83ed06aa4eca217c07f004a0054040842f0256195ea458264885f24c4733896a84cb0f44a0e4201806608042868515135211b44c3420183a20c544e880c1017201fc00a8083004e0204295886129160994a36941d11320bf41e882251fc1074601981d1085e195c10089870bbe452c50e465783a210bc4e8825d8066282c2f28987010a01fc1e2845f09520972217c1d10066021403f85e10bce176c217837112f60f1422f84a90a52278a217c20122962602100c61f04010e3601988dd0bc2179c2ed88cb116e4be44684371a00200ca0e8c0b91fae075c0e886e706ca02e404280150c36113436a807304c22be4524434586d2049c41c425d8a5227ba01ec07f010637b2019c03d0066400a128c61b24dd00ce01980c30052009400a802704a2412423683fa84a300f4019825106a2030c014921304b71b449884251818600a4019825107e61acc01e8025098e4d34a42834516cd094603f8e190d9e1beca4e403d8066030c014803d16b24e3c1fd403d9fae00f2068c2ed0ce100f601e889f1f160342047c6170df500f6068885d10d224fc01e8251011e28c2128ca3b148a030c060807f010602042f6825f0c52194c85d817d1fe103460608375007a023c5188a3b018603040428081148a194c31491a31162432a047c6150df500f606180c11446275c01e8fd71476175450880a914621944313900b0182021404083772346147c865403d9fae0d0c06189d71446030403f8a3b0baa28440548a310ca2189c01e889f042e1884825842e807b15e4471893f010a020c181825f1fbe147c8b74033807a0d0c01e839700660d3c4b0403381a203040138241007a3c0c019808106f60dc412d834f12221abc3fe825d011e0944522425d807a02e403f808104360c9c50885d514763f5c0eb819d1da621a212dc03d01a20d3c51140d1807a0d3c2d3803d006601fc041893f068603442e6825b113e24bc1c68a3104be09747f4438d810a020c823425d806a033c042808322ba1d648ad425b80fe020c1098249053d0346019803d068601fc04180d106ce084c45440d19e06244449f8059018202e4042807f010602041cb889f125e25840688a3b05fa0b4c85e915322e23fcc8b9907704ba096c23883a3019e00d44f240d18c4a020c9dc8a31148a097c8d68ecb229d00f640e80330cee00f440e80330cee238c03f808311120e34176861d110a034414f86d106d6284433c865714461764255898a8caf21a41bd80c10d7608f42928375282e)) (q (ReplayFast.packedGroup 6 0x3e5c7d5840f0bd234b4252829a82673e5406d8fa908fa3e9c2408fad0a4611fc7d78041033a17340208f971f36036c7d4847f1f4a16e40dc8ac2801f3e84007833702b1003e23380071f3601740858f9500f200dc58192dd265e4a74969871102663ebc164848508fa3e947d485b9001e0be623385eb07c50b260858f95000e3e6c015827b1f4e119c03c803700ba4cbc38885ed055e148c7d6848b1f4a0e8c22142af88ce1112099c4670056123424784891f4a3eb47d38523074604ca133ce1504ce3eb423b84731f4a3e9c0ee866d09e9099e1338fa508d63ea4259865484cf13cc0ee4241803e009406680db0196120c7d44115821a042c23d847908ea3eb47d28fa7022a206a0d8c10d021600b400f802508f611bc23c8fad1f523e948b681150de5001e19c810f021a00ac70a8241000e3e94058c5bf0b8e1a6a003ce15021e043401582410b7a3ebc2d3810b1f2a00dc1ec8007049a3b9c0d880b1035e3eb424384811f4e3ea424e8858836311e401580db1f5211f42408fa71f5a0e8c291841107c613bc3d38f9d1bee04ce3d18446816338542de824d1dce3ebc23c85a700f24b52003ce15021e043401582410b7a3ebc00f8025019602c4773800701de3ea2058c025003e032c0668e15021e043401582410b7a3ebc23c85a702163e5403c803725aa009400f80cb034e3e5c7568e2910b100de0158e1505560abc0d88faf0592090401b8f93021a043c2de4037804a0aac00f803703623ebc01582af0592090432480cb0b4e0be47d280b5016203e41338133049a3b9c2088131028a0f947cb87af048a1c543958f988267126c0994267804a0aac00f803703623ebc01582af0592090432480cb0b4e0be47d280b50e661ebc2e2840904ce0f947d684dd0a9917167d48ead01de3e5c0a28ee685930b24157449d9f4a090412185a725c23e6431d8ee685f300dc1578e1505f23e9c24e81b11f5d1276016802b0eda17142ff8311093906c60d882ae85f30abc16482f8893b4f640ee42f9887a00dc15782ab005609043b6824b8c2a0eb201bc2af006e3ebc0d8c2b1049500de15782ab01f200ac01b8483091a123c2448fa91f4a3eb47d382f904820cac2f586511f26139c0d887ab0939194601582af05560be419c824085f300dc2d384891f4e123c7d6848d1f4a0abc15580f91f420de4730832b0e6e3e4a01bc2af0556007c012802b019609ec7ce82ad1f3e0be401b87ac85f30be432845bd8b7a5042157cf9b055e3e7c7d082ab254119b624485ff1c6118f615f8ea28bd318941ec85cc8ba30e9c82740df8082037c7cb433b803601ca06fc1471f55036e06d80df0675000e15b80028b57161c30185ca8abb180c13d442b9d623b9a1f0c0dd01b20cee7cb80411dcd0b6e2128faa85930cd47d0426789ce0f92125c2491f3d058e033801d01963a7415582c7057a3e747cd8f9f00f6077c0b1878701b241d43a882db0f2a108c07d8fa90bde099c7d341dd891a0fea070c0f10cd9001e12580071f3d01061268fab067601047d4801d00c2091ca11404187c20cec00e80eb00c20b247d2848d03ba3e74065833b1f360afc7cf80e10cc2094c0ef82b31f463e642d5804104fe17443b4820486770cec1f0cfab008e03ac039872508563ea41648fa486773e6c7d78fa307c23eac20c825306750f8632e863c86773e642d585e883bb123407580610106442a0b1c01d0b6a16c47d28e3d1f5d01b615e8fa0806f17147d280cd017e02f405c80371dce03bc075873b1f523e5c7cf8661055a09fc16b87710f8215747d5403783ba07d42e28fa50b4e033401b841100da1d64386870f0e263e9c0b187430ede3e7c156827f040a0b5c2d58661089e3ea20b1c0f51f52058c235846f1f4a17147d7416381e23e5c07a8fa9019a00dc2d3807b1c2a0f847d2816309ba1ee415a8fa11f5e16f42e1833b028a3e4a19dc33b027604349ef47b980b205143ef8f93034e3e547d0833b1d010f860788f9701ea3ea401b842307c2169c3868715254e1f043dc8f9b0b8a3ebc32d8dff1f551ee60ee82b30f0d1eb61228f988f4717b413d47a184a63e6239dc06101da032a1d7c3af1c1d1cae0758ead1dce17ac01b83e08c7700dc3ac449b89c63eaa1f0c0db00d90b2600e80eb00c20f841d18fa70c76126c244872b0b6a3e6c16480ca8e5703ac2f5806108d60f9426f8fad016e3e821f0c3e10c773ebc003863c87c303ac2f5846b09360f8c1f085b509ba138c26f8f9b1f263eb4164848f2045126e00e80eb00c21eb494e863b25a61ef42f5846b091e3eb42aa849b0c7b09547cf449b81c2198424d463b81960aac16282c91f3a3e6c0ef85b50f0d17ae2038faa8ba309fc16b44ef8b5e17bc76484df1f55124e24391da86df01ec2e8400f801e022a16dc0a70b6238d43a8879505b617b42f7922f1f4d0b6e32e85b1003a0abc07d863b08f211bc23d84751f4a3ea47d68fa700ce0b6c00281df1f3a0b0c39d872b1f2e3b9c1b7806d045e1c4c195876f16c20dda16dc3af1f5a19742d882af0f0e0b6c7738e0f09de135216dc7510fb217ac93a882d0f3e1bdc3b582db06fe0dbe3a887d90bd6054441042758cba16c415781d900f6002c7ce84930f0e0b0c13e875104ee1e542f6863c83b30abc02e88050e7e07640ef827d1c223e72001c5b100061e8a133c48500ce) (q (ReplayFast.packedGroup 6 0x123c329463d822e4d9a31dce05110117ce35c83ed22cd058e2f985a502c61b849898bf28be7058c3708bf30b4a17cc5f84627878e397a2f4c1bb06fd058e0b18b9d292a297c2958bca82c72fd42d28bf110ae058c5f986c50d6e1acc5be8be90c564e420b1cbf10d3e058c2f08be101b22bd416985e922a917fe98985f382c6178497c8be08bd7399c263847d09a516962d292948bd314542868bad1dae2ef22e3c1bb26d51716264801b26f116fe37292868b7b0f4495d45a58c361b9446988d7095e0a042b8416582ca46ea2d1cdb502be2baa2aec55d1bd618c46f8455d8c5218ac6f444f59bde37d43138df289df1ae427e44a58b0e162c13d449da8f20a7a24dc58128720f5a24bc2c50ca90a0691c8678810f021c1408fb488fb4c8c2b444798afe4ae2078c0f103ad11de27e810327650cc6098833088e7494419640398c2600e2235c307100d119e93088211032154c3aa44478a264982222c1572881110e81e926088573efc3f8440d8a1e49821ffc50501190f962f185e11ab50f863738266877b05140a38ef881a31b7c06843b381e249721d7c3c728f90e8e24381c6850b019c9f04087810e0a04830828520e10e761d983f286df02f40e7433d8c524d6a19bcc790386319a17cc0b903a90b6e084916485b317cc7ec835685930ecc1fb42c78dca099a159c60d08a60a9a14dd1571ba1029e053909f053617942ef8dd48537427c14d8de0855f1a1c4e1429b8b26427c9cf4275805e09cc13c82c51e0109ae30d8e6c84d3131c264941484cf1b1c742421da8524af471683bd0439091e927924b229d0906373861d05e219e2117c5a10b4a1a5c369832883b70f4c26c41d983b21a7c3508da90d4a31043518d6703b6077e1f6823d0b99076e34f81db1b42179469a41db8d3e1a9462086a1260a36a20ecc6a10d3e19f46cb8da903b22f440ed863f1b5e077c99a81f501b22d2c18b8773114a326a0efc69f1b421a7c4ee86a11b521a9462086a31ace276434e823d253e179469a83ed096a4d042e79203283600c20eec2ed0c3a4d120edc69f1b661a846d486a5188208f434f86a11b521a8c6b3869d0bc2179c6d08d3507da41f20ecc69f0d4a0d0c62041c7875238c200dc02d003604aa0dccae702362fda0d8c4a908c906761e2846482cb0ffc20b8f8081571b1ca3f80aa82c72fa42ed8bf082c30acc1b741598602507a099c6210b4504561b48e1a821f037439f410d865e138492d410ba35a487c134872d02cd038618381310a1a3d1a06fd37b0061036e31193c681b3188410b90fa8077037401d40d786ca0e6a059c2bf0cd20bf2053d08b162a353c6ab408b8c9a1954244860c800f112412540038006001a036c3a707e501062d88e3480770ac496e4003800638e47d040398b02168a01bc6170551003e07a863c801b0b142ae40038006001e7c980df0855000e0038003048e3eba001c007000601b47cf4003800e000c7cd82c71f41000e1f0800d02163e5403c800f1f5a11ec0018ee70b620f840ed87a08007003416d8002801f00dc007846f08f211d408a8fa91f4a3e9c2d384f300760ebc7d18ee700721c34953822f065604f2007c00d1f420f8413a400d800e032405e810b1f2a00dc00f8025014e02cc0d781a71f5a3e5c7d080b700820b1c7d78ee71f36058c7d2884f2231001e0858f95005a007c01280071f36003c06580cd01163ebc06b8fa7001a3e9406c8f9701e603847cf80db035e3eb427983f307fa071a06dc025003e003c06580d91f2e3ab40458faf01c23e7c32f846f019a3e840038f9b02163e5403c80db03b103660458faf0362036206dc08b1f5e001c2d88f9a81b3042c7ca81a7000e3e6c0458faf0b62001c7cd810b1f2a01e401b8025003e003c06580cd01b23e82006c08b1f5e009400f800f019603340038f9b02163e5401b85b908f2036c7cb81a70019036e06680411d5a17ac88c8ee681af3e8406b813506f1035e06b8fa501163ebc23a8025003e003c06580cd1f42001c7cd810b1f2a00dc01683fb0b4e036c2a68fac81af022c7d780071f3616e4099408b804a007c00780cb019a3e840038f9b00ba042c7ca8079021e043401b802d1c2a05642f681651f4e067404582670d3618041bc8f9d065604d40ef839d0e921bdc9058df725ba09ac0b080d68117022c7d0419d9c2a04340878fa102b205947d385a70b8204cc7d241658bfe022c34d4159804a007c00780cb019a3e840038f9b021e043401b8e1527d2194c2d385c10cb23e9425983791f520cac2358409092e388c1174133804a007c00780cb019a001c7cd810b1f2a00dc238800d034e3e5c0208ead0bd61d1c773400d881a003206dc079035e036676f87fa81af17b42c3844703ba0e8c7d2408b867a0de2007c0071f36035c0078f9d08ce01740858f9500f200dc0458fa5091612142468fad1f4e3ebc0d785230bde4cbc38882ae811703647d480071f36035c0078f9d08ce01740858f9500f200dc0458faf091e12247d68fa7035e148c16c408b83be119c0858f95006e022c2dc875106de1ebc0d782f91f5a0e8c2438fa681b3035c0078f9d08ce02fc7d080071f36042c7ca8037004a11fc0b284811f4a3ebc7d685b9035e0dba06bcfa1000e3e6c0858f9501b609047d48faf08fe120423e8fa51f5a3e9c2dc852302663b9c06c80d71f3e) (ReplayFast.packedGroup 6 0x6cc00e80cd10e639ac33884b91702191c5c4459b99862e3489f924703661dcc2b691d5273503366608b8b1e12496a05ac2e106ce06b41b58b59019a02d42dd85310b361514402867f94ee14ac61f45bb8da215b40d9854521a2166e5bb852b149d129685f84a48a8706cc95a44a586c606b41b38352835b06b425784a489e33bfc0a4901289df051c77d44a58cfe06b224cc6d108fe1c2a1b7d0d106fe1e5c8ea927508d106b60d682e1006a0dac1b3834b06dd11a65e7852b14c50dbe35e84c70f42399c08b812b02063acc27d853106de11a4402816f21a21dcc93681bb23aa1e6457386dd092b19741be446988d22984531851514a617842ed8ed707da2f7a234c1bb0a562f3c8fc927486df0dbc1c5c4f114c90dbe733811702de0dbc575851508da2aba1b7d26d0f3217a214fc259292106b61a5836b035a3b5441e41ad86c600d4475838b0da20a7c2b885310d7a0dac1b386cd098e1e84733881f290a045c00d83b706de1c9475993d3085247cc7458587035a08f444c92ad04ae07d41de903524ea20946a287e324da3adc18e8b86877b32642958a8887171af4848429f86d60d8c14f80bb039d0a7e1c5836311d60e7c1b587230d7a0d9c36686d10da6131c3d08e67290a13f400d836f27a60a0444c829f077a3b442344475993614ac54544699966175c65543bd997e32d42ea8cac87170dac3a5436fa79604aa170c36306d62d6415582e108da4bd454685e515290b86295846d25ea331c2f28ce685572a6c2958cec853f1a2484884c71dae38b408184fb07ea43a20d6c6892122399c3d084c71f1e040c27d90e90a8616ec170417580ce10e48bd40cd97fe14ac53340b5988214ac53c405984120854018403586d60d9c1b186d1053e1e84733881f0256040c082803500b2115c1558fcf0306429a02cc57106de0dd4864403586c60dac13e8367053e399c753817506de1b443d0812b02060aac2b48543101a0dd40d6802b003600944bf80eb1c5201e408384c70a9e1b4c5a18281006a02d402c87b708da4bd405386cd02f21294a4840b58caa11d42774035819a1b34369843d006a3a0c38d86550c0205e201acffd006a02d41c591a50e061c7c3e08423092901668c08f87238e470c02c846e806b06b41de8469006906b60d6907e806b42647c681ad006911d636685c10ca90ef603c80351f1a3c7c7b3805b0cc2126201ac059006a166c8d242aba3e2238a0bace670f4204ac0838103004a207c26386d10ae2113c392845727160aac0ba905d220e3cf47ed805b035a11d480a417582ea0ef47de44758d9a11c423a9101221a17048f9459b88d21ca2278c52b17a10a7e1b5836706c60a7c5328a5109e22d6453144f18da2237214fc6d111d60dac366836711ce14c44108e670da20dac1b186cd06ce13c41cf81cf0ae20dd416582bd018a03041b986bd1c961b4c00d84c709a61e849e9845702561a6c14f941b0b3610a41a58671155a1d3e56d85e315cd13c61b586d106ce13c42b884c709a61e8473387250256040c2b1d0f51ee2051483f44f186d623ac36886cd06c60d9c47386d30e9e02e405d8563098e1e847338117025648b408384f1109e3acc35e835289e3131c0d985310da21b4c2788b43050223bc53d8a89150e3ad40c6862b14ce226454248ef860643449848a9a91d71b44366836b0da640b43a7856c91cf2a2c18184c70f42399c08b812b0632040c083877d1032239c7598b4315d647449388a790d422b8c1f68e8b155e179456e48e78d3a1ad43608aea91c7131c8fa84d291bb223c41088d783665032179c37f0f321e6c936881305e5039607281ce91a7175c5e948d182362292465cca10bb6327a460c52d151122f692191d0916f46749d142e18da21b4c17048b18da22d0a454c8a921d6197488448a98cc2196c87748a583764342170c2e10ce1226636680b1067d223e712926091131894440c2cd0ce121ce1808861885e4f9a42cc09d0255214e302869a909f1ad4a4284fc900b511c93a47fb83ea380a0b9c17306fd1fc634686930d32500a3efc6970d1a1a4c34c81ef03d251e42e547d9897e14ec27447d7a2ae36d23dfc45f1dea1172399c1c30e651b5e35486d68f7b1ba4a4a46278c46189a3ddc54f03b102ce07a80b28f73162ca3747af8d8e518a0f3c1e728c91eb61788c828f571ae494f47a789123942356c6bf0d591da630e87688793186c1e447318c261cc23d1c61128f51e8626394828f2b1b1c343868f0c9a173c246922f1e920982237c46f26dd050635985ca80d301a40a047878d9a40da3b8c6a924751db60a193f08d5b1a7c356476986c64fd23acc30f25b11d5630c923e87931b7c937409381260f223a8ce051ec611823a3c6070c1a12348854743809e497a209c42d04b905963dd81650e86106c2098f7e8e8746bc2108f7682cb05948d8473b8dc215a2164c6890d2e1a3c1644737824a04847c7473386fe38ec223472d8c3a479a395d2690d16498a38ac61f07a24a0c86686950b0a136472291b28e271e0c19645ff826217fa388c1e328f11c3e21d82d5087117fe18389908b4b0daca52416382c64d545eb41638bfe2fcc0b185310b4a2fc438786890d6e1acc5be8bf517d217545f0948d06a22bd49ab8b9c8e1f17fc9198bf28e1b0c1c803466d8d520df484a86da8bff16942ff8bf08ca3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c43de40c5818a0ca2063c127018d11c630b8608871b3a541944175850613bc4ec41459dd648ca067c61f12f1031e08a80c58d32136205dc1c30abd01a6238806900ca019c2e68057018e031405d806300c202444b186bb0d720ddc0678989121a26ac21c813120fe3c5438181512102205482b40cf92c6031403380650b9a031c04886bb06a61ae432980cf147a269c2868800819f1ae4033805700c2033c2868969086e17841e58998819f20042f08a130436428a034c471071a16d41c684711432019c030805712fa10dc3348a25018a031c32a817500ca018c1a7834b119a0ddc48092e310aa46ac89e907f232e3dc4317814500d2033c87a81951ff919a6512805712fa03140338063079627fc2f08a1f069e0d2c85f88cd06ee24044d0830102621c0c7a845b580c2019c02b897d086e28641e3896f13fd11c61c6805700ce01842da88d9131a289421b8439138e50bc334844f08e123661c6805711b2271c8be897d1002143486c896890030194033880091b30e3402b806700ca25cca1b917d12fa144c400c5cd0e3f18948ec44718176075c4b9838d00ae05d40e184710a26141c86f447180ce018485a8f3d2202441c8768471100116d602b8e0712fa271c499438d818a27041c686df0d8a1adc1bb86b500ae019c03280631266271c4788969026241a42da907a871b27041c685a702ea031c062865511b2284c503834b06ee1c7c4d4908291b327041a5898513820d3c06283770b4e031c32a817500ce175451e88d912121a9c18084690b6227324c2c0c50b4e031c32a806700ca018c03089a9130a3aac0a885b51e2126a60a38145135127061c689c1141a015c4c485d5286e28da4ecc06300c20a0c78681431df90e36033806120220e324c2c06700ca018c83785b5211d24cea249262871b270402b80c522fa0d3c1a5898d116623c41bb838d130a1b7c94686191cf225a40fa8932871b26342d380c7018a019c0328659071a19544e8d141139b16d48cd49c18bae27342ed89c0939b175c02b89cd136a25e497290cc939b175c0ba80bb00ce27444e3897303ae144c0e189cd2169274602b83d112f127362da9100938f019c030939c9383015c0338061130a404450349bba80e46b24dac06700c210da4d7c12709b526a603280611f223d4a4ced0af0e2d260e1b582a093030b4c316497f822e3b1a4bdc903210125be2f085d5143d25b6166896b86d6027c31182a892cf019c03083c508650e3603380650c4a18ac314897d071a260a4b1c0c7018a019c03286b30531257630e942482eb05d44b1494787961cc20bac17512e642bc4a3853921121fa44ae495b920641fa0bad17b00c212a40ba41c98a1a498204ac1c901290136028804c92af1a8c35288f292ab34fc2f18dcc928b181c30682c528d5250e183830316f124ee7028e0a926f0f2c5e186c4926704c496d49318d162d32497d3c109a21d0a32dc65b0cc24622492ccbf0bc631fa490cd451bba45fc6f848b1976a22c45e241d18806074248eca8d02be331a48cc07700fa3f2a48acaeb158e14ec55d49118c3a32c2481c90309ce13848cb4903a332138c8d448f98c4606c247ac035054902ae055826091df12d421841b9837232fc68988a517ed23ae93a8de291cf185c2c7826f0c11238e906908491bb01e452340cf819e4462458cbdd0a762eda2adc55b1b7d22668e891d7229d21668e4865d230d213e6f78df5107b17546f247c181ea12ea3dbc4dd234e141c69f44f58aba13d23a5c07b00ee3faa394c6e5095e19e423080e70b451c8e34c84c909964ddc08a471fa3f220ba385d1a71a4a14446b8470389be138483d4487890e2c9c0168e368b771a3434b85ca8b471184723845c8b37027c31191928a8b07d4978454384de07ca25cc4d309b6132c095449d89962162244c51b158d11ce6f38695119d11a6239837e881b14ac5e6438b837e057c0e3411f8a5a2f5201ac11f006a0dac45892ce838f1e2490f411f88d214542a2838b023e071c29692730a5607620e3c469006a0dac0e3838b0a8a047c0b7877d103211a401a836b081a14a4a50446986d611a4296846d0a522a82234c469006a0dac244852b1dae2a8a244c469006a3b5c6944469806a0dac2348acb08eb14ac6c742518c7e0942234c03506d6175c2348acd0a563642234c01d08d22a8c2958d2888d3131c35c8973103e399c1dd83cd07da4d0427e810300610e2e01a836b06ce295a1b7d3d30062163c80f42e18a6a20820e3c5e50bbe2b2c06c8acc823f0dac01a94a2819b12240e340358a8a00d205ac6d10ad215c42988542806b02d417080cd060e00d45ac836b06ce047c23483190ee61dfc717921f0b4643440a393e6823f02d417080cd060e1b4401a8b5906d60d9c36986a508ea12741c584b903660dfc9c9836f1db61e6c298812d0f0615a427f920d065a12d41f6811f0b624eb45ef44b9860e15b4298836f094b051c7a8449d806a145401a82e1016a033423a836b06ce294c2958ba488fb085c17693330ce241cc8518e7b08ae127223ac3071dca0c649368799035b051c1bf40cd816a1b440d68b59094a0b841b583670da615142cd84751cce131c40f847d0a6249d495a8825036649b42b880cd0bce178425c8ed723822e1a25cd247170103362989275105a1e7c4138783104a49b484d82cd256a) (ReplayFast.packedGroup 6 0x1e642eb847b09c2200c0af878b0a8246b43ea86f71c6928660d99028941b057c69a47e398ce29f477b8c788b3326440698397144a16643f18a190a261a7c63c8d37060e28b45d38a0d1452175c3c088251cce34e419686d90e6e089c3129084945b049c7338a289433144c61047e38a2635022ccc6e706ca099c51a9261101e4754a278a37145a28f48fd859924c220443c58ba508864a2417781f514322c8a2ccd261101e47548fd83070efe1a7c196822723b22044373836504ce18943f1869f1a5e15dc318846b0b3234b251ec30724c2203c3bf869f065a089c8ec862510221f8c69d85770c6211ac69c8599141a2e9a2ccc1270b3207d42dd8114946f31e42948c76946b35042948d34945b498440791d51a6e47ec6954a2981c2346a512c99101a6287e3738a1d839a409250cc2590f59285e2898a1383863ad2506d26d0f16494c97891ad164a07d412c861d06d64862505c531252913e627f84f907de3692115ceb5104206cc11549a186d613124c8ca0706a508ae29885be81a708ac069898b955a14ac69940d3845634cc069822b18fe30a41838d5b0a5234fc0e686e907263494733881f024215c45b3825d08aa30548f140d381a60d4a45bc53b097e28321d0c13113210e4e098853b1ea1034e11581271316034a115c22b0726396c2f089d887272684115c22b014e0e841f283931416284c45b85e1142e34f42948d30942f0d94183869f039a1ba40708d23098e1ae4733881f022e11dc2b892711dca104c22a8c4f0da9284e5d48a131a6e14a46954a1386ca0c1c34f81cd0dd2038468e84c70d72399c40f8117024211dc2b88b6724e2104c22a8d0d0da9283639a859526c5282e1158352853f0a7c177422b869a0e4c1d083e51d72029c18386a5140e282c72d85e1045605840dd8469256a4e4c76d82270a62189409684e111c6348a505ca0713410cf612f833c940f0d1409380d29403027c4cc40d78dd2073406b4161860e1a7c44c91d11d6a204440788191c6606ac3c5877f0f3e11ec8d6832d06fa03740b049ff904a268a4fcc51b1c6527ce8db8d2a93df189447143938726308a1f2cd4b07ca3562325c6490c96032a330c66123491216324903b090a0eb22e9c5d3075916ce29585b281a71c8c26a4087810e052406949eb898e24324f2c86509a9278e5568513154527766a485131a6d27662958d30939b06ec71249c7954a14b469b49c1951a14b466449b58a5a30824d5ca7d0a5a31e24d4ca690a56307a10fca7d0a5631da107c36709b2031426584c9043e083c01842eb85be0bac06549a78a56331a4d0caa5133b14ac695499989aa132c4c4498d9e1e3ba486d814920a5262659381a2930b2c9ca36497d8a52331a4bccbb10a1a2e8a4b9cd490a1a34724b7c3bf006125a6927924703ea045c1e349679a66143468c4963838641b4386492f83de0e521e3c9c524fe25aa1cac36b07290e861e38c7e84d31a5413442f585ea0e82009c013125d255e009904c86df004c1b7474380261d0a391c0130e45016600980588e8f004c3a3473780261cda140c01305011c56009871485bb004c16e42db80260b6a499c0131f1d24360099380801f004c00740df8026037a484c01327c524060098e2c8743004c1d048f380264b1a10ec013043923c60098ff691bf004c9e448d980264f52466c013271522e600989f89167004c9e948ad802645b244dc01320a921f60098e9c901b004c40641cb8026072a05bc013016d0b9e00982e68197004c0654031802600c2432c013239d174e70285d2908b0da4133484184be0b623dbc013013e271486e829d2566068a38bc37d04b20b341e7470b86962bea334c34b17f918be30d91e28b6714b469443c798f6178463e43958c46027c1534393984e1784614422b99a217846694175813e068a068c61d01a1039e9fc80cf81ce0bf2034c69b00cf004c11540658f6e1c2a031c6170da90186009807f0062473c9af4057a3a6345a011c6e5160100860818138802701a41a88021136a004a010c3c50025007e37492408027007c034801300c20734374917d06ca008c38b89f3103d007e034834d1166015c1a388f122fa0084174887d0046004c1b280610dd2007c36a4061a2fa01a401082e9004625cc1a68347072a015c43e88b311e2144c00fd289019d004e034834d0026007c0958e6700ce01a41a3895700420e4c009801f0cd204ac030806511e50186031806100ca211445c8159023605d2032c50d00c9019e009801f0cd204ac010806905d2018c43289ab11be046c033834722fa0ebc486889b0b65019e127802080cb01a4031806107263c1a010c62f0cd20184032825700ce10dc8498021078e2104a2a462f8cd218bc034802300ca018400f801304ae07d41a3805722fa22cc47891e10e2e42bc7578e67103e04ac22a836523f918be4b3862e90ab1b9c73d484180d2008c602899c902b07d44b5462f8c5e45f473386690e2e01a402b88b312d220541a388f0902b023440788018efe0c048034669869a01a2317c62f00d21ba42b881cd0cd11c5e28a850d12d119a6034801f002622b2317c06912e6015c8be8347069a23c438b88b30a261a94263830125ee015c034834711e21a94289834d1166056442084d90c5e0f444b58979251221f2317c0690a26015c1a388f1069a22cc0fa91e08b6b)) (q (ReplayFast.packedGroup 6 0xec02b834317b9015e01d83430a522f4201dc03b00ae14f404687e919b61794662408d99e2179466440578076015c0468cd90a2614b4547899d0c4a4c0c0c6408d80ae00ec3f481c9101e4dfc672405780761afc0e586bb047a195c6888ce319f2340c02b88110a5a1fbc3dc8a9c80771bd4046803b0e6635a42f28d1a80771fa40ad85e512e225d401d8c7882b7469c13484d5022e274c64e408d8dea056c0468d7b0bca349a0add2b71b7d023637a91a7011a205c38386a30386056c50685e50a5a2aba506c52d15b9056e134801d09aa045c39b927102aa505417f815b1d191bd60e586f5144a144c5068ab30a563572512c50d0de928369ba86bb047a195c4ce86451c62113237ac1cb0dea1dae93088190f3e49548ec46f58dea516c179837f0f36204c046811b15791bd60e586bb047a195c37a8a0d1ae6372c046899d102218943f7876b2741283650685291acd283604688190f3e49623dcc99d0aee18942f8876b887a113237aca0d1b7d14f666a85e51a050ffe3b582d68397072c512853c83971afc29e81cb0bca178411e83ff0f72276472d453d8dea072c51b81cb0bc21bd42eb93b11afe1434659808d1022203c936853c948314ac64b46f5868e1bd40e58a410bc214ac6b14a418a1a072c2f086f51482291e2958cea94831bd44e6808c900b50541d393cc8deb0d1c0e585e10dea2ae41a18bbf1482267431285e11ac64ec42f08d8b19be322c1819393228e1b640a68595104a4fac4024a418bc20d0c5df93b10d822044407926d0a7a322a37ac1cb0bc20d0c37a91d3101e2f349bf8bf88deb1bd40e5403b8a1a00ec44746f58a1a1bd251ed26d06064bc42ca88068deb1a8c2f0808d1022203c936853d192e4dfc660453da4e6421c51e403b836e023440c879f101e4754408926d0d4649cc978927506fa28f408e811903f214f436c803b09821bd251ed2f10b2a50d251bc343275928d658893ee945b1c7c4cec23d0d7600742e589738d2a23ae39b84d4902b204440783c521711946289850d1add072e0e586bf0ca220521b7c6c706dd194647586511a8e25cc56c85151bc60d1c67f81bb111d25ce11e87b9039523ae4b986510bce26744758973944a072a475c1cb0bce1944552823d0f731eac35e801d098e399c3d0873712121e542e5465183960ffe1f686bd003a08f49ba89a903be4d042c3941b229200c4328806f057e10dc029825683970d1c1ff8cff03962b642e38d768b5b048c01844e98a5636621ffc34703960ffc55a852b1abd0ffe0e583ff092b2a542958ce687ff072c286808d10321e7c24a837f03762b721f2c5ad25e1072e0e586ad07ca35dc6ea8de31b3a14ec28691d3031a203c2d787c30fb10f962ed8d751bb20d1c2ed8cfb0a1a12520e5c1cb1aee474c4078d9d23aa378c29d88ea83970d1c2f386bf03960f944b984951995072e0e58cdb1a06474c407937f19cd072e1ff84e90686007424a850d1772321c1e28e7509524eac9348431022e049430a886507d620143dc81cb272d13a61ff801d1af61a8c28691d3101e1f0c6d084bf078a39d425493ab24d2437421d8431024a18544328b5f00e20f6423287b905a60bf4274818f0a364302514c1171ce927ce09288de87ff26ac1ff8dbb1322176c6db89c107fe35a46df91d3101e4dfc6c7423f847e4f321ffc34707fe33fc3998de2938300744f943ff86860d1c2ed89ab13823b445ef8cfb0a26070c1ff8d75144b1afc40ac46d014d0ffe2ed86a307fe455440882cd05a649b440a8b5694331d0c26c49e38a52339a4e0c5e71381205640a92f09383144c50c89c113c628345f34a198d7e0f943998cca93e727cc4d44a0d83860bcc1bf81170f36204c1ff8e671af5278e0e189e2892b498440c879f092a47624f9c7371ccd278e8ec92610cba4aba4e0cd031382077c289871e9383340c3f48cda936b14b456c49ab88ea2b2c2948ac088eb14b423a49a9847a4ce24c8cd370bce36ea4b6c4cd1219259e2968d3891c707d41ca45b38e4613622ccc1f512d91386069898b01a62894252cd3f0a5234ca0e2d1fb0a6a209495a909b26c61e2c0e28089235908ae0698991131502d625780b4837f18fc73840d391c616cc47180d30b3206fc11584a509c20e5c29586e712ce186c25789a7850240a24b3c5eb12cd238e0698599037e08ac25284e113c6200e37382f70fc7186c9a244e18dce4984408878b09c2087c719921f0a62057c0708d190bd614b440144e18dce29f4719853128c203842f58a9e894b1664557852b1a6908ae2cc89a8837f166406989b5141a08ac25289ab138206fc27081bb0fc5200e0af8d288fc71ccc40144e18e662a8a0dfcaa51a6e06fc4f944a5a4c220843f1881110321e2c3cf921f28c2057c663924d1a5108ae4da822b145a12944d38a8c894b1b942a786a51432129440181b30ada14c436d8a291049129618384e1036615b429884a489c30c1c35292b527263b6c23485d70a62189409684e1044e2a9c4718a9e943328644f9c9f3038d28b66338a0b9432247650592b484571b949308821102214c43c58a2d243e08ac48e4a2d98ce215c75a4a0d99022abc506852d1a81283666a8aaf143228340e34a298f1605dc90f49b5985629a460589b5145228641bf4a298f2e4754505927490070c1c352837f256a4e4c76d81c708d2) (q (ReplayFast.packedGroup 6 0xc349d9411f81a612ac1e283890899034e06981610d7e029c10d811e81a700ec0e081cb0d7e034a14bc3071081072e08f859d023e07040b0864503960a5a0e0c11f02c2191425185df0bca00ec35f83d7189a1eb428783330381191601d83670c3a20e410982ed1c021914154459d8c360f4473293330246167208fc11f00761afc22184e081a70f5c0694297938e175c4b38aa6823f058435f85e50bbe1c5440a8bdf07ae177c52e85e517be0a5c08f472987a21ca238ac1610bbe179c38a85e50886375238ac1610fc61c542ef85e500761afc1eb8c4d0d4a1454360881124da177c2f2803b189a0bb4907896a8e2b1f8c00e87150bbe17940b0803b0a2a1eb462647e3894607740b087e30c3a0f4472f47e38bbe179456a852d03810a5e3728619095e0f443f18465052e4cca251c4a302c217942ef8ad50a5a072c0e0447d8c3a11f23d6c5df0bca05845ab8dd312e2329a3b4d28311bd05868a5816100761c7a0c6c1790b16063238fc6bf01a5058628a876901b21da438f81610bce179401d8ddb0f5a33fc6288a05141209f444c8de28f5b00ec62893af06c61ba4174834d17c6056456c80d7254a47723b4c515229605842f289748e3f452c0b085e5132205842f385e51bc6179c2f2803b18a247a440791d523f63672120c95d10724cfc130416182c20904109816104820d9c30e82ed10720aa40f48645a0a2095a120c2410d7e00ec1a9424182c21da40b094310c8e090432282f106c61874104827b054a03a438f476984821eb43b480e9013a07a48de4161a2960ccc50685150bca169c01d8a2d0d4a274c36088110f1628945098160945b3044621873318a9058667881611939289658d8cfd132a31b250cca710a5a310a506c2f70dce007430d86710cf2191c21a49e38d3e1b624d3d24108ae503a44cc899134e20824efc625096d274e6ef8b5f12e232ba4d3c63512f12676372867092f3474440c879f113211ec75a837d0356043a4bac03b0d7e034c2f3892118a22d6c6558971a3a2490c4ca48f5a0863152447c0dd0e4d215e49985ca90ab15fc83e83a725f9210e26784b28437086c2394815902a176c98a4815975e177c5f5422f843608ba01dc03b0887187c22147fd8c3e1ff2394c61f1cca51f4090859c843b3994090821c87871324269426984d250541e184d28d431ba48f14641903611722c2c62118090e269178430845f00742d0822f0b0616140ad438387060e222e3c3691cd91676941801d0b3a1a543478689143116b62d6826089671af4a0c44a38c32110e1e88e88886b12cc25180ca87670bdc42a41d5817e07520eec6e503b900ee1d9803a83971b9425b861b095e4a6c39441c18bca39ca044c81b086a119201dc3470396196400e86410076177c35088151b7e33c469b85c706862f4c4218d690a1a474c40888190f161e7c64e8443111e0df48ec82ef038218c40444843898e399c40f8c9d00ae045c09083bb02de0dbc3b98db923aa481a2e3c641102a00ec2ef8d37068e33c4565846d0b8e35a240ac641102a14a46d048158e6619041a389e28ed714b455a403b8c8200ec6ec803b068e33ec3998db68d5b0eec46f46418c82175c1a3803b03961ab46798dc50ed614342368d6a8d5b19042eb803b102a32dc289846d0d5a1b04408884306862fba421d26d288628f240ac51308ce175c1a3803b18de20541a18b9a902b144c34f8443088e165440a4805a49a2ada320c03b0bae17941a38ccd1a721ccc6a842e78c820b9a3d5c61b0cf1156e2ad8d8e8e3f1b9c00e82e72926032a37ac6110c7e19ba2ddc28f03e516b64ef8a488a7b015c018450990ca242227bc3cd108513ce02482a8887300d4153418d8d2a162426a815b825216b2046ca7f0a762a0202bd48109a900ee1a3808d068600ec21c815b031a1ccc02b44398872023401d834300ae1a7c930880f23aa13cc31286d889e712dc0e54439811a0d0c01d83b30a26056a1d9c1cb06670074372861b03cf12bc0e4c9a7252900ee0e5803b039208f40f385cd07e20eca0f3c1cb087207220efc85706fd072618a81cb007608f435d801d098e0ccc84285bb0b9a07241f884f3067e0b7433984d303be115c30d84b303ce21f447a43338076072c74b8645098e08f43d586bb09f613dc51a83330b8112de372861b24ed129e37287e2887319141d9c6e5003a14f20e4c23d0b9a0fc4842869524921eac35d801d09f604d416e8933039239bc092874328ba095a0efc6730e4a095a0e4c053265502360e5803b047a00741f681df0392191c0658071096e10e201dc6bf068e1bd41d98343011a063401d850912f106369c38b988077072c1a383b30dea0d0c02b818d0d3e00ec372871f12e2129c33982cd0ade06cc8aa418d847a14c40c686250b9a122c4b843b3862a1bd40e5834700761b94402826909aa006ca0a868f0c360eca402c23d003a09a426a84d30e6e20124b8c23d0d7649242dd839d0b99244605b85be8f730bb448843b38fc60ecc81446f5839608f40e48347007612d4372854d0ad114f616e87e2839319141f585cc82b72e9c2f28bd2811b2e8c2f28bb880af2ecc2f28be6807700ec046805706862e5c3f48b92811b00ec046815b06862eda0adc03b00ae02340ad83430b8e2962046c03b00ae02340ad83430a5a29520adc343262e28b2046c7e900af) (ReplayFast.packedGroup 6 0x27cc8404a9d98c204c46c445efa33e457c2f791aa95334ee42c387a30c7e447254ac6eb151f1b1c65c4a8d8dd632e2543cde50c5237723d9c7b30bb617846ec4a7f8b1a299a266c4cd09b129ee2c6860b243a1952533c44b0ead1f5e2958db08537455c14d87d70a66363252fc5291b4d296e365948708c9294e68284fa883f48bc9d9802d25e5105620a84250832107c7bc47199d8a353438c4a5195b614ac6cf496d8d8e161c4b64a4f8c2219e24b6d12b12da00c251ec6c70b0e05e251bd0991d523c7a512c0c904ee07ca20aca25082a10747c642c58b1617340f982c50b6528a66558de318a203846bb4a0d8d321324480c15b06511fce4808ae4882f3c5c20b87f31e31019603291a7141921ee43d8f4f0b5e3d52139c2c504e5182e304860b010a019a512d1b508463dea43dc5b110f51f0623f87c0882f105c202908c9433142c59d4a17848a4bf2509cd791b3e14ec6f24a0d8a22142c6b849f3826231224f2c15f1b290de60648378920314ac6d6459d9c4239aa132c9011166407a074c26507a21672025c04b1d8d02869c6856a809709941e8861f280a464c025895720e6028405f80e91c6248d24e9d02901ca26f2477c4d328a62c3447749c78a2a352a4dec4af272a4a524daca9502be339a4c8ce8d126624224bfc96b072a0ae4a014173a87a05cc0b7497183ea0a2a258ce7f014212c42b8496794de14ac61b49199d8e0f44839822312ad2366041807f054d10362068a6090b34bd4642481783761f1a400c125024224023fed0dd11e2036a3f1c12100b11f663a993e68267188410b8133285a4c7c2c189f28ba317441fb418183023cc23e9c1f512fd090630e821305da0d9c15486e51cda0dcc130824125611f1e54c81c3159d15f62be81bb231e33c21d8c3f70762134a185c699061502561b180948f7f1aa43ec47ad80f22462021d201002e1be43668043008a26223b5c61927ad0436354810c8e471ac43e341af835e1f4a0acc6a502b1196e116813b0c8b132c26c457d952a070c565457b8376070c52c40998c46026472c42dfa6be056a13dc2a9054e0b7c13d44bf8d3212fa29bc68b27050e261e284a907121172117c6b907da131c9d941c9895e186c7eb81c8843308bc269420b8416086419389e4818f031c26681148a0330f42948c4689db0a1448644eba94214a42958ad28747098491783a30a0113a6538852b18710c2e185815b03b6236225fc30b061a0c7c0ed9379006111d6098947487c712a41e28431087648bc748845e845f0f341dd815b13c9072e32d8858823f0734a07810528d9034e9e189a280231eb401d80d3045e1784008811f08ea4eac549411f807608bc2f0801101a6176c62684e901a608bc008801d078a072c2f0803b14310046069822f0bc2176c3d6811f097e28341e286a50a261b0440b8707101e1f0c8ea83fd0c8a14a46af81310022045c821815302c6154c9838be6802304c429486a509b212f49658d9b137e26f42758e4909da478482185370afa15ec1f1803f02320042322c6a50d82203c5e988011ad1144e2899388897f034c23680d3003a1c8c08f87ad045e178425f850d045e17843d684bf0d4a474440791d50c8a2b2c56b8add0c521b5a322c52d1b72268c6df44bf8ed635a208fc11f0c8a12fc23a464581a613a650384a924d20f1427b8645087648bc03887be823f034c3d6822f023e4eac2ed85e109d2259a3d6c7fd01a508be08f80d3007625c44c887e3188e31744ba8c510a2615dc25187ad045e2dfc3608811101e0f1485c8c068fc726444b8811f01a608bc4da803b0946399c3f19497022e144c82149b581a60f14352811f12e21944360881124da08bc4c889b523c2499c724859526a636ea4dac11f17b214a45e6422f803a034c1178723824e1c8ca1d49918e5208ba4b8c22f097f4eac069422f897e11d406983cb045d12fe08f80d3007625c44c88a751532259c35289b509462ae48e981310a1a203c3e18ac5097e12a41e284ed07b210c24dac11f007629d450b8ace9323047c01d899101a6047c4b889c713a606ec506843723a604c428688170e0e26d2506c46d01a5274e67f85d71a0d271e069811f12e200ec251852b1ac6474c098850d102e1c1c67581bb136b4d9473a49918a5630f24b8c34d08e910de6bb85d71afd0fa61f4843692cf26442ed948888eb034c23a84f710830f1425c47e39b76175c6e0447592ce1f8c08f80d3007621042f0844308e92106420881512e22f645a881f503fa0ebc6dd499195be175c56c4975807631442eb8c5692e325c440a91e117b111d623a8a5b0a5a2f4a23aca1908da39d408b847520852106236884092e3205462347e38fc6259e25480d28fc7034c31380d308da00ec3f185e112ce11d623a906492cf259c5e98c431452410a4b3c529117314b456047e3823e034c1e2846d00761eb43f1884190822266567852b1b252106282852d15711f8e08f803b0d82204493687e3102a311c6e38bd9060215dc9a848158a5214b456247e3936a36ea351c6a30d4a30c23d6c6a30d4a30d238ac68b0d2a4c62322c01d0d164d0443245b38906194a107c20f079a0eec10988b88ab7460c2ad459d8d2a4c7448040898c3612ac23683c501121132266c3cd07762362251c6b907da131c23b8e668397049c2d941c1805a13349d941618d32)))) (q (q (ReplayFast.packedGroup 6 0x31e06387d7140e2b9a063c0c7107a37ba063c08b018e04542ea8c5916ca0c1c169837d21361e643c583590a36369a08ac5d51969031e427909716b9022e68485d51a01019e10983670c2e40641aa820f063e04a410c806711ce09bc045860c81730d3c04380470172176c2eb846d145102e63d980b91966315c070846d086d02e62f08c4d194e03842368d74811f31cc1838c1a810f021c04780470172188c1c440b9869a0d3c043801106e602e404786eb06ce47742a3829b1d7d02e60238087011e084c1b383ed0d724d040c681c102c23c0c480408f811e0c9c08a408f869a0d3c0438047040e031c1a6834f010e081c023808f0d320c7c266408f869a0d3c0438207008e023c19280b9046e135426d83cd10c902e610384d509b61a2c34a84c909960f3442b85bb0061023e1a6834f010e081c0238329017208dc126808f07d2056a05cc329069a021c008834f040e0dcc0e7804702f201bc12a8123045e24cc116820b07c602e4a1f85ce817308b41b984130171082e2cb907f22ea1c943308a9c82f30ca41a6834f010e081c12b93fb024604a449981f302f1073e008820b1bc22d746298de51a02425c8a741518a5a37320a4c14902a2051c78a41499e66052482b418d87da1c1427f90e9240a123c38a41618d1a0fb40b04087810e045673a8046818b03d43054087824e0c9418f8327008e0d3c04380c48173074c550854721e5021e1a683c50c2a02e422e84650df6112c748808702b503161a780c5069a0c9402380b98d8e02e2062c047078a0312075cb692945031621d8046817312a4546408f8776056a02ad1d5229d011e1a780a700aa4144129804706d2049c0d18329061a2c9a023c34d069e045402a825504a609340238011011e00441904047a0a2011c059c367006d011e05980470d1a161c733827525f9011e19486d10172011c39280731cce03ac9c6856e8173161c733853709b102ce0228775063e097403980bf01721b1c0c6856a80ab281c02a40b1891e1532043c587046e150a02ac0550162073c22b808704260d9c06280b30fbe0ca2059c0b1039e115c04380c50106084c1b3901900aa0d3418f812909a20dcc059823109da51a2062c3670426115415340b383d2095c162829304f5021e0588055048a031426a81cf01620b7c02a824528d20d3c22b844f069a023c193822d016608dc124823b0b660dcc04387f2848b0d3c1a68e67063e0dcc10382310319073e0588055103e134c062c68b0d2a1324379871509061722058c34d069e0b7c02a808f022a03141098367048a0e34109836720320d3418f812909a23c141d380990c46073c1aa86c9031a24cc0ad80b10ea20a4412b4245818a207c31d8164818b015408a82df069e0d34047824504960dcc11880c484970d3c1a68327063e04a409184d11e0a0e9c1b9820704620634499815b016228941f94245869a0d3c16f8055082a023e6ab8aad19a6356c6148d550c520dc202ac055050a115c122821306ce185c04782a704de05e41c6424580aa0a141258e9500aa0a14122824b8b0e1b1c1a68327063e04a409184d1147a092c1a2869a873b08dc12b428580aa1b1c08a82df069e262c14280c486431d3c3008a50850b0c7c51e84d104963c1202ac6c7069e0d3440f822b00aa0c7c14242df85be3a541a7811505be399c270801100aa0e74122ce6728d2161c26a83210d16113c122823b0b9240ec19486d306ce216c38d439d80221b1c062ce6709aa0c84782868b0d3209141ce8499065101562c384d90d16132497e8237048a08ec06286d306ce1bec242885b12ae0fcc304871b00aa11440b242df869a00442c386c7069e1384193831f064a04a40918a3d05be134434d824b1e0a115c1a28617011e0a9c1378178868b0d14059c0b304ad0d162c3823710b6170c478860e816702cc2e6424b8d8e38142e0824a85bf0c7c0088a3d0d8e0d3c2708285882a1c64269847f0d160e72105ca871bc1021e13c85ef010e28620bcca0d05bd04561a780a70416094c1268179022a26bc1a28525008e0a120bcc20b049a05e4192832189aa399c345938482f30d341a7820b04a609341c6901906e641443758045063e097403980b9017e24cc52d817900ca02f41b98a8f284e004474187f304ee4ff42f7420b940e0d341a781d3097e0d341b9834f152a08c437594270642081c10544bf864a399c26a8065099604ec783432186e6074c3758a8f040e12fc194832100ca08b42b14321898e0dcc190831f024604a4547820704622432366cebb28ee19ba2cec59d1961194e0238072839f073c2b84219825208622d7c58f0b5d182e9fc82fc846712641fc408b8f4e022c11981f2840f004406080c3040d18062f285e30fad17ee656825f16b907560ea91428b1347342314321864228f42c445af80ce17ec041860a8b13004419083670d9a05e409481230b1624cc2c4921d0182081e329820686ef03241bb420781060dcc518889f127e29144f38a3a840716c42d79138800b080c00282068b1b163413ac27514cd17ee32680670c0217ec0608a7a8e271aac36c8713104d074696281d1236a10248d84597a246165c8c84acf8c222a6455ec63f0045213e6f08de5105e375a139c6150eae09cc30347b38f66213a10cc865043115ae2a6856a8ab7156c6d085291b7d2a862a38d710536) (ReplayFast.packedGroup 6 0x14a453641af8dca092c0d787a30c7e161c12193fc850b184417b8cb084eb04fc197426b8b0e2422125c61110dd09061208bd2848b175c2f0949712ea4a245b1424195963ec462141bf8c2206fa11dcb712512318a117c02d108508ae1b587b6843713249af4219926224da109c6c7245e1bba107c6b108e9082e3638944840f000c1a941f386d628020e7c00310150186024806083831ba44d341b79382128a045c47b011506be25a86f4835b12d4374801d0022184452782e70045063634a880109b105f600b8125131104e6322813882f3399c3d084c7003612cc095411f839a047c4c240ed81da0aa20bbd0a30021059e3088abc80d31b1c034416184de0aca08ac3ab0229056e4568464825f04bc34d41519cea3c8c43240e1919a03844068570825f07cc43241298c3232c2091c5870ba504560f2859082071cc400841018cba0a1a07fc8151131039621a867281c3233423040b5a816356a001c343000502ce9da870e811f17ec6ee40878bb2370a033c15115cd011e12c8b68808300c416d810309f5001635d823d0cad000e10d8047069a0014120806700060014023834d06e60104043834f15d6319466181bb038e057c6da4041808e0d341b980050082021e30d86e50b8e08c425782550cf101061a780670cfe000c1a78067000a011c372854f069a0dcc020808701662b944318867149a023c56d40b383760dfc0e392b50f36057c29887830e1a17ac6b24087951206ec48e4041869e0ef40208a4d058e0c8c1928307010e06cc2df853124b63d44412882d027e1e2c3cf89bb205d021e0e384892569010618386ab0a9e06ec1bf81c7256a4e4c23487990f3640240af847b0f161e0c8d6870d0a821f5437b804080cf001402386e500221b1c4ae8005008e0d3400886110d8e171c0018acf00ce021c62a85d718b5021e04380b3016a175c57140b58376071c2eb815f1b5102ce56e81bb1d6a16744e34087996e175c6574067800a011c1a68011159e4c8430886c70b8e000c1a780670166021c0dd85d714e5021e00886112726179404340b3802218446268a7103764e4c2ef808680cf0014023800300221b1c05a826a8007011c002834d0482011c00280030d8e18442e3806680070d341a780031a022c7c60c8c71060e011c0028d0f0aee097c4ef82d880cf000c1a6834f0555000e0238005069a000c681824100222b3c2eb8d0a800700443638005008e1b94a138005008e0d340088acf000630442eb8c1280070d341a78005008e004436386110b8e2b3c03380b3243e26d400185d7152d000e1a68005008e00443638611159e019c1a785c70166487c1b9817702f605f41638325204e039400140b38d3e0044308878d0f26204c41686c10db21454043c625004608aa033cc6d0bae31ba023c34f008e00440028067010e374408a825910724f6a043c067069e011c0088005010e37246518c4913e236f44fa86ab060e023c5a9883904b246b45b488290f1a1e3c3c9878b0c6a18cc3c187ed105a1e64803832f1496496c1bf812f0a32223a047c3070d56265412f878d0f1e1e4c5b488290f061fb441682d1059e18cc803832f1496496c09785190e4d021e033834f008e0014043808f04260d9c176861d10720aa412c809f0022070c1bf87990f1646b42968a76811f0d3c0238067010e281c008852d15ca29dc52681c30f122652043c34f008e00442948c9880cf0d341a780470022281c9604047800a019c41c825904fa0d3c1a68659011e011c6e88ca3189227c467b89f50d5646b41838b690f1a1e4c3c58783105a1e64a19832f24b6453c1bf82b7025e11ec0874047811e0014033883904b20d340438047194a312c35280ff07cd011e1a6800500ce20e412c808f010e09bc1768367110a09f432c869f0166038428680ff008e30ba07fd1ad060e1e343c587830f3206b419740e1869e0d342868515190a11b411540b390424764930847b102220643c5879f06fe0df406e82b105ae1d9c05983e706b623ec46e40b39802249c4948978810f33c467c8c6b181e1a7c0708307235a33643c6879310261e0c41685d7065e0cb493a86d9010e04b4113853113dd023e1a7808f000a019c41c825905da084c059834d020203fa08accc318ca070c3c491ac8203027c46081c306fe1e643c591ad0a5230fa07fcc191a2e31c48d68793105a47ec676408f80ce001441c82ed042602cc1a7834d04b20bb404f808f0a1e08ac25586730c061132047c08f08ce516c75a852d14f1023e07f808f18e6306c45e835681ff2084930853510221e2c63491ad1819031e31f80b98b0e4cea045c0ff035d019e5038066810f33cc2238d0a80cf00140438089069e4b3c1a6834f045617942be8067145a3ad424a4087800a18443d1863f0df62a6422484ab26da0b9406540678a2a2772023c4c726be056c733400584360d3c0438047002213d40028df11bd631846fa8cbf0af2489c3538ebd104a11ac28e8db0800b0d3c04387b3010e0d340238011069e13d41b9864d0172084c892827d062a022c00285d5002213d462c80670d564e4c12c81bb072a2b82002c01109ea213c6ee8dd723da32b46298005104a15e491393930e821e2c23581bb036e487c21f851d0202059a045c34f069a022a05cc011018d019e62c8de90d5620a2023c087008e0d341a780b900ce)) (q (ReplayFast.packedGroup 6 0x1e7c0b9921506d62a7a069c0051a3e33141a885d71a490016069800503ff0d44662400581a6113469380050c4a07fc134c003174507fe8a780fd905a1e7c4138783104a49b443940d381a603f46918d1d0bc2349207ec0050c7e03f40ff82ed000a191c0ff84a71a3614b454f836b013e17dc39c83ce83ff034c6938d1d000a18945908003174607f409182471839048e01d834b1a49034e13480d9164216f469180d31a4a0d446628c1d0afe233c1698003174607d431640d3983a0014312946700061ed45d181f5249e1dcc8ea86d91a4d001606981231a461e8c70280050eaa113c95d400583fe349468e82450246348c00280d2824707fc69281230bc234721d2c1f50f69048e069944d0b0e048c88e8e0a8247034c30b80d903fe3494069871f0d7608f409141ff81a6111c68e86b30b0e000c5d18351225e172c6628e05047a0eb43d18c1d0c2e348c9518b2081a7034c07ec0111a49034e69080031746169c693844b1a3a15dc7038d230c52117c0ff834b183a0c04355934701a620a44128e3524da1fbc4038749248e4e841d280fd0de1117e69380031746091c226c34b1839112e69386b31a42000c5d1857f01b24c142e58b21183a089c180923101a61e04691926d249e07d40fe93351a39034e35580d30659111e49d9132887f1a2c91981d30d8a1b444cc443796ea07f457d4197832e0db20b9c79f0efa1e4c0b942239a662ec45568c7f02be380a108c223042200c221ac5390cd9104e55d8aeb0cda2a6a1f6cd370386332a1f4ca4f27a106f63e381bd102e33d21f3c73709b10f8e01d8244877b1054587871887771844338438b8716100c20e8f3686a706cc1bf410786e6098204cc1fd0e5d021e254819c80af021c02b8ad0810f02640018bdb098e134c1db8e67022e4bd46de821b08da0eec624830100062f6c0838b53243625540438a991b91041e4fb83bc80af131c02b80990006399c0b8812a8133000c5ed84c709a60edc733811725ea36f402b846d0056041c1a981f503fa02645a9435393ee4a4c6e4896d010d026601a8e6702422b44263805708da026403983530eb62794651435388da00d431183bb25ea36f436a800312aa1b9c1a943bb80062f6c26384d3076e399c08b92f51b7a015c10d846d13ee1af445983bb005642cc117804109fa28f411e848b1b924a4c0fa81fd16a600d4175809923710eee0018bdb098e134c1db8e67022e4bd46de8057043611b44fb812b07762d4c1dec3bd12a90eee0fe83ba877b0bb402c896a877727dc1b792931b910a0e783828307761db40a68f0c87770a0c2778efc829305242b1438d8e0625ea1c5d0f908223cd21c4c3730461053e82084f1029e050c78a41a581e206921b8d3bf22850cee1fc83f7017e0cea1b4d059222d0d6634a8ea110c90d5635d9222864b12a42b48291064a15321a7c6c70c261a821a2c5810ed509a62bf82688687352c29a8d2a865320b495f4327a7521b6a026c125009a1362192c615017e112425085a286470d94547432180ae0b1218fc44b05390c3610d88df07a6049426d42e7965e07f45d942e583fa2d3a170ce050ea2118a05ac0b51bdd021e0438d3e85bf189436e42db809e0892135c6c704d50b3e041807f0549018e3638062859729fc1df844b052a118a162c6ad11e50ade00182b3878a49a473a849d11f10aae4128293a4da1e2c075425184de0e520f1c22503c63902122c0c704771afc103422b889600c2063c003018d025e2568096818f0044363808906ca18548fb80110bca00740448593018e1c7c04f861505d2412c1e7826d078a0a74115844b0fc5031e06380110d8e1b9c3178088818f17942f085930e3e031c2368650818f17942c9871f0bc202249d782450d82203c3e181b7018e2f645bf8bbf247a2f32063d3af0d82203c3e1823b018e4a24280424b8c2a1124241845c84870fcc379848b253106c60d88072838b067c08984d8801f003c89b80da836303bc04b41678d0e1b5207fc2cb1d3103ae0b7863d2879031e5828b470ee22ce2044c003011102368d68f5d2865022606380ff011217840468a4711a2178452040c7818e17942c9871f0112004425581b10c7e4ee40b3867304b20b34075949e836302242f285930e3e023406385d70362092c0e282431b520e2c6e242438bae14ac2a88d90838b324c2948c9e8363175c2958ce8818f17942c9871f0bae178412181b0811b03fc12183010d4a17942c9871f0bc20224008808d15d22b1423688b7157102362eb85e10bda12ac12581c50c7e4ee4063867304b20b345488b691516023484d41c595c62b0c5428a97038a2b32121c5e50b261c7c2eb85e1011209441218c1711a2301a121c5e50b261c7c125824284a3004453c8a7514e6059c0638a6f14d629b428282e081ff02242f085e50bae164c38f81b101fe103400885e50b261c7c2eb84ab06660944149863f277202e4339825911620b345b4909b171d0a4e2958bc884a34d3c5cb41b180222dfc5bd816714ad03fe0088a6114ba031c0b38a6514aa1fa452c40898bc2179400880890b2606c49db80fe83631b9c17887ff0e3d02260d885e10b26179400880ff0dce1c7c12880888363004430a85e50b261ba438f84a9078a136c0d884f709610a4625483c50ad2134c26d8571092639fc22f424b878a23ba121c9670a5a) (q (ReplayFast.packedGroup 6 0x250c02c428d851a09a45ed83a505fe0cb636f86770c22489217fc325172e2f741d2828d0b0e09a45ed945116f21aac35985cb044e0f5484d837d0f361e0c19682ff147a22c21d2c325051a18fc1ea8625172e2f741348bdb06964a3c5bc432584d20d445ed43218d6621542d0429784d20d2c5ed428d84d22f6c146834b16f10a365ee8163051a2f641348bdb06a20f543e88b96851b0a345ea82691c0e2f6a146c05902c609a45ed8af106962de414b8bdc84d309a45ea849311a5087630c821c84d3452c1f18bd2841f0cf40b1418580762f6a0c1c4c7064106060c081fd05a60a340c181850639060e936879903063cc20c0c1fd0ec21d8c17d879d03020c72050c3c508da12a419289b125ce39fc050405984d2000c5c28059041e327400884ed1945083e02c820f00220e9202cc20f00b2251c64e405984d2000c5c284d909de328c02c84d089df09a412244d984d2031c1a88ca2874b0864651426980760d2c651420f841e328c27884ef18f209a460083a50bbe327a1d2c003074a2e12134c20f0076328a107c4ef2296136427786df0c322d0c941834b04d2083a278c4ef18f2142c42c44ef993a13bc65185e518f113be64e8003170a0d2c276c4d106a20162107c20f193a13462688c9e841f1b7c5a1820e89b3327c65088cb0baa17746518c9d043231e2268cc0100062e141a88c6b194a4b8c54185d51942498c9468687190a04c426c92da80b331ac3598c01125613442638e0719424a8c9718b0b150600d440f84d5077e04845a1830d0c46027c02c86c903de0a9a268d3bb1802134464244d983fa169458544d1994a0e4c647420f990a086463c850b0c320d2c9418c0104d2327c1ef8003170a083c3b98fb10e522a0a107cc8518021dfc3e1820e84d309a487d44cd991a04c460443af83ea07f41d78d9e897f2f3c5638fb1187d12ce4f98d7087970f2c08142818e760a04a2f44b18076031a084c04f021112862958aac893b000c5d84499a7ee167a24ac6a725fd104e48a8412881b086c29e42bf857e1032249c3d102050afe01d8729048a2f8a112c25f057d068e1b5809f03460e5200ac0270106005404282250c2e1832246c2cd0913189497f42978af218c414b4485891a120c218428f8c060a3a23ec00302550a6e14d82450ab50426095810909a5119604f8623010d11163168889048d0ff6357862b25fd0e961d291e085b3097c314835705b21e4c33d882d13450a1e1438fbf0ec1068e0d182591ac10f5e1049104857f15dc414867d05b1003e1e082bf001d0f064b58711079d0c7e0fa817684a31a3ca464211a9360f5c090831f0b023a84054821104a200c218fc3c1063d0f5ea4d80a912310d6683983591bcd04a60948cb4864f0c9c08b816f0ee649b471787990e2e0bba193c09f06d627140d181b3088904a66f7846507fa342418a8485059a04a497893bd24da09643cc847d1b860c9c1e78b6505a6129c6f54129890a0b3418a83fd1a12124c177878b0f3211f46e18489092a2d949d382d31bae37ac09483d6892b1664242449383ea121412c827f16ca0e54244c315064d121618a83fd1a120df41f2879924da1e2c0b782ef022e09640fa8327072a4e9c7638dd688fb0ff492c8d08864f0ff46848bed15c205cc41688a5022e399c6c083270a76369a23ac09f08ea1e64936878b02de4534a1e447586fe0df40d982cd098a25ac0ab87fa88cf1b9c39643fd996a0ff42338ae087fb37bc1fe84750c42288c10e8485069e11f210ec21d07ad12161fe84750c4215743268ec10d4211f223ac3fd08ea369c29493b71b8511d66eb84751bd215dc1a38c59060e37bc27a86ab0db220943f78807274214746d3447587fa0bc452f84a71b850ff66d3847508fa0ff45b2447d94be370a23ac52b15c1119e2958da688cb000c5f643fd87fa0d345f643fd8dd20d945478de9196a097c6d38def28261e3c3c987ed105a287c6f584f51cba1464513438d871a256a19dc00302c504ee1fe833b274a0fdca3b802d027628da230c461175617545d444618bc617745ef43d5972e2f641698af0841b2e6c0e18bd480330064a3940d3824a219204dc0d31aae00ec38f80110c264a0c851873100a627645558987041a237a01cc3d50072026a131c25f03db07b40b740d381a6118469e835119a2098c63e44618dc2356463e834b184e0c1c5ac800506a233440efc131200e3d443c185310f36077a22fc6ab065a4f0c92d434587420012131c2631ab109a62bf86b3142d098e0e18221a1a2048c0ffc1171cce0012091d1f9257d034e0018bae800b09a41108cc501a6347400286190dce07fc17b945904c639ec95e81f50246307492787731c5e2c8463a8995068a34820ffc221198a0014373845e800b001468f8d2303fe176c69241ff844207fa22fc0d308fa3472226c25f1c9e05ba110c2211a4d112e70592a9089e1cc2110cc75000a08840698d1d0606112c8a386d903ea2094416878b0f3e05cc1ab837d153e0964166827f164218844c1444b81a634740028d1f0c4a18ac3188d231a421604a268259277a07d478e40d3800a347c693822118ea034c2eb8d250baa348c36f844b03fa4f948a383e51a4218941ddc2cd0775112e0028d1f0baa348c59080051a3e349c63a80d30bae34941a5861d01a230743128247229e07d4412882d0f16) (ReplayFast.packedGroup 6 0x2741a5801b002a1af4263881f022a1b2c364824f014e19e4338844f279d005e0348215003600b407080251cce005c40f40e1805a00d48ee8623003627ac70b82cf0cd63c8c73385671db211f2016c02d002a131c40f868f0d7a173c19a8339074500b626383ef07e2134c00e800327de0054917802d0a92131c03492ab0d7a13541048040805b131c03492ab0d921b2c73380e1005a0af416183ce80d311b473386230f4203b401a8069103e00d446c801b0d7a131c27e901d074e14c424583f5002e1b2410993ef0e020a8416180e10a91005e263901f13221cdc00b40ed806a236400d80150d7a131c09a881f00a203b41d5803103de0e54001802c81db03b41d492f281db38e413040df83de10e204ec6270f42006c263825108f2407c2c180350c42085c46c822f04c900b600b812a8037027400d8311061e0c2400a802d1cde04ac06f89a0813b0274187831101da01fc4b740ed813a006c18883091cce40e4095409d861e0054016401b802a0c3c00d802d806a131c311809d03b6013c13d401b8d2600d48ee8311061e0c2400d8e670ace1ff4095401b8d9e00d401688b3059e0e6400d402d861217149be86cf0d2600b41c8830f0052060c3738311002a1af401a84c7032a0a94a0180c922861ff2016c6cf002a00d40e9937d032a075c07880bd0a01006e98882f8802b000c0168697061e0c4400a87a1003503960e193ec8037185c072860d010600c400d83bf05390396042822a802b131c0ed801481bf0c445934015805a0c3c18880350c2e005446c80de80d341440768072802b00b434b800300d202a400a4069805a0c3c18882cb006100b60168e66807b00c4988812a805b1af400186c7203e0394016861705da0db42639480805b00d4263803d00d2049401640e5898e048400b84d2805b185c01e86c700361d0c279812a802f0f140bc824f068e1af40168025002e00ac0208179045e03dc267831101ca1dd40e98a490aca11e40e78147806a477207bc13506221af4a0b40e582f204d435e9327045e005c0018025005a133c135802b0082122c0fa831101ca115c8288a35069611e40e785c108a60a54339803b1242088c0dc81cb115210940a3844081cb1af40168025002e00ac0208135264e122c1178179062203dc07291eb0a910396267802d004a00aca2a8a35006a188c15285c10586039207bc6bd005a009400b802b008204d4993848b07a2515451a834b006a477431182a504a621f407b85610dd505e609a8311002e1af40018179047a0cfc1a38505073e01ca282c311000605e409a86bd068e08f419f92ad04ad14063f882a48973136c269906b01a5011626d80450971138e6fd889309c62c7224bc48b2425105678293a508291216242849689ff04c41ef850b0276423c116904489ef000c5dd44f58b96390a278c5d50bb2026a277c16f00b113b600180d889c3178409444d9898e11da029c053039d0426978805880970f44025810908e513461b58062898b32c425a938f04aa02cc8a8431f85f60c7c927448d8c4a453a22fc35107fb0d2c1b943ed87ca07f40af43218afe0c821ebc59302bd0f560e18122865b18fc19642cb8c460b2a11fc58b047d0afe15f8bf6800f192400341b983722b9a0a8c15109a90e9630d89d282b750740ad41618c2e05821b6c5870b5d0d2630d89bc868b0e843418b6c864b1d7ca26825923950bfe18f862c8443334c1698b2c836314b453e415f8886010e63d83a50442352c1a28ccb062a057c1a4834b18460dcc355836d05fe1b7c30d8043095e06c217fc34b18460c9469b41b19c9a123433c40438c361b7c73e823104c2095402182ff03610db60af86df154a0db4296861b02ce0f521a4c34519960d244688aa486930d141938cca868b0d44110cd49007613820afc22102be35221a1c4c71cce1e843de922d09f5057e0af803b184508860af8c2304420d24665415f8442332c6a5832b0e3e3524371815f0a6234ac1a1853b1a6e17ac00242ab8e1a00120afcc7b05562a946a5925b104a1e2c90f815f1a550aae1108ccb069a2ea46a58365068a34dc0e68c7b0556496a1a2c32b0442332c1a68ba91a96496c412926d2382045c1108ccb069a2ea41808d4b1cce0d12192c00317520c046a58345053f399c08b935884430a7c63d8c2309c20c941eb8d370442258c00242219a6e0dec6a5925717520fb411043d798f6138461183071a961b845ac81df00090c9655283251a861acc29683d5a46634da1d2c00317510a7e01d829e864b352c04d882f105a000c0b98ba8853f0d2c6a4428d8f160a7a0c2c34709c10366087832502c603645ed8185018e2f4c2c0948d05190c9619285ed00210c965ed810f86a2036614b8bd9021e2f5414688c70c4603645e985e3174e295c04f9269061a527434c826f07ad0a5e0878bd5052e381c0c24297821e2f5414b863f051a03645e9824501a22f6a14bc29700222f6a14bc10f1c0e2f52087c29717ba2e5c02c810f16f2250c8a788270f0620943c5921f02ae1abc146900727262edc0d9857b006a1312087c05912862e5c5bc8bdd0d5e0a3446188c50c5618dc31c85b108be09f4a1984690f0606ac3cd810f06f90a365ee826917b20c945cb83d5051a2f5414b83fd16f10bfe227867884d309a45ed86df168609a45ed834b16f22edc5ee8bc50726))))) (q (q (q (ReplayFast.packedGroup 6 0x51c42341118f22033a07bc0870a5a14a442440f580062392076c0031069033e043807900f60d6c41d40c393aa021c2958866810f021c49e80b7010e257c00188e10186227403c807b2222395483c878b022e07d43cc83c68187021c05b895f00f201f403b807b0006238449e911120f21e3c0fa81fd0ec61fb450782891472428c78e8573145d021e05b80870696030c07b807900fa01dc03d810706e603b407a8875218e45747fd81930bee24e416991730572033a07ac0f7018603b41b9810700f201f403b807b01ea228c489921f218e3fec3c781930ec61fb41448a3f0dbe241c1338a151a2a28ca07ac0c306e601e403e8077218e3fec0c7818b207e43c407a88fd0a5223da07ac07900f60d6c3c687830d560c1c13a40ed929a14a44a540e783864ad2061cf2d01ce030c1a5807b06e64582073c0f701da039c0c1888681cf03b407380590a6a248a073c0e70f96030c07b807900ee01ec1ad878f0ec61fb407a8179277227a468a828b265a278207ac0ed00f201ec1ad878b0f3214d42a9837f129503b603c807b13f625944a0835b0f161e6496440e781da030c073807700f603d41fe8fe881eb063c73340e78b4e030c07680f700ee01ec40d80e701ea04444d981150e96137c7f7411580f6062c08a8af30aa6439a08ac07b21c2155c8af411180f201ec29c86a71ca6247a07ac13b0229039e06180ed0b4e206c07a807700f61d2c2dc8fe31c263fa2061c0ed01ce030a07ac193031e062c22981c481cf03b472580f7051e17f4088924502f2039c0c5930e81cf039c07a411181ce114407ac0771c963ffa073c0f701da039c302828f10b6050408986051c964bac94281110d361ad440d813481cf17f407b828f01da1144922817901ce062c0c780f50aaa40ac0a19285106d03d672590f481cf17f4302828f248a039c2ab81c303962562076c0f702c20a3c07b816101da09dc13c80c9005e38c2076c16101ee01e403b85fd0c0a03d47e890d702ea114486a924501ce430c32f80ec81eb058407b885b00f201dc0c48137057203d417e832d0f9611447e185b11fa504de2f68451001602bc056807900ee3f0c7e98fc701f703ec2d88136831301e403b81891f9a05d40c890a5032a4b7a0c8c0790aae434a0bac0f702f21b7c0ba418982c217f407b8191031205e40bac44b02e906260c4866f01d9064636f817901da06262ac818901be259429a894a8313228c0c1c5351105037e03b807b01bd05e603c807700f6253402c888713da0d6c706828882eb01e403b807b129a016444389e106b61e3c3b1828921ca27b4422826882c301ec03c845f216d04ee03c807700f625344fd8059110e394c1ad86a70f1e1f2c3b1832d051227b208ac07900fa01ec02c89e906b63f642fa40f780fa03dc03b809f00f63fb47258ffa81ef0454064837501ee04ec22480c2822b045403a82eb079d03de07b92ad079d03de04f80f6822b045404f81610d6a1adc3598373103604ec942813482c3392c09d81110226030c36388528277027c03c80771f9104d603b8fff1ff23ee42738997136614d44c94115813e188c976854881ef01dc03d8fe881e3000c45740ed8a52273a071c7930651021e37080870f5e5084070c07d00ee01ec0da809f1c3e030c71340878dc201f403b807b010e06d49758e1f1d36228422884870add021e05b800301c21b8404386150521021e37080e11dc2066404340e18dc201dc03d80e1115e149c436916b1156038c46d82890ec203b43c188bb0e1a0d2c45340e380ea079a070c0e322d6038448d80f10c3624e2078c6e10bba38643e540e381c603b63708e67103e065c0cd81910ae2113c3d640e381c2038c48f850b1235038e070938f1236247c03c80770f9608cc1ef90050326433a070ce55022e051206fc28926e23cc205bc351016d030e8bc8b2681831be40da40b7816e219c29589d4816f030405b80c3276e28ba061c00311c2030c5078d150fee1e4c888893c81870844060c89d018228bc05b807d00f6000c47080c3141e47ac51c80df0ee60d1c4879247022e399c4d686b12066290a06fc0b70186283c8f58a3900fa01ec3f58e5d1485030e03b807b0ec9030644e80b700ee01ec1a78a0f00060d1c4709329121d02de05b83510a52275205bc35113e9029e03e80770dfa3f9a04ec52d1075025630f861510a1020617b86e70f5501ce09e813b211d01a630d92ee809b14b441a403589de0362016c083010a03040618876804b0054103401b806a006c0ba806908da009c093802d098e134c026812125ea029c00a8035098e1ae451e8025062501a60138015040e086c7a084c7005a0484034874312fd01a615780151a0a131c269846d00d247d427c80da80d3013400d809508da485c90480da809b00b4013801508ce081a01ec77500e6038c0d0402d88da005426390310d0e1b1c23b841f04c249f4682942b09f6084c05b8e3e804f009c3648b42804f207c7338015098e1ad423b83a702420d4492b8035003601340a386e104b600f43a1892e8037005426380810546399c0928121031e062400d86b5103e13f43c383a7028e00c43a186cf01bd006e00a820705d20f3c00a82071cce063c1748189010200d4411839b0d9e006c09084c7081900960f2858f02c1006e97d82a8802f009c012803c802b11b41a3801700d2) (ReplayFast.packedGroup 6 0xaea070c0f719ba037c412882d24da1e7c4b4880481bf13dc0708d75166e07f407b8cdd01be360c0708d7501d2000c5dd8b3703fa0d2c61980f11afa15dc07b8cdd24a649b43cc877323aa4d8c342837f0aa603b2078c6df01ee337430884451b0503a607080f11ae9038607a8b3701d2000c0708bba81d3000c5dd80f719ba47ac1a58d6b01d230ca07bc35101e235d407ac493025103c61f1812881db267c6c1925b06fe453c23d837d01ba06ac158800a81d30c0407183170632494c0fa81171d8e35d2071c1c30eed0386070835119b9038606f81f503fa11cc6ba40df9afe0b4c1f28c88819f26ec92740cd850e0162029c1e500a60b6c26b400b80161c9a061c00b16890306005846e816f002c37640af80161cfa056c0e305dd029e58c81c3167d028e3a69324813b14b46c74039807234d404e846d1acd02760538d97013a36d41a88cef014602b2053c09d1b6a00e469a82191b42000c5e880a318824e3c6d49233028a1a2c08b84d3248e0edc3bc87e70baa02646d987b91695028e04e834b1b69027601c8d3507c60f2c6d04039807233bc0518db50bce00442ef8db3037e36a201cc0a31b6a000c5e8809d014e13ac01c81f523c200ec6204039807217946d040a7814636d404e87bb0d8220643cf80a70bd22b22053c0a31b6a000c04e87bb0d8220449368bd1014e368401c81f525e2326a053c0a30bca36d201cc03901d2233a051c35119de028c6b380a71b2e0d2c056cc4112c6326a053c0a3271e0d2c6b38da907be0274620813100e5028e97a8da10d6a498c2f18db2813b1454288850b1b6a365c5ac8d66812b1a0c3e440878d56395a03dcae715ca18a45754079813e503a03bc101089901d630e90dd01b603343374063822e068a026d48b2839002e026803b00ea250407a807b00c6244c8d6878d05f601345b480870d4a1e04a1980a3001602b403b85d70bc2494c1dc407780f6013448991ad0f1a0c7c50a407580ea025403c807b00c6013434f8e530c4a021c412927510221e6403b926106fa0dfc166865d0aae242c47e86111339025603c807b00c6013434f8e53010e1e0403b85ed001602bc056943301f62da203ac077009a01d43098611125a178449c4075810e2094474914f0c4a013404a8059048a14b4496807510750256043882511d2453c312804d012a01d449685e10bca24e4011891a80eb01dc2c08e0b289a12641da81f100e90256043804d00c623a4412914f0f32022449691eb06fa197449c407580ea237a043c0870f1601e403d800306b622aa043c3150f1601dc04a81f5016e428c04340958f164444026926d249e00ec474407d8c2a1124125860680ef0044026406380ee018c02680c3018e2854031807d00ee000c04a88250186013406389bf002218440df87cb0bbe010c73882850c4a438c4f0407d80fa013403180770962282203bc07d013a000c46d804d007605dc48581f5042e01dc44b409d80c601341d99459013a004401d8103037e113c8f984570f960784053409d82ee013203ec04d00c601f401d80c70bb6179c3e5809d0e3e01348e984a3133501de03b807b019d0276031804d0076031c2f3815f009a176c97c87ca80fb018c408807d013a000c3c58087016f0f8c02640958fde1e2c02680871a2a030406386110dce1b1c8f18a8f0f161d7c03b807b06c6025487280f6813b20441a3878b013a24e48f580590a52248a04ec003222201e490f88a680fb018c0618811009a031c3c5807d11fe24b403c807b06bd01f603e88110f16037c05b85850139037e001807900f6229c1af88aa813b20443c5911100b2084404e407d809a031c40887ef00fa01ec06f8e5d142a1fbc03d931b0f96187c1a6923724da1d7c07680e110e103b603b807b0515037e02680c7102249b43af807700f6037c4828a031122000c0b192470fa60a2a06fc07902d6013406380df111a23544388581119e204493681f5110603b43748529110d03b61b080e1a49e21b206fc0e10006037a070c8110ebe01ec03b828b03ea1e2c888804d018e428c49640df809a031c408875f00ee01ec46489712145030e01d804c8183058c8888934816f1b1c07080c0812b21d4888834110d9021e89388c880c7013401d80f1062a23b4026806312a20c7c3c6813680c70914026c04d016e000c0318879115e01ec03b8095023644b42218950809b018c0268087000621b2043c04d012a018c061807900ee06ec08d81870e7a0bec7d8834b10e1013606f8003010e03b402680d881db02540dd80df018601e403b811b030e1cf417d8fb10a5a0d2c47e40df81da0254061807900ee01ec0dd811b01be44b40c3873d05f63ec4088834b23d623fa088c34b121503b60018527012a030c0dd80df11b647ac5ac88c9098a22d470385d90f95033e65e924e812b021c0768087016e20fc0318831018601dc03d80950dbe217c144875d1c5e033a04ac087016e0c5403180c1012a207207bc8bf0a5620d2031c08700c6276c295886a80c703dc08880630a5626e2031c115022202dc09a894b00c60d9c45f88d11245018e06186e100c504de4579111122d045608881150fee1e4c295807900f60d6c49141358a56044208ac0c3022a01f403d85f9271e1f2a08ac52b1395044604380f7109a04543e68110822b030c37080871092030403c807d1436)) (q (ReplayFast.packedGroup 6 0xc25f877323aa452c094882f0071022604481010bce03ea044c1010112042404e85e700090276560809b013904265608011276e0272080c351020204246d880891b39042608081090112042c45c8d8e821704240808089002206b40df80050bbe3662084c80306a24b3a080c351092636c48f592ce81f70f2c00240eb8886357a071c3070f1a1e4c4098783105a498492d810d0a6217cc6af40a18e662afa04dc0a11ce902162f380050bb61a7c2f6808519f6161c04d82270ff24cc41778cdb0f1a1e4c4098783105a0434360409ba64a1c4c3c08625051902162ed80850ff24c9438987830cba49aa042c2ef16d21e4c32e882d13c5010e24a837d0b62010a028c0dd035602ba021c79b0f064c9201ec5d509c100c66618cbf0c5232ea002c003010a0d4400240278d522022002c005004e0212002c03d199a010c0188085000a1b8401e80510d161a7435b84d5184a045c923877324da47543cc86db0133235c1bf4051800a48cc0424043810a00149c7803d1aa100c6042803d1756009e9c78005821202141a8800512fa3322002c003000a2ecc6158d41004e038c9274027800a35045d9852d155e009c02182e7064e3202013d14b01310016042944f01f60014551800325c6043a002c0fb12ee513c04280990d660404001810f000a009c733881f1c0e2c9409084d900a20e9c04d803125464af40214005a89e021407d8003021e0c0404c8101000a040c93680eb249e48dc02141038f02401a075d44f010a03ec001810f020606cc936878b24a62c941b580eb00b1040e07d944f013202141bf87990f3649b43c18003021e0c04923924f27ce48c408b81f5044e040c73383210085040e9298b25003604c400240fba89e02140e192b50a72001407d802701f6513c0e1809906fe1e5c8ea810301364d1c085852d1551042e1bf879723aa453c31287990f16161c2388259235a06c207dd44f038602641bf879723aa4ad4081809b268e14d407d8d2e8207381c04240fba89e070c04c837f0f2e47548a78625256a14e400281010b0e523c42d9084813300f46a88c251a72040c02180fb199a042c2968aa70036001495f8825105a49b43cf8099007a34e42968969154d042e01e8b2900062eac18080e583fa0392081c08506a200f46a892f5000a34e41ea8ccc8133000c5d5403d81f6026408080850206263c01c852b0a522abc6a0809f06d6006c0f9830d05c205f48b5800525d20d2c01e813d09c5040e0848003013230ac5d98cd5165e0c040818d41190228844b181fe820702640018bb302be021492987730efe2d641558c8081330264081800302122dd204cc1030132000c5c0409988860c1c08180990d4e021402184f1021600140018aed01a204c4312832f27863af2085c04309e24a340424103813202140818111022a110c36f804302162d0c002410b8aea0c04353870d072604c43c087091ea249b43c5846b105a14fc9278fb105de130c75e81f9056a18c408541158206044418086a70b4e026c4178825104e49b43c1816f065e045c08a81450109045619580851cce00141a883730ba2151c481411181322c1c081821f022202141a880d118ce18949c881dd066d040e04286690132040c04d8115010a1a9c1a5835101a2302c31293931d7a23440d9882514d20dac14941158e160212088c21109e2010a081c5d502bd0266081808500060d2c5ba809906062ff204cc0850696000c13e8443008610dc5ba85750d4e026418b41038206110c021857500061a9c04283511722494c18080998ef21dcc3e787e7097a3b7404c41038886010c00180850baa026c081914f2722209441381c324da1e0c929826916b20aac5c041038006021422180430baa026c36f86a7020218942d88671059a0df43cc879b24da1e0c9299433170104063118103008603ec080800317222e045768bb30222026c169837d0f3218543f7820e82071b4c04286cb2602026c30980fb0202000c5c88b8115da058c12f82d316d20d2c5ba41018202188c0818b2f01f633540848c2b02224a8c04d41118da61b2c2fb8084820703ec08181110212302a088c0fb0206186c04d8615199e18a42bb8623162e0c0435592530ef21dcc3f687cf0be2147466341038d96021436981030bee026a081c62302221854595810915f60c04081411183fa0b4c4c083e517fa04261a5808482074d1c0818825105a49b43cf842e82074d1c9e193e68203187c02140fb86a2021207bce050e8e161c16440858886010c04282450076021624e8c7f01f62ab404280f719a6026c1938b2d04420fb207dcc7f01ee234466940f79316129407b834f030903de1a38d55069a2ec463f81cd010a026c1b28c291ab61aac14989fe810b34cc93d8c7f00062ec40428b2d1a6603dc6698327094103de0428b2d05e2129a042c0850dce34cc294852b1a7e2874556408580062ec463f8d3319a60f5c0218d5b03fa380c1f292f1059a1dcc294851b23aa34fc36e86e50c4a01a2041c083010a1d5a07ac0dd018503c629680d881db4bc48f08c0281d30e3406f820313a1038608480d881bf03846ba80df134a0d62070c0e101d200ec09440e9869603866c18c3301ee33740018bbb01be03846b5824502521b846448327156e05cc416925b0a6215b40d990d102f6071a070cc3300062eec070925b23f6) (q (ReplayFast.packedGroup 6 0xb62023c003001e02645e68039010e2bbc16986ab0912003c04c8bcd010e2bbc2ea8bc905a62e0c30a8047291d021e04c800d00721aac007808900062f345c186230116021c312862b17921acca4783ad0b560964113808c810f453c043882d02ae1e7c1a989a08117027c311808a814f18a40b140998132282c01c40a38162446a04cc00d001e0dec0018297251a153c01c800f000622c4073400f8146026400781c303fa190c060800d06962ffa04cc00f0072026418093590742038a04cc03d01f5003e007803d01f6003c01c800d0602029c370809903be491c071c1171cce03aa053c4431b1d003e007800d0dc2028c0fe803901c6029c1a5800d1c0e498c61d868b0aea13542698117076e3f1418e40a78072028c00686e101c600f49c780a681c7026492940a78b261ea2007c0a3007207f418a800d011205c402c80e106061dcc8ea877f1c5e0d2c0078c368147029c044801b0145030618093ec814700341a580a301c626dc6ae8039186e0c0409890071ea21e043848783027a14fc936882d0f36491c8a7837d06fe045c06081b3029a136c14187252131038e01c80a306f60224053836b038600f41ea8c2d06024d649f6811703ea027c0d2896a81b7144400240a7814600e41bd800d167e029c06d8721256a0d2c57e40db81460dec0538e67022e434458440a38072028c01e8afd060200343708b4303be2cc2051c03d014502a618081de81470034370808909a20dac01c831506f6188ca10847502ce1a3c0838373014610f49178231244e09340b4408b8bc6527400240858bba0012021c729011100f61a5800d8072021401e800d011202a400880db0936339c61c808b1b32177c0028003178e03940218d8f059a38aa045c00d01b602a4008808b04fa0224042849b187232441838611277218fc1d6858704b2216c1ab80e327f903960448085001a00f405480110936036c67385511871022e06d800d00221b1c042808901ca38240458d8f0fd2006c6af408b8116039606d800d00220214044849b1681036e1f1800c815300ec00640a381120dac64a847502c5022e108808880c71e2c93692f102de07d40314085801a0044006803b010a022c6ce824500190216006808b000600f401d85e10bb6339c61c8bc70072366435283010b0e02145a082d32616028c97f879b0f2e089c31288130f06475484286c1021a357a042c00d0076022c2f08c3900062f1c01e8039060209f40428c90811700f4006808b015233aa045c00d0116036c01d8c3c81b70034054c5e7128e0012045c039001a000c0458bcd063e1e34413914f0c4a513412c91ad192d022e00686a50112084400185db01160bfc5778bc926164bfc3da87990c4a07d4192408b801a0224108800305a62bbc18f88270cba453a01ec08b0152003401c808906ca036c6c7803d07c236742ed85e71b3200143f481b71abd036e044800d06ca1ba405cca8f002102a6258800c811700f430985810932022405492bd0ed100f6008800c801f1aac92d8027243e1b64045832e801b275c044800d1b62003c10e8d9e801f326404480b919da036c05c8039007a30fc0068db100062f3c0fe824713be003a05ccc99007a30fc183800d1b62186c04483650dce0f848f28dad0aee01a45a489950f1a0d349b08bce80d30d941f082f1078250c201ec347193200346d8803919da00f437280b91692000c5e7830303fa4fb41f292f103660b343b985bf00d2475429882de8173326405c8088807b32646768089007a036e5a480b9864e040201ecd9502023264676830301c9003e5e78ced1b2a30fc18093630aa64fb2006c00d1b3e0f44044800d1b3e275c0c6800d1d3e367a006cc99013a00343c5926d001e2d240018bcf06061514044839504b20d5a007c00d24da000c5e78303075e0c5a006c039104a00f42f18003000a2f3c0068b49075e326405c8dad0c2a003c67682d307c902e6215833c801f022436385870d42365495f8d6513524cec2468c3e801b000c5e7808906d6027c311800d054a0e5416682e903ea33b41f28c98801b178c002803d104a19644eb8089001a003c0f485cd245e036c214829c801b00e432c8089000e09bc13680b90c4a00348a780db053a30fc21486bb047a024205cc039011202e46b292bf08ca3652080c003179d02762f1800481331dcc93691d50f32026492d4089813a000c04480050566026a07dc4431871022608080fb0112042c67681bb0212046c8688c9882170404084811b0a2a179408581bb05e5042e04e808919ce47ac2f38cea8213000c0808089172a02742a780fb179e076428a89cd0d81040608080fb158e02742f285e700222b0456281af2145040607d8ac70bbe2b0a07dc0fb0202110c560410181f604042ec8ac282034e3c04e40fb8202027407d938f06964b8c61d85dd0bb230f48f58c388203027407d811b01124e3c6748b590696335c27f8c0c81f7000c04e80fb23d6381c5e385d9179103ee0018bcd0006027437086c50d6617745e440a181ba02ba04ec089293e000c52b809d0a5a2a040508a6d053e258c55840a1813a14b4050834b158d028604e852d014200e204ec00301b2022402c8abf11a23392044c34706a2022496780fb013a026c00240fb86a2022404e8005056e4b3a04ec10101120d4404e85e31b3d0276080808906a2) (ReplayFast.packedGroup 6 0x8443441378042258209ac0211b1104be0108c8c823f00845e04115804231c2089c02119ed04460108d12821f0084568410d80422b9a085c021149904260108ae4820f00845d0410180422e3207fc0211a1d03ee0108df081db00846e440eb8042361a073c021183103960108b6e81c700845a940e180422c7a069c02116d5032e0108b72819300846e640c78042345a062c0211be902e60108cc2816700846c640b180423742053c0211975028e0108b128137008465f40998042302204bc021127d024e0108bfa811f0084630408d80422a22045c02115d502260108b3a8107008457b407f8042298a03ec0211976000c0b1807900fa07341a38c5f1be60d9414988250b6a496a03ec021001e372203cc0210fe501de2ec800480df00845b78b6b0c522dca030c02117f6029c15f402d86d61854163802d0619013e1de8004808b0f9c34d403b87ee38143d14027995a379496b804514a2013c6298d01039a0d94374803b06060a4c3c080271af215c440f8457023d011601d800d06f63794656830300c235e450986a90cda1b6c1668825105a49b43c5817325e20d5c56d81f504b2011413f8b5d06d6368a030ccad001a37945088a51064e207c3d08e67077e045c090816f03da212c3b9808f0a3647541b7925b18a501563a69006809f0d1c6804045811e34042958adb064e00ee0018be4807305942198004805300e466f800d0c3600a436f89490a52336425782808073110c66d803780220272014cce10043004401d803880330014008c00300320044934868b24650066008835124d21a2c00c86c504b60044934868b00420d441e280190d8a1b44367806f06e611b43958547001a1a543488e75022e0c3401b8237268205041f58045085a00a414e866704ae07d4007810f00b2380c28d851f234100a631282370d8a1b443678351001a477c228802903ea013c0d98529021e4eec07093ed0ee633e402a8c0e809f1b4400681a102ae14a4087804d90960162022c3c524d2132422e864b1c6100de00892690d161b143678021078a11b432d854706a213243958e4304a6093425c8485006e10b4320403786e603a200cc01124d21a2c9ae80111cea49a4348868b0d2a51c402784cb003201841e2804506a20084236865b0e56132425e8117043252740ce84631c8638643688029044e092401b81d3001a263400b800d009a0c04923877324da1dfc3cc807100ee1aac9b4945b23de362c7988b3c80ef1f3c2ca89aa80e31ac4198404d8a52152a014c5ab04ae0a9c06240178a520362008c0170022008401483cb009900a600892cf002f004415b809a8023008400884a9003e081a008c3c509b600843948207024e045c006802108da0044122802880230f14236802105360d9432d800d00222a3c03b85470f4a4202008c3c5024e00840388017005e045c2cd801080e3008443f82068053144c35186c100e2204200bc3c5002e50741864011802201240078059128637246e682d916a5005e092812700421b4c1868029072e005a03bc529096501c6294926d0069013612289aa809337d46618bfb1bca2dcc0248df280430f1426980211ce901262bb816f0ef21d8c0fe80768043013426480490d2a1a2c23683c5004201c424f84ab1c8608f41c78f4909e901c61e2843a80df0f1403884ad0875012634a86910d16000c1e286150092024c04b94708093185434a846d078a0084001806f108201240ad80c904720e3c43e80fe80df1a54041807d01a6032c11a827101fe0e3a026c6990d2a1a44345846d078a00841a3800304a601bc0388255049a01141c7896b009a01f4041887d025d01361e293ab03ae044c93c84b900fe0132010c021027101ce170847f261900e6221803880874aac0e740398476001428a8089018e00e4002808b18aa010c369807911ea073408b819f1cce503c1518d7b20a24df422d84590262090c20b40438112010c01c80c7195e2d7c039807911ea20441b281cd0d42045c3c5819f0d8e055c1ae8dde8117022401c80c724c2022c82181171cce203c3e1800d0a5602343b88ab4811b00e404480c724c220440459043022e003440787c31cce1e2c1b281cd033e055c90f8771190d022e37480c709d20d9405c4089818e2a4c063800d230a01cc40885290f1636fc02c89f9243d01ce9308832808701cc063804300720d348c2807924c2003c408926d048101e662a815915b901ce01c8043018e0ba44b5918503ea01cc930881124da03b2039c0c723c23152023c1cd00f239dc4d04043a76e004201cc0c7069a001401c85e717c500f6295800c80730d340638005002206fc2ef8bde801f14a4006c0430112003c0458ceb007200f4946800c807b00f40078089181a335c0988047000a142c0018b9506020034046938f00e60f7c674408d807a003c0448c0d07423392045c089001e339c023809c81130d440064047801a0d2c006804706a2003c0458ce7251a33ac25185d519d1011e0068219001a02241a8938f008e023425a80992456131204cc0a3016502360078ce90baa33aa044c00d06a200f401c800f19ae339460685ff18d1011e007800d06a2339a007c003001e011c044408b84320032044c443178d011e0018046810f0684a0482a4808f003c023803d16ed011e04380990072003c0238003179a2bbc0b18b83060e)))) (q (q (ReplayFast.packedGroup 6 0xb43de83470a62014c0018351005e1ba40168365008e0c8c06b8027254a1c746d5802100920214037806104c600c2042c027252e1b740ad882524da021c18c405385c60d4404788cd00a602141a8808f05ea123c24582490b99023e42e803c810b021430f8351011e1a8401e408f8d1e3caa042c3510109014e94c803c808702547a84041808243fc0868f3a8083057c0898f36805f045c26d81c1005b0d4401e402b87a2009401583d3005a001400e8041005e120c475912e8083009401583d3005a0014359872524660074a3484291c0e2d0c92b801b061a1f043648053073900be01583d3005a001400e88eb004a00ac1e9802d000a1acc392801d0b92173c054802f03d638dc0ae9400805b001401286b3003a131c4329469268100ae008802b0902009400286b324661522015c3d3004a0014359801d00560e9ca3484c71cce2d0c02091f50d921d64682402b804a0014359923300560d4470381d4805700ac0128351004a00143599233005a00da015c02b0e4a00342278043011e043487e85232141023e79285231e7100ae01280050d6648cc016845507a605b4015810502a1010e79f810d220500de2be809d037900b60128e07000900961e983d1089e008401b80110086000c15f8021000a00741db83bf08aa009407281590e4a00b443294551392023c2c3802724ca4a4a047c509011e0c043f28273004d00b6010858b046e050c001802106064bc43f28779004e1d8c3ab81e304b24dcc12b402588ae11541df8005005a162c104904b040e0094a0a402d8176115c22a80430006008415f83b701360c0c01680270fca07d413d836b007900b69db802d028d02ee021801107a200840078156808700f41e9801d000a010c11b80a9877e237a021c0a9000a010c3458695098e4e0a021c01d088602a405d847f074e51a4910801b089e1c942d6804305ba095a05dc0050b9a120c32386650cc63b0c8f18005003a25cc9e682068153001400e83cd085200f41629341046e08fc34385cd0cca198c8f18206810b00440a04005800a00440b44005810a12ac00240798a0e14e41a24005810a1b7c5a18443017602a424883b700061c941a8807902ea00145f380d91d0e2ee495f808b02621c8c41340058d5e0c0400280291ad235ec0e184690b624e42002c08b000a340c6df8963195d00160468131060205ac67893e702061c8c3c2926d0f361ec401a837f029600120bac0df1bb236dc0b58bde80f301dc06f832b071201e46858dc512c632da03cc07919e603649718131159a4b6c39682e480f301e429c92bf10561f742af820d02d70c041d0408586a202a400883d101760cac04291f302ea05ac9ff813d071a037c03b8d7682eb3a941bb84ba817702140ba834b07a2314400c80ba82eb0d2c1a880a9017605dc36f8b43088605d46088c5507aa30c20bac175017505de2218c4302eb12ac03b40bb810a02a41a58c4518ae316c36f8b4301be14e424883510a0e304c05d87db0fc247543cf86d707021154444416b9cce1ad426c408581520044042809d07a2003c6db40a9802212bc0b48b59028a48cc35b822d04ba02a406f91f3011a05ac0988c57013a0f44626416ba11e043478f40a982d20d445ac800324661adc370808500ee0f446bb8de317c633fc0548c5082d30f440a0c12900ee0082059c141016214cc0594005884e00120b3c3db000905961ee800482bf1024002413b880e001209cc405000904ae20580048247103c002406b80d60012089c4230009043620880048217106c002410988060012083c41d000903fe200800481f7106400240ab88420012046c50b0009022e1ef800480f3140c002407580f20afc00780d90dca00f426884af00e901ee03c82be809700440028729009500f601e8079021a01ec09d8803094e0b340af4079888601e203fc6e5095e1bd203dc13b001a14ac04592f5004203b404680fb01fe009c03f8025021608941d2807a80ff04ec076800d0a56023407d80ff004e4bd4010881f076e399c08b86b9069a0d0c03f83032436042c4e1806900f602aa07fc6b9098e18542c3820b276e009207dc00d0a5604e410d80ed0d72131c3d08e6725e61b1c51e858727820c2c09540ed8022001409484430bb20082075c38b0009035629480e281a710c40e88004815b105400240178006005a00cc5d90031021e18183010131013602680d880d30d1c034834d06c63eec17886e70c3a021c32780ad24fa03541c38910815b098433a85c527dd021e034813a80fb110c01380210c3a01f404380a7801e0162043c09f00360dac193809301b2047c21a8123257e0b340d988250f16021a03ec069003615dc06381070226045401483030a721aa495f80ad0e6a209c12c84bd11c60c6a03cc011000a012e2f18020804f012c03e80ff014e00f40138108809701e4025810900221ca4490404b800605c403c80fb01a601f407f81630302012c010407980f2003429480ed002203ac30d86e5069240a48288dfb033103ae00880050a160d2481480eb032a399a013c327067500860108026809300840244031804200c203dc02100f5058601084cc80cf0084033415f8042104a094c021025102d601080b480af008402b415b80424f720acc0212731055e0108954828f00840dc4143804224920a0c02125a104ee01092ce8273) (ReplayFast.packedGroup 6 0x4c00f8775005602b2018c0630531007e012806300de01a401f8031024e007a018c06300de01a4018801300fa136c26a937d012600441f9905108ae013a00fc069001a06cc08b852901b200d402c804d0ee6434428d91d5003d021e034803f20a21dd404340a984520ac438940a78aea029c06e80a903fa0c0435580ab00ba515c38987810c56201c16b876f0aa6145c37f40ab81ba029c0d58301015e20bc412882724da1e0c3ec40a988f6453c412882724da1e0c923813f27cd029e180925b1ea24ad4412926d0ea5028e1fc80bf01ed027e367901a813b004c014409b80d215b204cc013027900c693e8030812f012c074404f812e013c055813b1ed5025e7b7919502464692027cf710256465a002c005009d0256245803780260fec16a83c28037006c01b401f8036007a003c497000d024e003801b087d023e00d83708113111c003408780360da2042c145000d020e0688006810305fc003407fa8be001a03ec01b277d01ee946800680f30f2400340759c0e001a037c6c5000d01a6370800680cf1b0c00340658d6a001a031c6b3000d018636f800680bf006c67e4029803600a202bc01b12a5014e00d894e8097006c1b94049803633fa022c01b19e100fe00d81d2807b006c5cf403b80362e62019c01b163500c600d81d6805f1b3c1704027800e009c2218dbf00ee381c6e240278006373c013809d1b7d009e01380d91b9e27f41e8818d005e08445aa87310b42372c0fa80cc805f006c67c89fd05a604cc5aa4027804e2b4a016c013274a0ec2013c01b000e009c009945b005a046c2968d73005e1dec383815302620d2c625402f823600d2016c08d01b635ca013c00701e21b840e48007002203c4221938f004e2fac03b8be2804f001c078844300224e3c23040258696001a010c72501de162200dc351000d005e5df8bf900f22dfa00ac015002e3dac0859196802f03fc09c8f70802b46447b481232319003e02c80d911a22aca003c443007a0044003800f002e0054001802500f5005e003801a802b009c00780070042004c0018093023e056c03d86a913be20a2007c00d002e001e0088013005a003c30a80310b1a00bc006801507ee0074003806c802b004c00a402f801a0044009800f0062163401d802d002b00540174031801e18540168011002a004c04f82e1001a00be2a380b300ca46fa007c00f005a0c54013803100fa00ba018c021014e003401980d4805b004401f8045005a0504024807f0061012606580210066009a016c045007e00b400980530112012416684a700960392029c0110042004c0fe93e507ca4bc401382d30ee647540a0804700fe04d2022c3330022050c010403f8022005401080130c46027c170803f025e02340228011028501167678e08807f0c9c016403180960312016c011002a003c0098029018e045401880630f8a0234016402f809600ba018c00f022a0c0c06380130052004400a802101c207f418b808d0ee61f0c016c7bf0019005601f803d002a00b41ec800f0026004403183270f0204dc014870d0116039c0188128807f011401f8013025e04a4008808a808b003c103403f807a025c1ec8031847e0c3200ac02d07b20084009803f03fa005405c812f0022022c094805300621a549084031802a00b4010803f03fa02e4009812f0022022c09483d90d0200c441380450019014e009809902c24b6a022c013025e07f429d87f526c618941aa80988063008401e803f005a07f43408827002a391405c8011002604bc029854f011604a40b3809702e2017c34786970d12161c4998045004e03e41db87e525260c1408e80b70a5e1fd431284b70061014e0538015802200540168303004200fc0fe805700a6009c08487e480af008404e80c480a7004c00a8a99016900560168021007e07f4978926d0f321dcc8ea80130022014c98593e5004e011c00a813480a700fc008802d004207f400780130052022c09481090606003c3f2809d004e2a6408840478d52011a01fc00f005a008400980e101460224065801100921aa402f816502ce00fc023c0470db5012633680478a76003201fc825105a49b43c5879f25e205bc177943d06fe07e401f8119055a069c07a402d805a000c03a8082805b000c01080530126004c08f8101002201ec045812900fe009c4ef8224804b01fc0a0400f805a003400785290192012c012400f81da16f4010861b008e06fc73880270c4a003c058822500b1011e034800f01c50096295810e803b3814039845c8037000c03a401595320502009d2f50022011c010809d002a004c00d8069005a019a009c047002200541a692f5098e134c01283b71cce045c10d81410d72008404e801d005a015c06d8081057e056494980270d8e18542c380130706448a00ac047002a081a023ce67098e005435a8a5316b2005435a934b09b1007e67c925b181d005697a80030696399c35e84c7007a04840928011003a005440f83bf081a22cc11a81410666215c3ca889a802b00847338117007a04840928047004e0054008801f098e014c02481fd24524a4c340877b020e03ec3c6870702aa504c02c81c30229014e00780d88093038c07082010145011e00a858d003a0dba00fc00d1cce00f4090801f0a52015a00fc365103e073400f8457164e0682017c09b0006044419382be805b)) (q (ReplayFast.packedGroup 5 0x4da400084951d7a4e4c8a380a9105a05cc053401780260044004807f001e110c03a8d6900ee037a007c013001200a46b98c2f26d2004400180d9000a35bc00b800f01fa1b644d186251ada02242688d6925462cca00bcd6f1ae630bc01480df01fa20ba004c009002b0014037868b0056134a005c25d0029001e002801328d20f0c00340098012002c006c01f000a15a404a808501a6004401f400b8012012c04c801f002601f42a380370719002603f84ed00fe012c18a8009001a002c29d8047235243dc412926d029a00d2005c011004d00260098546800b004403480610d9e0014828800b00420022005c00520a2004c0174009800a09340098025027a01a4033806101a6194c05e80bf269202440188096800b002c0128013027a002400b800500da0de40a440058016018403486cf1e46001404f800900ce01049a0830d0035005e03480610d9e007401c400b800a027c009800900d2019c03086cf00e63c8c9a0830d0056006c0754005802602b410d8004801301a40308013003e023c04380ac8003000c00480010c56189401e807900120004221807700750026009800100060044195862b0012005c5df80d90262023404580430e4614c43cd837f0366026a004c0010006004431881630656169c31280610c2219c43668249070a080a000c0190b62110c0058625000218ac024863100be018430886710492095402b80090c6e18e42d4803303f607dc0118081013a0c0435385a709ba01c4051878110f64274403806b0a7e130426180c2804701243088301004601ec02283a1005100ce18083170ee61dfc038807b0051002e2218001060218c43158625001648c43c180330f3632ac654837d00c20eea005c30100161e343c582fb0f061e64430400b8d4e18e431b800100ba16dc00583010c6218ac31280fd24b6013c6558ca9009a0184308888100a9013e18089bb0f324fac006404d995601ec643400b86020c5c06092db26c618b43b981ab05a238bc3e784e50386002c290921f0026321a019c7810f0649b43c5879b019d000631586250002110c024808300650026221805280030c0431586390d4e013402d800100120294a2b92db0f0608143cd874507fe0df2026c6250c5618c4049805100ca0c0431b86390d4e013491893e70b6e04b40558531009e1e6440384bd09f5013e1bf804f06f9024e18086310c6e18ac31c86a70c4a024c05040aba56a013c84d40938886020c44580928143028405582c1112a024a055ca05012502865158093809a401a028c0511b0a2ce41608d7680a3110c0418b34809f06a4050404d8e121e0c416879b0db60dfc028837c807f) (q (ReplayFast.packedGroup 2 0x2f405f934907d2195404b40018096004c00480110006007c06f800708860002003c099001a03cc00384db0ca6053a003c01f005a00fc00540038022012c00b8019001e026c0428007000500662218075002e004c00880090096037ca3b8001010a000e015800a8003000c0148059185e35cc06c89431ad2) (ReplayFast.packedGroup 1 0x4a0044000854f000a004c037868b00c61354016822d002a02b412a824d2856)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35282 : (runProg 6 (evenMask 217) (s35282,get4 s35282 0) p35282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h109 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,Z7010,(R u1 Z3 1)⟩,⟨(R Z885 u20 20),Z4676,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,(R Z5424 u93 93),Z1820,Z1820⟩,⟨Z2758,Z5980,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4221 u109 109),(R Z7262 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z4971 u93 93) u109 109),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5531 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4350,(R Z7470 u108 108),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z5641,Z2241,Z2241⟩,⟨Z3328,Z6741,Z3328,Z3328⟩⟩,⟨⟨(R u46 Z665 46),Z4496,(R Z7719 u108 108),(R u46 Z665 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5328 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z5809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z6865 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7064 u108 108),(R u65 Z26 65)⟩,⟨Z908,Z4703,Z908,Z908⟩,⟨Z1836,Z5447,Z1836,Z1836⟩,⟨(R u126 Z2816 126),Z6060,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R Z4249 u127 127),Z7300,Z294⟩,⟨Z1124,(R Z4994 u109 109),Z1124,Z1124⟩,⟨(R u102 Z2058 102),(R Z5569 u93 93),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4388 u93 93),(R Z7533 u31 31),(R u106 Z473 106)⟩,⟨Z1320,Z5249,Z1320,Z1320⟩,⟨Z2308,Z5676,Z2308,Z2308⟩,⟨Z3382,Z6761,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u110 110),Z4602,(R Z7784 u31 31),(R Z702 u110 110)⟩,⟨(R u1 Z1666 1),Z5350,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5827 u109 109) u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3620,(R Z6892 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R (R Z7141 u31 31) u108 108),(R u1 Z45 1)⟩,⟨Z969,(R Z4728 u127 127),Z969,Z969⟩,⟨(R Z1893 u38 38),(R (R Z5487 u109 109) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2854,Z6192,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z325 71),(R Z4284 u109 109),(R Z7349 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5030 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R (R Z5585 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6600 u31 31),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4419 u93 93) u127 127),(R Z7604 u31 31),(R u12 Z548 12)⟩,⟨(R u92 Z1421 92),(R Z5286 u109 109),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2423,(R Z5692 u127 127),Z2423,Z2423⟩,⟨Z3488,Z6794,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z775 12),(R Z4628 u109 109),Z7831,(R u12 Z775 12)⟩,⟨(R u102 Z1744 102),Z5388,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,Z5844,Z2656,Z2656⟩,⟨Z3696,Z6918,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,Z7203,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4949,Z1034,Z1034⟩,⟨(R (R u102 Z1974 102) u110 110),Z5506,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u52 Z2897 52),Z6300,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R Z7425 u31 31),(R u7 Z344 7)⟩,⟨Z1212,Z5049,Z1212,Z1212⟩,⟨Z2196,Z5623,Z2196,Z2196⟩,⟨(R u126 Z3302 126),Z6688,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4464,(R Z7657 u31 31),Z615⟩,⟨(R u126 Z1539 126),Z5303,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2488,(R Z5791 u109 109),Z2488,Z2488⟩,⟨Z3530,(R Z6830 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),Z4651,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z5404,Z1787,Z1787⟩,⟨(R u52 Z2677 52),Z5860,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3764,(R Z6955 u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R Z7023 u108 108),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z4683,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1824 52),(R Z5429 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2767,Z6004,Z2767,Z2767⟩⟩,⟨⟨Z268,Z4228,(R Z7268 u108 108),Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4977 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5554 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6428,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4358,Z7482,(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R (R Z5227 u93 93) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,Z5645,Z2250,Z2250⟩,⟨Z3339,Z6745,Z3339,Z3339⟩⟩,⟨⟨Z679,Z4506,(R Z7729 u108 108),Z679⟩,⟨(R u92 Z1639 92),(R Z5335 u93 93),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2547 121),Z5814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6871,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,Z7076,(R u65 Z30 65)⟩,⟨Z935,(R Z4708 u127 127),Z935,Z935⟩,⟨Z1845,Z5452,Z1845,Z1845⟩,⟨Z2827,Z6084,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z306 7),Z4256,Z7308,(R u7 Z306 7)⟩,⟨Z1128,Z4998,Z1128,Z1128⟩,⟨(R u102 Z2067 102),(R Z5573 u93 93),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3030 57),Z6508,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4395 u93 93),(R Z7548 u108 108),(R u106 Z486 106)⟩,⟨(R Z1339 u122 122),Z5253,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5680 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3388,Z6772,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4612,(R (R Z7791 u31 31) u108 108),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5357,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2614 52),(R (R Z5831 u109 109) u127 127),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3645,Z6896,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4091 u109 109),(R Z7159 u108 108),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4929 u109 109),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u102 Z1900 102),Z5492,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2863,(R Z6220 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),Z4291,(R (R Z7366 u31 31) u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5035 u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5591,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3195 126),Z6620,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4436,Z7615,(R u12 Z555 12)⟩,⟨(R u92 Z1427 92),(R Z5290 u109 109),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5696,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3500,(R Z6802 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z798,(R Z4634 u109 109),(R Z7845 u108 108),Z798⟩,⟨(R u102 Z1751 102),(R Z5392 u109 109),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2660 u116 116),Z5848,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3722,(R Z6923 u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4116,(R Z7218 u31 31),Z141⟩,⟨Z1046,Z4954,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z6324,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z364 71),(R Z4315 u93 93),Z7438,(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),(R Z5055 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2210,(R Z5627 u109 109),Z2210,Z2210⟩,⟨(R u126 Z3306 126),Z6714,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z623,Z4478,Z7672,Z623⟩,⟨(R u126 Z1545 126),Z5307,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2501 u108 108) u110 110),Z5796,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3546,(R Z6848 u31 31),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),Z4659,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z5408,Z1794,Z1794⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5864,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3783,(R Z6973 u31 31),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7041,(R u1 Z18 1)⟩,⟨Z897,Z4688,Z897,Z897⟩,⟨(R u52 Z1828 52),Z5437,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2800 126),Z6020,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z272 u38 38),Z4239,Z7275,(R Z272 u38 38)⟩,⟨Z1105,(R Z4983 u109 109),Z1105,Z1105⟩,⟨Z2030,(R (R Z5560 u93 93) u109 109),Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,Z7495,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5231 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2260 12),(R Z5649 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3353,Z6751,Z3353,Z3353⟩⟩,⟨⟨Z684,(R Z4590 u109 109),(R (R Z7772 u31 31) u108 108),Z684⟩,⟨Z1646,Z5340,Z1646,Z1646⟩,⟨Z2556,(R Z5818 u109 109),Z2556,Z2556⟩,⟨Z3595,(R Z6880 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4055,Z7089,(R u65 Z34 65)⟩,⟨Z943,Z4716,Z943,Z943⟩,⟨(R (R Z1865 u108 108) u116 116),Z5475,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2836,Z6128,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),Z4264,(R Z7323 u31 31),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5021 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2071 102),(R Z5577 u93 93),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3034 57),Z6524,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4403 u93 93),(R Z7569 u31 31),(R u12 Z503 12)⟩,⟨(R Z1365 u28 28),(R Z5277 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z5684 u109 109),Z2401,Z2401⟩,⟨Z3428,Z6779,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R Z4618 u127 127),(R Z7799 u108 108),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5361,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2620 52),(R Z5835 u109 109),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3656,Z6901,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,Z7182,(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),Z4939,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1954 102),Z5496,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2874,Z6244,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z336 7),Z4296,Z7383,(R u7 Z336 7)⟩,⟨Z1196,Z5040,Z1196,Z1196⟩,⟨(R u106 Z2171 106),Z5595,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3203 126),Z6644,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4447,Z7631,(R u12 Z564 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5295,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2455 46),(R Z5701 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3506,Z6812,Z3506,Z3506⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4640 u109 109),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5396 u109 109) u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2664 u116 116),(R Z5852 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3747,Z6929,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4195,Z7227,(R u84 Z186 84)⟩,⟨Z1062,Z4960,Z1062,Z1062⟩,⟨(R u7 Z1990 7),(R Z5519 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u116 116),Z6340,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R Z7455 u31 31),(R u71 Z368 71)⟩,⟨Z1223,Z5201,Z1223,Z1223⟩,⟨Z2232,Z5632,Z2232,Z2232⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4485,(R Z7698 u31 31),Z652⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5311 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2506 u108 108) u110 110),Z5800,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3551,(R (R Z6852 u31 31) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),Z4665,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z5412,Z1808,Z1808⟩,⟨(R (R Z2740 u54 54) u61 61),Z5869,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,Z6981,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7054,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4698,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1832 52),Z5441,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 Z2809 126),Z6044,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4244,(R Z7283 u108 108),(R u102 Z289 102)⟩,⟨Z1116,Z4988,Z1116,Z1116⟩,⟨(R Z2054 u38 38),(R (R Z5564 u93 93) u109 109),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2963 121),Z6468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4372 u93 93),(R Z7513 u31 31),(R u12 Z443 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5239 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z5672 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3373,Z6757,Z3373,Z3373⟩⟩,⟨⟨Z692,Z4598,(R Z7779 u31 31),Z692⟩,⟨Z1652,Z5346,Z1652,Z1652⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5823 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3615,Z6887,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R Z7114 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z4723,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5482 u109 109),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2843,Z6172,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),Z4278,Z7337,(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5026,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R Z5581 u93 93),Z2076,Z2076⟩,⟨(R u121 Z3058 121),(R Z6580 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4411 u93 93),(R Z7598 u31 31),(R (R Z541 u76 76) u79 79)⟩,⟨(R u92 Z1375 92),Z5282,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2407,Z5688,Z2407,Z2407⟩,⟨Z3443,Z6787,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z769 12),(R Z4623 u109 109),(R Z7819 u108 108),(R u12 Z769 12)⟩,⟨(R Z1736 u42 42),Z5384,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2632,Z5839,Z2632,Z2632⟩,⟨Z3689,(R Z6908 u31 31),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4104,Z7196,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4945,Z1023,Z1023⟩,⟨(R u102 Z1966 102),Z5501,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2878,Z6268,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4302,Z7405,(R u7 Z340 7)⟩,⟨Z1206,Z5044,Z1206,Z1206⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5618,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6664,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4459,Z7642,Z602⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5299,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2463,(R Z5706 u127 127),Z2463,Z2463⟩,⟨Z3522,(R Z6820 u31 31),Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z4646 u109 109) u127 127),Z811,Z811⟩,⟨Z1765,Z5400,Z1765,Z1765⟩,⟨(R u52 Z2669 52),(R Z5856 u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3756,Z6940,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,Z7242,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u93 93),(R Z4965 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1996 7),(R Z5525 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u116 116),Z6360,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z387,(R Z4340 u109 109),Z7461,Z387⟩,⟨(R u84 Z1227 84),(R Z5207 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2237 u108 108),(R Z5637 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3324,(R Z6727 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z657,Z4490,Z7706,Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5320,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z5805,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z6858,Z3568,Z3568⟩⟩,⟨⟨Z873,(R Z4670 u127 127),Z873,Z873⟩,⟨Z1816,(R Z5416 u127 127),Z1816,Z1816⟩,⟨(R Z2745 u61 61),Z5964,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3818,(R Z7002 u31 31),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7016,(R u1 Z4 1)⟩,⟨(R Z886 u20 20),Z4679,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u52 Z1821 52),(R Z5425 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2761,Z5984,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4223 u109 109),(R Z7264 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4972 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5551 u93 93) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4352,Z7471,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,(R Z5642 u127 127),Z2247,Z2247⟩,⟨Z3331,Z6742,Z3331,Z3331⟩⟩,⟨⟨(R u46 Z667 46),Z4498,Z7720,(R u46 Z667 46)⟩,⟨(R u92 Z1633 92),(R (R Z5332 u93 93) u109 109),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2541 121),(R Z5810 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z6866,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7068,(R u65 Z27 65)⟩,⟨Z909,Z4704,Z909,Z909⟩,⟨(R u52 Z1837 52),Z5448,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6068 u31 31),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4251 u127 127),Z7301,(R u7 Z302 7)⟩,⟨Z1125,Z4995,Z1125,Z1125⟩,⟨(R u102 Z2059 102),(R Z5570 u93 93),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4391 u93 93) u109 109),(R (R Z7535 u31 31) u108 108),(R u106 Z476 106)⟩,⟨(R u92 Z1325 92),(R Z5250 u109 109),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2310,Z5677,Z2310,Z2310⟩,⟨Z3384,Z6763,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u110 110),Z4603,(R Z7786 u31 31),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),Z5354,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u122 122),(R Z5828 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,Z7152,(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R Z4731 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1894 u38 38),Z5488,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z6200 u31 31),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z326 71),Z4285,Z7350,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5031 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R (R Z5586 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u92 Z3104 92),Z6608,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4420 u93 93) u127 127),Z7606,(R u12 Z550 12)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5287 u109 109),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2432,Z5693,Z2432,Z2432⟩,⟨Z3489,Z6795,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z777 12),(R Z4630 u109 109),(R Z7833 u108 108),(R u12 Z777 12)⟩,⟨(R u106 Z1746 106),(R Z5389 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2657,Z5845,Z2657,Z2657⟩,⟨Z3716,Z6919,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4113,Z7204,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z4950,Z1038,Z1038⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5507 u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2907,Z6304,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z361 71),Z4308,Z7428,(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R Z5050 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2198,(R Z5624 u127 127),Z2198,Z2198⟩,⟨(R u126 Z3303 126),(R Z6700 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,(R Z4466 u127 127),(R Z7659 u31 31),Z618⟩,⟨(R u126 Z1541 126),Z5304,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2489,(R Z5793 u109 109),Z2489,Z2489⟩,⟨Z3531,Z6832,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),Z4652,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5405,Z1788,Z1788⟩,⟨(R u52 Z2678 52),(R Z5861 u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3776,Z6959,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,Z7037,(R u1 Z13 1)⟩,⟨(R u84 Z892 84),Z4684,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨Z2769,Z6008,Z2769,Z2769⟩⟩,⟨⟨(R Z269 u38 38),Z4229,Z7272,(R Z269 u38 38)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4978 u93 93) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5556 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6432,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4359,(R Z7483 u108 108),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5228 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2251 12),(R Z5646 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3341,Z6748,Z3341,Z3341⟩⟩,⟨⟨Z680,Z4508,Z7731,Z680⟩,⟨Z1640,(R Z5337 u93 93),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z5815 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6873,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,Z7077,(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z4709,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,(R Z5453 u127 127),Z1848,Z1848⟩,⟨Z2830,Z6092,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),(R Z4259 u93 93),Z7309,(R u7 Z308 7)⟩,⟨Z1129,Z4999,Z1129,Z1129⟩,⟨(R u102 Z2068 102),(R Z5574 u93 93),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3031 57),Z6512,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4396 u93 93),Z7552,(R Z487 u76 76)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5681 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3390,Z6773,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4614,(R (R Z7793 u31 31) u108 108),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2616 52),(R Z5832 u109 109),(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3647,(R Z6897 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4092 u109 109),(R Z7167 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z4932,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1903 102),(R Z5493 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2864,Z6224,Z2864,Z2864⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4292,(R Z7369 u31 31),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5592,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4439 u109 109),Z7618,(R u12 Z557 12)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5291 u109 109) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5697 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3501,Z6806,Z3501,Z3501⟩⟩,⟨⟨Z799,(R Z4635 u109 109),Z799,Z799⟩,⟨(R u106 Z1752 106),(R Z5393 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2661 u116 116),(R Z5849 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z6926,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4119 u127 127),Z7220,(R u12 Z159 12)⟩,⟨Z1049,Z4957,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z5514 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z6328,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z365 71),(R Z4316 u93 93),Z7439,(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),(R Z5056 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2212,(R Z5629 u109 109),Z2212,Z2212⟩,⟨(R Z3315 u127 127),Z6716,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4480,Z7673,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u126 Z1546 126),Z5308,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5797,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3547,(R Z6849 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5409,Z1797,Z1797⟩,⟨(R u52 (R Z2691 u20 20) 52),Z5866,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3800,Z6975,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7044 u31 31),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z4690 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z5438,Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z6028,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u102 Z286 102),Z4240,Z7277,(R u102 Z286 102)⟩,⟨Z1106,Z4984,Z1106,Z1106⟩,⟨(R Z2051 u38 38),(R (R Z5561 u93 93) u109 109),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u121 Z2960 121),Z6452,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4367 u127 127),(R Z7503 u31 31),(R u65 Z431 65)⟩,⟨(R Z1282 u93 93),(R Z5233 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u12 Z2261 12),Z5650,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3357,Z6752,Z3357,Z3357⟩⟩,⟨⟨Z686,(R Z4591 u109 109),(R Z7776 u31 31),Z686⟩,⟨(R u92 Z1649 92),Z5343,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2560,(R Z5820 u109 109),Z2560,Z2560⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z4056,Z7101,Z35⟩,⟨(R u84 Z944 84),(R Z4719 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1866 u108 108),Z5476,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2839,(R Z6136 u31 31),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),Z4266,Z7326,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5022,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2072 102),(R Z5578 u93 93),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3046 121),Z6532,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4404 u93 93),Z7572,Z519⟩,⟨(R u92 Z1370 92),Z5278,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2402,(R Z5685 u109 109),Z2402,Z2402⟩,⟨Z3430,(R Z6784 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4619 u127 127),Z7800,Z758⟩,⟨(R u65 Z1701 65),(R Z5362 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2621 52),(R (R Z5836 u109 109) u127 127),(R u52 Z2621 52),(R u52 Z2621 52)⟩,⟨Z3663,Z6903,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,Z7188,(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4940,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u102 Z1957 102),Z5497,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2875 u127 127),Z6248,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4298,(R Z7388 u108 108),(R u7 Z337 7)⟩,⟨Z1197,(R Z5041 u127 127),Z1197,Z1197⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5596,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3208 126),Z6652,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4448,(R Z7634 u31 31),(R (R u12 Z569 12) u28 28)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5296,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u46 Z2458 46),Z5702,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3517,(R Z6814 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4642 u109 109),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5397,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2665,Z5853,Z2665,Z2665⟩,⟨Z3752,Z6931,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4196,Z7232,(R Z189 u76 76)⟩,⟨(R Z1070 u93 93),Z4961,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2927 u116 116),Z6348,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4334,(R Z7456 u31 31),(R u71 Z369 71)⟩,⟨Z1224,Z5202,Z1224,Z1224⟩,⟨Z2233,Z5633,Z2233,Z2233⟩,⟨Z3320,(R Z6722 u31 31),Z3320,Z3320⟩⟩,⟨⟨Z653,Z4486,(R Z7699 u31 31),Z653⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5312 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2507,(R Z5801 u127 127),Z2507,Z2507⟩,⟨Z3563,(R Z6853 u31 31),Z3563,Z3563⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨Z1813,Z5413,Z1813,Z1813⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5871 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R Z6983 u31 31),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7056,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4699,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R Z5442 u127 127),Z1833,Z1833⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6048,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4246,Z7293,(R u102 Z291 102)⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨Z2055,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2055,Z2055⟩,⟨(R (R u121 Z2964 121) u122 122),Z6472,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4375 u93 93),Z7516,(R u12 Z452 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5241,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2299 46),Z5673,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,Z6758,Z3375,Z3375⟩⟩,⟨⟨Z695,Z4599,(R Z7781 u31 31),Z695⟩,⟨Z1656,Z5347,Z1656,Z1656⟩,⟨Z2596,(R Z5824 u109 109),Z2596,Z2596⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4067 u93 93),(R Z7119 u31 31),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4724,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5483 u109 109),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2847,Z6176,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z319 71),Z4279,Z7342,(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5027,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2081,(R Z5582 u93 93),Z2081,Z2081⟩,⟨(R u121 Z3059 121),(R Z6584 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4412 u93 93),(R Z7599 u31 31),(R Z543 u76 76)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨Z2413,Z5689,Z2413,Z2413⟩,⟨Z3446,Z6788,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z770 12),(R Z4624 u109 109),(R Z7823 u108 108),(R u12 Z770 12)⟩,⟨(R u106 Z1740 106),Z5385,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2651,Z5840,Z2651,Z2651⟩,⟨Z3690,Z6911,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,Z7197,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R u102 Z1969 102),(R Z5502 u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u52 Z2884 52),Z6272,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4303,(R Z7407 u108 108),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),Z5045,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5619,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6672,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z603,Z4460,(R Z7653 u31 31),Z603⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5300,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2467 46),(R Z5707 u127 127),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3524,Z6822,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4647 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z5401,Z1767,Z1767⟩,⟨(R u52 Z2671 52),Z5857,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3758,(R Z6942 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,(R Z7258 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u93 93),(R Z4966 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5526 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z6368 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4341,Z7462,(R u1 Z392 1)⟩,⟨Z1228,Z5210,Z1228,Z1228⟩,⟨(R Z2238 u108 108),Z5638,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3325,Z6731,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z659 46),Z4492,Z7712,(R u46 Z659 46)⟩,⟨Z1606,Z5322,Z1606,Z1606⟩,⟨(R u57 Z2524 57),(R Z5806 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3569,(R Z6859 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z881,(R Z4671 u127 127),Z881,Z881⟩,⟨Z1817,(R Z5417 u127 127),Z1817,Z1817⟩,⟨Z2746,Z5968,Z2746,Z2746⟩,⟨Z3821,(R Z7003 u31 31),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7018 u108 108),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z4681,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z5427 u93 93),Z1822,Z1822⟩,⟨Z2764,Z5988,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4224 u109 109),Z7265,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4974 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5552 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6416 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4355,Z7474,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5219,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,Z5643,Z2248,Z2248⟩,⟨Z3333,Z6743,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z670 46),Z4502,Z7722,(R u46 Z670 46)⟩,⟨(R u92 Z1637 92),(R Z5333 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2542 121),Z5811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z6868,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,Z7070,(R u65 Z28 65)⟩,⟨Z915,(R Z4706 u127 127),Z915,Z915⟩,⟨(R u52 Z1838 52),Z5449,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2825,Z6076,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z303 7),(R Z4252 u127 127),Z7302,(R u7 Z303 7)⟩,⟨Z1126,Z4996,Z1126,Z1126⟩,⟨Z2061,(R (R Z5571 u93 93) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R Z6500 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4392 u93 93) u109 109),(R Z7538 u31 31),(R u106 Z484 106)⟩,⟨(R u92 Z1326 92),Z5251,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2313,Z5678,Z2313,Z2313⟩,⟨Z3385,Z6764,Z3385,Z3385⟩⟩,⟨⟨(R Z704 u110 110),Z4604,(R (R Z7787 u31 31) u108 108),(R Z704 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5355 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5829 u109 109),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3642,Z6894,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R Z7154 u108 108),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4732 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1895 u38 38),Z5489,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2857,Z6208,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z328 71),Z4287,(R Z7363 u31 31),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5033 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z5589,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6612,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z551 12),Z4422,Z7612,(R u12 Z551 12)⟩,⟨(R u92 Z1424 92),(R Z5288 u109 109),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5694,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3491,(R Z6797 u31 31),Z3491,Z3491⟩⟩,⟨⟨Z778,(R Z4631 u109 109),Z7836,Z778⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5390 u109 109),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2658,(R Z5846 u127 127),Z2658,Z2658⟩,⟨Z3718,Z6920,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,Z7209,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z4951 u127 127),Z1041,Z1041⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5508 u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2912,Z6308,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z362 71),(R Z4311 u127 127),(R Z7430 u108 108),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),Z5052,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2202,(R Z5625 u109 109),Z2202,Z2202⟩,⟨(R u126 Z3304 126),Z6708,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z620,(R Z4467 u127 127),Z7661,Z620⟩,⟨(R u126 Z1542 126),Z5305,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2490,(R Z5794 u109 109),Z2490,Z2490⟩,⟨Z3534,Z6833,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),Z4654,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5406,Z1790,Z1790⟩,⟨(R u52 Z2680 52),(R Z5862 u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3778,(R Z6962 u31 31),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7038,(R u1 Z14 1)⟩,⟨(R u84 Z894 84),Z4686,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1826 52),(R Z5435 u109 109),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2770,Z6012,Z2770,Z2770⟩⟩,⟨⟨(R Z270 u38 38),Z4231,Z7273,(R Z270 u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4979,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5557 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6436 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R Z7485 u108 108),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5229 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2252 12),Z5647,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3351,Z6749,Z3351,Z3351⟩⟩,⟨⟨Z681,(R Z4510 u127 127),(R Z7769 u31 31),Z681⟩,⟨(R u92 Z1643 92),(R Z5338 u93 93),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u121 Z2550 121),(R Z5816 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R Z6874 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7078 u108 108),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4712,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,(R Z5473 u109 109),Z1851,Z1851⟩,⟨Z2831,Z6100,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z309 7),(R Z4260 u93 93),(R Z7311 u31 31),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z5000,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2069 102),(R Z5575 u93 93),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z3032 57),Z6516,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4399 u93 93),(R Z7553 u108 108),Z493⟩,⟨(R (R Z1363 u28 28) u31 31),Z5256,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5682 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3425,(R Z6775 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4615,(R Z7795 u31 31),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5359,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2617 52),(R Z5833 u109 109),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3649,Z6898,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,Z7174,(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4935,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1923 u109 109),Z5494,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2872 u127 127),Z6232,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z334,Z4294,Z7377,Z334⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5593,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),Z6636,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z559 12),Z4443,(R Z7619 u108 108),(R u12 Z559 12)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5292,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5699,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3503,(R Z6809 u31 31),Z3503,Z3503⟩⟩,⟨⟨Z800,(R Z4636 u109 109),Z800,Z800⟩,⟨(R u106 Z1753 106),(R Z5394 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2662 u116 116),Z5850,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,Z6927,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4191,Z7221,(R Z164 u20 20)⟩,⟨Z1053,(R Z4958 u109 109),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z5515 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2924,Z6332,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z366 71),Z4319,(R Z7440 u108 108),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),Z5196,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2213,(R Z5630 u109 109),Z2213,Z2213⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4482 u109 109),(R Z7674 u108 108),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1547 u93 93),(R Z5309 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5798,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3548,(R Z6850 u31 31),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z853 65),Z4663,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,Z5410,Z1799,Z1799⟩,⟨Z2719,(R Z5867 u127 127),Z2719,Z2719⟩,⟨Z3801,Z6976,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7047,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z4691 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1830 52),Z5439,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6032,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z287,Z4241,Z7278,Z287⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨(R Z2052 u38 38),(R (R Z5562 u93 93) u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2961 121),(R Z6460 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4368 u127 127),Z7506,Z436⟩,⟨Z1288,(R (R Z5234 u93 93) u127 127),Z1288,Z1288⟩,⟨(R u12 Z2262 12),(R Z5651 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3359,(R Z6755 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z689,Z4594,(R Z7777 u31 31),Z689⟩,⟨(R u92 Z1650 92),(R Z5344 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u52 Z2564 52),(R Z5821 u109 109),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4059,(R Z7109 u31 31),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z4720 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1867 u116 116),Z5478,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2840,Z6148,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z316 7),Z4267,Z7332,(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5023,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2073,(R Z5579 u93 93),Z2073,Z2073⟩,⟨(R u121 Z3047 121),(R Z6572 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,(R Z4407 u93 93),Z7577,Z535⟩,⟨(R u92 Z1372 92),Z5279,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2404,(R (R Z5686 u109 109) u127 127),Z2404,Z2404⟩,⟨Z3437,Z6785,Z3437,Z3437⟩⟩,⟨⟨Z762,(R Z4620 u127 127),(R Z7808 u108 108),Z762⟩,⟨(R u65 Z1704 65),(R Z5382 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2623 52),(R (R Z5837 u109 109) u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3665,Z6905,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z4102,Z7190,Z87⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4943,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z1962 102),(R Z5498 u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2876 u127 127),Z6252,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4299,Z7389,(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),Z5042,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5597 u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6656,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4452,Z7637,(R (R u12 Z572 12) u28 28)⟩,⟨Z1464,(R Z5297 u127 127),Z1464,Z1464⟩,⟨Z2459,Z5703,Z2459,Z2459⟩,⟨Z3519,Z6817,Z3519,Z3519⟩⟩,⟨⟨(R Z808 u79 79),(R Z4643 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u102 Z1757 102),Z5398,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2667 52),Z5854,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3753,Z6934,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z194,(R Z4199 u93 93),(R Z7234 u108 108),Z194⟩,⟨Z1072,Z4963,Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5523 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2928,Z6352,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z370 71),Z4336,(R (R Z7457 u31 31) u108 108),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),Z5204,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2235,Z5635,Z2235,Z2235⟩,⟨Z3321,Z6724,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4487,(R (R Z7701 u31 31) u108 108),Z654⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5315,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z5802,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6855 u31 31),Z3564,Z3564⟩⟩,⟨⟨Z864,Z4667,Z864,Z864⟩,⟨Z1814,(R Z5414 u127 127),Z1814,Z1814⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5872 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3808,Z6986,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7057,(R u65 Z24 65)⟩,⟨(R u84 Z906 84),Z4700,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1834 52),Z5445,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2813 126),Z6052,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4247,Z7295,(R u102 Z292 102)⟩,⟨Z1119,(R Z4990 u127 127),Z1119,Z1119⟩,⟨(R Z2056 u38 38),(R Z5566 u93 93),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z454 12),(R Z4376 u93 93),(R Z7518 u108 108),(R u12 Z454 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5243,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z5674,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3378,Z6759,Z3378,Z3378⟩⟩,⟨⟨(R Z700 u110 110),Z4600,(R Z7782 u31 31),(R Z700 u110 110)⟩,⟨Z1659,Z5348,Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5825 u109 109),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3617,Z6889,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4068 u93 93),Z7122,(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z4726 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z5485 u109 109),Z1871,Z1871⟩,⟨Z2848,Z6184,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4280,(R Z7344 u31 31),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5028 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z5583 u93 93) u127 127),Z2083,Z2083⟩,⟨(R u121 Z3060 121),(R (R Z6588 u31 31) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4415 u93 93),(R (R Z7601 u31 31) u108 108),(R (R Z544 u76 76) u79 79)⟩,⟨Z1386,(R Z5284 u127 127),Z1386,Z1386⟩,⟨Z2418,Z5690,Z2418,Z2418⟩,⟨Z3454,(R Z6789 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z771 12),(R Z4625 u109 109),Z7824,(R u12 Z771 12)⟩,⟨Z1741,Z5386,Z1741,Z1741⟩,⟨Z2652,Z5841,Z2652,Z2652⟩,⟨Z3691,(R Z6913 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R Z7198 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1028,Z4947,Z1028,Z1028⟩,⟨(R (R u102 Z1971 102) u110 110),Z5503,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u52 Z2885 52),Z6276,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4304,Z7417,(R u7 Z342 7)⟩,⟨(R Z1208 u20 20),(R Z5046 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2189,Z5620,Z2189,Z2189⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6676 u108 108),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z606,Z4462,(R Z7654 u31 31),Z606⟩,⟨(R (R Z1472 u30 30) u61 61),Z5301,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,(R Z5789 u109 109),Z2472,Z2472⟩,⟨Z3527,Z6823,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4648 u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z5402 u127 127),Z1770,Z1770⟩,⟨(R u52 Z2672 52),Z5858,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3762,(R Z6950 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4206,(R Z7259 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z4967 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5529 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6380,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4343,Z7468,(R u1 Z396 1)⟩,⟨Z1232,(R Z5214 u109 109),Z1232,Z1232⟩,⟨(R Z2239 u108 108),Z5639,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3326,Z6733,Z3326,Z3326⟩⟩,⟨⟨(R u46 Z661 46),Z4494,(R Z7714 u108 108),(R u46 Z661 46)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5323,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2525 57),Z5807,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3570,Z6863,Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z4672 u127 127),Z882,Z882⟩,⟨Z1818,(R Z5419 u93 93),Z1818,Z1818⟩,⟨Z2755,Z5972,Z2755,Z2755⟩,⟨Z3823,(R (R Z7005 u31 31) u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7022,(R u1 Z7 1)⟩,⟨(R Z890 u20 20),Z4682,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1823,(R Z5428 u93 93),Z1823,Z1823⟩,⟨Z2766,(R Z5996 u31 31),Z2766,Z2766⟩⟩,⟨⟨Z247,Z4227,Z7267,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4976 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5553 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6424,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4356,(R Z7475 u108 108),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5223 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2249 12),Z5644,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3337,(R Z6744 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z673 u30 30),Z4504,(R Z7723 u108 108),(R Z673 u30 30)⟩,⟨(R u92 Z1638 92),(R Z5334 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2544 121),Z5812,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z6870 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7073 u31 31),(R u65 Z29 65)⟩,⟨Z917,(R Z4707 u127 127),Z917,Z917⟩,⟨Z1840,Z5451,Z1840,Z1840⟩,⟨Z2826,Z6080,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),Z4255,(R Z7303 u108 108),(R u7 Z304 7)⟩,⟨Z1127,Z4997,Z1127,Z1127⟩,⟨Z2064,(R Z5572 u93 93),Z2064,Z2064⟩,⟨(R u57 Z3029 57),Z6504,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4393 u93 93),Z7546,(R u106 Z485 106)⟩,⟨(R u92 Z1328 92),Z5252,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2321 u61 61),(R Z5679 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,(R Z6770 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4610,(R Z7788 u31 31),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5356,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5830 u109 109),Z2613,Z2613⟩,⟨Z3644,Z6895,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,Z7158,(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z4925,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,Z5491,Z1897,Z1897⟩,⟨Z2858,Z6212,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z329 71),Z4288,(R Z7364 u31 31),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5034 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5590 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6616 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4434,(R Z7614 u108 108),(R u12 Z553 12)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5289 u109 109),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5695,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3498,Z6800,Z3498,Z3498⟩⟩,⟨⟨Z782,(R Z4632 u109 109),(R Z7839 u108 108),Z782⟩,⟨(R u102 Z1750 102),(R Z5391 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2659,Z5847,Z2659,Z2659⟩,⟨Z3719,Z6921,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R Z7211 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z4952 u93 93),Z1044,Z1044⟩,⟨Z1977,(R Z5509 u93 93),Z1977,Z1977⟩,⟨Z2913,(R Z6316 u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z363 71),(R Z4312 u127 127),Z7433,(R u71 Z363 71)⟩,⟨Z1217,Z5054,Z1217,Z1217⟩,⟨Z2207,(R Z5626 u109 109),Z2207,Z2207⟩,⟨(R u126 Z3305 126),Z6713,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z621,(R Z4468 u127 127),Z7667,Z621⟩,⟨(R u126 Z1544 126),(R Z5306 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2500,(R (R Z5795 u109 109) u127 127),Z2500,Z2500⟩,⟨Z3545,(R Z6835 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),Z4655,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5407 u127 127),Z1791,Z1791⟩,⟨(R u52 Z2683 52),Z5863,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3780,Z6965,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z7039,(R u1 Z17 1)⟩,⟨Z895,Z4687,Z895,Z895⟩,⟨Z1827,Z5436,Z1827,Z1827⟩,⟨Z2771,(R Z6016 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R Z271 u38 38),Z4236,(R Z7274 u108 108),(R Z271 u38 38)⟩,⟨Z1103,Z4982,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6440,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4363,(R Z7492 u31 31),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5230 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z5648,Z2259,Z2259⟩,⟨Z3352,Z6750,Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4512 u127 127),(R Z7770 u31 31),Z683⟩,⟨(R u92 Z1644 92),(R (R Z5339 u93 93) u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u121 Z2551 121),(R Z5817 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R Z6878 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3907,(R Z7086 u31 31),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z4715,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,Z5474,Z1857,Z1857⟩,⟨Z2834,Z6124,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z310 7),Z4263,Z7314,(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z5001 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2070 102),(R (R Z5576 u93 93) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3033 57),(R Z6520 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4400 u93 93),Z7556,(R u12 Z499 12)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5257 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5683 u109 109),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3427,Z6776,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z4616,Z7798,(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5360,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2619 52),(R (R Z5834 u109 109) u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3651,Z6900,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,Z7176,(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4937,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u102 Z1951 102),Z5495,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2873 u127 127),Z6236,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4295,(R Z7379 u108 108),(R u7 Z335 7)⟩,⟨Z1184,Z5039,Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z5594,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3201 126),(R Z6640 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4445,Z7622,(R u12 Z561 12)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5293,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2454,Z5700,Z2454,Z2454⟩,⟨Z3505,Z6811,Z3505,Z3505⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4639 u109 109),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1754,(R Z5395 u109 109),Z1754,Z1754⟩,⟨(R Z2663 u116 116),(R Z5851 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3742,(R Z6928 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4192,(R Z7223 u108 108),(R u84 Z183 84)⟩,⟨Z1056,Z4959,Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R Z5516 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u116 116),(R Z6336 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4320,Z7443,(R u71 Z367 71)⟩,⟨Z1222,(R Z5200 u109 109),Z1222,Z1222⟩,⟨Z2226,(R (R Z5631 u109 109) u127 127),Z2226,Z2226⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4484 u109 109),Z7677,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1584,Z5310,Z1584,Z1584⟩,⟨(R Z2504 u110 110),Z5799,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3550,(R Z6851 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z4664,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5411 u127 127),Z1805,Z1805⟩,⟨Z2735,(R Z5868 u127 127),Z2735,Z2735⟩,⟨Z3803,(R Z6978 u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7049 u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4696,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,Z5440,Z1831,Z1831⟩,⟨(R u126 Z2807 126),Z6040,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4243,(R Z7279 u108 108),(R u102 Z288 102)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨(R Z2053 u38 38),(R (R Z5563 u93 93) u109 109),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2962 121),Z6464,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4371 u93 93),(R Z7508 u108 108),Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5235,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2296 46),(R Z5652 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3372,Z6756,Z3372,Z3372⟩⟩,⟨⟨Z690,Z4595,(R (R Z7778 u31 31) u108 108),Z690⟩,⟨(R u92 Z1651 92),Z5345,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u52 Z2576 52),(R (R Z5822 u109 109) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3614,Z6886,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,Z7112,(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z4722,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5481 u109 109),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2842,Z6168,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),Z4268,(R Z7334 u31 31),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5024,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2075,(R (R Z5580 u93 93) u127 127),Z2075,Z2075⟩,⟨(R u121 Z3048 121),(R Z6576 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4408 u93 93),Z7582,(R (R Z540 u76 76) u79 79)⟩,⟨(R u92 Z1373 92),Z5280,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2406,Z5687,Z2406,Z2406⟩,⟨Z3441,Z6786,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z764 12),(R Z4621 u109 109),Z7818,(R u12 Z764 12)⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨Z2626,Z5838,Z2626,Z2626⟩,⟨Z3670,Z6906,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4103,(R Z7193 u31 31),Z88⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4944 u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1963 102),Z5500,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2877 u127 127),(R Z6260 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4300,Z7396,(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),Z5043,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5617 u109 109),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6660 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4456,(R Z7639 u108 108),Z599⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5298,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2461,Z5705,Z2461,Z2461⟩,⟨Z3521,Z6818,Z3521,Z3521⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4644 u109 109),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u106 Z1758 106),Z5399,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2668 52),Z5855,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3754,(R Z6937 u31 31),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4200 u93 93),(R Z7239 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u93 93),Z4964,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1995 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u116 116),Z6356,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z386,(R Z4339 u109 109),(R Z7458 u31 31),Z386⟩,⟨(R u84 Z1226 84),Z5206,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2236 u108 108),Z5636,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3322,Z6725,Z3322,Z3322⟩⟩,⟨⟨(R u46 Z656 46),Z4488,(R Z7702 u31 31),(R u46 Z656 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5319 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),Z5804,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z6856,Z3566,Z3566⟩⟩,⟨⟨Z869,Z4668,Z869,Z869⟩,⟨Z1815,Z5415,Z1815,Z1815⟩,⟨(R (R Z2744 u54 54) u61 61),Z5956,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3809,(R Z6988 u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7062,(R u65 Z25 65)⟩,⟨Z907,Z4702,Z907,Z907⟩,⟨(R u52 Z1835 52),(R Z5446 u109 109),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6056,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u102 Z293 102),Z4248,Z7296,(R u102 Z293 102)⟩,⟨Z1123,Z4993,Z1123,Z1123⟩,⟨(R u102 Z2057 102),(R Z5567 u93 93),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3019 57),(R Z6480 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z472,(R Z4387 u93 93),(R Z7532 u31 31),Z472⟩,⟨(R u92 Z1317 92),Z5245,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u46 Z2304 46),Z5675,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3380,(R Z6760 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z701 u110 110),Z4601,(R (R Z7783 u31 31) u108 108),(R Z701 u110 110)⟩,⟨(R u1 Z1663 1),Z5349,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5826 u109 109),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R Z7139 u31 31),(R u1 Z43 1)⟩,⟨Z958,(R Z4727 u127 127),Z958,Z958⟩,⟨Z1883,(R Z5486 u109 109),Z1883,Z1883⟩,⟨Z2852,Z6188,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u109 109),Z7347,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5029 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z5584 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6592 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z547 12),(R Z4416 u93 93),(R Z7602 u31 31),(R u12 Z547 12)⟩,⟨Z1393,(R Z5285 u109 109),Z1393,Z1393⟩,⟨Z2420,Z5691,Z2420,Z2420⟩,⟨Z3472,Z6790,Z3472,Z3472⟩⟩,⟨⟨Z774,(R Z4627 u109 109),(R Z7827 u108 108),Z774⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5387,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2655,(R Z5842 u127 127),Z2655,Z2655⟩,⟨Z3694,Z6917,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4111,Z7199,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4948,Z1032,Z1032⟩,⟨(R (R u102 Z1972 102) u110 110),Z5504,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2888,Z6292,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4306,(R Z7419 u108 108),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),Z5048,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2194,Z5622,Z2194,Z2194⟩,⟨(R u126 Z3301 126),Z6680,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,Z4463,(R (R Z7656 u31 31) u108 108),Z609⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5302 u127 127),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2479 u64 64),(R Z5790 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3528,Z6828,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5403,Z1773,Z1773⟩,⟨(R u52 Z2674 52),(R Z5859 u127 127),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3763,Z6953,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4220,(R (R Z7261 u31 31) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z4970 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5530 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6400,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4347,Z7469,(R u1 Z398 1)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z5640,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3327,(R Z6739 u31 31),Z3327,Z3327⟩⟩,⟨⟨Z663,Z4495,Z7718,Z663⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5324,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2535 121),Z5808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z6864,Z3572,Z3572⟩⟩,⟨⟨Z884,Z4674,Z884,Z884⟩,⟨Z1819,(R (R Z5423 u93 93) u109 109),Z1819,Z1819⟩,⟨Z2757,Z5976,Z2757,Z2757⟩,⟨Z3824,(R Z7006 u31 31),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35282 ok35282)
