import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34461 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1035926877187293236) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1130480481410842632) (lf 44535388921869) (lf 44535388921869)) (lf 16175177933)) (node (node (lf 112711552966797) (lf 6715425574329711493144) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 119858981978166) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1130500273828397082) (lf 121510330671253) (lf 121510330671253)) (lf 7986798647)) (node (node (lf 7822230218758660702340) (lf 9150395794262824747036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691307031) (lf 116561118134336) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029675162) (lf 1130525565012131902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162391)) (node (node (lf 10470252690) (lf 819749697295401004) (lf 10470252690) (lf 10470252690)) (node (lf 4362477601) (lf 131956831289446) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 7969786150348663422988) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 117659824472116) (lf 11611185285) (lf 11611185285)) (node (lf 8707800064226900869260) (lf 1130534357481406472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194343)) (node (node (lf 3288473613) (lf 981868287690752024) (lf 3288473613) (lf 3288473613)) (node (lf 1958055) (lf 9150539923744552026166) (lf 1958055) (lf 1958055)) (node (lf 122610110881943) (lf 1130514567882424352) (lf 122610110881943) (lf 122610110881943)) (lf 136905708339416)) (node (node (lf 117657945956498) (lf 85769020981276) (lf 117657945956498) (lf 117657945956498)) (node (lf 8120623157) (lf 8043744292016778559552) (lf 8120623157) (lf 8120623157)) (node (lf 6510338139) (lf 1130522267282505802) (lf 6510338139) (lf 6510338139)) (lf 3293473)) (node (node (lf 121506572230797) (lf 8486367059599694495788) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 9150548947436481200212) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 7969714098252183502870) (lf 128108608643271) (lf 128108608643271)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 105557411708935) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 9150548929844295155764) (lf 15637733541) (lf 15637733541)) (node (lf 62128917192783) (lf 1130534357749841932) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587536)) (node (node (lf 10403094675) (lf 7896125281440327368728) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 9150666024534118629430) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 1130511269750145062) (lf 66526963769431) (lf 66526963769431)) (lf 210014640521278)) (node (node (lf 1677893641) (lf 8855392004271011168284) (lf 1677893641) (lf 1677893641)) (node (lf 11584834534455804051498) (lf 1116998268758081600) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332689952801) (lf 7969849198544423469064) (lf 53332689952801) (lf 53332689952801)) (lf 3211569)) (node (node (lf 6375596055) (lf 9150503889449974857772) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 8855473100950141190230) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 7969759141945038684196) (lf 1908841) (lf 1908841)) (lf 3440993))) (node (node (node (lf 1188963496839159814) (lf 126450951569415) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827831861283) (lf 100062672142390) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430150867) (lf 1130493676490096662) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 117108257235091) (lf 6641602571436743295004) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 16643981370) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 1130534359763107882) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 7527082324569524437036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244511) (lf 119861129461846) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013430876934635680) (lf 7969660049559096819724) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522875)) (node (node (lf 123156108116120) (lf 819754092120686644) (lf 123156108116120) (lf 123156108116120)) (node (lf 58829979623499) (lf 1117015860944126048) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 8781623061066245931070) (lf 61030211084331) (lf 61030211084331)) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 1315079681447600132) (lf 105565196386356) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12249124497688531386380) (lf 1130491476527284232) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 15906480301)) (node (node (lf 112161730035853) (lf 7822230218754297856024) (lf 112161730035853) (lf 112161730035853)) (node (lf 1062946280693907620) (lf 131953610063926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990909030104334484) (lf 1130514567479771162) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712130743)) (node (node (lf 30238650343447) (lf 7527091322972686172188) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 126456722931776) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 1130512371275055172) (lf 15101305051) (lf 15101305051)) (lf 3293463)) (node (node (lf 1286173) (lf 11543199788) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 136355548954736) (lf 12953567408) (lf 12953567408)) (node (lf 65428391796839) (lf 7010456383720266088468) (lf 65428391796839) (lf 65428391796839)) (lf 3195211))) (node (node (node (lf 1089541) (lf 810731499300257803) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 12080463924) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436465227) (lf 1130488178260787212) (lf 5436465227) (lf 5436465227)) (lf 62129856913489)) (node (node (lf 5435957257) (lf 7527136356769936703512) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 8486484158687564480566) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068487) (lf 1130534359092019232) (lf 135804653068487) (lf 135804653068487)) (lf 892989)) (node (node (lf 1253401) (lf 7896071240443822080028) (lf 1253401) (lf 1253401)) (node (lf 4362510361) (lf 9150548936441364922432) (lf 4362510361) (lf 4362510361)) (node (lf 6376087639) (lf 1130522267685158992) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 990879889489084564) (lf 112161729380396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1035944469642133588) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 8781415873493153955862) (lf 131407143526599) (lf 131407143526599)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 1008911876090232843) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 9150593965840568942644) (lf 11879620745) (lf 11879620745)) (node (lf 101553901350691461298487312) (lf 1130493676355878932) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 9150503878454858579992) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 981890277923356730) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130522264866586662) (lf 53332287332377) (lf 53332287332377)) (lf 3219847)) (node (node (lf 5972959257) (lf 8855401011470265925660) (lf 5972959257) (lf 5972959257)) (node (lf 4362575931) (lf 123158993305676) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401054597152) (lf 5534689831825006821388) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326257)) (node (node (lf 53328528777241) (lf 8855401020266358947884) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 8486511200076538052698) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098150) (lf 8781623046772594769956) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3457383))) (node (node (node (lf 221195) (lf 7084252369413516525592) (lf 221195) (lf 221195)) (node (lf 10994736881380117200906) (lf 7527136373262611120182) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698602707) (lf 1130507970141470742) (lf 14698602707) (lf 14698602707)) (lf 991349)) (node (node (lf 86321931657349) (lf 7822194192156302082076) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094074901) (lf 1080980466318344250) (lf 4094074901) (lf 4094074901)) (node (lf 1117015867454554264) (lf 1130514568956166192) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3178765)) (node (node (lf 972865490711117960) (lf 8264952087519248678956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341815) (lf 131955757547606) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 8559964867118130970636) (lf 1859779) (lf 1859779)) (lf 3309887)) (node (node (lf 1335331) (lf 7822239241346715402292) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 9150666050922397696102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 8781650087062056714310) (lf 58830516477995) (lf 58830516477995)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 8043645206227906461748) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323595) (lf 1130500272620437512) (lf 130306155323595) (lf 130306155323595)) (lf 62129856929871)) (node (node (lf 253969) (lf 9150395792063801491480) (lf 253969) (lf 253969)) (node (lf 1450155) (lf 918834386655871030) (lf 1450155) (lf 1450155)) (node (lf 52232775720983) (lf 1130531060154433562) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 84023517546404981246148614) (lf 819740901202378780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 7822338327135587500096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (lf 3293467)) (node (node (lf 18143888187405) (lf 1035922479140782124) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8855401037858544992332) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 6493974571253223391252) (lf 57731273252903) (lf 57731273252903)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 1008889885857349643) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 8855355988668131672116) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (lf 62129454063665)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (node (lf 1369155863667154988) (lf 8486511180285328752694) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076798002144061571222) (lf 1130507971080994852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1941725)) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405158271735988248) (lf 8855419045659984740416) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 123160269373654) (lf 1130534362850115672) (lf 123160269373654) (lf 123160269373654)) (lf 3162411)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1117009263874359380) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 6493974574551758274586) (lf 131407143297191) (lf 131407143297191)) (lf 3359067))) (node (node (node (lf 188423) (lf 14362001419) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 9150666023434607001652) (lf 96768164659336) (lf 96768164659336)) (node (lf 15034097868) (lf 1130507970007253012) (lf 15034097868) (lf 15034097868)) (lf 13651122103079349665842)) (node (node (lf 1220629) (lf 8855401009271242670104) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 1080969471201902650) (lf 3959840803) (lf 3959840803)) (node (lf 119311441764505) (lf 1130500274902138922) (lf 119311441764505) (lf 119311441764505)) (lf 3293443)) (node (node (lf 88520954929289) (lf 1035913683316555804) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362575925) (lf 136353133035596) (lf 4362575925) (lf 4362575925)) (node (lf 123710025113761) (lf 6124985642184786214924) (lf 123710025113761) (lf 123710025113761)) (lf 3522869)) (node (node (lf 87046200935750735069642768) (lf 9150566939844758159404) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 1035947768177016922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 8191327239711350259754) (lf 136905372803303) (lf 136905372803303)) (lf 3342697))) (node (node (node (lf 24740152582149) (lf 6641602569237720039448) (lf 24740152582149) (lf 24740152582149)) (node (lf 33538393350187) (lf 8265006136212335362102) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 1130522263792844822) (lf 14698569875) (lf 14698569875)) (lf 991351)) (node (node (lf 117108257235077) (lf 774704904928591900) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148162724) (lf 1080983764853276730) (lf 12148162724) (lf 12148162724)) (node (lf 50033349713947) (lf 1130531061630828592) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 50031738724379) (lf 9150395803058917769260) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886466742) (lf 14630600794) (lf 12886466742) (lf 12886466742)) (node (lf 15235326117) (lf 7969687071156861091852) (lf 15235326117) (lf 15235326117)) (lf 3522881)) (node (node (lf 3422904355) (lf 8486322028001467220020) (lf 3422904355) (lf 3422904355)) (node (lf 119860459299010) (lf 137999716098084) (lf 119860459299010) (lf 119860459299010)) (node (lf 1941613) (lf 8781650096957661364312) (lf 1941613) (lf 1941613)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482917) (lf 8855301945472603127860) (lf 1482917) (lf 1482917)) (node (lf 121510062301381) (lf 1130517864806744072) (lf 121510062301381) (lf 121510062301381)) (lf 61030076833871)) (node (node (lf 647199) (lf 819738702179123224) (lf 647199) (lf 647199)) (node (lf 1400999) (lf 8265096208204882935862) (lf 1400999) (lf 1400999)) (node (lf 65426780905495) (lf 1130496975696117792) (lf 65426780905495) (lf 65426780905495)) (lf 13872496543863466164312)) (node (node (lf 118207768879251) (lf 10469457948) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 9150503900445091135552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 1130525565549002822) (lf 14832803997) (lf 14832803997)) (lf 3522845)) (node (node (lf 10478020867438799912972) (lf 105564659515436) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5570617411) (lf 9150666036628746534988) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780391) (lf 8781587009179482718228) (lf 65428391780391) (lf 65428391780391)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 12080021511) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 9150539922645040398388) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (lf 13577312604388730732592)) (node (node (lf 3422740499) (lf 10201415704) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 8855473083357955145782) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 1130534359360454692) (lf 1777753) (lf 1777753)) (lf 7986733119)) (node (node (lf 48929945346057) (lf 126454307012636) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064422427) (lf 1035933474525855808) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967062742) (lf 5460866824533992112136) (lf 14967062742) (lf 14967062742)) (lf 3309867)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 8486511197877514797142) (lf 14295802051) (lf 14295802051)) (node (lf 8781695141208057757862) (lf 8191327230915257237530) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490139))) (node (node (node (lf 9739988966106397196292) (lf 16107044871) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342088) (lf 954863182198292534) (lf 127555161342088) (lf 127555161342088)) (node (lf 5839167571) (lf 1130525562193559572) (lf 5839167571) (lf 5839167571)) (lf 2023603)) (node (node (lf 46732801187861) (lf 8855446045267516456984) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 14630469690) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 1130517867088445482) (lf 136904298930389) (lf 136904298930389)) (lf 3514795)) (node (node (lf 119307817394325) (lf 6715425585324827770924) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074909) (lf 126458065109076) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 7231790286609372577804) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277113)) (node (node (lf 123705863938201) (lf 9150620983040286703660) (lf 123705863938201) (lf 123705863938201)) (node (lf 15436792007) (lf 1117012562409242714) (lf 15436792007) (lf 15436792007)) (node (lf 1974505) (lf 8781623053369664536624) (lf 1974505) (lf 1974505)) (lf 3457387))) (node (node (node (lf 81000834017446539126980612) (lf 8043555118842196099096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150449851752004452406) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 1130491477735243802) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 974951)) (node (node (lf 117110136283269) (lf 810733698726395932) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1117019159478976570) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 1130514569895690302) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293455)) (node (node (lf 85232590957989897477251082) (lf 7527091331768779194412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592305) (lf 15033253984) (lf 4362592305) (lf 4362592305)) (node (lf 129757943185572) (lf 7969714092754625363980) (lf 129757943185572) (lf 129757943185572)) (lf 3227973)) (node (node (lf 12013838499) (lf 12080070708) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 138001997799494) (lf 119860459299010) (lf 119860459299010)) (lf 7584194637) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 1315079681447600162) (lf 98963160514612) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (lf 16175177901)) (node (node (lf 94568470126724) (lf 810731499703140376) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217476) (lf 1130507970409906202) (lf 990910679573217476) (lf 990910679573217476)) (lf 7986667575)) (node (node (lf 7822230220957683957892) (lf 819740897981153308) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680295) (lf 117660629778496) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029609626) (lf 1130531062570352702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211543)) (node (node (lf 14631010459) (lf 8855256905078282829868) (lf 14631010459) (lf 14631010459)) (node (lf 11806208975238779502624) (lf 136354877866086) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 61029942616163) (lf 8781623033578455236620) (lf 61029942616163) (lf 61029942616163)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 119858847760436) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132620) (lf 666609718516678668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16108085478)) (node (node (lf 5435957261) (lf 83569997725720) (lf 5435957261) (lf 5435957261)) (node (lf 1958079) (lf 8486466144289054965814) (lf 1958079) (lf 1958079)) (node (lf 119311441649815) (lf 1130517866417356832) (lf 119311441649815) (lf 119311441649815)) (lf 16712007896)) (node (node (lf 963870386017198226) (lf 1080949679992553500) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362526745) (lf 8486466149786613104704) (lf 4362526745) (lf 4362526745)) (node (lf 6510338135) (lf 1130525565817438282) (lf 6510338135) (lf 6510338135)) (lf 3195173)) (node (node (lf 88521223348365) (lf 864785693569187884) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 8265123246295321624660) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 8191075027137100775446) (lf 131407277777095) (lf 131407277777095)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 7114014727) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 981883681927544884) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192781) (lf 1130485979774369812) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504)) (node (node (lf 12013707411) (lf 8486421091800106762264) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 12885426234) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348761) (lf 1130512369261789222) (lf 53332287348761) (lf 53332287348761)) (lf 210014103650366)) (node (node (lf 48929945329673) (lf 9150539909450900865052) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455804051482) (lf 9150666030031676768320) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287299617) (lf 8781505937789120135176) (lf 53332287299617) (lf 53332287299617)) (lf 3244337)) (node (node (lf 6375858207) (lf 954857686116761644) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 9150621006130030886998) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642343) (lf 7969786163542802956324) (lf 66528037642343) (lf 66528037642343)) (lf 3490145))) (node (node (node (lf 10268778629) (lf 131948912394247) (lf 10268778629) (lf 10268778629)) (node (lf 10994520700901422022666) (lf 1080963973643714614) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698586323) (lf 1130494776001740822) (lf 14698586323) (lf 14698586323)) (lf 1859763)) (node (node (lf 99516339626131) (lf 6715389547731715719196) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187621) (lf 981896874993221690) (lf 3557187621) (lf 3557187621)) (node (lf 1008925627905638552) (lf 1130507971886301232) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260681)) (node (node (lf 972865490711134356) (lf 7822230229749414133804) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592315) (lf 123159664394326) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 3211583)) (node (node (lf 1008911880453062808) (lf 7084369478396991160372) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 58829979639883) (lf 9150666047623862812768) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 8781623064364780814404) (lf 59930564976683) (lf 59930564976683)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 7527136372163099492404) (lf 11611185315) (lf 11611185315)) (node (lf 12249124496039062568972) (lf 1130493675550572552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1957999)) (node (node (lf 918828892453707908) (lf 7896017195049270280216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907596) (lf 136351656640566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573102740) (lf 1130517866014703642) (lf 990910679573102740) (lf 990910679573102740)) (lf 16577781975)) (node (node (lf 47832447000599) (lf 7822239228152575868956) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 12885770304) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 1130514570298343492) (lf 14832853205) (lf 14832853205)) (lf 3195163)) (node (node (lf 18143888236565) (lf 918828887084318764) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567392) (lf 954875278302806092) (lf 12953567392) (lf 12953567392)) (node (lf 61029942616135) (lf 7969687075554907602964) (lf 61029942616135) (lf 61029942616135)) (lf 3244363))) (node (node (node (lf 872488965) (lf 10200743943) (lf 872488965) (lf 872488965)) (node (lf 1324114369164140550) (lf 131953475846196) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5436465223) (lf 1130491476795719692) (lf 5436465223) (lf 5436465223)) (lf 62129856913457)) (node (node (lf 3288604689) (lf 8043645190834743672856) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 981884781439172662) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 1130494776941264932) (lf 122609976533143) (lf 122609976533143)) (lf 208914994790460)) (node (node (lf 18143619768341) (lf 8043645193033766928412) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120705077) (lf 8265123235300205346880) (lf 8120705077) (lf 8120705077)) (node (lf 6376087631) (lf 1130525566220091472) (lf 6376087631) (lf 6376087631)) (lf 3260711)) (node (node (lf 990879889489084556) (lf 116559775957036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 8855473099850629562452) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8560262110191096102934) (lf 131407143526567) (lf 131407143526567)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 105560230330375) (lf 13221666949) (lf 13221666949)) (node (lf 15637815461) (lf 8855473082258443518004) (lf 15637815461) (lf 15637815461)) (node (lf 12396716473473078771728) (lf 1130494775867523092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974931)) (node (node (lf 14161207443) (lf 8855392002071987912728) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1008911876090232890) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 1130525563401519142) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 5972893705) (lf 9150548916650155622428) (lf 5972893705) (lf 5972893705)) (node (lf 4094124085) (lf 126457528238156) (lf 4094124085) (lf 4094124085)) (node (lf 123710025212113) (lf 5682263784414951669772) (lf 123710025212113) (lf 123710025212113)) (lf 3375413)) (node (node (lf 53330676293661) (lf 8486484153190006341676) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 1008926170412744794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 197920146980969) (lf 8191327237512327004198) (lf 197920146980969) (lf 197920146980969)) (lf 3178857))) (node (node (node (lf 352267) (lf 85772107743256) (lf 352267) (lf 352267)) (node (lf 11544125602) (lf 7822284278442500816950) (lf 11544125602) (lf 11544125602)) (node (lf 14430134467) (lf 1130512368188047382) (lf 14430134467) (lf 14430134467)) (lf 958549)) (node (node (lf 99516339658901) (lf 7895981168451274506268) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 1008926169741606970) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 1130517867491098672) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 1269787) (lf 8486313016404165951532) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 136353804124246) (lf 4228341791) (lf 4228341791)) (node (lf 1859747) (lf 8781325796003048243212) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 2617548835) (lf 7896026217641687826484) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 1117024657037197418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535475786) (lf 8191327257303536304202) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 8265006135112823734324) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082829) (lf 1130507969201946632) (lf 114912724082829) (lf 114912724082829)) (lf 7584211047)) (node (node (lf 647185) (lf 819738698957897752) (lf 647185) (lf 647185)) (node (lf 1450151) (lf 8855355989767643299894) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 1130534358689366042) (lf 48934106488855) (lf 48934106488855)) (lf 8121147497)) (node (node (lf 84023517546408279848181766) (lf 8855256896282189807644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161190) (lf 8265060184905422045248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 1130514570432561222) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 10478020867438799962132) (lf 94565114003500) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4765294659) (lf 1035940071595622476) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 7010483405318030360596) (lf 61029808365607) (lf 61029808365607)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 864776894657298439) (lf 1409392645) (lf 1409392645)) (node (lf 1499303) (lf 9150503893848021368884) (lf 1499303) (lf 1499303)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660481040) (lf 1008906379203444790) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076770979996205891734) (lf 1130512369127571492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16779149532)) (node (node (lf 2214797335) (lf 117658213859356) (lf 2214797335) (lf 2214797335)) (node (lf 1405189058732671000) (lf 9150566950839874437184) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 123160269373654) (lf 1130531064717836382) (lf 123160269373654) (lf 123160269373654)) (lf 3195179)) (node (node (lf 2214846487) (lf 126455380754476) (lf 2214846487) (lf 2214846487)) (node (lf 1459208065340948484) (lf 8486484176279750525014) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 135805189808295) (lf 7010483408616565243930) (lf 135805189808295) (lf 135805189808295)) (lf 3391835))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 127555161342116) (lf 864791188308705334) (lf 127555161342116) (lf 127555161342116)) (node (lf 16107839692) (lf 1130512368053829652) (lf 16107839692) (lf 16107839692)) (lf 2056439)) (node (node (lf 29139004497941) (lf 981868288764755992) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 1116998268757737530) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930391) (lf 1130507971483648042) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)) (node (node (lf 119307817394327) (lf 8855473069064303984668) (lf 119307817394327) (lf 119307817394327)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (node (lf 123709890961617) (lf 6272559594774731063308) (lf 123709890961617) (lf 123709890961617)) (lf 3178809)) (node (node (lf 87046201075363972919820304) (lf 8486511174787770613804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 8855473103149164445786) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145191) (lf 8560262121186212380714) (lf 16175145191) (lf 16175145191)) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 94568200896536) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 8486367065097252634678) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 1130525562327777302) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495)) (node (node (lf 117110136316053) (lf 8855211860285916020764) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162708) (lf 1117012562409111610) (lf 12148162708) (lf 12148162708)) (node (lf 1558297154224275530) (lf 1130534360165761072) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211535)) (node (node (lf 50031738740763) (lf 819749694074175532) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 15906709701) (lf 6125039685380314759180) (lf 15906709701) (lf 15906709701)) (lf 3547567)) (node (node (lf 6644129827) (lf 819754095341912116) (lf 6644129827) (lf 6644129827)) (node (lf 119860459299010) (lf 137999850315814) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584194667) (lf 8781695132953935151192) (lf 7584194667) (lf 7584194667)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1351813) (lf 9150449850652492824628) (lf 1351813) (lf 1351813)) (node (lf 114912724033677) (lf 1130522262853320712) (lf 114912724033677) (lf 114912724033677)) (lf 7449960527)) (node (node (lf 9961593097067841011718) (lf 9150404799263056248856) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1564843) (lf 8486457137089800208438) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 1130500274231050272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905708339416)) (node (node (lf 118209782161559) (lf 918820090991296540) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8486457142587358347328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 1130531063107223622) (lf 14832738461) (lf 14832738461)) (lf 3178785)) (node (node (lf 88521223397525) (lf 7527136367765052981292) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570650179) (lf 8043744303011894837332) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 8781623037976501747732) (lf 61029808136231) (lf 61029808136231)) (lf 3211601))) (node (node (node (lf 9463472261) (lf 100059450884103) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 8043744285419708792884) (lf 15503646887) (lf 15503646887)) (node (lf 7449862223) (lf 1130517865075179532) (lf 7449862223) (lf 7449862223)) (lf 132507192074449)) (node (node (lf 3422773267) (lf 131951596797976) (lf 3422773267) (lf 3422773267)) (node (lf 1581233) (lf 9150620988537844842550) (lf 1581233) (lf 1581233)) (node (lf 53332287348821) (lf 1130496976098770982) (lf 53332287348821) (lf 53332287348821)) (lf 7449862207)) (node (node (lf 5972893719) (lf 131951865233436) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 8855473088855513284672) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 1008923971389489238) (lf 14295867589) (lf 14295867589)) (node (lf 9076843046387410583718) (lf 7969786161343779700768) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 16107044875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161325704) (lf 981884780365168694) (lf 127555161325704) (lf 127555161325704)) (node (lf 6107603027) (lf 1130534358286712852) (lf 6107603027) (lf 6107603027)) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 9150620972045170425880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 15033172026) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 1130522265135022122) (lf 123709622493337) (lf 123709622493337)) (lf 3383707)) (node (node (lf 119307280490633) (lf 810742494819418156) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 14227947604) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764448) (lf 7305577262904345001996) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309881)) (node (node (lf 123708011454621) (lf 1080958476085968940) (lf 123708011454621) (lf 123708011454621)) (node (lf 126458200121538) (lf 9150666044325327929434) (lf 126458200121538) (lf 126458200121538)) (node (lf 2040041) (lf 7969930293024530235454) (lf 2040041) (lf 2040041)) (lf 3539307))) (node (node (node (lf 95118293049477) (lf 8486276976612030644248) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308434414017740820) (lf 1130493676758532122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974935)) (node (node (lf 6641530511650192507012) (lf 7084360458003596869660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309043) (lf 131948912394298) (lf 4228309043) (lf 4228309043)) (node (lf 122610379350219) (lf 1130517868430622782) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 85232590957988797898440714) (lf 7822239236948668891180) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592289) (lf 131956428636256) (lf 4362592289) (lf 4362592289)) (node (lf 127558517031076) (lf 7969732107153134878732) (lf 127558517031076) (lf 127558517031076)) (lf 3162439)) (node (node (lf 15235063971) (lf 918833285130829876) (lf 15235063971) (lf 15235063971)) (node (lf 14631395522) (lf 138002266234954) (lf 14631395522) (lf 14631395522)) (lf 7584194605) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 1315075282931302404) (lf 1080962874132086836) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (lf 1941709)) (node (node (lf 112160656171140) (lf 98966247473176) (lf 112160656171140) (lf 112160656171140)) (node (lf 130304007577741) (lf 126456051843126) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217428) (lf 1130511268944838682) (lf 990910679573217428) (lf 990910679573217428)) (lf 16712130791)) (node (node (lf 7822230220957885309060) (lf 7084369465202851627036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 119859653066816) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1071961172771455038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227927)) (node (node (lf 119857237680274) (lf 9150404810258172526636) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691323553) (lf 16107044970) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273482311) (lf 8781325800401094754324) (lf 57731273482311) (lf 57731273482311)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385)) (node (node (lf 2214731785) (lf 1116976278525132824) (lf 2214731785) (lf 2214731785)) (node (lf 1071961176731369638) (lf 8855401025763917086774) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609976631495) (lf 1130522264463933472) (lf 122609976631495) (lf 122609976631495)) (lf 2056411)) (node (node (lf 117659959230615) (lf 105563585773596) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120705079) (lf 963875880487796800) (lf 8120705079) (lf 8120705079)) (node (lf 53332690001951) (lf 1130531063375659082) (lf 53332690001951) (lf 53332690001951)) (lf 3162407)) (node (node (lf 121506840682645) (lf 8855301941074556616748) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 8781370837496880168982) (lf 135805324288199) (lf 135805324288199)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 9150566944242804670516) (lf 15637815463) (lf 15637815463)) (node (lf 12396644407632502292496) (lf 1130488178797658132) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1085498367919390896)) (node (node (lf 14161191059) (lf 918817893981454360) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 918839882200645690) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 1130514568285077542) (lf 66526426882073) (lf 66526426882073)) (lf 3187075)) (node (node (lf 2214797321) (lf 8043744272225569259548) (lf 2214797321) (lf 2214797321)) (node (lf 11584834534455803985946) (lf 116561923440716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1585320401457315920) (lf 8191327221019652587528) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260721)) (node (node (lf 1318945) (lf 8855392013067104190508) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1117010363385987158) (lf 1630279) (lf 1630279)) (node (lf 197919610052710) (lf 8781541981979301953572) (lf 197919610052710) (lf 197919610052710)) (lf 3514795))) (node (node (node (lf 10201669764) (lf 6346382606463792283672) (lf 10201669764) (lf 10201669764)) (node (lf 10994736873683535806474) (lf 1116992771199549494) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14295916739) (lf 1130496975025029142) (lf 14295916739) (lf 14295916739)) (lf 1728691)) (node (node (lf 117108525670547) (lf 7084324429206577840156) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 112157300195386) (lf 3557187605) (lf 3557187605)) (node (lf 1117012018962530456) (lf 1130511270421233712) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3293449)) (node (node (lf 972861642219094152) (lf 7896017206044386557996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 126458199326806) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 8559955859918876213260) (lf 7181492323) (lf 7181492323)) (lf 3244351)) (node (node (lf 123158188531868) (lf 100067638165556) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979607107) (lf 1080990361923174502) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 8191327255104513048646) (lf 61030076801099) (lf 61030076801099)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 7822284277342989189172) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531337228) (lf 1130494775062216712) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 62129856929895)) (node (node (lf 139275) (lf 8043591147639215128600) (lf 139275) (lf 139275)) (node (lf 1062944631225090188) (lf 8043699250522946633782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 1130522264061280282) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 7896026204447548293148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 131954281152576) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 1130517868833275972) (lf 14832853197) (lf 14832853197)) (lf 3244315)) (node (node (lf 18143888236557) (lf 981879282807029804) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624206496) (lf 8855392030659290234956) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616103) (lf 8781343814799604269076) (lf 61029942616103) (lf 61029942616103)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 10200743947) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 136351522422836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 112160387203096) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 8855419040162426601526) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571270) (lf 1130496975964553252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056429)) (node (node (lf 13745439023113) (lf 864776897476165660) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606745) (lf 8486484164185122619456) (lf 8120606745) (lf 8120606745)) (node (lf 6376087583) (lf 1071971068376105040) (lf 6376087583) (lf 6376087583)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 117659287601196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 8781623039076013375510) (lf 127008828350631) (lf 127008828350631)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 13690830855) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 1080962874132480052) (lf 15637717129) (lf 15637717129)) (node (lf 132506252353741) (lf 1130496974890811412) (lf 132506252353741) (lf 132506252353741)) (lf 811091)) (node (node (lf 12013756563) (lf 9150539907251877609496) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1035933474257109050) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 1130531060959739942) (lf 66526963769369) (lf 66526963769369)) (lf 3260675)) (node (node (lf 88520954929301) (lf 981870487788011548) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094124077) (lf 13691076684) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179345) (lf 5903624713299868942348) (lf 123710025179345) (lf 123710025179345)) (lf 3391797)) (node (node (lf 53330676293657) (lf 981879283881033772) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736550504384708614) (lf 8855446081551400173658) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 8560262118987189125158) (lf 16175145191) (lf 16175145191)) (lf 3228009))) (node (node (node (lf 614411) (lf 8855139800492854706200) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1130514567211335702) (lf 14430134419) (lf 14430134419)) (lf 958517)) (node (node (lf 117108525703317) (lf 8043555121041219354652) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 1035947767908483130) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909905947) (lf 1130522265537675312) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 32437673631771) (lf 810742498040643628) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732417495893935570974) (lf 123159932829786) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504007363) (lf 6125012663782550487052) (lf 15504007363) (lf 15504007363)) (lf 3375425)) (node (node (lf 2885984291) (lf 8043600170231632674868) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 137998105485324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475754) (lf 8781623070961850581072) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 1417381) (lf 8486367063997741006900) (lf 1417381) (lf 1417381)) (node (lf 121509793849541) (lf 1130512367248523272) (lf 121509793849541) (lf 121509793849541)) (lf 7584211023)) (node (node (lf 253963) (lf 7084369463003828371480) (lf 253963) (lf 253963)) (node (lf 1564849) (lf 9150503894947532996662) (lf 1564849) (lf 1564849)) (node (lf 47834326425623) (lf 1130493677161185312) (lf 47834326425623) (lf 47834326425623)) (lf 8121147481)) (node (node (lf 84023517546408279781031942) (lf 9150404801462079504412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 918839884214009920) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 1130517868967493702) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 10478020867438799962124) (lf 1080958476085575724) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5033730115) (lf 1080976068272013388) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 7969714097152671875092) (lf 56631493189671) (lf 56631493189671)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 94561892663303) (lf 2483200005) (lf 2483200005)) (node (lf 1892519) (lf 8486457135990288580660) (lf 1892519) (lf 1892519)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (lf 13577312605488510992432)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (node (lf 1369155863667154960) (lf 9150593966940080570422) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9076798002144061472918) (lf 1130514568150859812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986864223)) (node (node (lf 48930482233367) (lf 119857237147676) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638710399019) (lf 8855446067257749012544) (lf 34638710399019) (lf 34638710399019)) (node (lf 15034212570) (lf 1130534363252768862) (lf 15034212570) (lf 15034212570)) (lf 3244331)) (node (node (lf 4228128799) (lf 11543593004) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 8855419057754612645974) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 7969714100451206758426) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 1044931881714614408) (lf 12214288438) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16107962577) (lf 1130514567077117972) (lf 16107962577) (lf 16107962577)) (lf 2023651)) (node (node (lf 46731190542357) (lf 8855419023669752184856) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 14227767354) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 1130512369530224682) (lf 123709622509721) (lf 123709622509721)) (lf 3350935)) (node (node (lf 119307280507017) (lf 9150620974244193681436) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 119860995244116) (lf 4362575901) (lf 4362575901)) (node (lf 123709890896033) (lf 6493920523659648335884) (lf 123709890896033) (lf 123709890896033)) (lf 3211577)) (node (node (lf 87046201075363972919787536) (lf 1035922479409578028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14362927298) (lf 9150621008329054142554) (lf 14362927298) (lf 14362927298)) (node (lf 16712016103) (lf 7969849220534656024624) (lf 16712016103) (lf 16712016103)) (lf 3391851))) (node (node (node (lf 80999653353768227677749252) (lf 7527046284777389129752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 864791191127326774) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (lf 8121147479)) (node (node (lf 99516339626117) (lf 9150359765465805717532) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517749035156) (lf 126450951569466) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224275482) (lf 1130511271360757822) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 7084369473998944649260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592317) (lf 136354072559706) (lf 4362592317) (lf 4362592317)) (node (lf 15637979301) (lf 6493974566855176880140) (lf 15637979301) (lf 15637979301)) (lf 3178821)) (node (node (lf 11208532131) (lf 8855256909476329340980) (lf 11208532131) (lf 11208532131)) (node (lf 13691871426) (lf 138000521404464) (lf 13691871426) (lf 13691871426)) (node (lf 7315742797) (lf 8781695136252470034526) (lf 7315742797) (lf 7315742797)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 112162266251316) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132676) (lf 1130525561388253192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759)) (node (node (lf 1140957193) (lf 864774695634288664) (lf 1140957193) (lf 1140957193)) (node (lf 1958059) (lf 954863183674900534) (lf 1958059) (lf 1958059)) (node (lf 103367511432038939215151126) (lf 1130507970812559392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712122600)) (node (node (lf 118209782145171) (lf 954848888547131420) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 8855392024062220468288) (lf 4362526773) (lf 4362526773)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 88521223397517) (lf 7822284272944942678060) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644392003) (lf 8265105231896812109908) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798918) (lf 8781695095570539806740) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 8486466143189543338036) (lf 11879637157) (lf 11879637157)) (node (lf 1712209) (lf 1130522263121756172) (lf 1712209) (lf 1712209)) (lf 132507057856721)) (node (node (lf 5570256915) (lf 136349643374616) (lf 5570256915) (lf 5570256915)) (node (lf 1974449) (lf 1080963973644107830) (lf 1974449) (lf 1974449)) (node (lf 66526426882133) (lf 1130500274633703462) (lf 66526426882133) (lf 66526426882133)) (lf 210014640652382)) (node (node (lf 18143619751945) (lf 136349911810076) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 9150620994035402981440) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 7969669054559328321544) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)) (node (node (lf 6375596059) (lf 918828889097732140) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 8855446079352376918102) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 7969849211738563002400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457))) (node (node (node (lf 1188959098322862084) (lf 1035945568885194763) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 1008906378532044854) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1130488178931875862) (lf 6107619411) (lf 6107619411)) (lf 2056403)) (node (node (lf 86321931657363) (lf 1116976278525526040) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 15435874362) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 1130525563669954602) (lf 136903762026649) (lf 136903762026649)) (lf 3178761)) (node (node (lf 119307817394313) (lf 7084360466799689891884) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 7453151215494289850380) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359035)) (node (node (lf 123708011454617) (lf 1116987273641803820) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 1035951066711900256) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 8191327250706466537534) (lf 16712081641) (lf 16712081641)) (lf 3244399))) (node (node (node (lf 112710479093893) (lf 774702705905336344) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 116560447045686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486509076) (lf 1130494776270176282) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 974903)) (node (node (lf 7822122132367603810436) (lf 98966515908636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309031) (lf 136347495776314) (lf 4228309031) (lf 4228309031)) (node (lf 122610245001371) (lf 972881980969123902) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 85232590957989897410068490) (lf 7896026213243641315372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 136354475212896) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757540286628) (lf 8781388846397831544844) (lf 129757540286628) (lf 129757540286628)) (lf 3211591)) (node (node (lf 11476983971) (lf 981883680853540916) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 138003608412254) (lf 1679437) (lf 1679437)) (lf 7315497005) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 1315079680977813508) (lf 1116991671687921716) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12249124497688531386436) (lf 1130488177992351752) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1941677)) (node (node (lf 112161729912964) (lf 7527082313574408159256) (lf 112161729912964) (lf 112161729912964)) (node (lf 792728653582860428) (lf 12214681654) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972894631594852500) (lf 1130512368456482842) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712130775)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 123158187999296) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956382669815962) (lf 1130534361105285182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277079)) (node (node (lf 14631002258) (lf 864785690750566444) (lf 14631002258) (lf 14631002258)) (node (lf 106115624206496) (lf 16643981418) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273482279) (lf 6125012668180596998164) (lf 57731273482279) (lf 57731273482279)) (lf 3162443))) (node (node (node (lf 106663500726404) (lf 810731499300257799) (lf 106663500726404) (lf 106663500726404)) (node (lf 1324087979878400006) (lf 126455917625396) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854109071898083468) (lf 1130485979237498892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946225)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 9150548930943806783542) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1130525562998865952) (lf 118211661586583) (lf 118211661586583)) (lf 958525)) (node (node (lf 117659959222418) (lf 7822284264148849655836) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120623129) (lf 8855401031261475225664) (lf 8120623129) (lf 8120623129)) (node (lf 6510338079) (lf 1130534361910591562) (lf 6510338079) (lf 6510338079)) (lf 3211559)) (node (node (lf 720662262378037388) (lf 9150449846254446313516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 8855446078252865290324) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8781388851895389683734) (lf 128108608413863) (lf 128108608413863)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 8855446060660679245876) (lf 15637733513) (lf 15637733513)) (node (lf 12396716465226540220432) (lf 1130491477332590612) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1085498367650955440)) (node (node (lf 10403111059) (lf 8855355973274968883224) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 954868679756480570) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1130517866820010022) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 48930482233353) (lf 963856089278496796) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584825526706189451290) (lf 117661435084876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401457315872) (lf 8781623031379431981064) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309873)) (node (node (lf 53328528793629) (lf 9150539918246993887276) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687883331) (lf 9150666042126304673878) (lf 56630687883331) (lf 56630687883331)) (node (lf 197920146923622) (lf 8781587017975575740452) (lf 197920146923622) (lf 197920146923622)) (lf 3408231))) (node (node (node (lf 106507) (lf 6641530511643681980440) (lf 106507) (lf 106507)) (node (lf 10994736881380184383498) (lf 105565330604086) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916691) (lf 1130500273559961622) (lf 14295916691) (lf 14295916691)) (lf 1126035161941164210)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074917) (lf 1035944469373550650) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867454570648) (lf 1130512369932877872) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326217)) (node (node (lf 972865490711134344) (lf 8043591158634331406380) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362592287) (lf 14362165334) (lf 4362592287) (lf 4362592287)) (node (lf 1892579) (lf 8781316788803793485836) (lf 1892579) (lf 1892579)) (lf 3277119)) (node (node (lf 123158188531864) (lf 7527091336166825705524) (lf 123158188531864) (lf 123158188531864)) (node (lf 99739700883462732043010058) (lf 1117019159479009382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 8560289158177139441734) (lf 61030076604459) (lf 61030076604459)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 7896071253637961613364) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (lf 7584211051)) (node (node (lf 139271) (lf 8855247886883911794712) (lf 139271) (lf 139271)) (node (lf 1062946280693858444) (lf 8265060179407863906358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 8486322014807327686684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 136352327729216) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 1130525565414785092) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 15944730714125) (lf 1008900880973905964) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953452704) (lf 9150539935839179931724) (lf 12953452704) (lf 12953452704)) (node (lf 65427989127207) (lf 6125039689778361270292) (lf 65427989127207) (lf 65427989127207)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 1008889885857349639) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 918833287144243252) (lf 12282290339) (lf 12282290339)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (lf 62129722695761)) (node (node (lf 5436219409) (lf 116558433779736) (lf 5436219409) (lf 5436219409)) (node (lf 1369129474381414416) (lf 9150566945342316298294) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8191327264458147414166) (lf 1130500274499485732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056413)) (node (node (lf 1677910037) (lf 9150449837458353291292) (lf 1677910037) (lf 1677910037)) (node (lf 8120705049) (lf 981890278997311552) (lf 8120705049) (lf 8120705049)) (node (lf 123710025195735) (lf 1130534362313244752) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 990879889489035404) (lf 119858310889516) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 1080980466318524500) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 6125039693076896153626) (lf 135805726941383) (lf 135805726941383)) (lf 3490135))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (node (lf 15637815433) (lf 1116991671688314932) (lf 15637815433) (lf 15637815433)) (node (lf 131956429430988) (lf 1130500273425743892) (lf 131956429430988) (lf 131956429430988)) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 963853890255241240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 105560230330426) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 1130534359494672422) (lf 123709622509781) (lf 123709622509781)) (lf 3285391)) (node (node (lf 84122774184073) (lf 9150566931048665137180) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 131955086458956) (lf 4094124061) (lf 4094124061)) (node (lf 123710025179297) (lf 6051198665889813790732) (lf 123710025179297) (lf 123710025179297)) (lf 3424565)) (node (node (lf 87045020344130017658339344) (lf 8855419034664868462636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736550504854511622) (lf 9150593986731289870426) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1908967) (lf 7969786166841337839658) (lf 1908967) (lf 1908967)) (lf 3309929))) (node (node (node (lf 1155085) (lf 9150287705672744402968) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8043645207327418089526) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1130517865746268182) (lf 14698569923) (lf 14698569923)) (lf 2023543)) (node (node (lf 99516071190661) (lf 8486276978811053899804) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 119853881704506) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1130525564072607792) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 50029725442067) (lf 8855247897879028072492) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575607) (lf 126458467762266) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 7010456379322219577356) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 2886000675) (lf 8264961099116549947444) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 137999447662624) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164705535279146) (lf 8560289168072744091736) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539313)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 864790091615698996) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (lf 7449960551)) (node (node (lf 647179) (lf 100065759117336) (lf 647179) (lf 647179)) (node (lf 1958065) (lf 8043735279319965663286) (lf 1958065) (lf 1958065)) (node (lf 52232641372183) (lf 1130494776672829472) (lf 52232641372183) (lf 52232641372183)) (lf 8121032793)) (node (node (lf 100615582834835) (lf 864776894657544220) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 8855355995265201438784) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 1130522267014070342) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 10478020865789331144716) (lf 1116987273641410604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033746499) (lf 1117004865827848268) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 7674755343157132083220) (lf 65428391780423) (lf 65428391780423)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 864785690750451719) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 8855392017465150701620) (lf 15503646887) (lf 15503646887)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (node (lf 1450157) (lf 1035927976967716918) (lf 1450157) (lf 1450157)) (node (lf 9076798001593970114710) (lf 1130525563267301412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986864191)) (node (node (lf 1677910025) (lf 123155772080156) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399003) (lf 9150593972437638709312) (lf 34638710399003) (lf 34638710399003)) (node (lf 15034212566) (lf 1130534363923857512) (lf 15034212566) (lf 15034212566)) (lf 3260715)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 9150566962934502342742) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 8781370839695903424538) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473755))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 127554490237064) (lf 918834384642457654) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728595) (lf 1130517865612050452) (lf 1728595) (lf 1728595)) (lf 2023635)) (node (node (lf 46732801155093) (lf 9150566928849641881624) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 14362001466) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043033) (lf 1130514568553513002) (lf 136903762043033) (lf 136903762043033)) (lf 3482023)) (node (node (lf 88520954912905) (lf 1116978477548781596) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074925) (lf 123159530176596) (lf 4094074925) (lf 4094074925)) (node (lf 123709622460577) (lf 7010429357724455305228) (lf 123709622460577) (lf 123709622460577)) (lf 3227961)) (node (node (lf 106113677893785) (lf 8855473077860397006892) (lf 106113677893785) (lf 106113677893785)) (node (lf 15436669122) (lf 1080983764853407834) (lf 15436669122) (lf 15436669122)) (node (lf 16712081641) (lf 8191327243009885143088) (lf 16712081641) (lf 16712081641)) (lf 3441003))) (node (node (node (lf 81000833945388945089052676) (lf 7822194189957278826520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8855301946572114755638) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 1130534358420930582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147447)) (node (node (lf 117110136348821) (lf 6715425576528734748700) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148048020) (lf 1080990361923141690) (lf 12148048020) (lf 12148048020)) (node (lf 1558295504352788506) (lf 1130512370872401982) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 100067101294636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356260913) (lf 126458870415456) (lf 35738356260913) (lf 35738356260913)) (node (lf 129757943185604) (lf 7010483400919983849484) (lf 129757943185604) (lf 129757943185604)) (lf 3195205)) (node (node (lf 11476967587) (lf 864790088797077556) (lf 11476967587) (lf 11476967587)) (node (lf 14631403723) (lf 138001460928574) (lf 14631403723) (lf 14631403723)) (lf 7315742765) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 116560312827956) (lf 12148121765) (lf 12148121765)) (node (lf 8117504253868195217548) (lf 1130531058946473992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13503521126143666995278)) (node (node (lf 2214731789) (lf 10201022488) (lf 2214731789) (lf 2214731789)) (node (lf 1564839) (lf 8855392018564662329398) (lf 1564839) (lf 1564839)) (node (lf 122610110881991) (lf 1130512368859136032) (lf 122610110881991) (lf 122610110881991)) (lf 16712122584)) (node (node (lf 100065759912082) (lf 981870486714007580) (lf 100065759912082) (lf 100065759912082)) (node (lf 3691421721) (lf 9150539929242110165056) (lf 3691421721) (lf 3691421721)) (node (lf 53332690034775) (lf 1130517869235929162) (lf 53332690034775) (lf 53332690034775)) (lf 3277089)) (node (node (lf 86322065875085) (lf 8043645201829859950636) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 8855401042256591503444) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 8781343815899115896854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 8855401024664405458996) (lf 11208532105) (lf 11208532105)) (node (lf 53331750412365) (lf 1130525561656688652) (lf 53331750412365) (lf 53331750412365)) (lf 132506789224625)) (node (node (lf 10134659219) (lf 7822338305145354944536) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1116992771199942710) (lf 16174817457) (lf 16174817457)) (node (lf 48934106603545) (lf 1130507971215212582) (lf 48934106603545) (lf 48934106603545)) (lf 210014640652350)) (node (node (lf 2214797333) (lf 9150503880653881835548) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 1080969471202246720) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 7969714090555602108424) (lf 53332690018337) (lf 53332690018337)) (lf 3178801)) (node (node (lf 4228112407) (lf 8855355984270085161004) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 9150593984532266614870) (lf 13758931077) (lf 13758931077)) (node (lf 9076870067985174806694) (lf 8781505950983259668512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 1188963496369373188) (lf 119853881704455) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831877675) (lf 1035927976698921014) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 1130491477466808342) (lf 5839151123) (lf 5839151123)) (lf 2056371)) (node (node (lf 99516071190675) (lf 9150666008041444212760) (lf 99516071190675) (lf 99516071190675)) (node (lf 819754100241744018) (lf 16107044922) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930329) (lf 1130531061228175402) (lf 136904298930329) (lf 136904298930329)) (lf 3211529)) (node (node (lf 720660063086346376) (lf 98967589650476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244535) (lf 136353669906516) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976446263456) (lf 7674512144379207122956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391803)) (node (node (lf 105563922071704) (lf 9150666019036560490540) (lf 105563922071704) (lf 105563922071704)) (node (lf 50033081294923) (lf 9150621011627589025888) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030211084363) (lf 8560262132181328658494) (lf 61030211084363) (lf 61030211084363)) (lf 3285391))) (node (node (node (lf 112711552835717) (lf 9150359763266782461976) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1130496975293464602) (lf 119311307415701) (lf 119311307415701)) (lf 7986798679)) (node (node (lf 7822230220957885309074) (lf 8855247889082935050268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228309015) (lf 112163071557696) (lf 4228309015) (lf 4228309015)) (node (lf 9224371956933029675210) (lf 1130522266477199422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 120407060603027) (lf 8486322023603420708908) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575905) (lf 15435907174) (lf 4362575905) (lf 4362575905)) (node (lf 129757942939812) (lf 7969759128750899150860) (lf 129757942939812) (lf 129757942939812)) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 1008905279020417076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 138004682154094) (lf 44535388921925) (lf 44535388921925)) (lf 1974509) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p34461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1440dc8ec3021a1c0c38286c90d961c2c37a817701361e3473b8d271a6a10a4753400b811e1b6c14d8ce11d060a546798273188209bc65c80450106021c1fe806b0d4a002c3c68d2709de34d470c8d2f1142123446784ab1a39233e214839700aa0f243bd86c50dba1e64223863100c234dc1268c2091431a9429c478d87fa1a947238417082634746888d2f00aa10ac1c9817b1a6a14d429c853b091a38a228fc8070ef505ee2158055037a026c37886f50d8a1b2c3cc877f088a147c1e4400b99e609cc62081a318b602d403586a50016349c72384131a3a34bc02a842b02f634d40de81770e1f026c38588090de505ee352853503b222ca005ccf304e631040d18c5b016a0ff403586ad0d4a233c69786450852002c74b8d3511421e34367870f02f6097c4698bd703ae0aa459748a180d61a941f583e704be0e5c4508d1d03b238fa005c1770e161c3c36486cf0de61e3404d800b07cd233e1fe86a51c32106c69a8d111cee06f4751408f9d060a5467986db0536338435288cf1a4e02bc6978e191a6a023c2778c770d5a1a94679826f0556029c65c8c21049a054432188d4919f1b6c14d8ce10d4a0a5467983f704e602bc754408f8a3a02440478e830db60a6c670806b0d4a197432981071cf63b0c08687030d921c2c0ba817704be13bc6938e471a3a12dc24b8947119e07642908bba9d870c0414f8cce9d470e540bb83e70e1e1f7c3c64e9581563b2a741cca91d2a3a0c7684e958536338475f8ec3061a333c0f7805305f232a474a806b025204fc0a48c5b1a6202fc09084a11a6a39dc762809b1d461be2768c29b19c23afc761830d199e07bc17c8ca91d2a3b147668ecf852a33ca766c0530702089c0e78725100e1c6a765c1cf1d93026c763ce890e353b167618ca90d5e027c0528c41184200ec74d80830352053c0324ec39d7e197c3298e9e9d0706247608e8319253b0635281829d7f0dc475ec295071d3aee05f811e9d73043475bc2271d6b1c1c3ef872a9d67043402c87011d63201c36e4eaf80763ab60a880649d57104c1fb4ea99a5e104c6204e7b816202dc73d4ea79c3234ba752c70903de3a8e1138ea18da61cb274fc29f062d1f5640787d49d3b1cb404d86d30df13a6e3528e849d33386469a4e958d4a06c40d98e949ca707bc11348ed9d2e14d469a46db8d4a1b6c1b88373053e0a5414d8ccf19e6338402981ef00d6394c04882af0e7e1b1439882631d2e34d429a8e99192605cc0d8816d1952076c4764e998d4a060c0c381db018e32a40d98c769d2f1a940e081bd1d2b31dc6498e85818e061a729c3730d4a3a146548e871a5e386469a8e771d1e02840538c411842394c749c0831d23075c0324e8f855e3a3604d8e8b8e7e3a2640386f09d0f1a9405782af0e7e1b14378809b085210ac7304e858d4a02ac157873f0e8a1b1436786f10e3e026c73b8d350a6a14ec0e981891d06060c6494e838312062c0c68c5b18823a0602180829cef1a9421b84331cc334747238d268db71b6c32985db0d391fae31a86d78dae1faa36dc6db1372170473084b906ba381a729c6ad0cb600fc020857c9c0f19c435f89af9c0e1a6236dce6109721ab4352865b06ba15dc4dc8e53136e190421e8e17135e26d4693867107c21afc4d48819089a1b6c4d887bd0a421512729cd370cb6194c2e189b31ca616da730ce771cc226e273dce7d1925398673d8e831a621abc352865f0cba3a0443981171cfa324c4d689af131212f40b889ab1cc2239a741c65f02363a0a20ec43d08393a0e4398e81865a257c73fc21905e139f635281869cf739e41868d310d2e34dc356865b046e09042be8e1b18ee34c432e86530966347424989ac9cf3197c32983169cef194c34f4e758a2e120a36cc6d9100907260e485469ce7046c18b419382e2064a738c6710d811d36407874c9cdf0b541794e6d8d121a7a733ce670a8d39ae34384d70d3d39a633e86c09ccf1e8c40787be9ccb11842688e638a32398607684849cbf116c23c47f58fea19423d2c8010f493976342869c9cb71e8434dc81b0f6117462e8869a9cb3076c2b047ab90361eaa3a7c8010e9d395e085849c9cab196c7074e538b8608dc4d94e518a8a1f063ff88010f81393e2bb86b10905393600d80230785392e28881e09c930e9c1f94e47874e0fea722c2b31c871c94720c8070e7d38fe25585309c7b0f5c34583d49c77055c03247818f0216963ef87068b430f5c0fdc5a10b4a199a0fcc1f903f6199a257c68b07ae12ba71cc15103bd38de32082970c9138d634286a09c6710a422442ef80460e8c1d2810305de199a718c15103c138be0ae80649c5b13ac70c8e209c57154422a4e2987921114713c77b1c4b201c3cc44b5896a195c2574e238aaa1aca710cc1709de307270fc2190afd387625884af0d16386a70bc3a11c2d386e1cf83d69c33154429a4e17881e0fca70ac46b08da1994709c2f11c23088c10880269c1f146c3594e0d89e61aac3d88e0b9036202a39ec6ab0e7a1fb44094e098a261aca27cc52b09f210d435e44f787c213da703c7fb1c0b206c40c4e039c062e9c25e8bbc9c0713042638b9e9c0311942338026949b38042fb82191499380610a821912dd37fe2fd82a90c7137f6167835f06920d02203c5f9080d37ee58184c1160d37e653f8df789822a0a34cc6690d31) (ReplayFast.packedGroup 6 0x32f443d8e79011a1b3c14d8cd116e200ec75f8ceb015a3ab464d4eff872e0f2a75fc03b03de3a6c6408ebf0e4e1cb436486d31dfe1e0c6778f059dee014c3528eab19d214e477c848d1e07339c780c59b1ddf0e5c1e84ebf9dde0be47568ebe96e332f414d8cd103de3a6c640808d00a61a9460880a50152326c6758e1904a233bc0228eff0d921c9c114859b19ce391c67485e709de2dc277fcef70e661e247558ce90bce13bc13283eb04da3bf61fe80869d571a9475546cf9cf2024443d829f197a014c633829b19a207bc77e8c11014a326c74183011902089c05b872b0d9e1c1c09b810c9dfb0a7c65e887b053633440f78c671cf20244029803b1d520c04741822719021cac05b86cf0e0e0434779c12900c93bb612f8af69d53197c3298317071e0dc273cc87b053e32f40058ea9053633447768e791df93bb60f78ef700a61a9474d8c811dda08a42c0859b19ce391c7798ce90136179c37986c90f123be467784ef07da0e441eb4ef98d4a3392776ce9b19023bdc02986a50e521cb436586d30dea1e0c04d8ef9037a326c6778e191dda33aa754c06b1d513bf66338ef700a6026c37a86cb0e520c04777c0531ca63aa614d8cd09cf33be4754897f9d06326a43dc00b1dee0a7c65e80530d4a30cc14d806719a239e41b8887b12fe026c77c8c9b1dde319c75481c11d8233bc77dc1db0a693bbe0f780530d4a3a6c7798c8119ce06f42cd8cef045238647778cea9df306c40d98c811d36319a779c6a51d3632040de8cef19cb12ac29c497f83de019c02986a50de21bcc37a86c50d921b2c36e87330e52394c114858d0b3633c46738e4719d2179c1328277195e09346088301005601646338129029604942518cec90f739e41b8808f05363344619829f197a002c3568653013e028c04e8c9b19d63044779887b049a00fc34e864319e238bc2c68ced0d2e2f9c3078be890f730cc32f82f1195e09dc6728ce70b3625fc4b58301063e319c0a8887a99cb30cc35786ad0d4a391c70d8ce919ca10942f3840313793bce35786ad0d4a196c32985b70b7e174c723845508a607742128ef18082019273cc29f00163bc46758cbd053633440f7805305f2089c39486cb0dea30cc0338ef70cbe194c73c809b013e326c77983169def1a9421a84391deb33a47238ce69de730cc03386a51c3233bc21d809b013a30441b78e9b0d5e38e471d81ac9cf31a9473c8e9b190206f40d88cef1c32326a778ccbd053633440f7805305f2089c39486cb0dea30cc03380a3085e026c73c8e9b190206f46778eef8e5a1b4c3c18eed885e014c3528539091a12ac673859b079d275e4eb861713b53bae028802b013a04dc7144e3b807a38ea004c06b04e602840044ee99c8e3462773c6a5085e10ec66c8e1919b93b9605880b71cfa31fa771cc871c8e3222770c051014e04dc04d86f10dea1b1436586dd0e0a3b7e02c800302193b7603a82af1db71bac76cc8090e813b5e531898304be2af2765cecb01353b563fc87049da702ac1c08e8e9da31c14767c7f90de93b2e37b85a502191d1e36987469d8b3b1464781c118b93b160dc81bd18e53b0e00383ca80131a941578e8f0e7e002402880550d8a319463587311c8e09942f38c6c9d7301a40358c7e9d6302bc0538c189d5332040dc8c669d4731fc0dc8c649d33068c7404e9780a20bac0978331021a3a1c3a94e898f120fa2743c8070e0138a602c8bbb8136243674486dc91db186c04d41419c860aba005cecf0282002c35682a705360a2246ac4ad02411b6e029809b1d1e1bd41b986cb06e21ca417c822682830a7c66788d50db6002c1418cf317763084053828119c2333c0f78053121a01ac13686a5028238a41b8837303ba23b471f4e29999e014c32f865305f20c5c1138e291cf73ac43924e3f8d4a38fa0a0c0a703123b04649806b0d4a077c0a083730d8a1cc4131816d1c7f3a1c7478d2f1cee3a625ddc6db00160a046708ccf03de24340c48ec1192601145dd806500a604a40a88c771cf60c040dc8eb89777333c46ac8d51951243674b81290db62eec6548e83192638fc17c890d1842013c005828119c23a8c36287010e4a394c667830d18ee39ec753c1b902193a8e74b8e3f0db6002c1418cf3121a30840538bbb1952197c32986dd1c523a7a74bce3f05f21b6c005828319e62434610804f177632a41408ce104da0a7c6678e530e4a1b140a04e83833a3b020a0c0a7009e1b7439f82af06e6077c0d181409c7f1b6c005828319e6243461080a7009e2eec654828119c209b41b88373053e333c0f782af0e7e1d0c36286cb0e4a1b84113830118ee38a408f80bf0283316c016814100b138a60278129029a01640168c5a921b2eec65486db008a1a9432e8653047e333c714837100ca05440eb815d03ba31dc6988535060234d42588491121938a636d8045177632a411f865f0ca63ab418b4bbb853e2354667494787020aba46ac6db00160a0467081ef00a60a0c67980ab038a09b475f838105f20abc7218226919f201c39248a190121c2a36dc00b052a023e356829b0515002e14d8ce11d060a5467986db04e631041378cb9008a020c0d18c5b033a324c04781890015023e022812902820194610400b8db60a6c6708e83052a33cc1398c4104de32e402280830346316c043806b0d4a02d4047800b18ee)) (q (ReplayFast.packedGroup 6 0x264c36282890426184c39f8a0306a20ac2705c6f10e62099413381ed02e632ac04d824d014e30325fcc00b0ba63a6c75c816d011a0d742cc859b1d123b3c13a82711e2e2fe477c8bfc8fe319443558e0b0fe13c6e3788731013605cc1344f179e1a1b02789c6691ce23c363558e0b10312dc635686a516e13bf668a8ef91a553bb661b8ef9187d38b67168c089d9f07bc02985e71d5f099439887330d8a1b2439f87271ca60be41b883730c260ac2744c16d0016174c2f38e318d5a1a942778b718c2627545eb481190221aaa2e9ce9b1d7205b4005808d053e1a9465d8c7f00a6166c66a8e471df22dc466b8cdd086a06f4277809b0de21bcc37a86c50d921b2c39f87890e52174c1138bcb85f20dc41b986130569174e352859b19aa391c66b8435002e185c1f64261808a020a0b6ce9b0016023414f86a502da391c77c8261053632ec66e8c7f19ae10ec0368b7100a63be466e81bd0ba6026c74786f506e61b2c1b8872905f208aa5b8c0ab014e028464c8c0f1d5e30c22e9cef919ba13bc0de806d00a63a6c13685d30136029c0508c0f186223be78f8f228ba709b403680530de61bd436486cb0e161e2439482290026005c0bb83e703120ff40398089186109860b68ef91d36002c046829f04c21b6c2f3886118fa174c665486180d6014c0f786cf04ca1c9c42fc8090e65174e005829f011a05b413086db0bce10d412e806b0d5a1a9432d8653037a13bc42f8bd1139a16dc2ea85d30512084c5ec8bd7148621841958e8e90c31a941568b2f06420dbc55546db80d63be43528e471d3632246628d23037a07bc21d86db0156029c0508ca1182e3abc61c426180d63be43528e471d3609b4137827304c2189431682a9055621846448cc51a4606f402986cf08763a7246acecf0e51218635284350bce2184477805311aa217a477c4350bce218403586a51e1a23bc36587290d9e331c63e8cab09de011422a8b2f0106275e0ed838e91df1a9437a809b037a149c0db852d18f62f2c63c8b2f008a076c041486180d630fc65b8ccb1a56011402980870d9e0ff420d87271a1e1b241ca8e8884c33be474d8261086a179c30f87dd0d961ca44308ccb10c7014c36748618d5a1a9443186430ba621844778bd090c71a944318bd711df1b3c46ac4ef18f90986139826f04da01ac77c86a51c8e30e46628cb51a46014c367804508761c9c39486c90d961c2c37a87dd0c3e097c3528e471d3632240418ef90312348c21d81bd013605d405580b519423a6462a416d9d36002c046829f0d5a196c32985bf02da235413089d311de27562ec864293a709bc136806b1cf21a943168f2105520aac12f8b3917a2274c30a8eab13aa026c0b9852d191e38641c749d580d639e437986f50d921b2c3c487290d9e330c6628cab072e0fa40228efc93a701ac73c8cc71a2a322c36784391e2e1ca2477ceed17c90986356816d04ba254c46a816d00d60a7c329865b0b7e3a6c046800b0d5a1a944e5899113aa275c13085e70c3619147558cc5191205cc0b886db11de02ac0538f1f1c5a328246ac16d00d60a7c73c86530cb616fc74d800b011a1abc35686a5011e23540d58b711e2609cc05089cb132227544eb88ef04c219140b88e3118fa31e44e981c70db53c4e0358c2f185230ac36780ab03623a72718c6a5139626444ea89d711de179c226817107ee32225b8c6a5085e10ec21c8f19186e345468c83f704e614d422689d691ab023400586a511aa2dc4217843b0872345470c8d1891ab3a6c352865d0ca602bc05380a11876300470c81511e3e0194718801b0aae23525b8c08f02da0a7c329865b0b7e3a6c046800b1e262dc24ebc9d50c1e275a789ce791d361a9470c8f0d04e626ca786c06b185e30a461f8f130d9d05b614f8e79001602340b6829b197633546078439014e3c3478d8c309e4f026c03b8f258de2201c3744f0d82da3c324a9c215051105b614d829f1cf2194c32d85bf1d36002c04686ad1d7232ec63f8cd508723c7c0b689530c8609341448cad03d608a439286c50e7e3c8c61880a104f20aca791c03b010505b635686a50c56337c1268289195a07ac11487290d961bd4790816d0c1e25420b6c16d02e2026c15589ca9e43183c57a49538d4a2f4c57b817112a53c7e3578f1d00ca05440a781a89e3b1abc01d803d03593c6e0158ec300ba08a436e80170d8a1dec1e54f19886a10e46894f178d9605cc7874f158f0a026c36a86fa9d871c9439686c50da61b743c18ec29e1b0a7c14d8e790ca6196c2df8e9b0016023465d8cd5181e10e40538f0d1d56335c1cb83cb0ef61e0c36286d30dba1cb402e800504513c4e39481bd1e231b2c787c6f501353c3635686451d621a9475c8c7f19aa336460784390c5a2f4c57b81731e17026c37886f50d8a1b2c36e877f1d873b0c02e4f098ff21dfa783ccdf0d2e336a75fc72d0f761e0a5b8c06b1cf2194c32d85bf0d5a19145b88ebf0d9e1c9439486c50d961cfc37a8f070c5a34546458d2b087206f404d4f0797ca2bdc12f82b29d7f01ac6638c7d199610bc31681bd17ca2bdc04d825f0df21d1c1594e7980a601546614b7180d61a945b8842f0c5a2f945e98af704be0acc39f86c50de21c9404d86cf02e631f25b8c6a5198e345436784390e5a1b4c3c183cf10f7123429c46cf83de08a2046c29f0016) (ReplayFast.packedGroup 6 0x38b62a684b29c171a9466b8e4719a9346e35283f718ea0ff4015807699bf07bc2cd822c97e7014c729822b0b3633525b8c7f90e51243e096810c8dcf029c0508c008dc309e41398cac8db71c74369c7f90dc11b1602986e68ba7179c662452d8d4a10d421c816d998a391c661408f80a2026c7688114811b1a942e94009853e002c046816d011e14b40048cc48ba7123424b8539199500263528e47198610e4631805116e2197c32983171d520dc41b9829b0db632ec004806b185e026c75586f1198e1b14316873f056914b6296816d0016023414f86a50cbe196c3298053062e3aa41b8829b0ba6391c1fd85bf003e008c1c88e7d121e31ac63284390b361b3c39686d30f060f2a5f2c0af0135243e75c86a51c8e0dcc1808be519aa3a8c63f8ee70b363b845548a5f181e05c4748890e97cb014c72987250d8a1cfc52680af014231d42cd8a5f0c1e097c15845d3853e05b4754829b0ca6197c18b837106e6014c296808f001602343568c6d0ba60c040f782270e4a1b1439f8a43149a029c0508c17187209341448cde949b183c15a4a438d5a196c32986430b6e293469249d390361d72364c58d0b36346a296c16d053e197c329852d062e0dc2296c16d0a5a1b2414d8c648d9314b4047816d053e002c352865b0ca6174c72385bf0d920a6c65d46c98d4a391c32f8653062e0a6c5f28cd48ba70a6c66b452d811e05b4046829f0cbe194c03583171d5214b46368cc500a207bc1808e530e4e1b24399826504da09bc1398cb518723a64022808318aa075c5f9452d853e05b475486530cbe0c5c12e806b06e6023c005808d0d4a196c72383fb0b7e008c73e852d13a6318c2e98cc30db6093421c8e0b1819274e329865b0d4a391c2df865f062e097435689d30c8a10f47558e191d8a290c5f28c751a3210ec0044be58b362ade1808ab6948709746358c27087200224e9ca4318d6166c5f2886113a609cc6134a438ca6197c18b83010b1114b6329865f062e1ab4321858914860c042964c758d4a391c1fb8c3708263452521c6a5198a3334723862b1986162c5f248d38156029c60446d583d608a2365c7330b073b64159452d8d5a196c32986430b6e31d4315858d17c9023e2c1800b086a05b4046829f0d4a197c32983171d520dc41b9829b0d9631942f3808f0012309c7418c5d0daa09b41378c61008a020c0ed853518e613bc2968aaa8dab179c0368ecf10c114b6352865f03ae068c46982f3063e290a047c00b02da0a7c754829b0d9631942f386530cbe0c5c1b8808d0d4a1b547608e8303b6023c613853504e631cc29689cc8dab0244005816d053e3aa414d86cb18ca179c2c1843500da023435686a518ba3b1470c86450daa31ba365c29f02da3aa414d86530cbe0c5c1b88583011a002c35686a50d9606e40e083011c5a3a8c76285e71c321914645862d157938b63528e7d1d8203040ed81d70a6a337462c85e717e704bc44c46d58c5a1b52365c29f02da3aa414d86530cbe0c5c1b88373038a160c029800b086a0f74036808d0d4a0c047708bf31c62303c2f380091ca62aac60087291d061b2c60386f51c5a3ac404d4e319d520a6c329865f062e0dc41b984350d5a09341448cdf1c7638c42f38009130230b61378c2c9c633b946568e971899337e01d8e9297e71ab432d86530c8616dc2c485e719be2936315858d1571162655e8613156d160e005843500da05b4046829f0d5a1a9432f865b0ca62fcc631829b1976179c18b8ea906e20dcc2e986db1c1600246068c2f049a3a0c32185b7199a1a7463e862b17ca2f5c57d8beb157a16242c184f1067e0ce41908a4d0fe1382e02880a7026e026c7478eeb0de209b461786c51d321b7462586e7805a016236dc6a50372070463e8ccb1df63b022e9ccbb0d5a197c1448cab04a20bc4137896d13020c7c175887d02ae312a0b6c29b02d9165e662859b1a2505b60b68e9b00160a7c75c85d30b2e189c36d8cc50c2e1b9a5fccedb00f12f2e74682b28dcf0a7c0468b7100161a947238cc30b16333430986e696e302bc0508cc71d5630ba373c00b053e1a947238cc3087239e404686ad0dce0acc39f86c51c1627345eb808f1d561912373c6ad04e630bc755864517091b6e005829f1d3605b42cb86270ba63ae404686a500a616343738e471df21b6c6928d2304de10ec0de8cb5049a305c053809b0de21bd436286cb0e7e1ca45e58e528dcf002c2cd81ef00a6023468986e716e2099439887330d8a1b2439f87271ca60be41b8837305620abc31680a11a2a3aac61b4b718c2e002a373c00b0b36163468d808d0d5a09bc1398cb3186e093475586451a2a3ac4217862d0c2e1b560f780530d4a2f5c57d8f1b02e61b1404d873f0dea0ad436583730e520dc417c8e528c4f1a9463e8c890b36391c64345978ba63a6c75c816d0b02023414f800b086a179c2cb8c7d00a616342cd8c91190e189c136826f04e631ec614824d008a301c0538e1b07ae021c642839107fa00c41f4879100ba1b54373462783de014c75745978016174c2f384351d363ae40b6808d053e0d745fc8e3119963be473c8cc30b160e5c666859704ea189c5b882b30e7e1b143c38e0b07d92dc635280ab015e325c70c8cc68b2f3a6c75c85e71c62332c77c8cc30b2e162c73c8ccd17e6179c21a86ad16e23c5c13883391c16))) (q (q (ReplayFast.packedGroup 6 0x4f462f4ec99d3e0c5272fc65f0ca60c4a377c7bb0ddd0a0e14182609c6307141c546d18f761b42652cc730d7631da622c6ab0ffa203c406490d921a016a614c01b007606bc0c24afd9d92074a559c7df0ded2a7654e8c5f028e301254ec139026a3022527cc71194a04c460d46d98db21e9a3d9c80f0f651ffe40087fe8f5f1be404d47a399063a6c63445838f5e1f14411412f901e1e8a06dc0db025e3b9c5278e9b153a31a45598c9d0366014467186af0d4a061c0c18023018206bc6148ce319a601ac05586a507f633e457e82a1197e21840f7858104ca188c39986250b052bf66718cd300d62bf46834c299d3631a40d980510d4a07f4040829d07ee341c67c806d15fb10d47694ab3953a2acc74d8c6900a2338c352818703063a0c01180c1031230d46288067014200cc03a86eb10121bcc3a08afd053a0fec1598d0719f218b421a8cfb013638640e08d0095fb197c32986ad0516268c18a82f313020c744b64ab399c61a941b9838d030e060c74180c1031230d46288067014200cc76e4a9d9d362acc54e865f0ca60c52559c65f0ca60c5455f4a4f9dce320c5278ab3157f0dcc3ae8afc95673b9c6418a4f025e2a761c4834494eb1cc472082ae949f3b9c32f865304660c4a44cc62d15f521f64c9836313450d163ae8ace825f036c7738ab30cbe196c32986ad025e320c43e82c1068a1d7243ec12f19062acc32f865b0ca61ab41b48981068b0d14189475d86d20d8c53a412f9d362acc352865f0ca60c543ae82c1071626041b48187030631a406081d718a204bc43e475d8cbe194c18a8ab30cb61ab43ae8a7506d231a41808345197d1d7655983630cbe194c18a8ab318d2293c4c082150d4a2aac5fb83490cbe194c1788cb113e60bac171832b06520d0c55f88990eba1a7c26e881b09722a743d08e5e949f197c3298301063a0c9465f823d048a0bc45274ab3856e264a06dcee701b5285e3fc8a038e52394a06dca1701b62acc5014afd86ca2982501cc8314060aec5674a038cbe194c1b28a61062608f412282f10d3a280c1958afc9567197c3298e9b062a29845598acf06ca31a418e83250602280c57e8cbf05e2090434e4ab38cbe194c74d831514c21a941c58187030603040eb82f311460c7c5014a1781b63b9c50b826d03fa3a6c32f865307120c545678a6106ca338c669838104e62acc64e4a1781b63b9c6418c8107120de4567480b84d21cd439987f910121ca43a08e530d9e0d942c082d1856a189431140db9dce036a0acc67b0a461b0206dc159190639f40ac80db19063a6c634805104da07f4669880b197e394c39687bb0e120b443b08773104a02c40608c51025e043408881c10cf61b02405c26d03fa334c74d865f0ca60c5437e8ce3071209cc53a8c3507023a0c64e46fd8cb61ab41a2c23d0df9036e0ac880b142e0d1406d4a179dce3a6c1808c688dff33e421a8d0681b73a6c7738c6900a209b43298cbf142e32c411f81f5048208f4609826b0d3a338c775813719a6029c1398059186a1b7c0cf880918a21bfc05980db063a0c845a04a179cfa197c10082f11dce09b43298021018209ac6288cd305d609bc50b8ce3064a0914527c69d149d0d16773834495673a0c61a480b82b23b9c641415986d205620fec26b004239f20acc15906ba197c329836303fa3a6c18a8a75068b0aec1c441fd84da31fc0fe82d383d209aa168c34d05a60d740ac834705a20b3c16681fd1d361a9432f8653062a27cc17980c1030d07f613686a518fe09ac00e802503ee07f4148829d07f631ec63e8c811926322413c8053044e01b421a8c290e5a021c3dd83fd0df21e3c1f48395190a106c64580af06d6026a0acc35d068a0da41b5836302b11ec6018805c82b31ec432f865310162acc124823d0496301c1898c7d0d3a32440278a751ca62afc1c5872d065a1a5c3dd8899191a1c240a981591c623172559c3891615202e40583890432285a405c65f0ca608f4189821913e51ec6136865f0cb6194c3568c7b04de09dc6408c2905e21ec453a89f307160bac74c8c448f630c4c37ec2450af10d161b4835d069a0d8c1a28e9b0d4a197c329831514ea0e241c5824b0d3a061c0c18abf0182075c1798899065a27ca1a2ce9b04da1abc352865f0ca6197418a82f113e62aac53a866d07120e2c16381c51dae061c0c185fb0182076c55985210d56202c406881b101e1ec43df84f50a8e116c25c848515390b4e1a68343068a0b4c16782cd1df63b9c1368c8318263a6c6348f1b186a3c8c0cf819d18a232740958e9b18d23c8c0ce8c9d0366067c6288051021a1c0438388070fbe1bf439580db1ca600d465f823f19613c6e13b8273196209246714efb8d4a3b9c6418e9b18d23c6c64e81871d06030461a8c51013a04b477d4f1b9d3631a405281311df73bac02780590dba1b7c40388090e4a1bfc7298cbf01b630d413b8273196208f467140db8d4a067c62880db0312060a0cfc6a5033d3bae352802b005a30d4628819f8182067c0c24ee785463b9614a80089db70b3c1b483429d9f04c40968c471d063092762c80b0d55206640d88191ce13ac663f85e7191138867108c069d5f0a9c751c2a300113a4e0a88e91807e01920b6c437086605b2744c0c11cf93126624812b18c138c608680b701663112616c8070e611b863708c2d1861) (ReplayFast.packedGroup 6 0x3c2a2c7c00b1a0d05ee7c584270d4a0fdc1fd83fd072205ec2c74775900e1dd41d9480b884e202c1488d251e23029c0548eff9a163aac6754d2584e21a9421383fb074239dc0de8069009e026c37888070dba1aec687c04f0f623442405c2711eb513b60158078884f13bc21384ef04e20c1a213cee719f10c1e35d8d2684eb0bf4662427180d2013c352842709da09c4723829d07f6346466e83a11a1e00c413a8d2b1d5630fc04e8297054233bc665827303de098c02e86d30e6909d6034804f015210ac1518d0103763e1a138c4ed084e01a40278d2304e20a5c15082a3053a33bc6658d0119ba029c0f781bb04ea346418383e310150c1e027809b073a1bc42c088071c361b743d88d0e84eb10c41ce85810b22188c31d8d3284e313b469184f117fa109c034804f1a5602a4214829705420a8c14e8cef1996340466e81ef03760e7404d85810de61bd431188090ff218943998729179609a4729827504e217a418345878852013c77f452b809e0f2a276c0690d4a06f4277829705420a8c79384ed1f1a33e46718cbf07f6029c7bd83910e62340c2c0863b0c4513b6793843d053a0a8414b84ed09de06f421380690d4a161c72383f71d560fec1c8858f1a1614ac2268fb88a57013c31185810e6214ac6614731809e10dc78887309a17029c04e8c328e63013c3bf83ca8b1f13bc0de8069009e3e84705809d005610dc7c34587853a0a8414b804f17f6335c6748cc5014e07bc29586210c7634947bd8d131c36342c018805d0dba201c39287310d9e089c131858f0b0e0c0c13a82710fe13dee05384370b223c2a295c1ef0c461604295839c9e4f0a8c27786a51e4e3e3467c8cfb07ee0fec1fe839102f53c9e150829709da13bc0de842700d2013c3528fb11f76391c1fb83fb07fa0e441d08f270b02188c3128fbf19d6345468680a7086e3dea7dfc1bd00d2013c054842d1f7b026c37888070f32111a793c1bd00d23ef46758d15014e3c9a7dec1bd00d2013c054842d02f63d8c6614fbb809e2fec68f8ce9198a02a421681ef01360e7437886f30dea160440388090ff2188c39f87330e5218941598269044e17dc1388565060d3ee62908ada9ed309cc7b44fb78792016c7d9c48d025204827d8c4ef053a3ec47054f27886e3c2a213c4271e4e0a8c6804f27867a0a7466e44279f66109c1518f8c884f3ecc277817102e601a402786a5086e109c21e82a31ed63c9c67c442789de3ecc35786a50d5a3edc1fb83fb07fa0e441d0842700de0a8c0bd8f6a9f6f0a8c67c4fb3867a3ecc14e8f8a9f6b16041ce4fb3867a13bc0b8817300d2013c35284371f6210f414e8cd71f423c9e1fb809d00560ff47934fb189de1a947d783f707f60ff41c8817b053a33620bdc069015205ea7d7c29d19ad3eb669a849718ed3eae6698fa99eb633727d3cc3f1d5634aa7d2cc411d5634ba7d1cd270d76348a7b5cd0119f630d42778f6a9f4333746188cd909de3aac66b4f9f98ee341c05b833d02f93e7668e8c9f1e3210bc0c68c749f3731a46368f999eea3df27a4c6bb1e913e5e37d809a9eff0cf42f384ef09e23dd4133826907d22ff435b835b1efd3e5663984ef18d93e4e69a84ef1cc13e4663b843518d93e3e705843519c139863528e609f1b1a9467b8d011c8e13bc67c4f8b9c1613bc66e4ca59d723e2c0be80b719493e2e79a833d1f131aec66e4f8781361bc440386dd00b93e161fe83f69f0704b402d4f81825a043a098c04f0262043a7bfc1f303e217f43f84eb181b63ac46494f7d8bce0fb27bdc09b0de2201c36e804f0f613cc62a08f309ef3063448c4f7786b61fc27bac33d002a005c0be83e504d13dce35d8cee9e17013c7854f719c8e348a76bc1311dad3c6678c8d1d0862349a7b7c26f19a53db6378809a9ed73aac67c4f6986fa0cf44c34f6781361bc4403873f07020ad27b2ceb918fe3d8e0f7839c9dc71a9421984371dc53a2e04d837d1d160ad27b0c6a5086610dc67c8f5f9c8e33da774cee91a451ad62cd86ce8737166c1e5433f8bce2bbc13283eb07da0ce419f86b507350c1e18383030fe13a762f38aee873b3a74114439b8bfa0e6c1ce87f09ebb1eec39682289eb71aec6704f59826e3aca79fc6a5086a10e479f4f57901e1fce3f986508ddf01d4377872c9e830d947a04f558d4a29bc1b48ac89e9b013c7a64f53867a0db27a8c6d30e852eee5dd80609e9f013c0304f4d805e01627a5c131014a3aca486c04f12193d262f38d22833f00ac0168c2f033e312a0b6c6a502d93d1e1be82b49e8b0bfc67c4f438a82112a759c04f1dbe1eec3968227002600147594edf809e1b943848ede9cef10ec73b48d591aa08aa7a0c6a506c6296a79fcca11c8e327a763c09b1d8e075279ec43301353cee671830518cd1ce655f8ace8df31be413187bb0e713cd679a8c9284ff07dc13f4f398efe0f2279bc4a102413cd619e8ce08ef31fe43bc47858ed61e12388c7bb0e213c96792809a9e671bcc04d4f318136112c71286f09e5f334419e8ce284ff09fc1354a4f953a293a796c04f013a01d402d86ed8da61bb2795c0b702193ca619e82629e3701ac1314ab39566026a0a1c1430272310a77dc6ad051b0a3c148828c9dbb20743afc80f0ebd3b5e02780a50366073c0868ecf9daa1c7209ec6a503061abc73e80c1035e01bc74d8ecf1886)) (q (ReplayFast.packedGroup 6 0x14e42468bf900d206ec027809b0dea1fe439487050de6202439986f1100e1e6419e835d0a3a33240f7826907c20ddc2f0829717e2188c3128e3317f63864226838d158a0d947294bfb9dfa31ba5f8c04f1f69178668e8ef918ed0dde0dd806906ed0e665fc80690376013c04d86f50ff21dfc37988090f121ccc385833d02f614743528d1103e22fec29c848d07921ccc3858069002a005c1cc817504d2098c1ad85e11c192fb602781f3800e01720f8c33d037601a42788f750bce0fa4134826707fa17f400981ed03e607c413686b702ea06241ad80730fe22fb45f88f8b808a022a7b1c5971ec534467c58d110542349a7c5cbf900d206ec027809b0dea1fe43948d11198a3c4617e8e529daf14ec2254d1197f201a40dd804f01361bd43fc877f0de62024399870b02f63dd47934bf9837605ec03486a51dae0f7472383f707f60ff401283a11e223e9c14e826b052209b46888e6119ce3424217803118ea2fe47c54d11887210ac6888fa51a1e00c437680789f4f1a941ee835d02d61abc70584390856338466c8eab1c3230c40d5829719320e340c68cd106fa2492788c6a50a7212341fd83a10722391c0278f1105320a74148809b0de21bd440387f90dba1dfc6878f5b1f4e330a7adc04f07913c4635283fb07220f740278e0b1e2a3c9a76bc1bb02f61a942c98ed71e2210e478c842f086a3e3c77c8d1f05323e4470c852d060a3d2c6504f11837605ec034804f0d4a026c37a87f90efe1c14788829919ae3d6c66a8ef918ca14e405b848d093e043c09c8cda9e233b5c0bd8f6b05223c440bd81bb00d2013c04d86f50ff21c147dc8cc9809e1a946618ef918c614e405b848d093e043c09c8cc89f73013c04d86f50ff21c1437888070e7e0d74352865f0ca614e42468fa71df2127c18d8faf1f7209ac13682af0566183c55f4fb98dea1fe4394804f004a07a41148fb18b020f5a7d7c04f1e7633b4633813902253e9e37a87f90e521bc4403873f0dba013c6738f8b04da09ac01081e903ee089c65982f9060a3d346358129023d3e2e35282af05660df43168c9f1c323452788c0690376013c04d86f50ff21ca43bf86f1100e1b741e28f11198a165c114822b002e001417c830507a201646368599891a1662788c069009e026c37a87f90efe1a941cb8f109eff07a41ce4f6b80d206ec027809b0dea1fe43bf86a519ae32ec7bf8cd51df23dac6324f7f809e1a941cb859b1ef721ec1e84ed782f6164c1ae86a50cbe194c6708d270532333c7bd8f1908520f8c77c8d2f063631dc70c8abf016e0c146548a6102e23b5a7bdcce10532333c0dd8069009e1a9404d86f50ff21dfc7ad8d1d1df231dc7b5c539016e0c14246808e9eb70e5c793c04f0d4a3c4643d83c89e170a44670459385421a9429c81bb0b26330477c849f053a32ec66d8c651dff04e4699c3051d6533066608d2588623eba2c9c1bb00d2013c04d86f50ff21dfc2c98cc11a0f1a9429c848d037601a477c829d19760ddc6324cc1853a33522c9c6a50a7212340278faf072e0f221bbc0b704e30c14047417b84e205ec1bb85930e623b946804731998201a40dd833d0e61330604e80a91f4d1cc669a86a51c8e346421c804f01361bc440386e90e6233bc785880b1a563aac2768c3e90171ab421e862d0c8a185c57d47318d4a391c69a8d190872013c04d86f1100e1b7437a87f90efe1ca41498d351a3210e40278ccb03de166c11683cb079e0be41828007091a31cc02d8599825204922c9c27102f634d435283771c8e346421c806919ba0a64665859b0b320a6c68081bb0b2516660bd8cdd014e0a4467745938d4a391c7858d1886ef09c40bd8d3500d2348c1bb80a719de0a54680829119ba179c19e8293014e33bc1488cdd015234ac69a8ccb03de09a439a87f90e52164c309858d15f618fc6994593809e1b3a213c5bf0737166c57a437782f6348c1bb8d0104e23b921bbc27102f634d421a8069009e06ec04d86f310121c2c399878906ee0a6466e85e7067a3dfc134801302e90dde138817b1a6a10d403481bb009e026c37988090e66332c1bb8cdd0bce0cf40f7826886ef05ec66582711a6a10d403481bb009e13c41488cef04f618943168d2b08a60ff421a809b0de620243c4860f0c260fa400b839c86070da4309822a84f7026c37a87f90e521bc4403873f17fa0ad45e5837704da09ac0f481f7073a089c65b85990b260c0c13d87f082f709c4213817b07361cc4405809d01520a7c7b5480b82f609c4213839b0e6239dc0de8069009e1a9404d86f10dea201c3fc86e90f321dfc660829f19c63e3440584ed1ed53306149839a8e6306f403482931e220a4c35d8e77009e026c37a87f90efe1bc440387990dd21a947238d1d19e6202c3528fa509db09cc7c284ec8737109c1388d250736029c04e80a91ed60a5477f439b84e2109c692858f0d4a0fec1d083911c8e39dc0de8069009e026c37886f5100e1fe436e877f07360a5468387310b361ec4660439b84e2163c0278f8d073632fa692c6a507f60e447238e77037a01a40278d250136027405486bb1f49349635d86f50ff21dfc73b804f1a3a14a41e44d07801233da405c04f0d4a14a429083c9088a0e441fe83f882f7202c0bd8299053e334a0bdc2711016163c73b81bd00d205ec14d82911f1a32fc671859b014e) (q (ReplayFast.packedGroup 6 0x10ac0b7806915ee14ac72085970b363df468d4e4182de1a947858e33867a2b6257bc3971f451bee1e283c9079e0e441cb8d210b2e349a1f8c29119a505ee189812682df05ec0b783f1014a029c0548587052a228a1f8caf7053e2bdc1f8816f0d4a33dc72382a10dfe1bea57bcaf71c66390476b4f118e360752772c0b702613b5e30580089c830a54719caf70c160fc40b786a519ee1bec72386fe95ef05bc2c782a302f605bc35285390a6a2bdc1f8853b091a01a402b8cbf19ee33ec40585871c8e3be414e8e19153a06c467c8c6919a61bec1f180b703de04c43808707100e1f7c38d873703a205c41344af782de2bdc2c7842f1dca1bea686ccf71df2127c6348cff016e06e409c8bbb81363b440874af782de0fc435282a319ee1bec723842919f11bee1f8817b0d4a14e40b78069009e33dc77c849f18d233fc0dc813917750fc60bd86a50a72123429a816f00d2013c1f886fb0542163c14f84391016161c0d8814701361bc437a88070ff21b743bf805b000e0f2237dc3f115ee05bc0bd8069009e1bec2c7843917f21dfc3fc86f5013606c400485878d4a161a37dcaf707e21bec218817b0d4a05bc0b586af0d5a0a8c14e8cfb19c633e46698eab1c3230d414581ab193a063413988e6958b39043bd480b99f6153467f46fb87e205ec3528539091a01a402786fb03e7026c37886f5100e1fe436e877f03e60f2237dc16f02f61a940d882a30b0f33ec70c8c9c87e32bdc352817b0a6a14ec29c848d02de01a4027842b07e20a842c7829f19c618b4225879d0f3e1fe43b5877f0df60f3c04d817310150fc62158af70d4a05ec29a853b0a7212340b78069009e389c2c78ac502e6026c2c383f0958b194c1e2865b0b7e2b146864e278856013c151829d19a632fc0f78e0d07920e441cb8d2119f138363bd8783100e1eec3cc872d089608a431285810c452bde1498af69a53133c1e14d098b02342257bc16f02f601a402782970b1e10e457b8bf90efe1fe437a809b036234a414a8c9c9a531a9470c829519f52fe621c83c50d4a14e4246804f17f20e441cb8d210b2e0f3a690c6a507f52fe621c8f2695ef05bc14b858f15ee166c14a8cbe95ef013c0bd86a50a72123429a853b02de0f1414b858f15ee0fc421c86530cb616fc0348bf91a19346e1488cba9a1b10e47908d09879e389c22543f188720f1435286f10dea201c3fc87990efe11141e483cf07fa0e441f8859695ef05bc1e282970b1e10e4329865b0b7e1a940bd85350a7614e42468069009e0e5c1e4877b0efe201c3fc87990dea112c57b8bf982e6026a57bc6250c26099a2c3c6f50ff21dfc37888070f32013c35283970b0e0f242cd848d197a14cc3168ed6958b166c4058cbc84cf3c8457b416f82f61a9432f865306ba05bc05280a7013a02a44518777067a099c1498c75158a38646508c9f192e3be414b831b18be32a4572c3050bce2982562c35d0a3a197c3298d1f1dfa2fec663831b060a0a5c53085e71a5d099e0bd816f014a02740548ac5014e228c3bb833d0cb6194c1e28293052e099c7d285bf1d56331c2cd8adc958b1a9461d8e191855099e1e286a50cb6194c14b85bf04ce38646508ca9192e179c1cd42679a3e34bc2f3826691471a9464d8e1919d51dde35284271c320a4464c4427852233620f8c70b0e661e240f84267878a196c3298427198d05be133816f0eed1e3621782a11cc11dde35283fb0742391c684839107ee0ff4018804f00ba1b7c1ccc8090eee0eca0b7c16f02f6099c5fc833d087210ac1cc82a107bf1a941fd83a10a6a0fdc19e825d06ba1ab414b83df1d563864226828b071a1e3456f898905522b0a3c6c6af02d606ac6198f7919350f7e0278cc71a1a00c402e86dd100e1c9478843998d4a05ec1fb806902d61abc3c68fa51a5e386465481ab1ef105be352817b04ce14d429d8539091a0fec1d0839107ee0ff47238bf9037601a4027809b0de21bd440387f90dd21e643bf87051eb63424018816f19920a4c673844518ea09cc03c416f84ce1a940bd83fb0742391c29a83f707fa0e4429c848d17f201a40dd804f01361bc440387990dea1fe43bf8f5b1a1200c437988090d8e1ba429d81ef003205bc2228d1a84cf06ec0bd804f0d4a0e6429c8535091a14ec36d82671a263be424f8c6d1a4202dc09c810f0e02201c38d83df0542349c2178d1f1c3232840ea837d052633a21efcc6d1a663312133c17b17f20e6436d86a50a6a14ec29c833d037601a402b843508520f7c1f18ae511460a8478c8d111a5e3be424f87010e0e386422688070fbe32a45278afb0e361cdc14981d504ce0aa467948a38d4a14d429c835d0cbe194c45182971e3217846678ef9060a0c6c53048a386ba1474352865f0ca62b1477c849f06362afc567838d03ba38644518bfb027234a2562c35d0d4a34546738e19193e0e341be8ace8db71a9429a853b0376013c1e2843108563c6468f8e190a9a32846908297028e33a41be80610db607521cccbf9037605ec034804f0d4a026c37986f510121fe438587330f121c141cc8ac503e2344c77c8c6d0a7202dc246849f021e04e46904ac5873201a40dd804f01361bd43fc870502f61a9429c848d1a220a846648ac506ee344c77c8c6c9a231a9429c848d009e34742f0849f016e043c09c8d30958b1a940bd85350a76) (ReplayFast.packedGroup 6 0x33cc5ff81bb0532026c65e86f50ff21c143f9cf730bd31a9429c84ab091a127c7d740bb85460a8400586a5017606ec0dc833f19ee02f66728c688177002c21e80bb02de01a402786a5017a33dc65f8e47053a33e4669809b03de1bcc5f888090c461c2c3c48625179609b4139826f186a32c4022808701060ff40c483eb04be05e205ec0bd067a2b6205ec43d0016343405dc60b02f605bc034804f0d4a1ab46718ce717ea06ec723829d19d20a846688f2f197a07bc5778bf1013617a43118aed0de6192433c88090b82167438587c702fa203c05e80bb0fe5002e21e817b02de1a9432d86530d5a0f1468b86451a120a7c00585bf1d3a2bdc65e859b1a37183c5e84d09887a05ec3568d170c8a05bc02786a51a360a645ff8e2703760cfc2c785390a6a18b474e848d0a763422713cd171a360a640b7817b087a1ab43228bff00d2013c352809b0de21bcc40388090f321e24713858f19a618b429584471f0a33e2713cd171a360a64034804f01361bcc404870b0de2201c3cc86dd02de05ec21e86ad0c8a2ffc713833d186d389e3528ce10c5a112c35d853b0a6a337268dc43d02f61ab468b8645078a05bc034804f0cb6194c2df8d1b013606ec2c78e9d19c5346e1e286530cb616fc21e86ad0c8a1a9437886f5100e1fe436e877f0e52346c24685391a32389c74ec62d15ed389e246804f199e3eb402e8061000a04a411382f9024934666718f7319e5345e15182a10d4a32cc0dd833f0a7214d4246853b1c4d32ce034804f1966026c37886f5100e1fe436e877f0e522b6419e8cbf1ca6017403082f9000e04a41e4848d021604946344ad982de1a9456c4d1180d2013c0bd809b0dea1fe43bf86f310121c2c37888070dba09740b78f2f02fa02c400a8003016e0f2402d8fb318cd32ce6598d0d853a336e034804f01361bd43fc87290de6202438586f1100e1cfc36e816f1976334c720805d0b02000c002862302fa089c312835f056932ce0bd829d19a1329667c85e717ad30de0b78069009e3c9a5ffc6a51e5e33cc577860f15e12fde677849718cd2bde3528bd70c2e2f4a0bdc29302f52a7635d8730939717942ef87f091ab12340278cd50956127c6328cdb016e04e408747318d4a346466e8d351c8e0cf474e8d228df705bc0348d3519ba1cc42958d228b2b3b3c0ea452b872e3df219fc1bb037a34020bdc29502f50a0e46a809a82f705bc352828302f60a5c37f82b91ebd05ee0bd828302de01a402786a5067e34042c381b1052e14e415c848d013633dc37a8ef90ff231a43828ee4867f0a0c5fb8cbf02de01a402786a5037a0a5c2c7809b0de620243998789057233dc7238cf90522334c0f7833e8573163c65f86a50cb6194c1e2859b0b7e2f44576860f05222f4c66982b904be272a141c17b02de1a9432f865303760a0c29585390a6a0a5c29d85950d72391c77c849f06363e447a086fb0a5a0c1430d8aaa8df7015c3528d2f1a2234c470c8701153a32a44038f108d731a940b7816b0d5e3c6468a8eab1c3206ac7ce89348b2b1a940b7816b08720a4479a8ad88a571a9414b8e771a6a10e421a8f710a550a0e0dd8069009e165414b809b0dea1fe43bf87050d722fe4664859502f606ec034804f02de0a5c04d86f50ff21dfc38286b917f21bc4403871b0dba1a9429a853b0a72123428e80570cbe194c1bb8bfb1c3215341418ef90636317c5278f4103a90a0e64f8d17028e07447a68189031a32cc1418c368d731a9429c848d009e1bec6884595852e2bdc0dd8069009e0a5c04d816f0d4a16541e28e470d72329419e8f4915dd1ae60dd8069009e026c37988090f121ccc385816f1e16398419e81ef1eea0f9c0bc826307fa01cc0c4826d011231022cac16f0d4a196c32985bf0a5616542cd8aed067a32922cac6f310121ccc38581bb02de01a43528d3517fe3c2c19e81ef15de05e40be826315da1ae405e80bb06b617dc2ca87f08bc707bc577817902fa098c2f185e90d7202f405d8f7682f73ed47ad8cbf02f605bc034804f0d4a14e429a8297091a14ec2c78d0d0d4a196c32983c51a36166c2df877b17a2201c307879908953eee3be8fb990121e227adcf5b1f6b10ac2178429052e39827adc1bb02f605bc034804f0d4a14e4246829701361bcc37a88090ff21c2c39987890efe1c1468d8f5b1a2233247238ef906ee3e6c1488f6a9eb71a9429c848d052e01a40dd804f01361bd43fc877f1a361bcc40487890de2201c3cc86dd0a6a14ec68e844507fa3d6c1fb8d129eb705bc0348bed1efa0a4466a4d1b809e1bea0bdc16f00d2013c352817b1f4a3d6c6808cbf19ee06f47238cf9052e163c04d86f310121e2468d8391002e3ed41eb4fa58d4a10b42148ee89eb70a5c03481bb009e3d6c04d4f7985fa08b27adc6f310121c2c37888070dba06ec0b78069009e3b5c19e8f2782fa000c02e4ed7994a3c2a720c04f01361bc440386dd00ba00141ce4d1b9efa0fc2652c6bb0522337257bcccb0d76333a295cd190d7634720bdc16f00d2013c352865b0ca60f1421582970b7e05ec6808cbf0b1e06f42cd809b17a21bc437a860f100e1fe43cc877f0896148c37d417b852e10ac0b7806902d6013c352865f0ca606ec04d86f30dea20243fc870b0efe1bec246852b07f6008c148817b194914ae37a87f90efe1bcc4048789078a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4150800b086210dc68f83df1a551bee150817b19c6002c6758261017a05bc352865f0ca61bec67380bb086633bc70c8ef9071a0c6c398cf411ea91bee05e800b02f610c421b8ce907be33ba130c0bd001605ec0b786a50cbe194c1308e7709da164c2e98439086a3e3c14c85e31c321ae41c68f3f1c8e3be418d8cf90d6b0df47aa45e38d4a3ba22e9c6a50cbe194c2c78ce11a6a0a6470c838d19520df41898f548b2702f473b800b0d4a34bc6958439086a1ae47238d1e89db3bdc6794261817a0a7466982611c160f74219859319b9098621b8d251f4e337205ec17b017a002415180bd817a002c0b78069009e1a943c682610532026c37988090e161ccc3c485d30bc613b435a858f19ee391c67c85e71efa0fac00a801707fa05dc132818904da09cc0448c348d6b1e3403486a5067a2bbc0be8179002602d405b818904c609b4139826f18ea1ad47cd86bb0bce1cc477c8d1289db178c2e9800b0f1a01a402780bd01361bcc40487890de2201c374816f0d4a1bec67d858f0a5633e475584ed18691bee2f185d300161e34034804f017a098414c809b0dea1fe43bf86f310121e24399870b02de1a9419e8aef02fa05e400a8013016a0624131826d04e609bc35a86bb0c2e3dec37d46b598b6310465c80490105178e2e9800b0f1a01a402780bd02f6098414c809b0de2201c39f816f19c2334c352838906f2293459745d385420986005878d017a05bc034804f0d4a098404d86f10de61bd440388090ff21b7439f870b0e661e2439485e30d6a174c67b8cbf0b1e391c67c86cf1efa16041ca87b19c3633d22e9c16f00161e3403486a5067a2bbc0be801304c609cc63a87b10ba6333a3d8c00b0f1a01a40b7833d02fa000c058804f1ca61b3c02c82f915e204a408f8f9e8d6b178c005878d00d2013c04d86f1100e1b7405e816f0d4a1ad467d8cf7197e334c7238cf90f62026c37988090f1216041ce81e9002e09ac1f3826d07fa2f2c31284528d6b178c005878d00d2013c130809b0dea1fe438286b5199e332468446b58bc6002c3c68069009e098404d86f1100e1cfc05e816f153a1ad456c8af18d4a185c3098d1715dd2b6605e8069009e026c37888070dba33947304a9d8bc609840b78ce11c160f747b58a9c8d6b026c37888070e7e0a0c1ce82f903d23d04135826d055d178e005878d00d2013c130809b0dea1fe439486f310121ccc38586f1100e1b7405e83c50bc62b6419e8cbf0d6a163a56cc6530cb616fc0b780690d4a2bbc0be817915da004c05a81890c2e098c62d8d0f04da09cc02588d5810631022f1c65304c2196c1e285bf00161e3405e816f00d2013c35285e3197e334c2c7859b17a20e740f4860f0bd309ac1368bca8bc7002c130878d00d2013c04d86f50ff21dfc2f18ccf17f234222f1c16f00160984329865b078a16fc3c68069009e026c37a87f90e521bc4403873f017a23542f1862517960ad41368f4104d60be40f482268bc7194c32d83c50b7e05bc35285e30b36346c57b45e382de05ec00585e900d2013c04d86f310121e2437888070dba1a946878e171a4e0e5c2f148d5878a1a946708bf30b360da457645e98ca6196c1e285bf0d4a1ab466386451a5e166c68d8bd284c3002c3c68069009e32cc2f4809b0de2201c36e826119ee32fc0f78bf10f63386c3d88cf484c301a4027809b0de62024399870b017a05bc19e817d02f2004c0c4826304da09cc137826105a3013c04d86f50ff21ca437888070e7e394c5f8836505a11fce14e8cd28f1b06ec0d88587067d09866178261195517a605e829d19a606ec66d45e387ce0ff422940bd82f602f400482a3017b05ec0b78069009e338c0dd85e319e6026c37986f510121fe438587330f121c1405e8ce7017617a414c8f9919a117a66718cf303761fcc65e40bd82f6338c0dd8069009e178c04d86f50ff21dfc2f48299017917a66798bf91a31178e150817b19c606ec5fa816f00d2013c3528cbd01361bcc37a88090ff21c2c39987050f1a339c05d829d0bd2334479785e319dd1e360bd8ce303760a7405ecd1119a1002e0b786a50cbe194c005842b085e10a47d28e610f1a0a8c46a8e471df233e466280bd0b252356217842b085239847d2816f0d4a33dc689829d1c663e9a05ec31b18da0cf41828a5a81771a9477a400b82f602ec004843d02f61ab405d8645001605bc034804f0d4a2b6405e8299194a06ec04d86f50ff21c145ff862d0d762bc4398833d11aa14e25ffc0bb017a0a64034804f02de002c21e817b0d5a191456c8ca50376026c37988090e161bc440386dd02d630da05ecad9087a05ec35680bb0c8a002c0b786a517fe34340dd81b9017a0cfa686c0bb15b210f40bd86ad0c8a002c0b78069009e34342c78cbf194a18b474e858117960e74169c26d05a5343605d8069009e026c37888070e7e2b6421e817b0d5a19140b786a51a1a18b45788d1786c60ad2686c0bb00d2013c04d86f1100e1b740058ad91cc2333c672c05d00d2013c04d86f310121e24385816f0052001c001800500560f9c0bb8ce518820ff40c4826d01153296352858f19ee334c3168e47194930de79a8c369a131aec6654ce580d2013c04d86f50ff21ca40b78e8f044e0be47a04bff8cb6194c68e85bf1d392b6621e817b0d5a02ec322800b02de01a40278ce319ce) (ReplayFast.packedGroup 6 0x5ea168c65d0ca60f1425b865b0b7e01b46938c6d1a46165c24b885c82f70f14329865b0b7e013c5268e8f1796166c790835f050505b66748f3b18ce2fdc036808e828f02541f883c51e32013c0a38fa90db601ac7b14095878a194c32d85bf1e32002c35286ad1926322463e859b012a06d402c8c791c3219141b58266812b166c036800b1902029c02782fd05050186150806104fe002c35282d11d363b040c3818901820a740b68095037e06d402c897f18ce310c6328c5f0a72127c0168e8318e2309c0a182731e5905b613f806105a23a6c1f886a5030e030414e80b1009e05b429c848d15e232ec6318c4b198a01ac096810f0e021c1c40387df0dba1bdc0bd809a95e31a9413f806105a23a6c1f881870182008c57883d7149d2bc6352816d0a72123413f806105a23a6c1f8818701820a74058804f0b022bc4367806b03de1cb45f887bb0dca1c240bd8c6d15b30c1408a417b8cbe194c18d827f0016036c352842907c605ec3988e19071905b613f806105a23a6c1f886a5030e030414e804f15b232ec0cf8c631896332c035812d02da38a256cc27f00c20b4474d83f10d4a061c060829d00462bc452783d715b207bc035804f0b022fc436784330e5a31cc62c87bb060a04b476f4a4f98d6293c6294af1989a293c63242d180161a946408c89190e31f405382d10a7212ac24f8c5d191a06fc77f42d180160a7463f81ef00da32040538059191e3b8c168406185420f140308e9b12fe09fc1f886a5030e030414e814715db331456ccc6d18aa293e182812d1d6525fe00586a50ca619740df81b500b2317c29c85350d8f153c25943f1814a029c4bf8d0a828f0e5c218806d0d4a061c06080b11d36013c04d86f10de61bd440388090ff21b7436387050e52051c1f8808d98c6312c0468f8087e31a940c380c101623a6c02781ef003200b462183051ca5051e352818701823a6c6268c6507e232ea030c00b19120a841cb843104fe002c64080a70d4a197c3298c7d053a31fc0f78a4f0a7214d40308c8d0942153c62e831b071a31e4182837d14cd018635285350a7614e4246800b009e0f243bd8e0d100e322c36e8e1900c2051c63c4a4f801631f414e8c7f03de10c403680a7009e016404d839d0de21bd42c088070ff2188c39f87290c4a0ad41b2822682f705ec6638c6f18ae0fc609686c484ff002c06d86a5052e09fc641858f030e008c1f885e7084f0fec67c43f187e209fe149800b0d4a09fc2138e470eeb0fec6438023030d109e13f82970016036c02786a5084e3a6c0c380230162030414887750a72123454e8ad90bce33146898c6d18aa07bc182812d149e044256cce9b19ae31940df809c953b013c63b8ce1199e34740df830503de1ec4527c7070fbe1cac7d8822c8eeb0a4400580590db6178c04ec6a5030e03040588e9b0016036c027806d086a179c65d8c4d18ca04b4182810d0e0e1f7c37b809b014a027464c8e8318611b6e00580590d4a061c06080b11d36013c6708d350f6201ac73b87070fbe1bdc36d809a884f0a4449a427f852e002c02786a5084e14e4246827f07ba0fdc1fd83fd00460e441d08e7d190a324c313803108720f443ba877a84ff1a942138539091a14d41e282970cbe194c32e827f1d360c6c2c9c4b309aa153c09e889706d2227a13fc3c51e32002c0278c9318fa322449a859b072e09fc1e88c7b0f0607ac7ae4427852e002c352859307f6008c73e84268b270a5c1e2800b01b63c642c982911f5201ac7a48a4d8d4a061c0588e9b0016016463b8fad199e0c1404786db814a027436d493580163ac2487c06b011d178e35d85e28fdf05bc62d47b1809e31dc62d86fd199d1e366368c5500d600b40968e288f1306fc63b8c6d0eef179c63246fd860a243a36dcca91d06310235ccce10b3632ea2c9c00b084f324c19cc6bb191d098624b8f8082f7002c052809d0152328c61d8e83191505be0168f8282630f2405ec51f0db901660df81c318e63a6c647400b80163a8c14a800b801602a405380a500b2098437e817b02de002c053809d0152016405e80a50d4a196c3298131186a163c7558cf90bce2bbc19c82b7057a0aec4e68bd7165e184c1c18bd10ee216dc3b985c10fde37fa1efccbf0b1e1a9432d86530b7e33dc2cd8bd0826305bc32f8653026105ee00580a701520164052817b04c3228c68c417b87e2002c05280a90eee016476b413185760c4c39840bd8d4a196c3298ceb19f634bc213833d15de179c30b8d1f15da391c14985be80b30a5c00580a702de338c36d82a11cbd002e0bd800b00120a8c005c0bd02f605bc352826100b239dc276859300160cf4577861b1a6a38641c68ca906fa2b22005c0bd00b239dc00586a50dfe163c6808e4708721ae202cc2a10f12098405e80990016013c02b86a507be1e347b08cbf1a0233dc29c85871c3212ac24f848d18d2293c05b81310e021c1c40387df0dba1cac02c86cf006216043d8478d82de05ec37dce5f0db70e2439843df8f121bec13080bd001605bc0b586af0d4a10c421b83df1a0233e42c38e191d5606ac61a818d12690f7e05e84370862002c0bd816f067a1e341ef86da8f1b097435286ad1a463aac1458c3f04e626323c4c261017a002c0b786a50cbe194c67d82a1067a331c3c48d151c8e347c2198bfb1dfa0c1418d8a5a8f13)) (q (ReplayFast.packedGroup 6 0xcf40388cc518da349c02981ef016e0c1453086bb0c2e348c11685390e5a12343dd8709022901c632f8653063601c40bdc2fd033d05be2778f95060a332a038c33d0d4a20ec52d8a6107c613bc0b685e707ca02dc6678d3503de14e42468377022a1c1c38287df0ff21b3439b870d0032098c0ba802900e209b40c488d4828704f414b865f0ca6015c18d865b0b7e050c67c8cbf19ee163c634859b0bce2ada0a1c653052e196c2df813d1d62197c02b831b067a050c6628c6d1a4e165c1828a5e828704f414b8eb10cbe194c02b831b067a050c0b786530cb616fc0bd819f85fe318a0bdc30518d631dc0b6839a82df194c32d85bf14c2297c2f38ccf1a3a16441278d368287002c6068c0515ca308209ec2971d62015c00586a5181e334c65d8c6519c2014c05b83051f1214e424681150e0e1f7c3958249195a07ac113409d86760cdc27886b71395015e04e82971d6204f40b7809d052e3ac40a18ef9078a04f4352817b19f232747c6858f0bce3c7c02b894d031a30d20bdcef9078a3ac475c817b0bc60cf477c86a5086a179c4218aef09de07c465388090de6026c04f8057187d05ee19e8ef9078a1a946548f931e3e015c48f818d188105be15d812c8287194c32d85bf027a05bc67c8cbf19ee163c15c859b0bce050a0b7c6530cb616fc19e816f198a344c693859b057a099a0b7c33d0ca6196c2df824f02de179c57a86c91986162c666416f8ca6196c2df8ccf1a3a34dc2c88adc828f0bf4667414395ea05c478f8950827b002c352865b0ca630346098c1718420cf42f38aef1c423be42df839b182904c650b8764825b3c7c71c409d80161a946078cd71976014c14b8ce1086a3eac77c853919aa12341cb86b907a21e0c3dd82490e5a1b5465640579e3e0adc791402d84c6004c0f7817d198a13bc665400b9dce002c352802d1906061c0118427001600b406d8057011b32fc030c29919a6179c150858e80af01b4005802d0f46320c3528187018231440968ec1031209fc1f88eeb0d8a1b7c40486eb00ae07040d98d01193a161c7418c35080201da02bc27f005a002c3d18c830d4a061c0608c51025a0fc436286dd100e1c04378806d0162013c04d810f0866123429c8d00805b09fc005804f0d4a00b4723805705320a840308091013206d402c85390a6a34841fb897f091a0e441fe8e9b1902321c6498c790aa20f24645877b1c4a02ea030c6a51c8e002c3ba86a5011a018404e40bb8c5a111a04ec00b009e1a946408c5d1d72324c053843901361bd43fc877f1a420e441e4848d092e14e4647408d8016013c74d8c811d72324c053843901361bc437a88070ff21b743bf8d2100460e441d08c8500623eda02bc6a5005a391c005804f00ae024404c80590a7234844bf848d07220e8474d8c85190e00c4098805c80af09fc352802d1c8e0f7400580570176321c66180a71d36061c0608a4e80af09fc01686a500ae01860c3802307f5015e02b83dd0016013c6498c8118fa189c21c80a71c823b0c007822880af1a94723800b009e0a746908023074239f46428c81190e31f475c8c7f0062029c02e86dd100e1bc4392809b0d9e10ac2c085911916188c31d8c90805b002c06d8061013a0a6449a8e9b0f12018404e8299126a1a940c380c104fe0fc474d800b01b6023402780571cc231b462a8cd7005a04b4035890d11d9015e030809d053224d43528187018209fc1f88e9b0016036c04a804f00ae01b40b6813d01363c64219843507c610a462d8d351a5e04b429c8e19093e0e34654816106fa22aa09ec00b01b60a640b6804f0de2201c36e813d0bce05bc626413d8de2201c36e804f0fdd0276046806104fe002c35786a50d5a04f474d8ec1030e030404e81bf036a01646338c7718d631b462f85390a6a3864741849f03b219146378423184e31c431684010286231a04ec27f00c2023409e86a5030e03041f88e9b15da018413f808d027a3a6c32f86530636002c06d809d04ba051c2768433086a0f8c21485d31a5d051e0fe806d0d4a061c06080b107e23a6c027809b0de21bd440387f90dba1c143d8814702f6067c6318f83189505ee036804f01361bd43fc87290de2201c39f86e904da002c06d82b31d1e18347a0839d04560f8400281eb060a01e46308281184d051e0278c67189e1bf465e409d8d4a061c06080b100463a6c04e8a9c827b002c6498935190232246438c7d00da10d409e81bf00b23be462e413d814e002c06d804f01361bd43fc8729027a31741828283044e18340f485e8827b002c77c8338811b018413f800b01b6023414c89351d360fc43c489350d4a061c0608e9b078a3c640278147027a1e3466b413d8d4a061c0588e9b078a002c06d804f0ca61974036816d01361bd43fc87050a7214d424684b30a9e04f40874147926a1a940c380c101623a6c1e28f190016036c027814700da026c37a87f90e0a05b40bd85e71f5a3e0462d417b809e31341308cdc82db1ddc63b4147809e335c6368c551a4601ac0968497177502566748cd10bce33ca046c3c500c209fc04a8e9b12fe09fc03080950d4a197c3298e9b06360f1432e808d0a72164c29a408d80c209fc04a8e9b07e21a940c380b101820f1478c804f05a2026c37a87f90e0a0234030827f012a3a6c16886a5030e02c41f883c51e32051c0b681fd04da) (ReplayFast.packedGroup 6 0x1a9429c848d06ee301477c8f0118290ae602980ab06fa06ec034800b0d4a308429a8539091a0a0438e871f0ff21f7c38286f7013610c42f080b715b10a0629d803b1de6075213dc51d037601a435786a5035614d429c853b091a09ec64b8ca91e7e30ac02980a101360ddc37a8c5f0ff23be43bf8f01193d09ee0dd806906fa02ac1408c2f031a20cc13d4281837601a4029827b031a310421a83770136309c37a8eed0ff20e5c2cd877f07a109ee352855c827b015c0168281027a0ae419d803b07361bec0dd80690156014c21a809b0de2201c39f871b07be0df4278827b00ca04a40ea8f47084f14ec1f8c62508a909ee21a8053037601a4695862d04f50e6e1ef8d3485030e3435781ab05020ae61ef8ca685031a941be828107be2ff461f818d1256245c04e892c85031a9469a8c4109de063449542618376002c35786a5182232f464d84ed19e6014c1ef8cef04c200ec29a8539091a0ae42b0828107363be46338f3b016e3adc08a439b8ca6197467384b30b363c1475f839a850307a40f5826b050232ba1cdc0531ef1098602981bb00d21a94619809f01361bd43fc877f0a7212341bb8c671df23c0a0bcc057054a00b614e80570cbe194c0168ce919ae0cf4189838904ea0de4529416f815e10b404d402d80ae1a940bc82611c320e6c2c983f10ba61bec01d8593067a1a9470c81bb09de00b4404876306f21a9470c81bb1ea63ab40b7402d80d21c2c39984270059174e3528e1900ae002c71086fa87e30cf402b81bb00d21a94356828b07e209cc050898d106a264c27783e31996026c0f786f88b271a9470c835e87371a9470c839a84c3015c0dd806900161a941c68261181a32ec65e8c97067a0df40558841159e2b241f184ef0136332c3788535100e14ec38d81d303aa062c0c68129189630bc021806484c3015c1c6817900a609842c9833d0ba60de456145d380ae05e40298261071a164c19e8c9b06f62b0a2c9c6a50a6a14ec1c68cd119320df405586fb158606ec034865f0ca605c40e9871f0fbe1bdc04d83e319821d742c4cef9063515760e9892d12561c7c1f18ab284ff1bdc04d426180a6015c1c681bb00d2098413f833d06be1bec2778ca706fa02ac56783e301361bdc3ef87670bd10d7e1ef8cee84ff01bc21e8fa10df5098635786ad051606ac130833d04fe0d7c2778ca71ed230fa1afc6a5159226341be8273185509fe3528c9b186633bc0c684ef123d09863528cd11862326466e818d06fa13bc495417980ae06ec03486a504c205e46638cbb197a10a4057833d04fe0cec29a835f0ba609b41c4837910823a3a1afccbd1976331c35786ad0516108c617840104e6262a19dc3df199509fe0bc8cbb067a015c65e82610d5e1a941c6827f192e00ec1be8ac909de0cec665417980ae0984352805302f20d7c29a855d0b12164c2e945e985fa3d4a2f1c42917c9174e01d8f2303b201922cbc6490b76188a2c9c1ef067a014c034826d04c61cd43fc82fd140516263528539091a06ec0348cd119b202bc2c4455d8d4a14e4246851d00a61abc356828b0846164c19e855d19d630ec1398993131a0f844c5455d80a606ec03484290b2e30cc057809b06ee1bd461387f90aba3bb22cbc429067a028c2008377131609cc13b8c671d2632ba2c9c6a50a7212340dd806919a230c466c80a10b1310a404d8d070dea33543fc855d872e3ce21afc05303760d7c1cd833d03de0f7c695842900d233bc057809b0de62024385873304c6109e1368f231d32062462c80b5816a05d21cdc3df19b90d7e35786a50d5a0a2c211835f067a0fc41cd8ceb1a5609cc277898c87e330fc1efc4ef0df50e6e352840113162b8c13984ef19dd0d7e352865f0ca630c466e8cd909de1004571836906262a320bcc05704c21abc352838d04fe00ec0bc833b8a6a14e42b082b989aa01920bcc053037601a415c833d03de0cec37988090e161ccc131826d1e4623bc0c4817902ea02dc7ca433b867233ac6518d2b01563cf219cc429013602bc0568c9a85731abc2ae86a519a2326466e8cd906fa13bc2a08b2a84ff015c1c686af0d4a197c32986ad084606ac15c85350a721584250831b04fd0ae6356828b0d5e1a942ae8339067a0ae4277891f15c62bac564898d00e6072c61543398d5e15746688c311932337466c840106fa15045894261837601a40058c0d1832303c6088053015e10a419e81ef01361bcc37b88090fbe1c2c399876704c609b4139826f1802302c02282611d32300c04180b5031205d2130c33d0376002c35786a5181209841be85350a723d4c2b0830509423012168c24f04920b4219bc5e70e710b4632d86ad0af109fe35786ad084606ac168833d03e20cdc1828cc7192e09fc617433798be31bc13f8c2685a3336464c8cbb18623194200818d060a242215ccc3f194e34ac13fc18d0802246a130c6af0aba002c3528e21183a3064604854115d507c63528a6114b60f8452b40578522015a0cfc6170b11050e19d83370d6e1fc209ec00b184201e635d8c1c80e33c9403c40578cb6194c02b82971d6206ec0dc833f19f232fc669858f18d23be42f385bf19ee0f7c2cd817315e9015e75c865f0ca6015c18d82971d6204f40a1807119f232fc2c78c690bce0c0405b8053078a1a945558f8d0a721234752811480e3197c329831b0d4a))) (q (q (ReplayFast.packedGroup 6 0x5be3528ac915e60cac4fe40b5805a0a6404e80b519f2334c0a1c2a10b1e179c2c7829919a6338c0058c130d5a091c11f86431a0632c4144862b04de276a09ec23f051104b608b80ce816b00b404e838d016a196c3568247047e15e205ac2990016303c6088c09067a0df4561409d852600b202bc243182500b6352865f0ca61ab402b802d19063224640809d025a386405a8c930c8a0c4c1c48142816b32043528e19191602bc2148c7d00a601b464185350a7214ec24680b50bc606fc62e8ef9190e0e5c1e4829d1c1a07bc63f412d813a00b4644806d00ae320c647812d0d76324a096cc8f0016301c6408c7d1906197c329865d027a0e2418986fb06f20bf4294852114da29c42ab812d096104f66478c8300b231f40298c81191605bc05ac6f50ff21ca463e805319060bf4729829d18fd02760168c7d00a6322403680571906320406d838d18f206d41be80ab016a02747588c93086a026c37888070e7e3a3c7a3826d0c1a3dfc135409d990631f406d865f0ca6027421883e3190e162435a409d815606d4036813d0c4a027209ec0ab036a014c74540b580ae00b46408c790156320c1be81b5071a31f40298c8900da197c3298c8f1dc6026c37886f5100e1fe439f872906260bf47a38a530506189418185810c46324a04ec0530c460a742c08f64805b015c00586a50d5a01a40168c1319f232fc6718053013a071405a81771c32161c32281790bc61bd41c487f90e0a04f4094815118d20c0479541798b1e32fc32d8653037231a477c85bf19ee3a742cd817304cd05de05a800b182632fc352865f0ca63404277817906260e241268e3b19620bc462882eb13da2844180832318d2054444640b5838a32fc67180530016304c03486a50cb6194c35681771c32161c0e88cb1071202d40dc8c691df209342cb40b58d4a14d429d81c50b0e02bc214800b1826178c37886f5100e1fe43cc877f016a04f45e5844903b209b4200826283a31a9429c848d0a6a14ec057842900a601a40f581d1037231a477c8cf7072e38341e441d183d602bc21480530bc60e743788581100e188c39f8625053a3dbc159417799c632fc19f8d0109de0e240bb87f30cbe194c18984ef086632fc0058c1300d21a940f781d103be028461a803b1c5e33fc34f82750c76340c34b8aaf16660c041918c6902a2235a13acaad16620c945ed41df83de13bc219805300d21a9432f8653013609d41ce8bcb0dea160413682730ff2188c61a87290c763a64729869d05e60c741928a4483a332fc029800b18261a9431286230b020e7405082ad186a29bc01d830100ca054463441779a020cfc0058c1300a601a467d816f0de61bd440487f90e161c140968c69016e0c040bb810d031204a40ef409d805a32fc02b8ce300a633e403486a5193a06c4055809d0b1e1bfc04d86f1100e1c6c39f81d107020ad431685350a76202c0a481d483a332740d8806919c602ac65f80530dfe026c37888070e7e163c1c68cf90016304c3528d0109de05e41268cb103d60e041ce82b50c1a2cba0bcc58f19c6196c32986ad0c8616dc681862b15ed02766718c9d015606c41c68cbf00a601a41c082751a0209ec04e809b086233dc0bc81ef0fe505e667d805302f218940e8409d81561bc4403873f056a02743f9427b99c6327405583390de21bd440387f90e7e1dfc05a82b484eb01a4352843309de3a3c5648b2f04be1fca0e8c0ab0362002c60986a50a6a14e477c853b1016123463480b7026a043c38088070e361cfc0e882b30312063413682639e4630d20bcc43d0362014c35286230a6a160440585391df208a42468c690e5a02dc09a87bb0e12043a04ec6f50ff21ca404e40b588521a9431286310c46340c2c085a30a7233dc2468eee813b014c31286230b021b3a016c06900ae002c35281bb005a02740bc8e19016a305c6628ce91a4e347c029842f015e026c37a87f90e0a0e2409e812902a231b413a8f2a827b077c78e8064816b00b402b86ad0d4a02740bc8e190c8a197c3298389016a04f4189814386f2050c568836914ed050e3078344827b0e2435686a51c32191432f8653197a2fd418982fd027a2afc1b1814283e30d8c0f84147867a0cda05ac1bb00d233cc6678d2f00a610a4057809b0de61bd440487f90e161ccc39480b5028e0de471f82d3044d02d60058c21037601a46708f3503de098c136827318823c8c74c8189016a316a0cfc19f157109860058c0f18320cf42f3889882f300b47d18179005a015c32f865307360d7c1ef8ccb17fa0c4c1bc82fd027901e6005807882f3015c1c441438c1e298a09ec73109e2050c1a2409d80ae0e3401681bb00d2002c352809d182e33146748d271942014c1be80ab060e348c09e853505021c7c3ef86f70e8a026c30a8f46827b33a465080ab00d21abc3528c390356063449685350c3614ec57e409d80ae0e34016817904c204f413d82b906f232a45f78c970cbe194c04e8ef90636317c3988345060a13c40a1c5e50bbe050c529409d99522fbc64b86a50cb6194c2df8c9f0b362cb4566809d16710ae60dd806900161a941be80ab0572333c606852d0a6a0a0438f87df0dee026c0288e791df2318a15cc0ab06fa06ec03486a500a60ae421a809b0de2201c38d833b050214d219dc1bb00d202ac029843501361bd43fc877f0016) (ReplayFast.packedGroup 6 0xf9a1f5c06d07d501de0338076880f110c20342ed8cda0bb223ec66b08f911ee335847a88f319ac23c426980d609a21f6c06d07d911de33584768a0b20043fa450390021eb2131c80f04c51406407879289ff203c39d44f18ff21f32276c7f90ead11264038f6c8847201c3c343e58ee61dc21f1c7730ec10f7e3b9875087371dcc38c43778f8a1f0a1b5c7c50f710d7e3e287a6868b1f143cb433f8f8a1c5a19dc7ed0fb10ce63f687c8866f1fb43ca431b90361f4a183c76b0fc50c0e3b587d085a71dac3cf42d18f761f8215cc7bb0f9d0ab63dd875a85171f7c3ac42818fbe1c7a13dc8090e4509d640b86aa84cf20543554263901a1aaa130c8130d5507f63fb865083e30cf40dd836c83c3014c72941df816e014475341d18d4a14020cfc6a50a05066e352850482f71a9427f41798d4a141a0b7c3dd006505b634285d0829b0e9c1ea4147808238ba005c00b1835050e0058c168283002c608413d8016307a098c03b00c904ae53a8264821f181435940db829a3aea05ac151023d028617e8058813b3b64399409b80460f5a04ac55708a902362a781e080f3153c0f140758a6a14dc234850480e31eec3b44061814e3d6202cc053037604c47a940578e221cb201ac3011d6500ce14a8018805b1dac3c840198016197c32986ad005a05ac74d805707120c5406d8019182e33e46748c6d1e8a0de452980330532335c12f813d00f100ce32f8653005a3a6c18a8057071200646368f4519d233e41bc8a53037e01440058c1702d6036c3528cc5006a32847418ec1030e30e40cd80b1014231540198e9719ae32d4126829d1486349a01ac01900ae33a466283890cbe194c0168e9b062a31b47a28cf906f2294c41e81bf00a205ac06d80ab0066335c0fe826d1da6186c14e8d268067394c12f8140803300b40b580db006a018401680191d0600d461a8ec103363144019816b0f46014402b8ce30016304c0c4806d0cbe194c74d83150cb61ab465f830100b2334c0fe8efb053a09342c786430b6e340c315819e80b3028472982730ddd00d600c802d1d82066c741816b0cbe194c74d831501b6015c1c486ad00ea1cc41f183e1006a0a64145805900e208fc37082ff00f325d41b1897280e300b402b816b01b600d414c82a1012901663568299051601b46338c43184e31941bc8033014209cc0b6898706d601c201ac02d02d6197c3298e9b062a036c02b83890e620f8c00c80750d4a061c058801b1d823a0c03686af0d5a197403c817b0286108c2128e191c5e3bc402c869f096204a40ec808d021a1c1c3ef86f7013602740508035187902766778ced092237e4553408d8ca61a7c6338c71006b0de46fc8b0e803300b40b5865f0ca63a6c18a80db00ae0e2400c8c9d19c602341c0816b0f4606cc028806d01b61a941808a6f14a60f8c769826d04be07f46694019805a015c087806d02d6197c3298e9b062a036c1c4873107c6006414c823f006a39f40df816b0cbe194c74d831501b60e2405880c1016a027464a8c4706f20bfc74b409d837e014417f809c816b06fc64d8caf189e0bfc0a3403580da3a6c62f8c6703a20df40b64019805a197c3298e9b062a015c1c4810f0032093401a409d81560df4747809b14a61bd412f87f9189a1c140bb40359d3605ac06d809d02f601e439883e302de1abc352865b0d5a3b040c380b1018206bc04081fd0aee106c0328129006a06fc0868ed102f100d605a8c6480330e3474d865f0ca60c6c036816b01b61cc41f183e51d3601e40e886a5030e02c4060812b192e3254623830503d600d411380190da21cb2095c6a5030e03047608189037e3a6c03c81df01560df404d8e8f0de209b440381fd0e36073c0958c4904de31320efc079197a313c6578f3b03d63adc0bb41d19d36317c6338c61036a02ac1be8e8f04da09bc0fe8c64821f002c609810f00eb01b4760819b03123a0c74d800b0d4a304460286e71802300c02881bf0066074403a86eb10121bcc2f1809b183210cc70c8c1c83a3002c136827303fa303a0b6c29910960a840b6410f9d36002c60888d3180a30240df837d1d12300c059812b00163a6c602805100da1a947608189039e1c7438f87f90fbe1c1437b810f013612342198539183905e60368339013633ac0558ca282ef02cc095810c8287050c398409d813a1cc202bc02d05a2015a0b7c03d0d5e1a94614414786f63a5a05acc6318be0dec17e8a5304be25d204ec3e1013a0bfc05a414387c202d60f88a68813b318c62f837b05fa29a203cc05100a6318a02bc16b01b6002c60b82971842179c1488c0e805b00b414c805705423ac202bc02d053201e467c8cd30286002c02b4079816a071401682990d4a197c32986ad013a05dc19e8079048e08fc34e838905120bc40e8816f1c32192415081df04c20c540a3817884c3194c34e815106f22b4c4fb832d1139077e678809519e6228c3148afa83a333a40ef8cb482df197c178833d03a205bc65b81df86f209bc4c341d199de05be277816e82f331dc1bc82ff14a501e604e80b5005a0a64150800b1822305c35286ad184201e470c864504c105de0168299013a06ec05a8eb90016197c32986ad181e334466b8247047e1a741c48289195a0bc41bc817700763a6462682eb143638bc78341778d4a30c437080a110fa267c41b83e31d1d)) (q (ReplayFast.packedGroup 6 0x300e344869c9803143c3594bff8c0e087c5fec7d105e11df62b385ba840f07ac3be878304f63a8415c8207045a0c842e34035826e00d22c9c59304512fee28781ae97f30e4c1e44bf783d608a2355c6ab0f39121e00f80251c02121a5fac7790f1521a643788690656219a5f9c3a107e51e3e1f4861f05a21e3a5f8c379056913be277817c816f06e405b811497df0ebc3334be5837e0452155c59b00da179c0f7839d0452218439782ab060e187a5e9c3af07e9067e0b583dd033d2f461958a3e8f6f0cec3db4bbb8ce61a6259cc461165f1a3c3334b2d88d205ec3fb84b6965719c434c440d86b610323efc5790aee01343ef440d8bfa01cc130833708192c4e34784ac8bc30b6407382f4880f17842034afd8c1a15942f54afb808e022a57bc4b90762121a37ac6f500b92bd60ee838a95e3035455b4aef8d0215943f84aed8cd60b3c5684aeb921a151a3e6c4d30f992b961638ae383ba0e3a56cce050d7d2b461b48a6283fb07f41af8476959f03cc3ca4acd8cc60bc252fca5f04e92b2628884cf0f112afe13a839b032d2ae622d8478956f116425f847895670f7c3d44aad84c21b5c3194a9d8fd60982546c2c707111d8e3b185ec94eb3c3435f4a63869a1b12526c2610dae18da521ca4d1486364c0c78d76949b29346d94a5f87c63b6a52dc52109e9295e0eb838a8db31b6423c4a4f854e18da3b4c76910211f3e3e78476949b36240c88d6e9487062c0c68d56942f063c6bc4a03808e021a4fbc11b08c2120c70d84b2939717dc30b8263103a247a362c5f704be1b124cfc06b0f5d0fb6218839707a23eec1f6498d8a9e14da4c3c435072e166c1e8497f8b360f3a4a8c0b711dd25361fa83fb0a1a202249ac06d08661122496c0ef05ed04e609c8112923f19e435f48198c7e114a254c8190ff50eae23584a90756199a200c40107fe356248ec6350dae200a48dcd610272352248bc049020124361bb8266921302cc05b8d4a91df01445dd48ed809a009a46bc56d11ab1a3433348d3855e027478d426583da09bc13248c78872162c1e548ab8c5a0ad2451c0c7024d226624f83d8850b0a1404341a5834a1aca419c51b010206ba1bfc37f106521f641d85230f42217670286bc9097137c351484386ba38c2420c1dd0fe5204e0ee8812907b24741aa8ac68e6f205c25d852310760d7409787369077116425d8478902f116440b483588b212ec2918e6708f120ce25d852302b2151c40dc3771045205e25d815908f21e9440f481583ae204e160838e901f1444359480d8a22120a405c6890eb5202623481d0820b03040c040ff820a006c07f48078c1e1afa400c21f05e11fe623184828fef0e9c1eb47f58c0e1aca3f9c38f052a0e2a3f7c66b04c11fb606887e38cd61f3c23e47e18bfe192220bc047082e1f7e1d083c28fb31a8432a85788fa7175c35147d18cc615f23e7c35f04cd1f36343869e8f93142c23184848f8b116409784768f87118c24447bb843e0bd23dcc21f05ed1ec615082528f5b046c3d3c68f096d1e8e34783148f3f0b1c321479788c2121a3cac21905ed1e4e28e86bc8f2315e43c6c65b0d650e8e33085790aee01341d183c28f1311842424787877615f23bfc5090ef71a94359477783b60e2a3bac33f04cd1dce2b485768ee31a3c08d84d109611dae2b580268ed31e9423c4767858e0e3a3b2c4430bf2102237fc56b0dfd1d8e18d8ec48ec3118c0bd475d8bfe1aca3adc5d70d390d1e76282cd13a60d1a3accc450d311cee166834680cf01b4033873a8eaf1ffc3eb475185820e2239dc44308111ce60e2838c8e6f1efc71885468e6b0ec42bb473380a61e0c7848ea11e1e1cc600782288e5b01b421a84488e5314340cd4725808e021205ec3cb017a0172391c0310e3f029c02e471986fa1ebc038836c8e2f14540d7471180760212385c0c701691c1e06381808e0b1824212470185fe043237fc569004d1bf623485090a5e05ea322c6970b9116be13781ed0c8916a62d485af0ccd1bee28c86b28df30eac1d486668def1e141e446f59cf608a2379c5e907851bc623084828ddf0b5417846ed8a36043a0f3c55103cd01de36e88cf0dd100ae015840500b61bb403b46eb86020782374c2fd03c105d619e81bb02e91b9e3008e0e818703f408280c305e11b8605f81268dbf01341e146db8242008c1ea46d580360192362c6c506811b46114801707951b3e1cf83d48d9b3ad411546cb89560f62328c65103c11b2625583d48d8b274c76246b9873e0f0a35bc58d0c56391411446b5892e0452357c39f07b51aae369805c8ca31cac14583308c8b1b2c13246278836021a095c06b04de07b409545e9874a0e8c33345e59e1a1af22f1c3770a8917861a2826686332dc40f043118622196418c45df9d7e0f2a2e9c697066517460558ecc873b014c1ce428380a60a0a177c04b05dd165e01e80648b27015476144af895e12c22c4c06b1e51161e2168f428a5701b4295455d80aa337a296c5191c9505de0d981768a0f06cc7a5405d809e017202fc04f00bd016e027805a82eb01a40ba422780a6089a132c06b04c905f6034817c879b01541e643cb80aa0f2a1f4c06d07d10f2602a83c887a301541e843cf80aa0f3a116c053045908a602982288457014c115411580a20452088c0510221044e0288112821b014408643e780da) (q (ReplayFast.packedGroup 6 0x270a517cb8b0bee26ea4b6ccdd145e25b200ec01d004a0f0a705c04104a9296e61d8e5b14b5381e32587ce91ab159c46a4dff8a3a341a52dc45b14b537f62ec821b0afd37d61db857c966f2cdc50d835312e1132626488bc9bd3131c26588b498c331842f985f713892a6e33b86731535379e2b5820d0af913262648b7c9bb7036c70e4c77944a31dc50f4c9998aa28b445e8329161d29466ed8a5119322d7a6edcb5716fa12f45b14db587aa16e26d9c4431439364e33482629b23130451045ed8aca18342f64d8992be0d4c5044bbf89062efc2444a3b8a46148451d4a2f8bfa28ba6bcc4cd098222c26bbc8b5098a2d8a6b8cdbd1bb615046ee4d6f87f6109265fc5ff197d34ee1dd8bd787420fd24e7c60f182126fe26e86a2937b26f42fa85f70be626fa4e6c9cd17ae17dc4e749cd8be617ec4e649db93b617dc2f989de9a6f34dc2fa85f7138134de4ee85fd172d34d6291867b0bc934ae2fb85f31305178e29184c10bc63042685c0ed1a152c8634682370ace173c2db4a4f8a462c821c6ca4f0719349e2948c109a4b184c2e186329a472ad4190832b14e1347e1ea85ba972b148c26089ae8bab175471a4409888601cc20443af875e15da4edcbeb0bf627720e4c523039126f64de8b950bfa276a42ecec50cf2184c291885c937b17e42fd89bc8f6b140c3da4d1d8ce61d6268dc35711e123d61ab88f4977f03b42734b3786a20d5c4d3456f8d1a15bc3334ab5956a2cda599c5290a422efa557caaf166534661928df89a2f03b461447598cd21d6268ac56b041a15e2689c5ff0ace17342bb4c4f8d1a313a663c5ff198d33de2ff8cf69a2339445954d0f85860a3a686c459176d25764ae88e106a623ea472c35106b20d5c4724d0b83ae06ba672c6bd19ca1512684c2670fe20d7c17284789a0f185c33c86bc9a07116c3e74d0185ca1fc267fc35304cd33ee039819899f30c844bb4ce78a26339a67bccc707f133d632782ec99e7148c35e476b8afe15e41df876a99e317643244cef8d1a0c5a606c5d718192c4e2348b128f9f19ac3e74ced81ae21aa652cca505d933ae347811b096133a6195897499cf11342ac4ce5887a182c3204ce383ba156a5f7c6590d390eb61d68bee99c3098419d8cdf8aca185c2f54cdd8bee17d44b04cdb80e6102a4aec35b06aa257266cc07304ce0d142054cc7875e0e8465fc5d90aed328e6518a39198e2c7a651ccbf19452ad618e8ab499af0b0c4a94cd5863a2a52669c7a71626046c2744cd18ace17342bc4ccf86ba0e22666c4bd16cd332e2918aea99930e9c1fa4aa186562a82663c31d1541331618e8914955f0c745574cc395fa1d5c65747c18a8e1f0434c4cb7996e2d02660ccc113f20d245044cc186a20d2c5614cbf865632f61908a6a99770c845374cb985820a3a65bc32911b932d61928a149947283419289e89427328c50949ed864a27b2659c4d5095932c62638b78995f170c5dd4cad898e2dea655c6610caa12b2654c0c70309329e1958b1a994b193c23c4ca3864a27ba650c35906a224ba64fc90106aa286a64ec35d0d7d2ebe33c86130d792ea65d786131751326e307861717012eae307861717552e6e29085231735292e3078617149532662608b52992f11b43334c95896e12b408c84e8977314a45dc4be197c214845ec4c93815e3ef22c9c59302cd1cee1a5873a9923036441d4c8f98ba2e12646c60f1c0d2c961958b2484430efc110857c991719a43358a389913184c48f4c7b898231ea643c1cb1219321613187fd1655320e1628388990336441bc8d9298ff03040814a51898e12ec5b54a19943227d41928a5098fb3b7435f434786960d1a55fc66b06b2036455f4c7b8c26148c4d74c7986aa0d2447c4c77898e28b260fc9e5064a28b23c7c4350f1d27de33c8c1e915702bc455487d8cf621f24bfc4d113ed251e055894683270d3c0c944ef837a13ba380c43912fd028e0df870080cf17e4033402b814600aa2c3c0ad0b0d31d60558f468a5710c429543e788520f9a57ec5f315f905de028817698e7166c05e4c718886151255bc0d7156d31be153838e98db195c3504c6b8baa3972634c30118a5319e33185ba8dc30e4c1e64593824a1b840b440bd817a164a632c1ef0459249e0248102907b20f41a4834f124d318e197832b110531864e185fb175d30be1ac835b12e1285e6178a171b69317e288848498bb184c3078b7e98b322f462bc5c3116d315662a8a09065a229a62ac32b065e2212629c1eb044d314623181d0989f199c2f4856f004d26be33889af0d790f9e1ca83ff07cd31362d183d698970bf41414c49828a029402d4c4780720eca621c4fd0a6931062cd8228987f146c0d74c3d8a2e122261dc45b08ed30e60f5839c921b24342a44c378312060261ac54d09d614c2619c4fd030930c62a986b2985f06440c58d709857103c70b87c9078530a62bb8c278cc21222283c3050a0d308612f8dfc983f184c2ce4c1d83de0e724fbc68f13ed05be00a83d0828705bc0a14c1b891a14da60cc5670af1305e3308655096516f67dc87268b7316f432a85b8982b145c3c44c139a9a06cc6a44c118ce21af24a8c1b912a102f600b80050179303e2ff8576981b1a1c34e4c0b88b211da604c13b1a75301e1168eb5022930166028de70b1a37a2602c5910b3637d22f1c5e31045) (ReplayFast.packedGroup 6 0x9c06e83b108da046477180cf1ca2189c25c814703fa0af4310864689ff322c5508a1313da28442a387bf025e283461d8cba83fb27cc59b81fd1682299427f82a70c8e0a8412c44ff87061dbc3b684ff1c0a09f436085f717c127ce6458aa1142629bc4f6c32b064a27b44ac89f30a4217dc71f4a6f9422151c3df87bd025e381461d8a0d06422aa23c7ccf71caa17fc2ec8d15076e009c06e857904d61e7c1fe8625018e3bec2708a510a66331c0b2823f07aa29bc1b882a31baa1e3c2998a5109c22ccc59e832b18091e3e6e88de51be237bc6e58deb0b220e5c3c74a6f8a3629ba77dccf71caa17fc2ec8d15076e009c06680c70f3e331c77d8c971dce1e8a77dc51b06e229be00c86b29423148453783211421105e238817f0e52105c0d64ee38cae19640674e558bfe0efc6fe479f8a3617642ff82c70f3e395435986490aee103c7744cf799ee3c2c7714eeb8ace3752771c5ff0bb23a6c7758ee29bab1a3411b8d1e947728ec5274cf78bfe176467b85191e161acc0198e109b7b15a41dc85769a4714dc2874cf79a4617fc77d8cf697472e8c6ea83811b7933de2ff85d91e323c846918cf71dd73bac74d82490285348e2ff85d9057a3842509cd2314253c862bf85790ad20f0a78fcf1d064a0cac4f24f1d94120c845334f198bfe176410d8dfd00823c3612d829304ad2e765808b031d5e2e721b1c32b06c627e2757cb090c2e2c2a74cc5ff078237f211ec311047a15e46e7c6630caa0c526e1c6711d31334622d847a91270d8c44946b98bb217fc6688567046e370410d86b89b831a342dd4d81858e38424eec3c113b92f3e2318467030d28ee1958a3a973b116474540c1835e06ac060891696672ccc5ce8bce95570fdc00c4aa99552341c555446b8d1e11aa111c0dd0259038e11180e29aff2c0425e8b029af714bc40441419d5e05024e3c3b908ca12220fec9c713a2116c0fe4c958ad63252663ccc707f509e63528f0c84e709cc6e78d8104ee370a139c27304de09e46bf42739af609cc6e04f1186c60d0a786c627165d28365068c3b14213ade0a08eaf003130166028b069caf05fc75b4b2f88d22cba6dace571b693c2e66383f49e0f097c1a04f05809a15da781ca67064e229a0fbc1f704d52b6e1d0802695ab2b6c2638ad49e030fe42b483a10af9263e1ab834b131d348669080189dff19941794efd89122b2424586570cca119c70084db03ea048418b488d8cc215f2360c6c11cd2223277dc6a51d35322e3368c8a9d3319ec74c4d0d86c62b8264ac6550cc232540134ba59682269a537ca6f0a4229c25d0cba11a1a2e92600c6a518013be653e8a83098e2a2a708c4510c91038e7088ee501c53bde34686270ccd2ede5328bb696832d0458f4c05949e2c246028dca8f1f179c3c74d79873e3b925a0ca7915a62bb45a04d779af235da77ac3171de7032c33340e381c60bca64bc68f192d2b3656685789ddf038c0134eed9362131c4d5407580ea05fc29a4ee585ae0b6401349dd87723b92313c2db1dd9011e023862693b31a3c08d8e5083fb27744ec899712e2271c2b28679059a19b40fe4eed85ba009a775ce9b0c863ba615180189bd337a445784cd16ad2cf651d8a248d871af4361867915f20d8c59e4ee581ee3b6a771c65b0af12ede569836914f12e762918bb697372e6c5ce44c989922d7a76dc5e105ea0b5c0134ed98d1e11b416e86669daf31dc1958ecc97bf1b0c48f8bd50a422f7a769c11b06213b4607582f6868f19b41a34ecf86560c745454ecd961e3b0e58084c7160d36ee0ec855e911b19e455d488b911a14a44454ba386f20dec6dd4b9d973a14a45d14a6586ca0d8c5324eb985ba0c4a382c51b0e09143e287817a94bb0b341658a5c9d6f11c40e84eb38656257a747ce8f16391ed63da8b5a9d632d7c45e84bf16d53ab65ad84cb11713aae4d684c510e533366668b5a96ab2d5425e8b608823104435947b58f6a22e272bc68b0b6d1ed625f8b6689e71a0c22e83e10a52395c3da84f29d4f047c2594ea586ae2662751c32114f53a7629489ce9d3714543594e998cf22f0a74bc1d90ac11a7e32c869e9d27096474882529caf14a472b4e8f865628da48ec60f123a2caa72bc45d1cad2a7e58e8325153d1a6e34d8ec49d1719ec73386bc98df31bc31a4e8989be1a7a741c3651e1a322273ec81d0d7d2e8622d845d17411ede28c848489ef1edc27b4e79864e221273bc3b50911399e2c1849c89eb193c27a4e61815a3ef266ac0af1d1d2abe5578b18956b1a3c7394a49956a292265eccbd13db0cac4f64cbd99762842557ccd5146529165578a44954332f41928aa113d132f665e8a0c95b32b643f2407d80fa30fa72fc2cb0d061412486c44312192ed629085231769387633d8e1c9cb711742824e5381da13742424a4f8a42293a1c6c1c507190eb61d683fa9ca314d42584cff8bee33fa20ec3dd083929361548353149933963df881d19c9392e1d88e45843215ea235c46b0ccd38fe338835315d638e61bd8f168d371a6c27a4e338d3a1a8c34384e299cb19ec2918ce49c63148c5d74e2788862d72712c67916c93886154863494af0d7452b4e1d8c1e1792706c51d139d2ca618e8b2899bb159c2bd4b8b83ae1d9a548c5ff19a128be2ff857e930328bc2fe85f5130128be54885f712f1270e51785fd0bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13266f484c88807100c505832d06522c62505ca0b065e28ca50dc6bf0ce22f7a362c34d059e1b12474c8e91a7e04dc6d048e982963022454cb1f125e036450d47a38c4e1e8a355c6ab115223a406b88e09153034c06a89628d5721dc43280d910e110161a88ea488072324443832b11510ffe1ff8d970806357a1ffc40507fe3572223c0a90d56111a7bbc393118d3dd6215854308953dce08d84e0990f012c081444787fe111a44ac355190d224e449889492330d541a489189c4b19ec7124bf386a60d544734415882a13ec5f94f7183ba0e1a7b7c3b11ed9152622185489e8b0d5c03980d90331285e22c84bd08f1063650b818c83271dd40c94e0f8c12383a6d8c2c11e8935d611b82588d131a24350418f9aea063c6d847b18bfe1ec26b9c18f1ae5319e32c8c668ed718143b54025804a008c16f4f6d8c0a15da72fc2131da11f5e2fa866d08ba0f8472f87d70bd5309e28b83bb184e1e1a7b5c5f504c53da6011846f03021ca2107c56b041e1e1a7b2c6690b862a727b1c35b04c53d8627e85309ebf132c4424f5d849e0e3a7adca1f06562c02392c41b0e493d6601d81689eab0cac51049439286035c4804f5383ae05a27a8c2bd046609627a5c6210c853a360578e8c9e9319f41b4834f14e93d1e24f814c9e8b0854303828e9e87085430385789e83145c1dd8482834f069c0134da3837206c40de8da29e533ca47a64f3f88c23cf6347811b0965399e22c867b02b2148c25d8e66830b142428a818497eb146466a43b3872a0fa45fa83b2807700ec0434f3b9a420e8400c477188c21dc279ccac90a22133c79ac04b09053cbe08d81649e5b18142bf4d6d8a3212220c8c2fd0455062e0c8818b1ad929e617e8a7891b72f0c46d84bf17593c8e2c88e8898e710e46394d9d846e094a6cac66b04c5363e2c8859b1b39361e6c38d509b17090c791476d86de1db20c6cd611b1606346ca4d879b0e06346c7474585021d1269ec133028a052469e4bd7881e2f5a795c747055d3ca67a882ae9e4f0a040ea473986ba1ce2792c6770cea29fa70ece1d17113c8e18683869d1b3a3445548d383da09bc4694f19804a008c16f85e88b2b06cc099859502193c2e06381209df70e9c1ed4ecb8b1a2fdc764c72f06061712103c591040e0f2a744c733079639a600880170739395e2fd85f70c3d35ee6bd819b17ae15ea729c43b085e15124eac5ff13a932ee2b38cba9ca304c41284a69817e048a4f3ce5114d20cac4f34e51864a0c845054dfd8236059a223c429088d2fbe10c8bef05e137be10c85ff15993776772802701be0bca6d4c56d07a616ea1d2c5ff0432345470f857905ea0e9402580df004d35ee3308bd3033535c63328659096135ae6d482771ad5345e32c82f099ef2e5c4034ceb846e1a342db829706de0e22671c237062133567008482998f10b40e18cd4972f0d745cb49d5858e275265dc5cf0af11ec616385d90f62190a658c29904a531be0eb83869043183c338838b06ba201c41086d718dd02ee05780ba9943013c7c34c9f8b4e386a64bc431072e0f2264ac0c718651ad60e086b498a31534228445f8a163142203c5f9080d02ce059845f093930ee21c81eb0bbd301606c847c9807198c32a831697c30b5473f4ba58bb6300a36cc4590db21a62162c603058a190a5cec085051d2e5e15383889683328464f406186020182269c68709a51c16040870495531464729495d8bfe37f2472c8e512b9088630482208f0f18143c34aa18a1235ea3fcc50b0ff129be3448e888e3301447654421836a1c6220fc4210d62107a532c2fd18a5296e3d7874717e1177e2cd85df188128ee39586e300b60014114495180d22542269c4d30d41284610f828e941b012c1e149f385b20bca4f6c5ff0bb215e23cfc4db18bd0e0e1a982a907051e3e26d8ce28edb0aec1c346c1999a14bc6588b5a8ae315c45f585f9172d15c62f985f5173112a62548b2a8a67148473440758bfe176403a8219159901d62ff8cf700ea020410a8d0e89ff17fc27f40758bfe176467b807509ff113471b43ad823a0f5c25943638d1a08dc0d6c11d062d069e3138c9680eb33dc3cf8c9919ee146c2ec85ff00ea0eec68b407599ee39542ff85d91a2a01d42bb86610cc615a40d385ff0bb201d42bb85690cc6198468a826b19ee1e7c72a802701ba1db40d680cf022e046429984e106e21b045098a3b1ba236e46ee833d06c62b0a0d6c0dd0bfe17642bb85690a3635bc72a80c7033a06b42708162835b15a468983d70a6a325203accf71caa17fc2ec8d15076e06b4330866300ea069e013851b01ba395c0bf80cf023214da03ac1ad0ae2159c331866119ee0edc1d885ff0bb21e7c72a851b0ed603743b68075019e041c08b811906e2138429984ff038a1b040d3841b038a14cc2708a13147635c41bd8b9c80eb195433180c71d9205ac32a86630cb60dc43c78ba514ca27b459983ad00ea13846ee49ed8ace0f5c32d83fb00ea32523c7caa11426296c65e476d8caa198425c8a510232394220bc117062d07f608d8ceb0cca1e8a0d6ccf71caa17fc2ec8d15076e009c06e851b082e33dc72a85ff0bb234541db802701ba15e410083b10f3e146c3c781ad035201bc20d81c503fa138452884ff0c4e045c7718165047e0c5a27fc53306e213fc360cb33174a29946ee41fd838a) (ReplayFast.packedGroup 6 0x352402881bf0026354414c8d53133e0b4430f85e70d7635746b184111c8d004e0df8051060a186c787808f16e2004c116461b801a003c60345a18c5a02bc14f829b1aa2354c60d8d4f10c6390c15944fb87a62c7a208c3d302da359c24684ab1a920fd42c084fd1a9616fc6aa84fb00d630941fe85a10822357a2dfc293052a35446ab81ef060a02da2d0c1b900a2168205bc22d1d6a02da2d0c62d192505b66b3842f087210ec21a8d5f1ab6358c6ae849f1ac2127c6648e47182a14bc22a816d0c361b045c341398b0212346a881ef1ac2352409c8d5705461a2c0e08d6303f2198425285be83f335240e08d630372352c2c0848d03de358409c8d57052a35541518d670d16309425983d31d4a35742f388611a9e07e401380cd0b42395c6b24139837e0c14116872b0b4a044c09c812900ca34e2765c5810082013469c8d4f123602a47a686dd119e3b2c6a9829917ee3542765cd4f0b023b2c79bc2351aa13cc6312862d08aa357a78ac1b3036a35241868d569de703247794ecb83da08a2764c11f1a9139ee2558d62992b10b47984c699abe02bc20a48ed891a3074476858d1aca09346348d4e983b1cac2d28301022523b6180822a907f1c5c64a476d836a1122373c06b1e1d175609482f9061e34e42ea8d5b08721db42efcc1d1acd175608d83d9061e34e4049812905f2177c6b384351aba175411d8d508bbf160414e85b11aa635443738c64861f055418745d58236177c09482f90ed90c3e08d8c2502a217546ab8309061e1be46ad8439192d1be637c83d48edb024c21c8d67053a354c0f782270dcf39ec7a745d59a9a046c08b812905f202646b0837b090e356c2188437087235746b18d6705420a7414b8d511aa635540f785d100b206246198d4a890f1db41ea86cf07b2121c6bf85d5161d0ae62f488ec8073051c6ac815d0a9e3b246ad8c25011a1b9c6af842b07260154717801b1e6e00e46a48d6502de093c1238d671aaa354415182b9015e0c046ab8311079220fc0df8f148dcf314437384549d93226424f8c6b09cd3afe0d981b11a92352c0aa84a11e1514960568055085201b41278d550a4a1e7478781b5036e06cc0d88d571ac635246a580c71b2e3dd4744cd6102aa3cda6cbc62d192f0a8c6b345258a4a09346a74525872e2dc412385251aa2359c5328c2b8546355a604c38103a92fe621c88db8542359a322c4b917f235640208c97079235741c88c2a82df182c15c86451a92236c09483cf0872166c180822b0e561cbc2d2878502de044246dc0651de2356415c803f1a9e0f3c344ca330b361e0c7508bf68c8b359c15c81511de2356412680651a9e006c12380b51aa20be45198ebf18a510561278d54879f091c6a842b9891a0f3c15c8d48879f123424984971ac2358c0ae81470a9e023429884e30a321f0a15cc1510daa048201cc39308560f3c01c8d550c62365c2e242078152017201cc2b91ac2051c6ac8393085609246a78039040e090c6a843cf857235840a38d5907260f3a15cc2b91ab20e4c32243cf9ace18a429342b98c8a004400b82b91812365c21583cf091a124c6a481511e160a5c1518d4b054235546ab81bb1aa202bc1ce42b98c8a0e5c6ae84b90b8210ac1e28d670176162c6aa869705720f3c2468493091e35246b18151024a048420a86890486032c24285b911b50ae6314858b057119167448d670b16231c31482b98f060ae43224e89885630241e58d978b2230761508d5098131e0c7508c08889702bc318844a98130a741508d531aa207bc2c882288a4b302429242b384de0aca293c58b0a4e231a2efc14d1ab5147e0358c1c87ef09346b2862b007e166c21c83f7015635347178d610d2e17243e5851f119e365a1fbc24d1aca18ac21c859b1c561d0c1538e89056a0d9c6ab8d3f0bbe0e5c14d83f71ab938ae2cd84391e122dc46cbc3cb002e310260dc0bb1aca1f741268d388fbb02bc63943f79aaa0fdc69c80a718e50fde6aa8d5303de166c114872f0c16089401f824d1aca0a943c2859b08720fdc6b187dd1a9a38bc6b0848f079d1f7605581b71c550fde6cb87dd1a9a06c460d8d4b09fa0fda3eec7850fb9218613788609b2f07bc2c882290e5e1e1403580bb0872365c6af80ab1a9a1f762a887dc9d4b13f47234e579a7e18ac2c68ec9045138ae2c68d971bd301ac37a4d97873a34fe0f786f58536354a000c001001e1bd2030c0611a9134ce2d18d650b6235442c082a3053a18846ab8d5310c62dc43a18e2b1abe18c45f84c3f9a92246c6994c1b838a06cc0d88d491a9630fc64a47dd98361c02292cd3f1a7102ee05d88ab0b1618b421585250b8b0f2c293cd970f05149631680af01760acc1a9858b085601540088525079e1e0c78482b905a21e7478785c91cae112c1b385271e251496008862d015e02ec15983530b1610ac02a8c230b8a1e743ee8f0f0896395c292867b06ce3c5a2e2c62d0b1613c42e240bb88561d0c3a48f0905a6231c05d8391072e0ff41fa8d5c9b43355431680af1a7e35946d08bed8f061b945f688c69b43162c6cbc2b90b8934fe0578c731aa218b41208d4f005e01743728747056609bc61dc2991aa53026123824d1aa230ec6a74bdf856a0e046a64b1f8d8e0f5258ccecb1a9d28ce2cd839308720f42363c4ab0d76358a25bc6c7096d282e2428e630209)) (q (ReplayFast.packedGroup 6 0x150c21e851d036e157c21680a908021fdc2c085b11aa2215461c4401887a35742138d510b620f5c1cf841f08022d22213c06d085a02a40298c39126a16043cc83d7073e100422243cb8e5e233c3c286dd0796001c02f43e78b360b9e14b8d66855b044c6ad80391a9a0ab46b282e71aaa02ac1f382a305420a746ab8d511aa606d41be859110c61cac5b882810e86075421382b487cf35946ad8d670b1635541f38299047e08d46a982871a9e09bc4d943e79ab6359c6aa8d5107ee094a173cd5b007235341498295052e35446ab8d8f0b720aec1bd8b08855b10541268d4f0226356c01c8d4d0156091c6a88381055a359c151863b1aae11540da8a650a763c9c39542ad807235341c081eb015631043958b7105021d0c13f82b51aa63cc414d853b1aae06d40ea4113807235340898023003e0e7c1d382e71aca093c6aa83e700ca0ab40b18d61070212ac243812687cf093c6aa80391a9a02ac1d38d5d00da0e7c6ac80231abe107c1ff842908e635842a18445109a1e6c3cc8fb908920f9c0d884eb0923061c6a544738072353405588991d7e168c2d38d671aa218b40298f6685cf044c1d38d5d00da0e7c6ac8391007235342398d5f083e0ffc054842905ce226475f858109220a4c1488d510a3e354a248c84d1abe02a42e08d550c62296c5a78d570546191a173cd5f0152170401c8d4d1ac2150c5a484450f3a1de46238d4f049235543188b4f05ce1582239c113074e0ea41cf80230072353461282ad1ac211cc6a486cb0956049c24388d706f60c246ab447382260e7c1d382ad003e019401c810702c50ab624f854d18a214c422a86010a1a1092089c3d71e6e00e46a683d5095635240d9848d07ae16041568d670546355c1828113053a1c246a9836d9d423192156c0391a9a35240d988ec815302a405682ac866310dc6ad843b0866359c6ae83a718990b9e3588648856302ac05382ad9a9a00e469c427f84de251a102c0a71e99079e21c843b086a356c0efcd631e8e35720e7c62b056905be3678d58828f0a7c14a8d511cae355209dc30b0cce17a40658e0108e502e66ac83930a4d005602a80391a9a06cc099842b015a0bfc1bd801501721c2476a8071055a1c743738331039e0b9c09d806904fd04ee0cb871313a61cec1b640b9807235340d98055021a003413f401580723534056842b026606cc61185a505020a2c089810d03be073c1988497093212540588015017224240c483591ac630cc0cb8d5d0e2a0e6c292850504ea35942c2862f0b8904e617f81eb044e1cac5b885a51e1e003408640b585fe352204ec2931aa900e609c80390486355201cc0b51aca04e401c82a11ace0a7c6ab862b06f204e411f8d4f053e355c14c82331aa61c2c13781ed1a960ac404e8588807304e414f8d57016a35946a481471ac600e46b082931aaa04ec17f837902dd04ee09c82a11ace0a4c6aa80391ac20a7c6ab84ed0e861d4c74381bf05fe0de409d88ab0226357c24681918aa214da0a3c139053e355c0a386bb1acd05be09d85d2828f0a8409ccd51032204e46b0815d028e356c14e8e2f1d22354c00f80291a9e07bc1eb858110c61c9c13d820504de18546aa41478272358401c8d63028e35640c88d51016a35942c88393086e0f2c3c18ea110c60cd209cc191066a354405a8d650922356c2c881910b8e357c09c8d5905460a5c6ab8d5502de17244318d490e5e1e14370848d091e04947858d6305f2352c0f3837300b1172618281e10e5e1e1424986e08b8f064414e8d530322354405a8d6505460a5c6ab8d55015e18c417e8bf11c860782248c0b5027212447488065003e33741eb44919aa2064414e8d5302de0b4614b8d54827302d46b28ef10d2e35440a88d49060212e435181391ab616442498b8315162dac6338ab48273064477881511a9204a402084b91aa20a7470d86cf1aa616042468863027230720c8c0b51aca35446b3858d05a212446b086970b921f2c4678191045234fc6ab44919ace0b4405a8d651aa22c640ae8e9085a302d46b28d510b1a1894314862b1abe35541248d4f17ee1cbc1818225012a3582112c6970b8d05be0f780b51aca04a40a88d490602089c39582a30516355c1bc85d2816b02d46ad85cb02de355a05ac3cf049a353c11280b51aae093c6aa82fd14ca0de43958b710b4a0a2c3a182d11ace0a746268d53003e09bc0328e2f055e05446b08c6909223522168c24d1a9e02d46ab8a6516e21d0c395828b0b4a093c6aa837905fa08944558d5f0d9a352416884911ac11b3605a8d5702a21b0636386da8923355c083813b037e0c441998113092237dc2a88d6282df091c0b78d508b970a7c05a8d5089e31e7427885ca8c371b340894615828e09241278cdc89f71fdc6ae441187ae0e7c6ac42d1837e0de41688d39014e00d409b8d511dbe1d1c15a82991aa601ac770861511b50b460ae80391d2201946b1801f054e1aec6b383d7189a08d4129416f849a353c5328b710e861c9c42f824f1aaa0de40f5816f1ace0b4419ac29d1aa50b460b7824d1a9e1704611826f04ca3c6c15882af066a17cc0578aac816b02d46ad816f192d02d614d8d53049a353c1278d5503d6089405a82270e4e217c13282a31ace179c6ae85cf0fed02d617c8d510602352405a81510da908b66b3862d085e02bc2c0848d09f6) (ReplayFast.packedGroup 6 0x352401a808d00f2359c2cd80131aae0a5414d8d551aa616844318d5f0e5e1e144c38a331aba385c6ac408d80d200b46a8809b1ab6005c6a480b101220ac46aa8111052e0a4408a8d671aa61c242cd836c80f301a40168d51002e352405882a3053a355c6a981bf060a243a01ac069005a354401a8d6300ae352c00b8d49016213f46ae806d00f202346b382a31aae06fc138408d80f2015c6a580351ac613f46ae84eb00d200b46a8809b1ab6005c6a4859b00260fb46ab85e70de901e603480351ac6005c6a480b101220ac46aa8111052e0a4408a8d671aa61c0c7dc808c80d300b46a880351ac6026c6ad80171a9212342498d6100d202a41588d5f1aaa15340888297052214c46b38d530b3631942de808c80d3026c6ad80171a92124c6b0848d006a358c03481b3131a3532034c0171a9200b46a88301091a00d46b180571a9601a40368d5d09fa14e2034c02d1aa2005c6a480511e1e2dc40348d67053a07846a940698136356c2cd822a805b00d46b182991aa60a846b3806b0526355415880171a92014414f8d57037e3e5c016808d016201a46a6887b00f1023602b8d4b0136356c27584fd0a563572034c2991aa601ac1498d550562005c6a48051053e355c0df8f97005a0a846b380351ac6015c6a5809b1ab601a424684931ac2153c7b085311aba13ac2954069807234e41498d550562005c6a4829f1aae06fc14c8d5300d60a846b380351ac6015c6a5809b1ab602c44778129123602346d0817f1c32357a01ac0351aa20a7c01a8d51011e01a204ec2451ac901a66ab809b1ab602c400b8d49016a1ad476a80351aa2070402886e7187500d601a8d550136356c0348d670b36026c6ad80171a9202c414882951aa6355c18280c70d6901a61688035802e35240e0809b1ab6125c05882b1006a34e401c8d4d00d2359c0388079826623ba038c06b066901a615880171a92070404d8d5b092e166c03440358562005c6a481c1006901a63998e6907a1015e03480571aa901a603482e680af0ac40348d6700f2354400b816b1dc635240dc809b1ab602c4151829d1aae354c182833d00ae01c40be8437085613ac6b18d5f0a7214d42368e2c80d301e46a880171a9206e404d8d5b0b3610e404e8d55056201a418281fb1aad027604d8d5b00f235442cd80171a9206e40588291052a354c6ab81ef0b7e0cf418280b7091a124c2ae80691ac6358439380a91142357c61a817c80d3026c6ad8439002e35240dc806900f235442cd828280f301e4047c2b1013901e603c80171a920a6414f82931aa6355c6aa82ff00e101e604d8bf91ab501c604d8d5b002e352403481b90162023c2498d61092e358c38c812900a21ebc0388f33114205d419e81f1031210841b980791a99026e04d80cb1e6d07ee14a829b1aaa354c158851e8197005c6a483010195044600b8d49052a355c14983051aa1032e00b8d490046006c1ea83d7091a16040658d390072353403281b3046a04a430d8d508197032c6aa802307aa11b424683d7002e35240588111093e358c0e081150b4a04dc1588581002e35246128a3b1aa2109c2d880cd1ace352c21d89508223032c6aa82b100460f542368e3d002e12c448d81110b4a1b8c7a741bb8072044c09a8d4c8223005c6a480b1091a127c48d81108003000414140cb802e3524058802305260a541488d511aae354c1ea83d7091a16045f280c79d6a319205ac0170169015e3868b7103de0c1411340178162008c0638d4b00d206ec00b8d67052e0a8c14e82a11aaa355c6a98d5105620cf402980570196356c24a8d630932357427784330e1d032e00b8d67054235441518d57053a354c37480171ace0a846a88053018e352c1518d57053a354c19e82971aaa0ac40dd80690162008c3938b71114214147874057802e359c1508d51053a354c0f782971aaa0ac41518d57018e352c06580c9184a16042d48d5b0a1a015c1144017802e355414a82910526355c6a98d5103f61c9c1fb858105fa31921fbc1fb0e4e005c6aa82931aa20a546ab82911aa6026c6ad82fd0ab907ee0638d4b002e355414a8d570522354c19e82931aa207bc0dd80b10046217c450826902fa179c276401783f6356c00b8d51004608d41eb41fb802e35440fd8d39009e031c6a5829f1aae0a646a9833d056206ec03484390f5e1d1c1bc82b111a6073c20f41fb818e352c00b8d51053e355c14c8d53067a355c01c8d4d06fa0ac4469823f1a9d005e15881bb018e352c034802303f6358c21d80171a720fdc6ad8fb10562147c6a9829b1896355a1fbc2b10b3630e46a78c1b07ee357a00bc1bb00a6031c6a580691e1e3c243d78ea10a4e356c2cd8c410506005c00282f907a2166471445278376031c6a5806908e73904650858107b700c420841fb804607ec21c86c91ab507ee02982b10376031c6a580690196032401187af1d4207ec6ab81bb018e352c03480230d9211ca0fdc29b1aa607bc62081fb1ab506ee0638d4b019603240118091037a06c40dd8d631a9a355c1518039053e359c69c8d5103f631cc6ad41fb984a051c2558d6503f60f6a286c1bb0162008c19e851f0a0b05f421884ed89d60fec6ae4499929a0f6a24ac4ab07b511ce6ad859b1895109e2d685b30ccd107e6b282411a9d02de24b859b016d01de6a980771aad100601c8d4d1ac2))) (q (q (ReplayFast.packedGroup 6 0x1446b38055047e3a446a8812900a616341c080c70226073c6b187430e8e10ec5b887310f5d01560068d6500a2359c31580111abe0ac415380391a9a353c02a8d5105320a7c11a83871aa60a1c1c080c700d609bc2d78837179618644d04055801a359431582b1007235342c681eb04521adc5b8826f0e8601c2028c00d054e0a8412980391a9a0a8c6ab81b506fa0a846a8829d1aa607bc00b8e9102520bf405080a30ba1005615880391a9a005c6ad8051002a01546b382a1053a0a8c6a88d531aae01ac0f7886306fa06d41ce872b086210dc1408d5d1ac6074c0c48c330142352a02ac0151ab600446af800d1aca00e46a6862b01723bc409482ad1ac606dc04b8745019500560088d5f1ab60144158800d1aca00e46a6853b002a04a40e68ef11ab20e4c02a8d67039e2b144634055807235340e6853b00a20ac4150829d1aa2354c4318b710e860fc415a4051801a35942c8858b0bbd00566ad80111abe0034028801500d6215c6a98299053a16e2028c437055a358a00ac0391a9a00546ab805505621db439f83f1012d005602a82b1001a359401c8d4d1bd20a8c6b3862b0872025c3a0873f1f7211240db81b11ac6352c29a8c4309d60a6c6ae852b1aa5004601c8d4d070201446a481b3026600540088d5a802b00346b28631056200e46a6801503aa1c843a382b480e331d40888d52802b00e46a685410226358a008c0111aa201446a4823f1a9e00346b280bb002a30ac6b34051807235340088d51070200346b28631002e02d4028811f1e2a0c346ab8c7500e21d246ad82d30856112a028c0b5007235340088d51070208fc6a7800d1aca18c4158812902aa358434b80511ab613c47ba4051887a00e46a681131ac6157c21681b7080221544298e8d1acd00460068d650c6200e46a680170022352405a80511ab6025c3a482d30896161c6b184ab024e0c3c0904097856200e45ef405188561644225879d1e122dc43684011856200346b280391a9a06cc0088d5b08563c8a008c0391a9a06cc029800d1aca18c4158801100a235847b38429085a077a028c011007235340d98053001a359431882b1192a06ec6b1401180da35740358d53012e0ac40a687f7091a16040098110801b00e46a680111a9201440d980a51abe02a41278247049a35546a88d4f02660e041808c530e562dc475085a505021d0c08680cb056a003422087ae814b10542e0808d1ace00446a480391a9a04cc1568d63087609346a781b300a20ac41238d510602314c09c8b711aae37a478740118b82029424680111abe09340468d4f1ace02dc6b0815509463bc46ad82471ab21a246a840b78b8200446af808d1ace029405b8d63018e09346a780391a9a052429f824f1aaa032c390874704fe354c35d81118536355a065c2b1181102de01c8d4d055a128405b40c7807235340db8d631d7e0ab405bc1491ac1004605280391a9a005c00881b70362358c6a584ab1ab614946ae84fd030d029600b8121016e357c01c80a51ab635342928d5d002235340db81b11ac6352c41f8f60816f02946ad8017024e0c3c0aa8d61025200e46a682ad1ac606dc29f848f049e3554158838103aa1c747848644814b005c09381551ac200e46a6848707021052008c415016a00e46a680a9087a00446ad838100e204a40aa81131ac6157c21680391a9a0e0409481d50e360a9c052844900a60f3a052c06b1092354c14d838680e33534054843d002e048425184ab1ac2358c2af8149085a20c44178ec6802300e46a683810a4a35740388d59074201042158055016a02a400b80a50022112438d879903aa111409483fd0242047c5e9827907e502d601c8d4d002e15042a18e891ac5029601c8d4d070214946ae801700e235640208adb03d20e842158055014a3c245b883c9091a049c17c8247044e3542052c0a9002e1c743ce8f0f03aa111442a812902920ff40908d291ac101c62158055007235340548017072601c40aa824d0242047c6a7848d05f20f243c18f091d423c3c1c08c53108e362c6a84071807235342158055015235842a181490702091c0ea8d510e3a1c6c715844900e2359a051cc371a95026e6ac80311b2e111c27d40939a9206fc61f4091805e0ac402e86dd185a09946398d5305323542046c2971aca35540468d6105620a8c14e82a11aae354c6a882fd06f207845b888cf0e861b74157826f1a9e093469c808f82963d3a046c63b08aa3554158854d0aae358c6a68331036e0a846a8805305460a746ab8d5305fa0c64373406180c234e203cc4530a261152001cd39014a35341588d550152357c0498017052e0a4c1488d671aa2354c2c688630e5e1e140018d5b118e1c041e58397072612340948d5d1ab20484207891b0aae1142001cd39056235541498d51052e359c2c682911aa6218c3978303052a355c0528d4d00061b040a98078800735241588d550526354414b8d670b1a0a446a98863119e1b7439585a5052a355c09b80a30006017a03cc2251ac101a61bc81ce80af1b943a386dd009e0a4c150829f1aaa359c6ab82b10e5a0d9c0e740359a9a34e4016c2a1054635442838d56802f005c6a4809b1ab6015c6a5802d087210dc218842b1ace358c6ae8d5f09fa38646218d4d0a9a358415082a3026a35446ab82ad0a0e34e2016c069005a354404d8d5b002e) (ReplayFast.packedGroup 6 0xfd2001c1f5057100060018d51001e00046a481bf1aae0a6c6a980110dba233c37540018002004c6af8015000e356c0018d51001a34e400b812705f2004436e88cf03c2089c1158d53000a160477d86af1aba356414e80551acd004600080131abe001c6ad800d1a7200a40b74001800e356c0068d390002000c6a882b10022355c14d8d53005a160443188cf0dba00bc251808f1ac100be0068d39000635440098d5f000e356c0088d570536354c016858110c6233c36e80291ab2003c6a481c11ac6129424f8ecb03f100b60088d570026357c0038d5b001a34e40008e1b0135004600780071ab606fc0e18010801f004c6af80150002000c6a8800d1a720ac40168d53005e3564018802919421b7400788cf044e0a6c17e8d56805f001c6ad839f005a354c0098d5f000e356c00083d705360f546ab829d045900b60098d5f002a001c6ad8001000635440068d390562013c035851f1e1e16043698411005300c41034013802a001c6ad8001000635440068d390562013c009829d1aa601ac0148f0f0a3e1b4c2c08723082100a600980071ab60a8c0144013800e356c0068d390002000c6a882b1005e00a414d8d53006a160470d8d590062004c3c586d316e2016c02881e08027001c6ad80350b020f5c1c883d9002635746b3802f00520a6c6a985e7005a359400a8c2507d20ff422984510c7a00e46b181b71c46353201cc4ab0aa2304a01ac0131aba359c0038d5b005e00a414d8d530bce000c6a881ef002a005c43187270e5e217c7dc830704d2187c312845307fa0fac2758173092100be00080031aa20ac40098d5d00da003469c8015000e11cc6ad402d802635740368d67000e356c00a8001000635440068d390562013c2c681471aae00a4396828306ca1cfc0e740299aae06fc0e181b51a92358c6a684ab0321004e0038d5b0fee16046b380291aae001c6ad814d002a000415880031aa2123400986c71a9100a60038d5b001a34e400080031aa20a6c6a987f70b022f5c4318d59119e00c436e871e802b001c6ad80150052359c21a84fa8053001c6ad80151ace10d46ae816d0299005600080031aa20ac40068d39002a00a40498c2a805300546a480071ab6003469c81e71ace00a46b1842d0866357c6ae87f7005a188404a8d4c8053079c6b380151a92001c6ad80010562003424f80351a660f6200ac0071ab6003469c80010006354400b8c25002a047c09082f9094e12ac6b1843b0866359c6ae83a7053a354c0f088cf0dba1c7c39180291ab2189c6278e1a802b001c6ad800d1a7200040018d510562005c09485d5024e12ac6b1843b1ace3d3c151829d00ed001e00b8015013200bc003848d0242175409340158006354400a8d5f007200040068d39056202f2028c2f9002e04a40848ec88073166c2c8808d1acd001e00a8d5f0002000c6a8800d1a720ac46398d67011a0a742c88d5310c61cbc46787850dba0f34003871e805f00040018d51001a018200ac001000635440068d390fba359c19a80031aa2003469c80010fba359c61580031aa207bc035842b001a34e400082b1009e005c00a84491e1e07cc36e8b71091a3d3c1138129060a04846a440158856003469c8001000635441588017037e352400a82270e5e233c36e871f1e9e001c0948121091a1bda00ac00305fa3542001c00d1a72000415882a11ace0a646a9829f1aae000c6af80151ab600bc6a780bb1aca15d46ac8031001a014469c40158006357c14c8d530542359c0068d39002a327c2d38d590fee00e46ae40158542359c000829f1aae0a646a982b1001a34e46b2802f046a353c3fb801480a3081c37283790e8e22aa017c06b009e00bc13781ed00ba1b743728c2d0e8e099478d82b3055e0d84308844880070a646a982a11ace0004158800d1a72000c6b2862b00a2353c2d782b30bce1d0c6ae86d317ae1c8c6ac40518002000c6b28015001a34e414f8d570542359c15882350fee356c034874717d900560fa8001001a34e414c8d530542359c00b8d5d0bce015c3918d59009a009c1cf8d5b0b1608d45bf40038532354c14f8d570542359c00080031ab6169c3fb8d5d0bce09046a982b11a9e0de40954003800600545eb8d5c802b0a646a982a11ace179c0018001001a34e42ba80911a9d000e14f8d570532354c000800d1a72356401882b1001a34e4120805d1a9e1b941bc826f1e5500060008d5f00a63552000cd55000600046b2800d1a7218fc14884551aa609146a881ef049608a46a788cf005e1b746248d4d0aae35840a5805e8007000c6a8801507ce356a00ac051000235942c080531abe206470d87f70029015621e83ff088e0e54103860d0dba108c1f4405180a2357c029c00d1a7200046b2824b1a9e00bc0018d510522081c14a807680a300046b2863f00f100e62f3843d086a00c41ff83b2802b18142124003813a000601c80010b1a0b9a000c2971ace17040068d39002a0a4c6a885b90522354c001829510c6355c46786dd1e9e04a43608d49123606fc18281e70001005600a80398526354200ac2971ace003469c82911aa6000c43188cf0dba00546ad8439017900560068d3907b60172008ce7b1a9100360068d550486354401c8d4d002e0a446a982951aae0bf41bd80591a9606045fd8186801b00346b280391a9a0ac40088d5f002a)) (q (ReplayFast.packedGroup 6 0x2e1c57689b8867b180419e414788c214440a34393899e0e4a0a3cac9099e051a1f3c52f07cd14365418df9099a141e7328896844f089c290852916c514161608e51197111ce2398a7c89fb05c452f41ef83b607ba27bc3251601123627b848d13f113ee67c895e894b0cb445d445588aa0c42197c32f1e062c3a24bc919092e2b0a150c2a100ca095204ec4a5013913de1a58357131113d6076851903b2136c0d78561008e1082278ca2d110a131451044ef898a2d1a276c4ed063a0ca444b44ed93ca0c8c44244a5894a3c72275c3211411135e153806a84af3bc412b44b181ee3bfa048c661012112be06a8cec89570d641ad895e895305ac39444a58656307a06ac0d901aa2212251c35118f112865f9892506b6266224fcb0f06a228b20dcc1b9161912662388b0a892f0d241a78924892b0b5437c44918922124e1968321112d124673c89e4891b0d341a5895e891719dc04c448786ba3b4a240c32b144d11ce1908a1e88e30cac514446f961628a41958b8687b313443e443cf87b20f3a1dac3b51ce911ae07a8eee865f0cbc45e832315150cbe192832f112d1156779812088a311640f8444b843e181c56644498c0a3822223c1d7071d11163328c5e8883142c3e142d18c1a0b4221dc52f165910e607b842080d7020403544378bee2bba21ac5110ab110ce2f9860d0c6510c625e8c0a885b241c19088fc885723cc1ac896e885303cc3dc41139146044a213c6050776145c614442386b20e02210c5190915107e5998b3d0656293a20ac3211511104e2178e8c8823135c71a440180e600021c0cc0501b20c1a0c7c18f148504ee185811b07e204ea055c0ab070216521ffc68f0966305c32e8665034d0e661cc870287ef380424441a788d6069a1f8c6a50cce0fb6238846f004d0316062892687d7249c643857c83730cac51541b3853209420d8c1b31b4a06c46cf41b3837206cc6db418f86f60d741bc818f19010fa66578757005d0f9e23484b087b7017443680d9111d0f662468d7716fa130c45e43d58d623a5a1e8c66d0eea06621e7cd7716d50f3632c86630b6d0f2e7a086610f0d0f262218638877b17d43f1403988c200e426882ad05a60e7c24143b3842a0b0c51782b90e4a0a3a1d3c5f30bea28c21b6cc6306d90e861eb8c16872b189c1ca439d93c2240c06c8a58872f393464343958d1e3a7c3d1439388c220321c8c391128603540698a388723233443780d911210df6662890086db281c19488a486cf2ba42e18ae686c321a41b08901065e23ea1b0c869065a0ca4497433d889a192219ac5db1e85052629781488663072c3e04319848a0c3e14c8286861b279c557414988d20524404413588fa2acc09a430795660bb2182c4a10e0e2022181c32114510326064812685ff06040cd42e79eaa2c0a169c0e101e2009a168c5fb1c41077e28581de82ff19e40bf42b98bfe33c215ac67b19e50ace1f78f6880ef1a2c03b42b182b6165a157c5171ced0ab62688f3e85571a2c6d4429188c23ce2141c5db17dd0a06329865b0c4616ec3528e471dd109fe2888efc84fb3044361427185ba3bd2137c6031a1d09a62fd8a4c84cb19a4642424188720aaa11ac3491e2108b63528b2e82a7054c758422b8c0e335a114c2db0add089e5b0852316d9089665e8a44843b012401380fb122e0ee45fa42079c0e02620fec6070df507ee26e8c6d155107e61d8840c83eb18143bd40958bf202520f9c5670efa0a842da41f18cd61da20f7cebd0eed0416082819a83db03b40b441eb89b6398a0f4c1710d35079e28a8e5883c30de43f540618cd601820efc7f917ae1d820eac35b0bf620420a3c1471019074e35c8d12839f1a4403a41cd8a221e3a0e0c6070582254a0dfc5f3123906ee50c81bb14ee0cac56041bb863a0c845a1419383262fa430b8bea8327183c3098be683231a2c259417f8aca185c2cf417d836e06d4254417586b601cc39e827c82e717f47b1416f8bb23d0a0b6cad90c65054e0a984c509962d4a0a9c8af097a22c20a5c463099e14bc55086fd0742052638384ae828f376c2ad4139896602fc7534101809611fc7268100826b0b341a582ec82670a7c128412b8d3e0bc208fc4d90d4504561f084f70bd5044e01d815e82230d7428e81fc821314f45d740d7802216da065c25f0e75031e40e875f0f6613d41a140bd82a20c4205dc25f005d02e6119836f1da502de37f821f005902d61a7819281531ac41638cf0806b087c3588035014b1f4417a40a38d1608dc7398ed30236199432f866309660f4c77b829500c601c412840a19426292204ecb0f15160c74516409b8b16126a04cc4c70eb1025e37f857a812b110c31940938c023822048c46108ca3752047cee505e902362bd866305e901e61de8c3c80ef15b41e985b480e3012401f816480db19a454e406b8c120a3a034c43d0abd018606a876880bf008c00f80fa80bb017406a80d711fd01764a080d3146d016e5d98523179101665da8bcc80af195c332831480ab35146a386bb1a81014e69e88e880a317641d2404f88c23d0201cc4d10f1100d61dc83c109023b6a018c35b0bfa3362017c5f30bd900b6303857c8053097c1678369069a0d0200bc519177d00561a689fe8027087407c82f48023198c32a8312801f181c10a8cba801b224c1b283691139001e2098087003e) (q (ReplayFast.packedGroup 6 0x6140e382398436083401341c7852e33742ae82a0831b170465d8d150436009a0c2c23716420a8c76940119c0200420b7c6071421050e2e0857b011a15a42b5822c80230b4c3cf4003874a000c00885ff0b8236f474c8d151c02050c3cf82408287170422683f505a6165c0b782a30c86050c407416f9a42203a03bc95f143a103447e40118d2201d42ff85c1076617042ff8e370d2e000c348807500ee0bbc2e085ff07020b5412a821b01160af432181c7054608cc0088e4d072e0c44090825902aa05441d886710c162e8c0b78185103a1e4a0b7c8e50cd205bc131418591ca1a44334855b0a12061411d818d103a24a4495852904f900460088576838f17040e3811b0471095600182ef0bfe17042bf8f2100820af41198254847704bc173826312da270c175823b08ed0eb61318f6b0bee26a21d5c96d065605ba1d2c5c10bfe38da1c0c9d505462a32177c5c109fd071e34785ff089a0e8c0e3854d0f4e0f5c70d877280ef17042b3807685cf04bc131847d138508ee327845b08b20e044a240778d1a188411d85b6800717fc03b800305ab170468a82d50432387c2bc82f50ad208b45064003800601dc1778c54838f17fc1d1813b0966303c1cf83be82df2bfc2fa8b0a815f1a3c1d640038b8217fc68a80770d2201d417782e71b7a3a641698027022e04d425c800300ee0bbc3488075074a17042ff8d1505ce36f474c8027022e38041698627019e05bc4728ec1075619c433480af09020cac0e3416f82de0b0c10a8dcf079b0a7c12941c791fa28745128a21079a072c2918f430b0217f44af40af8bfe189433485c115fe24944238b07108a2c0c1e98523181e15e47a183b1040226642fe840d02ea332c78980af087e071c52d42e7874a1a4400180770bfe17041d1841907e6294417343f382363cf409d841b07ad0b9e001807705de1a4403a82e7074a128c338812905f21a441958a1f143a28941f98a21016617d423743f3874a046c20742e78ce20e9433485c107e624945808b071612282408d809b05cd106e1cf8c0e874b170416a83a488331a44001807705de01d434884e1023612e4207c6710bfe17041d186910cd2128c1f9832b143a289451383cd181e3d0c1df895f073e17f4669851d1c7d0f366e78a2906ba185c1e643f389462bfc4928b01141203641e98c0f1e860ec44cc85fd0fc50f4e6e78eaf16160d741e6cf6b1cf90efe2ff8c0f0dbe15e2177c5ff0b823602143c46107ae3cf2121c5c10afe15e41e086fe80ef01dc72a82418b8208e60328f50818b17042bf83b70ed501de34880750bfe170403b81d309c208e41db83bf1a2a009c08b8273018a04d60f28162818b090c2e0828704921f8411c83bf076e17042ff8d15004e045c1218287047e0c4412481570d2201d40e98627074a31fc06280d100ee1384139820100061abc1d88a51081e1ca429b829b054609043488a51026909066dc8de51bd6372c6eb8dd11be2368c12041358d222cf45cd841f065604d456542878d2201d411c83bf0bfe074c2e083b700ee13841398d15004e045c177427386de2a32121c239077e0edc2e085ff1a2a009c08b8627074a1a4403b81d309c201d42bc87b10caa105c17782430bfe17040e987e10d222944270841b05320a1c13983179d662662177c1e502cd0b162e08279858a0a8c64142398bfe17042bb865512ba1bfc119841683a717046de83bb084e15dc2b582d2809f1344027413b8ad20e8203bc077025b0edc1df858c80ef17fc2e085770cc608cc55a40038d2201d42ff85c10d1a344c5488567009a000c03b812d09ce35dc09d8dbd1a3e08e411f800b093904ee03b81d2825b01342b3868d0b8204ec6de8d1f0c4e08e424e80271c020b4c760812c827701342b3868d0b8200741e184e114a20e7c3be823f00160bbc09d816480ef0c5c001c6911a262a4402685670bfe170400183cd00ee36f4230827907e63bdc708806502850c5e68985670b820edc6ea42bf88321d720c8c5ff057d01de34683c3074613a4155807707a6064425640039a262a4402683bb076e163427484c900063a4400540039a262a4402683b70c4e159c2e0868d11aa3b6400184a7062d163608d83948b17120458445898bea0f84670458786b203640f8409b8a46026a1d5c771055a0eac1eb4585865628f22c1c37b0a8d16061aa8aea8adf19c453a453f88c6142c08242bf8b820afc7a545358d4a118c333449d9c023bda0dac7c5103902ce29186691d8a099c78b8aeb1c0a1eac1af81b501660ad2185c3b1181502ce50b8459181602cc24d849d021a1e047bb422d81f214fa0c8c5b10b560644185822d0a69121679a84848adb1ac42b044a78cc2129c6e0455d809a382a1e6c2370b822ad431083cc83db07640f6454f97a22c9a083c4590a46130434683c50cc6004418b835d020e399a1e2c6710d1a37042db83c50c16126c2c18c108a8714bc58945418bfa05d229fc0e7004d018622c80608a7b0dbc11d838701af1a3414a829701ad105e16e841688f317e4486409b8d261a5c06c845910761e8470287ab01363042183c45901b20c1c23c44a3894624941ac8a088a73299c1a889e4880b10146c4453398ee0c8477c40698a3a01a2298c8af064e29f2295c93906b626ca293c93906b2289a292c60f0129031e1a783690a6614840b880c68a3f) (ReplayFast.packedGroup 6 0x1de2468077018e159c00184fb02ea0b7c5148a2b0bee19c43348263103a0a1c24842df80060c845438a890bee0c843388a870cd2098c196881d112e0a1e52b880682eb000c10084fb0cd217040ba83b1050e28a44f288fd1456183c2fb8f4913f10a1e1908287150e17cc16f417589f619a47b689bd04c6207416f8a2911fa2874515867119ee05d216fc66904ea0f7c190890701b233d42c34287850e0c843278abd1306244c2fb858680ef123403b42a18956239c1ab88fc80ef031c2e08cdd183217c41d8866900ee28a44af8a2b0c1e0a844fc40778b8233741d88c190be2340c063860500ee000c3f183210922034454081d714062fea03bc3b1000619a468188110f9e13ec21687a508b230145108a23143a01dc515803108860f7437e8a24858b25bc1a68a04830710ac0c1835b11fd0a1e19084231225031e5488219018d0506536832b13d5031e0018f1f1522000c16280c7043211ca063c6971522086468985c1058e1f845eb843d13aa182c10083b10d2201d42ff8003018e05040018287064228842f18a2485630d641834141867a39341d180cd050e0504158830282830c844b640cd8a120bfa063c2c50d162a441008d13009a0ec434880750bfe159c00185c11a2a08644ea82c70c161f845eb80cd02820a1c18182b10bee0c844b4896712b6031c47042b18cd20ac415082df069e0d2c47042df8642340c4b342b185620b7c190895a85bf0d6c1ab88f885630c8468189fc850f0a1c15841418b821a2c5488d13009a0cf41e182ab1e3208fc0a08f3a850f19a414342b194c228a41588910850f0b7c2fb828685bf0b7c4b94287850e0a8416fc95911c60ac6166842285430d3412f87cf0c9a1d8a143c9e112e60e741ab87e2819b1704352846907e23c6416f83bf019a1ca2120c0031e3d08f62e189b6844f316445d41df807606ba0e3c3b71ed9067e1d38a2882f3159c3be839f1a3d032e23680ae818b1814062409b87763db2001c0cb0136000c2e08be1033e053651585c3144d050e10c814281970cb412080cb0b86026c2e0814d07760ee47758b65116e2d2c0bc834b15b905e62fc86691d8a38142fc85c30cd22dfc62e89cf1a6a349c28e8b7716de136c0ef8434829b090406585c305c2026c00186910cd2071c0a6823d116e089c0bc8016847b19a4001809b05c2032c2e182410d22071c0a685c10d1a08dc59080910efa005c36d82a319c505360a68b65116e317429382a11a6a089c5bb821b041a144426d8cd4829b17042b38237164202446ea8e4f0aee0a04114801f0d620fdc14b814c838f170430281d31eda159c62c418385c20d5c21540cb865a032a0bcc465019f119c11c40cb8196071c00188bb00060b8404d8183170a2da406783bb169e06e42fa80030c2e19a44208b7b056a2074131834b15bd033e0018183170a0b8404d86910cd2089c10a821b041a26dc7008357002e06e41138215136e17dc10d820d1c0217040678605169e16240bc8b728307000c0658b80802f07ac00b40cf844e083410d8e010b8236f4313823905a6045c2208183019d089e2e0857b0afe19842b4856b0d620b4c24441c78136000c2e088bb09a225fc14386b11b79067e2b38b21038e02446ea8dbd07720a5c35884891c9e05361588d748137026c06583a50006026c17340cb9642000c2e0868d046e1df41778281092a0d9c11e409b865a026a059c25f0196067c2f7409b8136170c17080b3029a0d9c5ac414d8166026c2e18b5905de000c33485c10d1a159c11b8b21001e1df43058c611baa2d4c457814d073e0ea433a82a3052e15dc1e286b1044d02ce04d80b30696170c1708add06cf003c24640b3813608f417780b28637110c1c6890c8167170c33882f918ba2d945bf84bd08b217cc0598b770cd20cac13185871612207449c8c9d0eed08f63388b210b821a3411b877d00060a5c151860b001e159c17786691baa05341cf83a91eda15dc4de86b1044e0f1474942278a6e098c0bd881d044e1af2083cb170bfa269204dc32d0006041c04d835706960d4418d823d06cd0c6e00188bb136e204c586423d8136000c08382ef16f62da45c28c9b05d221f204dc003020e0bbc04d8b5d000608f425e8b68847b0f4c001867116d22e1422c856506362d3c2fa823c8637000c30285130b820c6c2fb89b70f1a3d0a18dc459097a08f43e785630e69026e001809b16b908f63348d088137000c1778e03020e026c1e941799d8a0c6c70286171a0e337c48f851d07ba0d740bc850f02f61c1c358823d0711026e001867105c20be45bd8b69170a02cc04d85f70bea24ec4db8b4f010236c40dc43d380062e02083c2ef000617043468567046e2c8414082a3052e041c22a83c58b821a3411b877d0ace105c12983111aea08e40aa8151073e3db42bb84530ad9041e59082970b82159c17780031c06041c19583891639041e11b810711a2236422c85230789041e11b83111aea05540a8853d17462c9c0838b3485df000c0e3824105de0e962e18be1144d0bbe001824105cf2f845154241865a000c0e382e70482315a173c0030482129216ac96b069a2802150c5f30bf22e4a14ac3570696264212ac35706962652120c2550432090213ec39f07fd095637782418006071c05c81b90b86162a11dc29504b5071e2e08567046e2c8415582811db2))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c10880351cca3b0a239c3251e3e0b5c3488ecd08520842237c6910142131c65142d7864a19dc01882d707b611bc250875888df084417f82d707b619dc018846d880a1d6216bc21108de10a42368677006219a434c82d70ff911be33b80310d2211bc251846d8422397c33b80310d221a643fe8cc108da364a237c75908db17d418643458c0e300201ac3250069024e1a2809287d3288425e8a1e845b17dc4b740358cee027401a846d1e3e08b41088d7f03e600c433486990ffa0b5c22583e909423652236c21100a213aa233c999160a2bfc1f08cda85b3176427f40938c061ee410982c3012603bc5ce422d85de084201ac09d0cee08440188f1f006a37ec33486990ffa0b5c250822d00a2112a16bc12f043e2ffc17882f707620b6416b80d101de009c23e83b7107a3dac58840359e3e027433b8211006203cc0098035094208b2028c0510432198c4f6441f8776110201ac01300f20f6a009c035043e004c3dd89c707823b921f4c41f153e0fa458d409d84221a4417f809c80f301e4179445f9dca0bc21aac35506a223da22ac5f30c1e06fc64689cf198e18ca225c5f70be626921edc5f70bea266a02ec3db00ba232a21fcab9139910ae2f984218bea2c5a20fcac704be267220dc60d01290b46542897705a22a2206ac0d5095e23f220cc5f51525103e5528aa305a225f2204c26307e717dc2fa897887a71764517434986aa0d24481435386aa0d4c471430985120a3c14c8e508027178405b802d0cc6004a0ffc5d903fd04ee2b3813a81af0a4c06b41ed89b607b20e9c60503a5071e2b481c681930c2406442af88ca0aba103c4c7040d04562fa8114878b2f3c50540a7814e3ca21dfceed13710c0e2e783028767173c2b382191c8a0eb63ca804b01850ea653489f302450e9e1d3835b069a24821d3c993069e23c207bc0f7096235b410c89dc874b173c66e439d81ee12c43db438d920a0d6c4ba436794a60d3c48243198c0a15e2185c12f0615010e021803d063209421a3c3f50a7d0d1632f880083e7173c2b3821903e63912116c22d0eb10c6e0188264860f1a4425c8d7718be054a177c0f31dfe1e7a03cc665055e01e2116cd191bf501e616b822d00f23b9216fcdd30ca2373214fc60f0fce207467b863484833b94120429d88ca384a12ac2550589096612c8923069a23ca12cc34f06b62652120cddd0042384a11ecb3f162e2cc42c48b3a846307742c94217842e24b2113c9ef098e27a20b3c169017e059a0c5cd87031635cc6d741cd8ce6073202dc05b0a422ee20cdc19b064232d20cdca73065627c20c8c2c702f709640a6c29f0711050e234880902f61c1c66484b4820b04141a6834b12b104164b9835713c1038e07180c585e20bdc07a8ee480ef01dc1a9834912e501de529834d12e901be1958a6c808f33a44ac40318b8205342258047046201dc0a6869100620bfc1134031846205d4023819b020a170c11e8231029a03145a7814d008e08c410c85c11cfe0bbc331806f1c9600c2082c0470462066c0ba80770d22053433485c117022dfc4d9852b03222d2c13a826707c60d140828143044f0c9c113414380ee19a40a182cf1842298c584835d15e9041610c866916ee110c204840d07ba0f841d88b6f1c3e391404686b10cc204120c8c14d018b08640c880c4846305342e08dee84231a4419741cd8cea19dc551419185b239fa0a6c047039a06440a64119823204ea0ffc603076507360018691070202720cdc9390b8624ea0c8c047064201da0a1cadf0b862b7203bc003150a170c544406f96b2170c5ae4047801e011c0a18076808f090403b82ef008e066c03b800309ea1242023c19102ea19a424682610dae3b14702804700ee170418181fe808f066c2e08077000606441818175151229ec4f2806f008e1242037c66912ee0d5c1338377068a2a1c28c8a830a1a29544868c7104be0d1c0e2851d02d6117c0d58a8100de0f843b2419b80ee0bbc334819102ea0a847628e05042201dc0cd8003064212445148a2b1c1a0732108c5c100ee06441818669054205d413086d71d8a38140cd81ff8cee19a434b8321145228945158a1d0c1e201c1ae831a8337170403b800303220c0c0ba8669150e25dc544890714f60d6c1d68267103a0cfc1a282ef03362a0c4e7851d039a12420cdc07306b6110c3b2840d07ba0f841d88a810882118c285819b01a205ac0cb419180ee344c1e08a91032208442e085ff1b7a0b7a0c8c6910006064404e41eb8a7e1f220c6c18d135217d44da418d8bee17f45a640478b82011c0f58dbd08ce06320a1c5670b8208640a183c107723b6c772822d046207fc14e8db4808f136c076804708410c0e2b3809a85ff086476842ef82861e54173ce7f035f0ee416b822c8227146473280ed03ae06bc08981a885bf3b9411682f2850f17fc6c040c78ce21afa03bc00f000601dc53e84f700ee0a1c10c8003018e3b4429840c7850e01dc06385670b82391410c8c190c0a39345a283b1135619a416f893116ae389c206428780ee000c239407780ee086403b85c119ba07ce17882f71a2e012c6bc81f280632e14334835b00620a1c1ee83e1097a32b45b986fd16d10b7e2e08cdd05ee012c42080fc850f1fb417b404783b20f54023871680ef090434b807682eb05d45c285f7136d05d62f985fb1369) (ReplayFast.packedGroup 6 0x3dc34e8e330ca63a6a095c0750085027e0eb80eb013d03e645d88ad088622d204bc08d01f2025a021c043159e0584021821905e20bdc0d7821902560aec128412b84320bc4331814d048a15ea093c56711aa1ab42bb40f389061ac42be40e19936323a064c5170849010e021821901921d9c71d82f68193086402182c70265027e064838a811f027c76340438086049c0218219036e0bda025cccd170d010e02182190576096a021c04b0b820864178865f011e1ed402180f3050611244de80e1170d03ce10c82f7011e012c3da80d10dde1704271812b16ce2d6c5c380df9e4a1b62047c21905ee034437785c10096085c12080df01e608c440984b9074e07c4047416f839a1d6206fc219042e090417b80d10b82012c06f816f025607c40cd83a7011d066e160808482df0a0c27040e1874e0992047c9bd04ca2f145d8845901c1012e047804b024f3a440cd40fd8046007c07e404b82de1a44047815303e608643ca80c300962ff43028133006219a459587fd10061b5c10340ef98162722047c16f011e03bc09382f702ae0aec1e68386824f04a4018869106e60b8401f8249047e2b8c52884e11b9a084c0dd82410046049c6ef82fd03ee0b7a093cdcd0536049c16f83011b5506ee11f812906e60b8417c8e6f05be053c14d831081df023c07782f702ae3d72077c24d011f086417b80ef02de00c43488669011e077452881bb03e6090459587fd10061b5c0f88389040f0a9c16089bd04c614ac12c860d0c6907c630283b717f906ee0478219070a04ca047c16f043221043778691011d06de0ab87f282df0a0c10c86ef05ee05bc06184e502a60ea401e83b3117a188c0c98dad026e351a0b7c21905ee0aec1c781570265023e2708592810b0bdc077808f010a05ba064c2f30192057a0cdc2f7007a030a099c133071105fe025804d05ed0586748806501f20bda0a5c60f02d901665da8058828721bc44d8f491149050612f876281e72b8c53784df025609241184059977a14a402c40e1959e07c45d840df96ce2d6c25d8b7880272ffc23f8012819b2ffc10f83ac80870b043dc82130086030a05bccad16b9029634784d502360f9a050c6ff0c4e2ce2022cc270776145c30289c71ade01141fb820f0105024e2b286171a0e123c2ce40478ce619d45914007800e011c54340798cea13043ac405186f218d2023c007012608443348f1f013a011c04780b71a56098c0284047813a3c7c0038669008e02dc20480518fce024c003803103e60b445334047800e024c070809d1e3e011c108805109aa03cc334821f17fe050c17b82f10762037c06882c910223b143d289d3014a11ec22d8a8080a33c7c0798007042200c4334809d02c2033405b80510126098c3ac87e700f2028453e40cd9e3e058404e80f3008e001c10880310cd2087c0478bff05ee0bc41d8801d1c9a0344077866501be2b6c066814101c2099c3ac835f16aa334453e4141810a09ba079c04704220bbc78f40e18be61062052ca6b1216296454b81710469028625e81f3081d01e653584bd14d901de613878701c203c437f40478296001c1088691008e01e477c80a10422052c023808f000e01dc01880510eb2029433981f3156101460288d2a814b181410387590762192c0f880d104320292050c2110296011c047800700ee01e4018897b044217dc0db8758808f052c00380310d2203cc050846f194605040bf819b0bee011a0cdc759040e19cc1d8819b0ace173c7b6417f8d2200d400781bb033617cc68e4141800e14e2079c14b000e08440188691009e03cc05081410cea13043ac85f70be606ec01a804681e70eec28b80f3080a03b438289c708820fea0a5c0070d2205fc77c814a84431a4477c414b800e052c78f822107e600c43ac8673000e07cc5424221800e05fc0a58f1f043e2ffc17b83b101a2088454c83bd151d08865ff83b1000e084411085f30bea0144549422180621d6410381b783e62a6a0a5c0070422052c03bc0df1cbe01da0a5c17f000e00c420281b70442279c007814b03361fa43ff8bba844306dc11384c706a229aa0dbca7106a227ba0bfc211159e3c7a0b0c1f30399052e3488035001e06ec20d819a81e702dc214835513c60d6448240df86920d9a05bc353071901e60798078800f0c940038b0a812b110c2fc80950a9231c431c8e53036e3a52003c3251e3e001c04e8093089607cc3348b0d18ba24947a48ac2812708440288f1e800f08440038f1f011f087c04780ef01be02dc1db845e811f087c30482f5011e198c6fa408f843e0bd40478663044100d610a82c3045617646584007864a00c40a58393012619dc4de80070cd23b147028261067205840f9823d100e0bf40bf8b08800f00d416b814b0422024c00384a082c300d416b821109aa052c0498143000f13540ec851501d61c5c0d4803b02c23a1426a86fd0a5e001c6dd4393842201440a5c32509d5024e192814b006a084416b866907263c7c10f80930856098c40e8bff1c2a0bc417b8b0d141a19641cf8e0d1965024e16b82111e3e0bfc04943938726125a0a1c5090a5e050a1c9c2111cbe3c7a0a5c2d7006a0e4c1088e650c0e0ee40a583f9101e0dc400c42d7864a0b5c3488ecd08e611dc108803505ae12841ed84b90cd20c841308337141203cc1ec87970762119c4924477864a)) (q (ReplayFast.packedGroup 6 0xf402c8d77027a02bc296838e80b3003400a803d054206cc03480310d2219a4288808900b20414755809d0bfa01cc3d8813d025609d41cd81bb01c22ab20ddc623097210f42b080e109e207146be81b785d6066202cc13d034500f60d98015097201a40068ae3054206340db87b1027a00f46678058807b118c285803c836f0ab40d28cc903d506ce0d9806906de1d420d9c0150d2206cc4eb8447099106ce00a818d00d2003434882a10366132405c8a5083671ec400a866915c63ab402d86710c1e333c53a415f8a32342a00ac2bb0029050e0b48f7302bd00560348015027b173c6ce401582860054303813c835f0a6c63740158d22050c03a89d7137a00520a1c08d001a00c433887b1137a050c3ac41a588c213444ec40af88c21e2424280ae83472b241488461099e02be02f80af01f5005600680310cd22cac3fe88030dae098c00a8254817b02f4128408d8c0e0a24046828e8307386c79e41438286060a0cdc29905360c4a0c4c11b09aa04ea0c0c509087505860ee84d50236058a0a6c6690add0166338866914ea016478940bd817a0e1a01ec3c50079041643584c51265027627788ac80d301a404e81050c0e01a4160813d888e0c22082c069001a00c40a6813d02c20604082898104c905860a6813d0d223be4006813d020a260418d413d80d2053400680310d220c9c190813d00ea05fc19086770cd21a643fe816112da0954131413d801a0534034832112da19dc04e80310d221ec409e8c7702c325b43ac869910061b5c0b0418193ca37e4196850682ff04e47328884829b01a40f7809c802b00541a58357131e0a544c9841b131500565148015029a106c16a416194520054292814d92c20d344fd413d858a04f200ac01512d105160a2896f0bfa28c20a4cdb3144905162fc85fb12c1050e0a1838906ba3232034c00700d2181c65c81c105820232034c0070f6201a209eca37148e122c4fa4069827a003434881490a6600340a28149137a04f40068031029a0a8425c86690642098c13a8a87120e29ec53e8977103a0e6c3078f45139e2ab40e28068829b26f4003800d006228a433882a10cd2098c14f4149937a0034150831a827b001c3d8800d027a051620a8a2a827b00340a6800d027a12e44de8145054205243e487f907720d1a0a2c4b9054205143e487f91a7614fa0adc15b06b20d5c432415b90e20d6c43341458cd2056c0a2832104c6207454089cf1d3a14740a38a7e82b719a45148263103a288c4e78e9d0a3a051c510414d9d4628720a1ca2906b2050a0a4c00d029200343348261066e0cec0a683e115fa056c1d283b1080e102c4d88073126d056e513832115090536511832115010526514814586422a1a0a1cd1b145104f6018800d137a19c43ac84ab085904e66c88a2482572da426288ba81df03d40958c0b01dd04de6bf832b07d103be0778b90826717ec2fc89a8825717ec23e8c0b11d603644b240ef81ea17f4077405b9176132c5ae405980b6184c02c41238a12074208ac4c3039103f637f83f08117022c00d818081eb03d45c685fd138903d62fd85f9137503ae0b8845d0229039e0738aa70cfe2aea073c6810d062f0a022c41f0089036e06d89c10bf2277a071c4d91cd9037e1f683ef1a4500365f0800c81b717f42fd8b9880333b9c00c40cd8866107466140c390f22ae443b40978bb23c82042c4dd0fa500ae25c86f1079d004e5d58ba8800b080c0028208801b0a0c00682ff00250036006802b04260adc042408d8e2206ca029c4d5029100ae141802b00a62a2c5af851f15c1014e005800680572b3c006c02b0f2a0034029800b06e203f4141821905e20eb41e986650cb20e941eb80070c4604e45db819302a63782006c7950506025c029800d09ca086470a82f101860eb432c801f074a0f5c04640978f2a0a0c029800b06e2086417880c3075a198c4ae83a50afa188c2f88007176e064c6828dbf1a8605140a14053801a014c04b844505e5025e029800d0a22039c04b82e70905025e332829c80a7003426c801380160cba006c00d019a003440082130f72036c009800d812e037c3ca802b00160dc400381e31d76014c0068283099221fc452889b11ba33f436240df812e0a0c274409784320bdc178809701b7198c33281af01e5025e17b847f0bc2002c04b85db065d03162718c0d09d1010e15980268013006431180090496092409e403d8a6e0742015ce9100ca00f417b400b8086002c73f82190f2a385432c86631c76165c0ad814f096600ac7ae857a813f068c1c7408d81b612da021c2bb043204ca015c17f1af1002e015800b00860bdc124838f03ae3a42015c00b008603ac07a806480170a0c005804303de138456784e680170a0c10c802b008604ac00582570526096a005c02b0086002c2ba83b70189002e021812b03de0f3c01585c1073a15cc2ba86ef05ee034400588bd115e037c458400b8056010c1ce812b0dde393409182f703de0f3c00581a500a500ae0158043043215ec046856b0ad211aa015c04302562f840218439029a079c528800b0dda010c071801f075210e40a681e714a2027c0c482190b9e2ff409982850c4603846a38de31bda36b46c181370055053602181ef008610e4528800b013e1bb4227412b81d63d4a07bcb8916a2110c5be409f8086027c09585ff0bae) (q (ReplayFast.packedGroup 6 0x29420a0cba5145a06940a08185974a04640c28c9882832e945c489b917062e1c57085650c260d5c2fd866d028106965d281a5166e26e45b58b89145a17ec291867b0cda06ec5c181c9164106ee4dc85fb10ba2daa0d2cba5145a2e9433689b916d62e2408c85fb06ae21745c14043808606920afc211042e0cac11640f1843603c209ac11d09ce033a08ec1cd0ad6026a07ecd130b9a2a4402680f1846e0aac31383630471025e2ec85ff0f62275404b81c71b01025e10d868f0472189c08e82a30629020e3468d130b9a020a021c6a50a1606ea00dc075040601d4336801b008634dc76288111c0a1d3c00d8075012e17640318f50812f17fc2ec8d1508d21a3c04b80fd0dfe009c10082c9181e0e7c17687ad040e37fc10440438bfe176468a8e550085020e11b8178802f118c30280cf0776139c6f38441002e057c0788082822f17fc2ec8d151d3236f401382d3022e04d20e6c1c705a6109a0ddc1bb12fd03e6334862504ca073425c80cf01f1087e4bf850b034908662e78567038e3752041c3ef0105085e23882108233173c2b38cea819f04641e580cf1e81008e2918022842719ac3368a1e8047151440d8bae8037006c011811d0729084622589a30bf62cfa02ec6ab0bf60172107ce2514e908264ab80d91761081e5d680d912a9080e61788f483ef205c1bd883483e312ec0f841f383da0ba439b41f182ae0dd41bf41cf86a2073a0f6c5230cf6332c4218f16837711841148038835b0b740d6405f80be0aba0d1c60f170d03ee00681a315920a440dd80fa834707bc0d141eb9d72048418841e986da2b4a0f3ccb71451079643f89710652269a0ddc2dd017e06ea09ec00d03de04f20f1cb6b1c3a2e1a0f0c1e112e20d3450341e186ae0d2c4cb41df83ae01f20dac1b50569070e3df881d0385074622c8d0108a1073e33c861304c2078453a41cd8c262ab20e1c5230b0605620abc67b0a4638e466540c982ae114c2b04083810603220bfc17f099a28920ddc23719dd065e16d81ba830f292c51441818a22076407681df03d9028e26a80a281bf061c06f802681d31f1c40e8180812b184c04a40b5973e2e9c29181590e72151a04acf6506f2053203ec0e900f9023e1a5826280cf20141bb88030dae1ff42808067012901a6133836b04ea0f8c1cd8263103a05c403480b5068613e40cb81c3011d072630585e4837708bc55a41b38466121a037c1b3064201ba0d9ca0f064a27aa084c81d0fce042469241a98a3a17920d0c2c104b6094c388830e83032ebc24789f682c33d7c50f40e18dfa1fdc070413d83ba13540b08dfd0196018c08140cb8046032a00bce65002d046623283b4816717dc05940ef86b20f42049c5f31041018625f806080d30d3c0f4402d8ace046200bcaa9002d0076034801d005704f414b8b20803b00ac00e8093002a003462a801d0056399400a800d005a13d40c6402d801a005400e802b1cca011c01883ab08d9007600a800d18aa0604016801d00560054034800d026e03bc046402d802a00340168c5480f7195420b86fe805b00740158069035200b433086630c0e196c3fa828d00f6068411141a9801a005401883ab033f101413240ef831213542be845307a9007600a800d18aa03bc015801500d2003409b801d011903be0158015001a00c4348807501de33041324183994e28d200ec1d9003a135408d8dfd02c6010413e8a0c8303073c01540938c0e07f41a28f01003101ee303802d0dfe01ec14640578bf617e44cd402b801a005462a8057002a01a40068181005603bc0068031007a011c0c680f2805700540c0800d00d2015c07280310306128c07780470cd2098476283391c0a024c1958a29145600ac1bc880681272c0c58580931611060e00a818100d20034077805701ca011c01880f28303015c00a8069001a00c401e8183094606040c6cdfb065604e20c1c0570a2217fc2ec87908303011c3ac81ff07550596446880c82bf1fe422082d309cd00f6268803c81cb14444bf81a280af003400a805701de03940a1c047006204dc079412b964a28a2079c4a30eb1015e0ff805681cb015c00680150062128c0ff80ef04ca023402b801500d200340728c5481df067c19580ef08422cfa077c5f90be62c52072c607031200b41cb80a10e220a32070c68f0a120604182854280af015c00a800d18a9011e33a86730b0a011a046c6911dad015e02b835d002a00344728031011a26f413280e10d2a26f43348a74811b0f4c02b85ff012e1764020823a80af005400680690062015c046809e815f2394132409f826e19c44de88e50eb102361198ed280af0f4c00a800d11ca01a401883b1013e26f4046811b00ae060c25c8264813f027c0068397002a01a434885ff012e01040f28142813f00341d8801500d200c404f808d0236135402b81828143046c26a8164813f00540068069006227b40c4867111ca063409b8758811b04dc33886990ffa04bc47280ef0eb101662b28140807b1184156811b07ae04ec1dc80f2802b0aec00a402b8c1e01b200ac015097206cc01e85190056181c147805903de35dc04f878880b3146407681d7078a06a2015c519002a12e4034869100b2275c6bb802b0d1e1e241e083b901ca189c37f80a10a6a1ab478080651d6d016607681d71eb2057a01ec08d0366005425c8069001a) (ReplayFast.packedGroup 6 0x32c0c48927034e009c0508d710be2092411f826b0a3a098c31182a5103a0d74738405b8036015c00980a309aa032c0c4809080af006c02b8045002600ac34885d90bfe020c03a8d1505b2007410d80110756050a02bc0450056017402d81450656015c083405b8056011400d801300b613d40018137033d0176022802b00ba0114015801b0026016c27a81370432000c023846c80b70114009802b0006006c02d801d0436083404f80118a22136c0088e010772120a02dc045002600ac001801b00b2016c02ec15f0be6085a02dc137015d016626d80ce808b006c42080138026315401540438cd2098c40e861319122e5c03640138056004c021801d0bb2022a021c01b00260b1c22682b88027006c0f78043054200ac00d80fb0026007410080030cd2011434a805b0266098c14f8eac808700ac00982a10086007410080030d22054c022c6710d321d643fe80f5028a01743a6812f1949010e00d802b00260074150820d04363e2c10080030cd214ec17c8e010ce226f43ac84b91d560c1c04e8105101a09d4068821d0a8201cc2ba839b016202fc6b480ab0331004e00d851303ea006c0f7801308ea00ac00d82a106e6000c334853b008a1a54265816101aa20b4459882b02ea21ac44f845b0085011623a866916561ff4097826300ba10fa021c2cd00d1004e00d81ef0056006c009804311960cb451b40138036144c150802b000619a402280fb0232004c6308aad04c610f43fe8b2b09721a540d48558808b006c01580030d2219c40218153054219a434c87fd025e098c02e85fb01860cb44b140438c0a144c1dd805f1ade3a04022402b80b2010c2e780f10055010e04685d90bfe345402c801b174a010c03a80e509fe01e426a80958312032c013408d80362e940218059166e02340cb84d50236062401c80cb1916024406d8b0f04c61dbc4dc8095004e025e28a81d91bfa03240b14095814a2e9426a86b10326018c134843d0ac207140d9838280c72fa45ed8b990b122faa013c039023613541f580a100c6009c1ff839f0afa09342bb4091832e00e426a8605011e3cbc6fe81d907d5023e3028063004e071c1db824d0af901660478083011e016400d8ba500860b645168075166e322c5af89b901222e0c5878b8706f6272a048cc8b161e26e45a8893d170e3d1419f8cfe811f006c047868d046e173c590802b0ace1df4140821b041a09c401381c7073e15dc358823705460c4406b8453024235d40aa81510ac1023e02c8043174a2e245d28b83174a2dac5d28c8b166e19ec04785fb161e184c6868a74811f2e944dc4079880607941b080ff072201e2046c043174a326202cc0430036038c02c85d90bfe3a6468a8dbd0022326202cc01b01c628b4021801b01c62cdc02c868d046e173c01581790122080410d812704fe203416480d109b607a417681e503ce1d2c12f89d306820d740f540598086006c0718b3700b2136c0678181161e2e0c33680db1d8a381413a839b127a26e45c48b5105523224039854106f606da02cc01b01c6010c64c40398a2200e2021c01b008607bc02c80fd0bb21ec4072813d01173a447a8405983de1f340f0811901ca04f4645839101fe023c49e80e1012a000404581930c4601640468d8c812b26e40398b50811f07bc08c80e5027a03fc3e683910a2618140c9862318b61aca02cc19313b62f645ea89d100b22bca046c17115c1010e00d8043058e17644ea82a304663dc4749407980e6022400040438036210400d8ba50232010c272815303de03fc1c881930c46366a021c043174a276a021cba5145a006c5d281e102322e245d28dc30cda144413a826107c60cec4dc81930bca14740218bc315f22f9c29480b317a9010e57080bb170d006e03c8043003628941958273160d01e6021801b16f626c451283570bf60cac1968b07116a04645bb867300f2184c33480b7029a179425c811080f304645bb8b7b13620d5c5b189b10bf6000c334826504c603a42b28b788087006c03c808f01fa025c0018ba500ea326418b858b008619cc04680f30bee1262047c07900362e94139808f000601d40c68a21141223f433885230661023e00d832b174a01e413986710c4a000c3348075031a020c18b8b03108e211458489251656148c5ca87fd0f82344430e8173022d01e604780ad00f2006c19581850372101418b8a270bf60252047c0ad00f2006c00181850372101418b8b090bf6023a056c0790036000c33481b9031a101418b8b2b0bf63112047c669015901e603c818500362e940478a2b12be17ec05b84cd18ee087c44240b780061234132408f80f2061400d8ba5065a023c45d89b7043e0d5c05b817c811f19a407c848d02fa131c1df8ad516b217ec047810882fb000c0ba826481f3000c10f8873116e0d5c2fd80f880f301e400d41418d32200c36b80cc80f30464338800302821234334807916d22d942fd80ad84ca098c08440798982148c03c89af0f8234442fd85fd02fa02b4217885910b63ef20a0c9b7135a31ec4d94135916222ec71888b6822f05f4730401b974a2df408b814101fa2e944dc8a2d012e2e0c5c383570cda326433c85f70c2e010c2f2801b0a422dd208bcba5145a05045d289b904e6326458785d906ae2dac3368075127a045c0ab81c30bfa04bc5a8813519222d7a08bc4b9022e)))) (q (q (ReplayFast.packedGroup 6 0x1a8c25c869d0d0e014422c884b001626fc109800303e626c41ab8b7915062974577402780ae0034013805d00c6176c0018a67063e229c4258b070cfa0b2c3368e6b00a2148c02d8b090c2638c440e806900be3d0c20285e480bf158c32a8f570d42116402f40698be62c2a02dc05d18d6018a013c05d00c6176c336800309da0d4418e884b150639ac0288027150a016c00785fb12ed009e30980270bf22172013ca7b004e047453e406380063b3c0018a6706422c3a02fc4dd16010176504800313ca0c9451684ed0bb601744258a2480bb282400189e5064a28b42768e6b00a2176c02e86a70d52128c0f881fb143d01761b28e6b00a2056441283e50a46176c33e805d12be003c7a18a29144e19542f98e830d421374109405d8bf60e0c78b81cb042607ec47e405b9c6a104425c815700a1015e001805b151228ac02b800b1619016e02d8b890006105202dc0031512015c586800b145619b42ed869d0caa3d0c4db835700b622ec73580510d4605d425c84df03da2dea02dc05b001a28aa02dc003063e2a2202bc00d063a28aa028c051001a2882010c2c1042a0082028c66d00a22d940018a7f06422dac2ed869d0caa3d0c4d6835700ae2da430985fb041e0da456b4057800629fc1908b6b00ae2c0c18f88b10bb626fc5a986a309721a7432a82cb0f622e2c607820112660ec4211405780060c7453f40558fa617743b3815d032100a6014836918f901460068a21000629fc1908c6b16d5012e2b385cf06320072023c5f519bd011643388710a82221a01ec915130a33ec54a403987ea2f5c1d74037801a3262015c003000d009e22c86790a4612ec15a81b51d16207440f8823025e140c1bb883b0936151c01b8177078e0e62001c00d0005006e1f68122801336cc51540058c2606d2001c0050012006c0158003004e181c26a811b03b204ec0228f428057000c00d8009001e181c01384d5032e0252013c0270006006c3e68c98804f00ac004401b803600240018215003a009c0238c54804f085430382c11b6201fc1198505007209440cb86ff011d006e0048003042a003c00d80271cd600f4023804b01ee322c3038c01161e127c0c9857104c6018c3f3881d0c6e0de450d404b801e085473580f7089e2d042b8803d1916046c303862303262c3c49e8dc7009615f42bf85690742170425c8aad112a2f8a025c3971b320bac5164047842a046c303812d0afa08cc601401b8172006a022cdfd049e0934123828905363b4a01cc68f03590086035801c8007000c002c009101601d40ff4003801208540078027000a204c010801d00ee144c09b8047003a000c30380390256153c2f981bf09ae03ca01cc1b900062cac3fd8e050ffa04bc00e86690072060c6058a1708b20ec42be85631eae0b940c38a151452031c1bc81be8073000c59588030dae1ff40978f5b18160ec406684988043009c0028a6f1712009c0028a6f004200244098607001e0854025857116d6322c01c857f0b822c3c0228b828097009c0028a6f004200244098607001e08545b58dc3191600e42be8f2d0ac6170402d804b161e2e0c2f98045839e28b201cc6230326370c64583b10d5e01140258b830be615945af8459145a127c0f187f1091e0b8c6e240218012003c10a8607000a009c26d816514de370c010866d145900860048a6f001e064c02c85711026181c10a83c100220084121849f04c629d458787e700a100165d28009001e0854013805714a2001402e8bc7173e2f0451f8003003a153c5dd80390ffa25240978c050762015202ec05d000600145d2805714a200241368b2b10061fec36b8e05109e21445108b670656115202ec005174a2daa002cba500ae002400284e1042a007407b8a51089e003c0c986231bd9016e6458a2d16be127c5c385f303a101165af8b8708b217cc24f87ce800b2e9402b8a510012003c0028b890006370c34c880506ee1fec70287fd025e01141d881b900ab181c10a857d0caa198c0cd81c0808b302c74782c1016900165d28009001e370c02b84e114a20854013800500061a643fd8e05008a0d7402a858b042a0b0411980bc80ab000c34c87fb1c0a011431186131c622ebc6988df30a3a015470780f30be62de202acdc906ba04a41368373058202f46ec8247014e0152002c009001e188c5d28057042a064c0028a5109c237245af8a2d161e2df417581f6800b2e9402b8a5109c2002410a8dc9004e04a413682f906e60b046d880390666376403f87550ea60a2c13d8e870dc6001410282eb1a8e366c0a78e3b020631fc6d681b10162043202bcba5004e002410a8077003a2e245d280570012003c6e18027042a01dc00e80f7089e15c431181931a5e34b40fe8b4104c629d458787e706f218da02bc02700122e9410a807700b6007402b8b8880b707041608215035e068202bc00f1b860b0410a8077003a03dc2e085710326333c0b640458cf60564644880717b900e628d80810c12075c0ef8cb9106606ac10580dd01bd00ae0e0829b0ea1009e5d280091932004e30380128037085430382330a09004e10a81c105321412004c01300ae006c26a802b0d22028c00480cb00ea065c0c485ff004d002600d80570026046c26a805b012e016c00d801300ae029408d84d500560074038819707fe392402288e50072028c00186690012) (ReplayFast.packedGroup 6 0xcd2011c0d5115e24c40698a1e804300840ff80048043020430382150519005e55586b2802b19f4014400f801a156400780030152001a007c7d3145a10d464585590a121454673855f002e0ec46898b75001e0e4410381dd1682005406c893c802b2e3c2c48208801f339c2ac8509002e2dd41d88d13001e14542af893d17060d6400a87db19ce2d445c383e1008d005e2ac85090a2a008400b8b7480430d6449e4017886a003c2ac851519ce157c010839103ba22a400b80d9063a000c48a40218a2a00543d48cd1002f000c0548ca2802b08040e2839b07be0bb400182cb042a00f2007c5590a1214543588ce70c1617643ec8a2f0af232ec70d856319562dac5a8893d16ea2e1c0758ae08013000c0378a4116522a9a002c0570006009c00280090cda004400780170642005453d8201042a17e44bb835700420a9c2a08907022629f43f786d7004607bc54140238bf200c41e44021802a08544bb8a7b041a086c0108447120d00861c785f906ae19b4133833f00e607140ee80ef1e8a2a0c0688a7d088611e47008af70819005e0078027000a00240088017004226e40e08db10582085414c838704a2075c3884021802e009c1c4800906ae19b402b800f000a2d442fc802104c21b5c07b82a70c6e00140d180568043005c002802700122bd40084017800a003c01380090022005c4dc81c11b620b0410a829904a220543884017801e00145a8805706ba17e40048003151619b41ab8263103a19f44038b86801f003c338801700060024007832114fa00844838359004e0014008802300060024007832100ae17cc54340238642000c018809910822a0a010c0030012003c1908027000a004402b81d70042024c54340218062003e01380050012004400782bb088d003e002800900ae24f41ac80211372003c2f98b86801f015c0028009004e070412e800f170619b4130833b005e2e1a010c017000a2d7c49e800901b20d640018a8b05961814336805703aa1d3c176820119762e0c5c382cb06b2036433681d50e9e0bb42fd8261067610dc0178afd08ae116c13b83dd16ea12a455f4017804e002c0028009002219b4001805700ee074c027805100420c0c0678059042a005c25c81750542008c54580e713722e1c5ba893d17060b2c0ea85651cb5008e001816e804301dc1dd851703ae01f4076820d07ed0046001849300062a2c18f88bc80130014013800b0006015c4f28a2d064e19dc0048a270b86004447e802112be010c302851b00a628940258023077605fc0668a2880a7009c005801111fa015c0018005145a27941938009144e010c3bb844906ba3174311858e8097002c50f895f0bf628b42e1805d1449010e0058a2d11fa00842e1888510720dcc50e811303de289463b8067195d00460028027001628b402b8009144e170c00189e5064e22143348011143a00742fc8201042a257c255854104c60a9c3f38ae3029210cc5144011800a009c0058a2d00ae002451385c30006279433b86050022145c1dd80cf145212e40a04011804e002c02b8005145a000c4f28327110a002451380110cd231dc65787fd0ffe1f540ea895f038209740178a288023170c005881312be12ac2fd80428013000c0028027001628b44f28327110a015c334804b0ace173c0078201043608344af85fb001228940088a1f03de23f415088110f4a016c28981c71eda0ec44fc843100a2014c27e8a2280b7002c50e8541054e2b8a004c02700160014516800313ca0c9c02b80090062002c007895f0bf622144f286770cd21a643fe8f6311fa016c50f805d891a026202dc00f0b9e159c04d8112801314ec013800b000a28b400189e5001e257c2e78567064e221433484b918ee04e406784611cc6393c50e800903f223f2011c53b0bf628b433487e70fd23d8c3ff88fd0d3205fc63b40058bb6000c02b86a30d3a12e432a868700a20014011805b103a208c097837700ba0c7c02f811f156e29f202fc003063e38cc541852318e2026c53d405d8cda1a7434380510cde195435184b91cba225c45b82cb00ba047c45a852318e2026c456405d915e11647ab85651171016e0118005004e1a7434380510d4612e472e805700b622dc09a8c89116a0d743bb811f0ea221ac457887308b217ec2c3405b8d3a1a1c0288e5d0016000c18f8a85191238c41ae8a830ea21ddc08f8977120e0a8453e85fb00c1008e00280270d3a1a1c02886550cae1a8c72e800b0006015c4f28a27110a184c085802300b601747028c8906d227e202ec21b00161a7432a8f4312be17ec72e8a270c26221434380510ca61f9402e88fd0dda3a44043817b054e18dc0a481db023e1454060405d8f7a1e8408a8af1144a047c50f405b8006188c0928da68047009c005800313ca22147a1895f00a2042c02b8a270c2612e4100857b0af2095c51486230d62181414c8a1d020213cc5118d7b114636146b5813f15f606746d24005804e1a7434380510caa1a8c25c8e5d0016015c4df884b000a289c50f8a250c26008c0da8f6f0011001634e86551e86009c00589bf0426212c34e868700a219bc72e8057000a2d645ab89ab0c26148c2fd83570bc90016425869d0d0e014432a86a30972397402d85f10bf615dc4d989b10762001202dce5d0d4612e434e868700a2212c00589bf0426016c0f98b7680b7)) (q (ReplayFast.packedGroup 5 0x741e1866700060092004cae5001215ac2b4802b001e137c031800f09be3774516400992ba01340048f0c801f005c009801f001e156c288800905b200845178a0d02d1008600b800f001201240b4401d9e0a15e200bc013001e156c28a82d90a2217fc790800902ce05a400689268013004c16c800f0bfe00742ec80090af228bc32d86630caa0104379851109b6156a004c5ff0bb2092410a82d900760074425800d0c8608fc007807515c6005c00481631952000c00382a300420df449740218006062c521818f14f1002601f85ff0bb20924006801d1096004c00780170ab6144403a8ae305b2190c305823f124e0e5c65f8563005a01ec0038021044a0c340048063145203ac503402192ae252c480894f127e1f5c48a40178bfe17641248649047e007416c800f0aa605546188ea9002d00762ec8e911de228ba009c5ff0bb20b6415e82b90c86152c1518016801f17642ff800f0aae38da007c5ff001e154471b400f8bfe339c00780390bfe388c00982a30066190a007c00f0c81006e3e78b5e802717fc3bf844d0aaa005a008c013002200041438004802700440028e5500ca0642008c0110006004c194800d13c9004e0018a668023000c44b4001800600f444b803d005e21ac01e80010022134c08f869d0d0a004c46188c1117e19ac22c801b10ea0d6c46289cb05f610da00dc0270021004e00885130d3a194c0874011806e002c01e80110002232401b804711220b2c1ac8021114a237c43f867d06d223747838edd100d0006000801b002600da00dc027000300f44398001002200f445e4001805e0ff4044800d00e6047c07f80230001004634880370016006c3488010803700f400d80210006220444182cf10e219a41b48028803700f401788670d2200dc334801d110e080410a820d0436056c43880730bfa00c40228267054e0cfc1c78389038a0d740ca8f1302d6147400d888a806300f40178003003a219c4438691042a056c43885fd009622240398201110219dc4148827006e0dcc33480451b2a099c153881d067e0e3c1c481c506ba06540a68e710c1606f44ea8413006228a40a5888e8097000c44081470a3a3c4c1b48882808f0b1c19e403d8006011c006803d065a279201ec03d00062a2c023c03d064e0c7c021c00d145900f601780030086241c021811f007a00bc00580ff00060014011827912ee0b1c0c8833d0262100453d4043805e047c01e800b01fe0c7c002802311fa0b1c13c8191067a257c0988401143900f60068003007a13b4533403d863e0c8c504402f807a1a743298515005d00f60f78036805f1d74002402994c628a2013c69d0caa) (q (ReplayFast.packedGroup 3 0x29f40288cbf06163392004c2cb063a00142ff80010bb2002423a800d0eb61f4c71986550d0e12e465f857900a20ec41008c0b05621e840978e05001e3394583400f800227545c5860b056a24da006c005006a0c84165866d15c226e45688b86801300142ec831f064217fc0008009117a018c5af82c7023a3842004c0050bb20c7c18e85ff00021d6c3e98655197e002406288a707763602004c005010a015458040018bfe1dfc2ec80010006003c26a84db05b217fc00486550af215dc572800709be085469b800d166e2e841d884b9003500262ff800905b2003c26d87df0032003c16c85ff09b60e8c0048577001a) (ReplayFast.packedGroup 2 0x1800d0002015a001c011002600140018009000e002c4ea800f12be28a4305801513f1004e01a8004802300240214001857a175c00085ff0c92384434e86530caa0afc65f400f80122792006c625000900260048005001a0e04031400d800a1764008800100062a0c2ff875b0fa6021473586550972)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34461 : (runProg 6 (evenMask 217) (s34461,get4 s34461 0) p34461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h84 h87 h93 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34461 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5335 u93 93),Z864,Z864⟩,⟨Z1928,Z5956,Z1928,Z1928⟩,(R u126 Z2812 126)⟩,⟨⟨Z293,Z4784,Z293,Z293⟩,⟨Z1108,(R (R Z5446 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2180,Z6252,Z2180,Z2180⟩,(R u57 Z3033 57)⟩,⟨⟨Z490,Z4950,Z490,Z490⟩,⟨(R u28 Z1349 28),(R (R Z5588 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,Z3422⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5218 u117 117),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u28 Z1623 28),(R (R Z5699 u36 36) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2613,Z6988,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),(R (R Z5354 u36 36) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1973,Z6028,Z1973,Z1973⟩,(R u87 Z2858 87)⟩,⟨⟨(R u7 Z337 7),(R Z4818 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5471,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2222,Z6328,Z2222,Z2222⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4975 u93 93) u117 117),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u28 Z1398 28),Z5617,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2404 63),Z6660,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3473⟩,⟨⟨Z687,Z5242,Z687,Z687⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z7198,Z2642,Z2642⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4369 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),Z5388,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2038,Z6100,Z2038,Z2038⟩,(R Z2925 u128 128)⟩,⟨⟨(R u65 Z418 65),Z4850,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z5506,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2248,Z6420,Z2248,Z2248⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z560 28),Z5018,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1469 u61 61),(R Z5648 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2463,Z6852,Z2463,Z2463⟩,Z3546⟩,⟨⟨(R u7 Z723 7),Z5266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1758 114),Z5808,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2666,Z7508,Z2666,Z2666⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4693 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1041,(R (R Z5427 u93 93) u117 117),Z1041,Z1041⟩,⟨(R u121 Z2112 121),Z6180,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z470,Z4921,Z470,Z470⟩,⟨Z1288,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1288,Z1288⟩,⟨(R Z2289 u100 100),Z6492,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3353⟩,⟨⟨Z594,Z5197,Z594,Z594⟩,⟨Z1556,(R (R Z5672 u36 36) u100 100),Z1556,Z1556⟩,⟨(R Z2506 u128 128),Z6897,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3596⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5313 u93 93),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1879,(R Z5848 u117 117),Z1879,Z1879⟩,⟨Z2723,Z7793,Z2723,Z2723⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z890 u20 20) u50 50),(R (R Z5340 u36 36) u100 100),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1948 u46 46),Z5972,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 Z2818 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4789,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1124 u94 94),(R (R Z5451 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u122 122),Z6272,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨Z499,Z4955,Z499,Z499⟩,⟨Z1379,(R (R Z5593 u36 36) u100 100),Z1379,Z1379⟩,⟨(R u126 Z2377 126),Z6604,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3428⟩,⟨⟨Z652,(R (R (R Z5223 u36 36) u93 93) u100 100),Z652,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5705 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2618,Z7059,Z2618,Z2618⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z3987,Z35,Z35⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5359 u36 36) u100 100) u117 117),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1981 7),Z6040,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2884⟩,⟨⟨(R u7 Z341 7),Z4827,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,Z5483,Z1197,Z1197⟩,⟨Z2232,Z6348,Z2232,Z2232⟩,(R u62 Z3192 62)⟩,⟨⟨Z546,Z4982,Z546,Z546⟩,⟨(R u28 Z1406 28),Z5623,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u63 Z2413 63),Z6676,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3501⟩,⟨⟨(R Z701 u94 94),(R (R Z5247 u36 36) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5779 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z7237,Z2651,Z2651⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5401,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2054,Z6116,Z2054,Z2054⟩,(R Z2930 u128 128)⟩,⟨⟨(R u65 Z427 65),Z4857,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5513 u93 93),Z1235,Z1235⟩,⟨Z2255,Z6436,Z2255,Z2255⟩,Z3320⟩,⟨⟨(R u28 Z565 28),Z5026,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1504 62),(R (R Z5656 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6884,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3551⟩,⟨⟨Z771,Z5282,Z771,Z771⟩,⟨(R Z1787 u36 36),Z5818,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7563,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4738,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u23 23),Z5432,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2121 121),Z6200,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z477,Z4927,Z477,Z477⟩,⟨(R u28 Z1300 28),(R Z5548 u93 93),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2294 u100 100),Z6512,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3372⟩,⟨⟨(R Z598 u92 92),Z5201,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 Z1566 63),(R (R Z5677 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6915,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3611⟩,⟨⟨Z811,Z5317,Z811,Z811⟩,⟨Z1894,Z5866,Z1894,Z1894⟩,⟨Z2738,Z7831,Z2738,Z2738⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z899 114),Z5344,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1953,Z5988,Z1953,Z1953⟩,Z2828⟩,⟨⟨(R u7 Z304 7),Z4797,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5460 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2196,Z6288,Z2196,Z2196⟩,Z3071⟩,⟨⟨Z517,(R Z4962 u117 117),Z517,Z517⟩,⟨(R Z1388 u92 92),Z5598,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2386 126),Z6628,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3447⟩,⟨⟨Z663,(R Z5230 u93 93),Z663,Z663⟩,⟨Z1659,Z5722,Z1659,Z1659⟩,⟨Z2623,Z7071,Z2623,Z2623⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5370,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2897⟩,⟨⟨Z387,(R (R Z4840 u36 36) u100 100),Z387,Z387⟩,⟨(R (R Z1204 u20 20) u23 23),Z5489,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2238,Z6368,Z2238,Z2238⟩,(R u126 Z3207 126)⟩,⟨⟨Z551,(R (R Z4992 u36 36) u100 100),Z551,Z551⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5629,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6700,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3517⟩,⟨⟨(R u7 Z707 7),(R (R Z5251 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5784 u117 117),Z1712,Z1712⟩,⟨Z2658,Z7296,Z2658,Z2658⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4479 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5415,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6136,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z440,Z4873,Z440,Z440⟩,⟨(R u57 Z1253 57),(R Z5518 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2272,Z6452,Z2272,Z2272⟩,Z3325⟩,⟨⟨Z577,(R Z5047 u117 117),Z577,Z577⟩,⟨(R u62 Z1513 62),(R (R Z5661 u36 36) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2489,Z6888,Z2489,Z2489⟩,Z3570⟩,⟨⟨Z780,Z5290,Z780,Z780⟩,⟨Z1791,(R Z5828 u117 117),Z1791,Z1791⟩,⟨Z2697,Z7682,Z2697,Z2697⟩,Z3800⟩⟩,⟨⟨⟨Z259,Z4768,Z259,Z259⟩,⟨Z1078,Z5436,Z1078,Z1078⟩,⟨(R u121 Z2128 121),Z6220,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z481,(R Z4933 u117 117),Z481,Z481⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5563 u93 93),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2313,Z6528,Z2313,Z2313⟩,Z3382⟩,⟨⟨Z609,Z5206,Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5683 u36 36) u100 100) u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u114 Z2596 114),Z6928,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3619⟩,⟨⟨(R u1 Z828 1),Z5322,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1918 u103 103) u117 117),Z5898,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2772,Z7850,Z2772,Z2772⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5349,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1961,Z6012,Z1961,Z1961⟩,Z2837⟩,⟨⟨(R u7 Z315 7),(R Z4809 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5466,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2209,Z6304,Z2209,Z2209⟩,(R Z3092 u64 64)⟩,⟨⟨Z523,(R (R (R Z4967 u36 36) u93 93) u100 100),Z523,Z523⟩,⟨(R Z1392 u92 92),Z5606,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2393 126),Z6644,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3458⟩,⟨⟨(R Z678 u46 46),(R (R Z5235 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1674 1),Z5750,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2631,Z7166,Z2631,Z2631⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4265 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z5380,Z958,Z958⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u87 Z1212 87),Z5500,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,(R u63 Z3230 63)⟩,⟨⟨Z555,(R (R Z4997 u36 36) u100 100),Z555,Z555⟩,⟨Z1455,(R Z5643 u117 117),Z1455,Z1455⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6713,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3524⟩,⟨⟨(R u7 Z716 7),(R (R Z5256 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1746 114),Z5797,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2662,Z7392,Z2662,Z2662⟩,Z3739⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4501 u36 36) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5421 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2086 57),Z6160,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z459,Z4886,Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,Z6476,Z2280,Z2280⟩,Z3337⟩,⟨⟨Z585,Z5193,Z585,Z585⟩,⟨(R u62 Z1519 62),(R (R Z5667 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2501 u128 128),Z6893,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3585⟩,⟨⟨Z797,Z5305,Z797,Z797⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5833 u117 117),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7729,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,Z3806⟩⟩,⟨⟨⟨Z270,Z4776,Z270,Z270⟩,⟨Z1088,Z5441,Z1088,Z1088⟩,⟨(R Z2159 u46 46),Z6236,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z486,(R Z4938 u93 93),Z486,Z486⟩,⟨Z1341,(R Z5579 u93 93),Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z6580,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3388⟩,⟨⟨Z623,Z5211,Z623,Z623⟩,⟨(R u28 Z1611 28),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6942,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3635⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5926,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u62 Z2786 62),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R (R Z5336 u93 93) u117 117),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,(R u126 Z2813 126)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4785 u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,(R (R Z5447 u36 36) u100 100),Z1114,Z1114⟩,⟨(R Z2183 u122 122),Z6260,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨Z491,(R Z4952 u93 93),Z491,Z491⟩,⟨Z1352,(R (R Z5589 u36 36) u100 100),Z1352,Z1352⟩,⟨Z2345,Z6596,Z2345,Z2345⟩,Z3424⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5219,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1630 u64 64),(R (R Z5700 u36 36) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2614,Z7033,Z2614,Z2614⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z910 114),(R (R Z5355 u36 36) u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1974,Z6029,Z1974,Z1974⟩,(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z4822 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5476,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2224,Z6332,Z2224,Z2224⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z543 u67 67),(R Z4976 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1400 28),Z5620,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u63 Z2407 63),Z6664,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3489⟩,⟨⟨Z689,(R Z5243 u117 117),Z689,Z689⟩,⟨(R u65 Z1694 65),Z5761,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7199,Z2645,Z2645⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4405 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5393 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2044,Z6104,Z2044,Z2044⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z421 65),Z4854,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2249,Z6424,Z2249,Z2249⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z561,Z5019,Z561,Z561⟩,⟨(R Z1470 u61 61),Z5650,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2472,Z6855,Z2472,Z2472⟩,Z3547⟩,⟨⟨(R u7 Z725 7),(R Z5273 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z5809,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2671,Z7518,Z2671,Z2671⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4709 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1044 u23 23),(R Z5428 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2115 121),Z6184,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z472,Z4922,Z472,Z472⟩,⟨(R u28 Z1290 28),(R Z5534 u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2290 u100 100),Z6500,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3355⟩,⟨⟨(R Z595 u92 92),Z5198,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u63 Z1557 63),(R (R Z5673 u36 36) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3608⟩,⟨⟨(R Z807 u79 79),Z5314,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1885,Z5850,Z1885,Z1885⟩,⟨Z2729,Z7814,Z2729,Z2729⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),Z5341,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1949 u46 46),Z5976,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2825⟩,⟨⟨(R Z298 u69 69),Z4790,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1126 u94 94),(R (R Z5452 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u122 122),Z6276,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z503,Z4956,Z503,Z503⟩,⟨Z1381,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2380 126),Z6608,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3443⟩,⟨⟨Z653,(R Z5224 u93 93),Z653,Z653⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5713 u117 117),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2619,Z7064,Z2619,Z2619⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4001 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5360 u36 36) u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1984 7),Z6044,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2885⟩,⟨⟨(R u7 Z342 7),Z4830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,(R Z5484 u117 117),Z1198,Z1198⟩,⟨Z2233,Z6352,Z2233,Z2233⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z547,Z4983,Z547,Z547⟩,⟨(R u28 Z1407 28),Z5625,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2415 63),Z6680,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3503⟩,⟨⟨(R Z702 u94 94),(R (R Z5248 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),Z5780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7288,Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4453 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1009 84),Z5409,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2055 u36 36),Z6120,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z428 65),Z4865,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5514 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6440,Z2258,Z2258⟩,Z3322⟩,⟨⟨(R u28 Z566 28),Z5027,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1507 62),(R (R Z5658 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2482,Z6885,Z2482,Z2482⟩,Z3563⟩,⟨⟨Z774,Z5287,Z774,Z774⟩,⟨(R Z1788 u36 36),(R Z5819 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),Z7627,(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4739 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5433,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6208,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z478,Z4928,Z478,Z478⟩,⟨(R u28 Z1302 28),(R Z5559 u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2295,Z6516,Z2295,Z2295⟩,Z3373⟩,⟨⟨Z599,Z5203,Z599,Z599⟩,⟨(R u63 Z1569 63),(R (R Z5678 u36 36) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6916,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5318,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,(R Z5869 u117 117),Z1895,Z1895⟩,⟨(R Z2740 u61 61),Z7837,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5345,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1954,Z5996,Z1954,Z1954⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z306 7),(R Z4799 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5461,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,(R u28 Z3080 28)⟩,⟨⟨Z518,Z4963,Z518,Z518⟩,⟨(R Z1389 u92 92),Z5601,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2388 126),Z6632,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3451⟩,⟨⟨(R Z675 u46 46),(R (R Z5231 u93 93) u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1663 1),(R Z5743 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z7073,Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4069,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u84 Z948 84) 87),Z5371,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4841 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5490 u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2239,Z6376,Z2239,Z2239⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨(R u28 Z552 28),(R (R Z4993 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5630,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6704,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3519⟩,⟨⟨(R u7 Z710 7),(R (R Z5253 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5791,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2659,Z7298,Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4485 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5418 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6144,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u121 Z2954 121)⟩,⟨⟨Z452,(R Z4879 u117 117),Z452,Z452⟩,⟨(R u57 Z1254 57),(R Z5519 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2274,Z6460,Z2274,Z2274⟩,Z3326⟩,⟨⟨Z579,Z5048,Z579,Z579⟩,⟨(R u62 Z1515 62),(R (R Z5663 u36 36) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2491,Z6889,Z2491,Z2491⟩,Z3581⟩,⟨⟨Z782,Z5293,Z782,Z782⟩,⟨Z1805,Z5829,Z1805,Z1805⟩,⟨(R u84 Z2699 84),Z7683,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3801⟩⟩,⟨⟨⟨Z267,(R (R Z4772 u36 36) u100 100),Z267,Z267⟩,⟨Z1079,Z5438,Z1079,Z1079⟩,⟨Z2131,Z6224,Z2131,Z2131⟩,(R u57 Z3020 57)⟩,⟨⟨Z482,Z4934,Z482,Z482⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5564 u93 93),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6532,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z615,(R Z5208 u93 93),Z615,Z615⟩,⟨Z1606,(R (R Z5684 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u114 Z2598 114),Z6933,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3620⟩,⟨⟨(R u1 Z830 1),(R Z5323 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5902,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 Z2774 62),Z7851,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5350,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1963,Z6016,Z1963,Z1963⟩,(R u63 Z2839 63)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4811,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5468,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2210,Z6308,Z2210,Z2210⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z529,(R Z4968 u93 93),Z529,Z529⟩,⟨Z1393,Z5612,Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z6648,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3469⟩,⟨⟨Z679,Z5236,Z679,Z679⟩,⟨(R u1 Z1677 1),Z5753,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,Z7169,Z2632,Z2632⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4313 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z961 87),Z5382,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1997 7),Z6084,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2910⟩,⟨⟨(R u1 Z404 1),(R (R Z4846 u36 36) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u87 (R u84 Z1213 84) 87),Z5501,(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2243,Z6404,Z2243,Z2243⟩,(R u63 Z3231 63)⟩,⟨⟨(R u28 Z556 28),(R (R Z4999 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1459,Z5644,Z1459,Z1459⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,Z3528⟩,⟨⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1755 114),(R Z5798 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2663,Z7440,Z2663,Z2663⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4503 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5423 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2089 57),Z6168,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2958 121)⟩,⟨⟨Z461,Z4896,Z461,Z461⟩,⟨(R u121 Z1276 121),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,Z6480,Z2281,Z2281⟩,Z3341⟩,⟨⟨Z587,(R Z5194 u93 93),Z587,Z587⟩,⟨(R u62 Z1520 62),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2503 u128 128),Z6894,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3586⟩,⟨⟨Z800,(R Z5307 u117 117),Z800,Z800⟩,⟨(R (R Z1817 u67 67) u103 103),Z5835,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7787,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z3809⟩⟩,⟨⟨⟨Z290,Z4779,Z290,Z290⟩,⟨Z1089,(R (R Z5443 u36 36) u100 100),Z1089,Z1089⟩,⟨(R Z2161 u46 46),Z6240,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z487,Z4939,Z487,Z487⟩,⟨(R u28 Z1342 28),(R (R Z5581 u93 93) u117 117),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2323,Z6584,Z2323,Z2323⟩,Z3390⟩,⟨⟨Z624,Z5212,Z624,Z624⟩,⟨(R u28 Z1612 28),(R (R Z5690 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6955,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3642⟩,⟨⟨(R u65 Z847 65),(R Z5329 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5930,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u62 Z2787 62),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5337 u93 93),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1937,Z5964,Z1937,Z1937⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4787 u36 36) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1118,(R (R Z5449 u36 36) u100 100),Z1118,Z1118⟩,⟨(R Z2185 u122 122),Z6264,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3046 121)⟩,⟨⟨Z492,Z4953,Z492,Z492⟩,⟨Z1358,(R (R Z5590 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2346,Z6597,Z2346,Z2346⟩,Z3425⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5220,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1640,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1640,Z1640⟩,⟨Z2616,Z7052,Z2616,Z2616⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5356 u36 36) u100 100),Z917,Z917⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,Z2878⟩,⟨⟨(R u7 Z339 7),(R Z4824 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 Z1177 87),Z5478,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2226,Z6336,Z2226,Z2226⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4979 u36 36) u100 100),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1401 28),(R Z5621 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2408,Z6668,Z2408,Z2408⟩,Z3498⟩,⟨⟨Z691,Z5244,Z691,Z691⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7201,Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4421 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1003 84),Z5395,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2052 u36 36),Z6108,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4855 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z5510 u93 93),Z1223,Z1223⟩,⟨Z2252,Z6428,Z2252,Z2252⟩,Z3318⟩,⟨⟨(R u28 Z563 28),Z5021,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1471 u61 61),(R (R Z5653 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6878,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3548⟩,⟨⟨Z758,Z5274,Z758,Z758⟩,⟨Z1765,(R Z5812 u117 117),Z1765,Z1765⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),Z7551,(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4734,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1046 u23 23),(R Z5429 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2117 121),Z6188,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z473,Z4924,Z473,Z473⟩,⟨(R u28 Z1291 28),(R (R Z5538 u93 93) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2292 u100 100),Z6504,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3357⟩,⟨⟨(R Z596 u92 92),Z5199,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1560 63),(R (R Z5675 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),Z6899,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5315 u36 36) u100 100),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1888,(R Z5863 u117 117),Z1888,Z1888⟩,⟨Z2731,Z7827,Z2731,Z2731⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5342,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1950 u46 46),Z5980,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2826⟩,⟨⟨(R u7 Z302 7),Z4791,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),Z5456,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,Z4957,Z514,Z514⟩,⟨Z1384,(R (R Z5595 u36 36) u100 100),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z6612,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3445⟩,⟨⟨Z654,(R Z5227 u93 93),Z654,Z654⟩,⟨(R (R Z1656 u94 94) u128 128),Z5714,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2620,Z7067,Z2620,Z2620⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4003 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u23 23),(R (R Z5361 u36 36) u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2888⟩,⟨⟨(R u7 Z343 7),(R (R Z4838 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z5485,Z1202,Z1202⟩,⟨Z2236,Z6356,Z2236,Z2236⟩,(R u126 Z3197 126)⟩,⟨⟨Z548,(R Z4987 u117 117),Z548,Z548⟩,⟨(R u28 Z1410 28),Z5627,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2417 63),Z6685,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3505⟩,⟨⟨(R Z703 u94 94),(R (R Z5249 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7289,Z2655,Z2655⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4469 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R Z5412 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2070,Z6124,Z2070,Z2070⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z430 65),Z4866,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5516 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z6444,Z2261,Z2261⟩,Z3323⟩,⟨⟨Z573,(R Z5032 u117 117),Z573,Z573⟩,⟨(R u62 Z1509 62),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2485,Z6886,Z2485,Z2485⟩,Z3564⟩,⟨⟨Z777,(R Z5288 u117 117),Z777,Z777⟩,⟨(R Z1789 u36 36),Z5820,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u114 Z2693 114),Z7628,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4748,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5434,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6212,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z479,Z4929,Z479,Z479⟩,⟨Z1313,(R Z5561 u93 93),Z1313,Z1313⟩,⟨Z2308,Z6520,Z2308,Z2308⟩,Z3375⟩,⟨⟨Z602,(R Z5204 u117 117),Z602,Z602⟩,⟨(R Z1574 u23 23),(R (R Z5680 u36 36) u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2547 121),Z6919,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩,⟨⟨(R u1 Z817 1),Z5319,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5878,Z1897,Z1897⟩,⟨(R Z2741 u61 61),Z7845,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5347,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1955,Z6004,Z1955,Z1955⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z308 7),Z4800,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5462,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2204,Z6296,Z2204,Z2204⟩,(R u28 Z3081 28)⟩,⟨⟨Z519,Z4964,Z519,Z519⟩,⟨(R Z1390 u92 92),(R Z5604 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2390 126),Z6636,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3454⟩,⟨⟨(R Z676 u46 46),(R Z5232 u93 93),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1666 1),(R Z5747 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z7078,Z2629,Z2629⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4197 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u84 Z950 84) 87),Z5377,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4842 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5492,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2240,Z6380,Z2240,Z2240⟩,(R u63 Z3228 63)⟩,⟨⟨Z553,(R (R Z4994 u36 36) u100 100),Z553,Z553⟩,⟨Z1449,Z5635,Z1449,Z1449⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6708,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3521⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z5793,Z1743,Z1743⟩,⟨Z2660,Z7303,Z2660,Z2660⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4487 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6148,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u121 Z2955 121)⟩,⟨⟨Z453,Z4880,Z453,Z453⟩,⟨(R u121 Z1265 121),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2275,Z6468,Z2275,Z2275⟩,Z3328⟩,⟨⟨Z581,Z5049,Z581,Z581⟩,⟨(R u62 Z1516 62),(R (R Z5664 u36 36) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2495,Z6890,Z2495,Z2495⟩,Z3582⟩,⟨⟨Z783,(R Z5303 u117 117),Z783,Z783⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5830,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u84 Z2701 84),Z7701,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3803⟩⟩,⟨⟨⟨Z268,Z4773,Z268,Z268⟩,⟨Z1080,(R Z5439 u117 117),Z1080,Z1080⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,(R u57 Z3021 57)⟩,⟨⟨Z483,Z4935,Z483,Z483⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5577 u93 93) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6572,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z620,Z5209,Z620,Z620⟩,⟨(R u28 Z1607 28),(R (R Z5685 u36 36) u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u114 Z2602 114),Z6935,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3632⟩,⟨⟨(R u65 Z840 65),Z5324,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5910,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 Z2780 62),Z7852,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R (R Z5352 u36 36) u100 100),Z907,Z907⟩,⟨Z1971,Z6020,Z1971,Z1971⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z335 7),(R Z4813 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5469 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2212,Z6316,Z2212,Z2212⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z535,(R Z4969 u93 93),Z535,Z535⟩,⟨(R u28 Z1395 28),Z5614,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2401,Z6652,Z2401,Z2401⟩,Z3471⟩,⟨⟨Z680,Z5237,Z680,Z680⟩,⟨(R u1 Z1678 1),Z5754,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2634,Z7172,Z2634,Z2634⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z5385,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,Z2916⟩,⟨⟨(R u1 Z405 1),(R (R Z4847 u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 (R u84 Z1215 84) 87),(R Z5503 u117 117),(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨Z2245,Z6408,Z2245,Z2245⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z557,(R (R Z5000 u36 36) u100 100),Z557,Z557⟩,⟨Z1461,Z5645,Z1461,Z1461⟩,⟨Z2459,Z6760,Z2459,Z2459⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z5264 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z5799,Z1756,Z1756⟩,⟨Z2664,Z7457,Z2664,Z2664⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4603,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,(R Z5424 u93 93),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z6172,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2959 121)⟩,⟨⟨Z467,(R Z4899 u117 117),Z467,Z467⟩,⟨(R u121 Z1277 121),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,Z6484,Z2284,Z2284⟩,Z3351⟩,⟨⟨Z590,Z5195,Z590,Z590⟩,⟨Z1553,(R (R Z5669 u36 36) u100 100),Z1553,Z1553⟩,⟨(R Z2504 u128 128),Z6895,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3589⟩,⟨⟨Z803,(R Z5308 u117 117),Z803,Z803⟩,⟨Z1871,(R Z5843 u117 117),Z1871,Z1871⟩,⟨(R u84 Z2710 84),Z7791,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3821⟩⟩,⟨⟨⟨Z291,(R Z4780 u117 117),Z291,Z291⟩,⟨Z1102,(R (R Z5444 u36 36) u100 100),Z1102,Z1102⟩,⟨(R Z2162 u46 46),Z6244,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z488,(R (R Z4940 u36 36) u100 100),Z488,Z488⟩,⟨(R u28 Z1346 28),(R (R Z5582 u93 93) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2336,Z6585,Z2336,Z2336⟩,Z3412⟩,⟨⟨Z625,Z5213,Z625,Z625⟩,⟨Z1614,(R (R Z5691 u36 36) u100 100),Z1614,Z1614⟩,⟨(R (R u114 Z2611 114) u122 122),Z6958,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R Z5332 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,(R u62 Z2792 62),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z5338 u93 93),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1945 u46 46),Z5968,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4788,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1123 u94 94),(R (R (R Z5450 u36 36) u100 100) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2186 u122 122),Z6268,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3047 121)⟩,⟨⟨Z493,(R (R Z4954 u36 36) u100 100),Z493,Z493⟩,⟨Z1359,(R (R Z5591 u36 36) u100 100),Z1359,Z1359⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,Z3427⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5222 u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R (R Z5703 u36 36) u100 100) u117 117),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2617,Z7055,Z2617,Z2617⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3985,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5358 u36 36) u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1976,Z6036,Z1976,Z1976⟩,Z2882⟩,⟨⟨(R u7 Z340 7),(R (R Z4826 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z5479,Z1182,Z1182⟩,⟨Z2230,Z6340,Z2230,Z2230⟩,(R u62 Z3190 62)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4981,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1404 28),Z5622,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2411 63),Z6672,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3500⟩,⟨⟨(R Z699 u94 94),Z5245,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),Z5771,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7214,Z2649,Z2649⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4423 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),Z5400,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2053 u36 36),Z6112,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u65 Z424 65),Z4856,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R Z5511 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6432,Z2254,Z2254⟩,Z3319⟩,⟨⟨Z564,(R Z5025 u117 117),Z564,Z564⟩,⟨(R Z1472 u61 61),(R (R Z5654 u36 36) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6880,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3550⟩,⟨⟨Z762,Z5275,Z762,Z762⟩,⟨Z1779,Z5814,Z1779,Z1779⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),Z7560,(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1047 u23 23),(R (R Z5431 u36 36) u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2119 121),Z6192,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z476,(R (R Z4925 u36 36) u100 100),Z476,Z476⟩,⟨(R u28 Z1299 28),(R Z5546 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2293 u100 100),Z6508,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3359⟩,⟨⟨(R Z597 u92 92),Z5200,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1563 63),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6900,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3610⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5316,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1893,(R Z5864 u117 117),Z1893,Z1893⟩,⟨Z2735,Z7830,Z2735,Z2735⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z897 114),Z5343,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z303 7),Z4796,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1128 u94 94),Z5457,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,(R u121 Z3060 121)⟩,⟨⟨Z515,Z4961,Z515,Z515⟩,⟨Z1386,(R (R Z5596 u36 36) u100 100),Z1386,Z1386⟩,⟨(R u126 Z2384 126),Z6620,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3446⟩,⟨⟨Z657,(R Z5228 u93 93),Z657,Z657⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5715,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2622,Z7069,Z2622,Z2622⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z5369 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2890⟩,⟨⟨(R u7 Z344 7),(R (R Z4839 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5486,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2237,Z6360,Z2237,Z2237⟩,(R u126 Z3198 126)⟩,⟨⟨(R u28 Z549 28),Z4989,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1413 28),(R Z5628 u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2428,Z6688,Z2428,Z2428⟩,Z3506⟩,⟨⟨(R Z704 u94 94),(R (R Z5250 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5783 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z7294,Z2656,Z2656⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4477 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5413 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6128,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u57 Z2947 57)⟩,⟨⟨Z436,(R Z4872 u117 117),Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5517 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z6448,Z2269,Z2269⟩,Z3324⟩,⟨⟨Z574,Z5034,Z574,Z574⟩,⟨(R u62 Z1510 62),(R (R Z5660 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2487,Z6887,Z2487,Z2487⟩,Z3566⟩,⟨⟨Z779,Z5289,Z779,Z779⟩,⟨(R Z1790 u36 36),Z5821,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7639,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z3799⟩⟩,⟨⟨⟨Z247,Z4749,Z247,Z247⟩,⟨Z1077,Z5435,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6216,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018⟩,⟨⟨Z480,Z4932,Z480,Z480⟩,⟨Z1322,(R (R Z5562 u93 93) u117 117),Z1322,Z1322⟩,⟨Z2310,Z6524,Z2310,Z2310⟩,Z3378⟩,⟨⟨Z606,Z5205,Z606,Z606⟩,⟨(R u87 Z1584 87),(R (R Z5682 u36 36) u100 100),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 Z2548 121),Z6923,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),Z5320,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5894,Z1902,Z1902⟩,⟨(R Z2743 u61 61),Z7849,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5348 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z310 7),(R (R Z4801 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5465,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2207,Z6300,Z2207,Z2207⟩,(R u28 Z3091 28)⟩,⟨⟨Z522,(R Z4966 u93 93),Z522,Z522⟩,⟨(R Z1391 u92 92),Z5605,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2391 126),Z6640,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3456⟩,⟨⟨(R Z677 u46 46),(R Z5233 u93 93),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5748 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z7158,Z2630,Z2630⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4201,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),Z5379,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4844 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 (R u84 Z1209 84) 87),(R Z5499 u117 117),(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,(R u63 Z3229 63)⟩,⟨⟨(R u28 Z554 28),(R (R Z4995 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1450,Z5636,Z1450,Z1450⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6712,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3522⟩,⟨⟨(R u7 Z714 7),(R (R Z5255 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1744 114),Z5794,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2661,Z7306,Z2661,Z2661⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R (R Z4495 u36 36) u100 100),Z141,Z141⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5420 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,(R u121 Z2956 121)⟩,⟨⟨Z456,Z4881,Z456,Z456⟩,⟨(R u121 Z1270 121),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2278,Z6472,Z2278,Z2278⟩,Z3335⟩,⟨⟨Z583,(R Z5052 u117 117),Z583,Z583⟩,⟨(R u62 Z1518 62),(R (R Z5665 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2498,Z6892,Z2498,Z2498⟩,Z3583⟩,⟨⟨Z796,Z5304,Z796,Z796⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5832 u117 117),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u114 Z2703 114),Z7727,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3805⟩⟩,⟨⟨⟨Z269,Z4774,Z269,Z269⟩,⟨Z1082,Z5440,Z1082,Z1082⟩,⟨(R Z2157 u46 46),Z6232,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3022 57)⟩,⟨⟨Z485,Z4937,Z485,Z485⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5578 u93 93),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6576,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z621,(R (R Z5210 u36 36) u100 100),Z621,Z621⟩,⟨Z1608,(R (R Z5688 u36 36) u100 100),Z1608,Z1608⟩,⟨(R (R u114 Z2607 114) u122 122),Z6937,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3633⟩,⟨⟨(R u65 Z843 65),(R Z5327 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5918,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u62 Z2781 62),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z908 114),(R (R Z5353 u36 36) u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1972,Z6024,Z1972,Z1972⟩,(R Z2848 u23 23)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5470,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2220,Z6324,Z2220,Z2220⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4971 u93 93),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1397 28),Z5615,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2402,Z6656,Z2402,Z2402⟩,Z3472⟩,⟨⟨Z683,Z5239,Z683,Z683⟩,⟨(R u65 Z1689 65),Z5758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z7187,Z2635,Z2635⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4323 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),Z5387,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2032,Z6092,Z2032,Z2032⟩,Z2923⟩,⟨⟨(R u65 Z415 65),Z4849,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1217 87),(R Z5504 u117 117),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2246,Z6416,Z2246,Z2246⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z558 28),Z5010,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1464,(R Z5647 u117 117),Z1464,Z1464⟩,⟨Z2461,Z6789,Z2461,Z2461⟩,Z3545⟩,⟨⟨(R u7 Z722 7),Z5265,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1757 114),Z5800,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2665,Z7460,Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4633 u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1032,(R Z5426 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2099 57),Z6176,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2960 121)⟩,⟨⟨Z469,Z4901,Z469,Z469⟩,⟨(R Z1282 u93 93),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2287,Z6488,Z2287,Z2287⟩,Z3352⟩,⟨⟨(R Z593 u92 92),(R (R Z5196 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1554,(R (R Z5670 u36 36) u100 100),Z1554,Z1554⟩,⟨(R Z2505 u128 128),Z6896,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3591⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5310,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1873,Z5845,Z1873,Z1873⟩,⟨Z2722,Z7792,Z2722,Z2722⟩,Z3823⟩⟩,⟨⟨⟨Z292,Z4782,Z292,Z292⟩,⟨Z1103,(R (R Z5445 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2177,Z6248,Z2177,Z2177⟩,(R u57 Z3032 57)⟩,⟨⟨Z489,Z4949,Z489,Z489⟩,⟨(R u28 Z1347 28),(R (R Z5587 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,Z3413⟩,⟨⟨Z632,Z5217,Z632,Z632⟩,⟨(R u28 Z1618 28),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6978,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3645⟩,⟨⟨Z859,(R Z5333 u93 93),Z859,Z859⟩,⟨Z1925,Z5950,Z1925,Z1925⟩,(R u126 (R u114 Z2809 114) 126),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34461 ok34461)
