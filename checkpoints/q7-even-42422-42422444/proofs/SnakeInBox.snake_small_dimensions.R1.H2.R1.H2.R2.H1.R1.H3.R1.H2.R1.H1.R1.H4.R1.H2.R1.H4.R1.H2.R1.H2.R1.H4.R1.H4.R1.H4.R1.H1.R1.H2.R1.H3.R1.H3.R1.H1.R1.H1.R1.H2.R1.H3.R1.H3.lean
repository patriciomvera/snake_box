import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s21710 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 128654941454442) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 8781397866791225835556) (lf 11745452199) (lf 11745452199)) (lf 120410617757850) (lf 1008889888475185176)) (node (node (lf 1140957193) (lf 125356809289828) (lf 1140957193) (lf 1140957193)) (lf 14295802051) (lf 127008828350631) (lf 1080958478770372632)) (node (node (lf 10805780617) (lf 9150539935839179931724) (lf 10805780617) (lf 10805780617)) (lf 936861435992506508) (lf 62129856913489) (lf 9150638986443679940632)) (node (node (lf 125905424130181) (lf 972865489569775624) (lf 125905424130181) (lf 125905424130181)) (lf 52232641372183) (lf 3457357) (lf 102266662354984))) (node (node (node (lf 13221568645) (lf 136351925502072) (lf 13221568645) (lf 13221568645)) (node (lf 1080961229026295952) (lf 118760007925848) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1008928926708908190) (lf 123157383012448)) (node (node (lf 1728659) (lf 1053958873117704276) (lf 1728659) (lf 1728659)) (lf 15503777987) (lf 66527500754985) (lf 7896026202248525037592)) (node (node (lf 88521223397517) (lf 9150566961834990714964) (lf 88521223397517) (lf 88521223397517)) (lf 16040714439) (lf 16510632146) (lf 125355869569124)) (node (node (lf 127005875364007) (lf 1071931485487693832) (lf 127005875364007) (lf 127005875364007)) (lf 9076798002144061571270) (lf 3375457) (lf 9150404808059149271080))) (node (node (node (lf 9731907717) (lf 1117009267364134996) (lf 9731907717) (lf 9731907717)) (node (lf 8120623129) (lf 999907981678854214) (lf 8120623129) (lf 8120623129)) (lf 123709555343520) (lf 1035951068658057312)) (node (node (lf 12147990661) (lf 1053965470187470944) (lf 12147990661) (lf 12147990661)) (lf 14564335753) (lf 131407411962027) (lf 8486421091800106762264)) (node (node (lf 14966841503) (lf 8412724221582542372950) (lf 14966841503) (lf 14966841503)) (lf 15101206673) (lf 1117028512710705334) (lf 136351522717816)) (node (node (lf 7046766601) (lf 909831588400414742) (lf 7046766601) (lf 7046766601)) (lf 66526963769369) (lf 3441003) (lf 8412679160297501147176))) (node (node (node (lf 918820095555379332) (lf 1117015864433901664) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1597507) (lf 8191327254005001420868) (lf 1597507) (lf 1597507)) (lf 1603338648727339076) (lf 8264898033328603856920)) (node (node (lf 100615985504407) (lf 9150539923744552026166) (lf 100615985504407) (lf 100615985504407)) (lf 981897982156300482) (lf 7584211051) (lf 8265123213309972791320)) (node (node (lf 15235063971) (lf 9150612004428334268512) (lf 15235063971) (lf 15235063971)) (lf 14698569875) (lf 3514795) (lf 1026943870812586080)) (node (node (lf 129205167022243) (lf 118759068270680) (lf 129205167022243) (lf 129205167022243)) (lf 16711950553) (lf 3506553) (lf 9150611973642008690728)))) (node (node (node (node (lf 1204359) (lf 918834391085056054) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 891817190964641830) (lf 16040452263) (lf 16040452263)) (lf 6510338135) (lf 116558702633044)) (node (node (lf 14026940557) (lf 136351925567608) (lf 14026940557) (lf 14026940557)) (lf 13758931077) (lf 135805189808295) (lf 918833290231250968)) (node (node (lf 1269787) (lf 8486529206778466173004) (lf 1269787) (lf 1269787)) (lf 7449747535) (lf 202317723664464) (lf 819747501627588648)) (node (node (lf 6641602578041397330052) (lf 738665112659066888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103367511432038939215052822) (lf 3473749) (lf 1008905283852566568))) (node (node (node (lf 1351813) (lf 1008918478260535372) (lf 1351813) (lf 1351813)) (node (lf 3691307031) (lf 972891880533196880) (lf 3691307031) (lf 3691307031)) (lf 1585320401457315920) (lf 963870384875814966)) (node (node (lf 10537345171) (lf 1008923976355545174) (lf 10537345171) (lf 10537345171)) (lf 127008023044291) (lf 66528037642281) (lf 8486322012608304431128)) (node (node (lf 2080595991) (lf 9150593983432754987092) (lf 2080595991) (lf 2080595991)) (lf 62128917192781) (lf 8121147479) (lf 136350985846904)) (node (node (lf 8486322024707362447494) (lf 104463000731660) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9076798002144061472918) (lf 3375461) (lf 8265060171711282511912))) (node (node (node (lf 10268844169) (lf 1053959972092461142) (lf 10268844169) (lf 10268844169)) (node (lf 8120508441) (lf 111063425941578) (lf 8120508441) (lf 8120508441)) (lf 7181492323) (lf 98966516727832)) (node (node (lf 810733705035399300) (lf 1053967669210726500) (lf 810733705035399300) (lf 810733705035399300)) (lf 118760544960648) (lf 1925349) (lf 8412670144302153367576)) (node (node (lf 88521223381137) (lf 9150611998930776129622) (lf 88521223381137) (lf 88521223381137)) (lf 1728595) (lf 1693419988264484952) (lf 1026920781068402742)) (node (node (lf 97318121808009) (lf 1071961174986047510) (lf 97318121808009) (lf 97318121808009)) (lf 119311441764505) (lf 3375473) (lf 9150548923247225389096))) (node (node (node (lf 1187975) (lf 1117021361992040554) (lf 1187975) (lf 1187975)) (node (lf 13624713411) (lf 8191291226307494019142) (lf 13624713411) (lf 13624713411)) (lf 125909316706469) (lf 8855193843688383250456)) (node (node (lf 118209782210711) (lf 9150593966940080570422) (lf 118209782210711) (lf 118209782210711)) (lf 1053962173398212802) (lf 132507192090855) (lf 9150566928849641881624)) (node (node (lf 1017906985415508131) (lf 9150666047623862812768) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 186922882998354) (lf 3195149) (lf 1117018062383415396)) (node (node (lf 97318390292645) (lf 114361961283664) (lf 97318390292645) (lf 97318390292645)) (lf 9150593986187843240088) (lf 3359103) (lf 8855491090059883266088)))) (node (node (node (node (lf 1597587) (lf 1026920782142144566) (lf 1597587) (lf 1597587)) (node (lf 132503030849705) (lf 7969885243834116915238) (lf 132503030849705) (lf 132503030849705)) (lf 123710025195727) (lf 963862688294420520)) (node (node (lf 11879587985) (lf 1035940076561678412) (lf 11879587985) (lf 11879587985)) (lf 8412670172895966150788) (lf 1108012517094375590) (lf 1008905282778824728)) (node (node (lf 102814874558611) (lf 9150621000632472748108) (lf 102814874558611) (lf 102814874558611)) (lf 14027448523) (lf 16174948529) (lf 1080956280015552552)) (node (node (lf 1368103) (lf 747672311913824264) (lf 1368103) (lf 1368103)) (lf 122610110881943) (lf 3490135) (lf 1080962877890625576))) (node (node (node (lf 188423) (lf 1117004869317623884) (lf 188423) (lf 188423)) (node (lf 135252682399910) (lf 1071975470382039128) (lf 135252682399910) (lf 135252682399910)) (lf 193520556769360) (lf 1008922873824018516)) (node (node (lf 14295474323) (lf 1080981570393604182) (lf 14295474323) (lf 14295474323)) (lf 14564253893) (lf 1630363545429098570) (lf 954865385785163800)) (node (node (lf 10805829783) (lf 8855473099850629562452) (lf 10805829783) (lf 10805829783)) (lf 16174948559) (lf 7986798679) (lf 116560313417812)) (node (node (lf 22542605918217) (lf 104464343285782) (lf 22542605918217) (lf 22542605918217)) (lf 66526426882133) (lf 3506533) (lf 8265096200508301541416))) (node (node (node (lf 106507) (lf 1026940573351444570) (lf 106507) (lf 106507)) (node (lf 12550750362) (lf 1071971073275052112) (lf 12550750362) (lf 12550750362)) (lf 15369789603) (lf 774711505085333528)) (node (node (lf 954862087519223940) (lf 1117019163505655910) (lf 954862087519223940) (lf 954862087519223940)) (lf 58829979623499) (lf 1974477) (lf 9150539907251877609496)) (node (node (lf 725166411895472272) (lf 9150666042126304673878) (lf 725166411895472272) (lf 725166411895472272)) (lf 14430150867) (lf 16712122584) (lf 112162669559884)) (node (node (lf 96768366002312) (lf 1071961175254482970) (lf 96768366002312) (lf 96768366002312)) (lf 16711885015) (lf 3482023) (lf 8412724196293774934056))) (node (node (node (lf 1302663) (lf 963870387895713846) (lf 1302663) (lf 1302663)) (node (lf 14161600707) (lf 999913473465630800) (lf 14161600707) (lf 14161600707)) (lf 61029942616135) (lf 918828892184739864)) (node (node (lf 7896026205551422750854) (lf 9150639002936354357302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 44535388872717) (lf 131407411994831) (lf 8855446045267516456984)) (node (node (lf 125905424130211) (lf 9150666049822886068324) (lf 125905424130211) (lf 125905424130211)) (lf 14564368595) (lf 3227927) (lf 1117024659453182064)) (node (node (lf 97318390243469) (lf 936857584882286662) (lf 97318390243469) (lf 97318390243469)) (lf 1558297154224275482) (lf 3473791) (lf 12483723436)))) (node (node (node (node (lf 4630618117) (lf 125356809224292) (lf 4630618117) (lf 4630618117)) (node (lf 132503030800529) (lf 999890383721447462) (lf 132503030800529) (lf 132503030800529)) (lf 122610245099727) (lf 119858311258202)) (node (node (lf 1204243) (lf 963886880570130516) (lf 1204243) (lf 1204243)) (lf 12027736550504854511622) (lf 66527500755045) (lf 1080962876816883736)) (node (node (lf 120409073868947) (lf 8486466160781729382484) (lf 120409073868947) (lf 120409073868947)) (lf 13893198023) (lf 811091) (lf 12483657884)) (node (node (lf 127005338443943) (lf 104462732296200) (lf 127005338443943) (lf 127005338443943)) (lf 122609976631447) (lf 3473755) (lf 8264961092519480180776))) (node (node (node (lf 1368199) (lf 1026937274816561236) (lf 1368199) (lf 1368199)) (node (lf 450601) (lf 972885284402954308) (lf 450601) (lf 450601)) (lf 123709958062288) (lf 1008923973335646294)) (node (node (lf 14295474329) (lf 1080983769416859738) (lf 14295474329) (lf 14295474329)) (lf 14564253833) (lf 16040943787) (lf 7822338305145354944536)) (node (node (lf 12819095707) (lf 8412697199984778100822) (lf 12819095707) (lf 12819095707)) (lf 14027432081) (lf 16712130743) (lf 125356406440036)) (node (node (lf 57727112241161) (lf 1071944682311630870) (lf 57727112241161) (lf 57727112241161)) (lf 66526426882073) (lf 3457383) (lf 8855392010868080934952))) (node (node (node (lf 9887797105876965343236) (lf 1117012565899018330) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015844192414) (lf 1071978769856446558) (lf 105015844192414) (lf 105015844192414)) (lf 15772442819) (lf 7527028270378879615000)) (node (node (lf 84022336846697872777953286) (lf 7896161326730020814902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 129206375243971) (lf 1679533) (lf 8486466127796380549144)) (node (node (lf 1008894837821472912) (lf 9150593986731289870426) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14698602707) (lf 25636552798) (lf 131953878859888)) (node (node (lf 102815948431523) (lf 999890387479543846) (lf 102815948431523) (lf 102815948431523)) (lf 123709622493337) (lf 3408249) (lf 9150593959243499175976))) (node (node (node (lf 1695903) (lf 1035927981933772854) (lf 1695903) (lf 1695903)) (lf 8338874188302428700867) (lf 108203214782563847118798918) (lf 1008900884732313624)) (node (node (lf 5972893705) (lf 1008922877246570580) (lf 5972893705) (lf 5972893705)) (lf 114912724082829) (lf 1080995317913600174) (lf 9150611964845915668504)) (node (node (lf 95119098552453) (lf 720658412878348296) (lf 95119098552453) (lf 95119098552453)) (lf 1761367) (lf 3227975) (lf 918828893258481704)) (node (node (lf 11879702699) (lf 118757994070104) (lf 11879702699) (lf 11879702699)) (lf 122610245001371) (lf 98966248153112) (lf 119858848432218))))) (node (node (node (node (node (lf 1204357) (lf 131953476337776) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 1071946878650482724) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 1116976279532273688)) (node (node (lf 5435957261) (lf 126456320917606) (lf 5435957261) (lf 5435957261)) (lf 15369543875) (lf 135805726941383) (lf 1116987275789402136)) (node (node (lf 14563942553) (lf 9150548943038434689100) (lf 14563942553) (lf 14563942553)) (lf 5436465227) (lf 1657386792662138960) (lf 9150666008041444212760)) (node (node (lf 99517413499013) (lf 999887087334047752) (lf 99517413499013) (lf 99517413499013)) (lf 103367511432038939215151174) (lf 3375445) (lf 918833291304992808))) (node (node (node (lf 1155205) (lf 954875282731991116) (lf 1155205) (lf 1155205)) (node (lf 1080961228892078224) (lf 130854635831406) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1008928926440472734) (lf 131953476034672)) (node (node (lf 10403111059) (lf 1080980470881976404) (lf 10403111059) (lf 10403111059)) (lf 14430101703) (lf 66528037642341) (lf 8043600154838469885976)) (node (node (lf 10537361549) (lf 8412724220483030745172) (lf 10537361549) (lf 10537361549)) (lf 16040845519) (lf 2023543) (lf 126455381196902)) (node (node (lf 6715398561535624495238) (lf 909831587729326092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8191327264458147414166) (lf 3408225) (lf 1116994973444538408))) (node (node (node (lf 10268778629) (lf 981902378054402134) (lf 10268778629) (lf 10268778629)) (node (lf 335897) (lf 108864402686022) (lf 335897) (lf 335897)) (lf 1859683) (lf 1117015861950873696)) (node (node (lf 14295474309) (lf 1080987067951743072) (lf 14295474309) (lf 14295474309)) (lf 118761216065732) (lf 131407411765419) (lf 9150503878454858579992)) (node (node (lf 88521357631641) (lf 8486511197877514797142) (lf 88521357631641) (lf 88521357631641)) (lf 16174948497) (lf 2039929) (lf 918834390011314230)) (node (node (lf 97318121824421) (lf 972881983183716374) (lf 97318121824421) (lf 97318121824421)) (lf 123709622509781) (lf 3457387) (lf 8486466136592473571368))) (node (node (node (lf 918828891648401540) (lf 1117018063457157220) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4765294659) (lf 1071964470836527172) (lf 4765294659) (lf 4765294659)) (lf 1603338648727339044) (lf 8412471985918548705304)) (node (node (lf 118208171548823) (lf 8043744286519220420662) (lf 118208171548823) (lf 118208171548823)) (lf 1053955576194228418) (lf 7584211047) (lf 8412697165899917639704)) (node (node (lf 11476983971) (lf 8855473106447699329120) (lf 11476983971) (lf 11476983971)) (lf 8043744303020015894674) (lf 3178761) (lf 1035951070067343456)) (node (node (lf 837765199746654370) (lf 11812470888) (lf 837765199746654370) (lf 837765199746654370)) (lf 15101272217) (lf 3187075) (lf 8634112146776456478760)))) (node (node (node (node (lf 1335431) (lf 963870387358842934) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 909831589474156582) (lf 16040583343) (lf 16040583343)) (lf 6376087639) (lf 117658214260822)) (node (node (lf 10805715081) (lf 954875283268862028) (lf 10805715081) (lf 10805715081)) (lf 15369674949) (lf 1108016365720846534) (lf 954862087250280472)) (node (node (lf 10404368998033136959498) (lf 8855464088253328293964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 6375989323) (lf 16175194321) (lf 963862689703706664)) (node (node (lf 8412490009117514285188) (lf 8781388844198808289288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 122610110882003) (lf 3490133) (lf 1026919682362081320))) (node (node (node (lf 1613957) (lf 1026932876770050124) (lf 1613957) (lf 1613957)) (node (lf 105015642742935) (lf 999913478297469008) (lf 105015642742935) (lf 105015642742935)) (lf 193520556818520) (lf 1008906381149601846)) (node (node (lf 12147957907) (lf 1026938374865059926) (lf 12147957907) (lf 12147957907)) (lf 127008023109831) (lf 13282196226605860044840) (lf 8633895965198249279512)) (node (node (lf 6375596059) (lf 8486529211176512684116) (lf 6375596059) (lf 6375596059)) (lf 14027448525) (lf 974951) (lf 100067639001142)) (node (node (lf 8486322024707295297670) (lf 8191327223218675843084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9076798001593970114710) (lf 3391845) (lf 8633995053186144632872))) (node (node (node (lf 11342585993) (lf 1080981569856733270) (lf 11342585993) (lf 11342585993)) (node (lf 105015911211163) (lf 972891881472720976) (lf 105015911211163) (lf 105015911211163)) (lf 15504023779) (lf 1026906487148806168)) (node (node (lf 954848893111255172) (lf 1080989266974998628) (lf 954848893111255172) (lf 954848893111255172)) (lf 118761216065672) (lf 1925325) (lf 8486457120597125791768)) (node (node (lf 123705863938201) (lf 8855473100950141190230) (lf 123705863938201) (lf 123705863938201)) (lf 5839167571) (lf 16712122584) (lf 1053942378832674870)) (node (node (lf 96768366002340) (lf 7969876227838769135638) (lf 96768366002340) (lf 96768366002340)) (lf 15101272279) (lf 3408241) (lf 8265123222106065813544))) (node (node (node (lf 1302673) (lf 1117024660526923888) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 999907975907491910) (lf 14161584323) (lf 14161584323)) (lf 15369543845) (lf 9150341748868272947224)) (node (node (lf 6715326495144419672198) (lf 8486529194683838267446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1679437) (lf 132507192090799) (lf 8412724187497681911832)) (node (node (lf 1351717) (lf 8855473108646722584676) (lf 1351717) (lf 1351717)) (lf 1531272257522516036) (lf 3162383) (lf 1080990364876013670)) (node (node (lf 95119232770189) (lf 118760007794776) (lf 95119232770189) (lf 95119232770189)) (lf 1794139) (lf 3383707) (lf 9150638995239772962856)))) (node (node (node (node (lf 1597603) (lf 1116992774689718326) (lf 1597603) (lf 1597603)) (node (lf 97318390276241) (lf 8191246172719034187814) (lf 97318390276241) (lf 97318390276241)) (lf 123710025195679) (lf 1008898684568207400)) (node (node (lf 14027071633) (lf 1053954475071193164) (lf 14027071633) (lf 14027071633)) (lf 1630279) (lf 1108016365720617126) (lf 1026919681288339480)) (node (node (lf 120407060603027) (lf 9150666036628746534988) (lf 120407060603027) (lf 120407060603027)) (lf 14027448519) (lf 132507124760752) (lf 1116985077034582056)) (node (node (lf 100616656707747) (lf 8781397851398063046664) (lf 100616656707747) (lf 100616656707747)) (lf 119311441649815) (lf 3359067) (lf 1116991674909655080))) (node (node (node (lf 581639) (lf 963886880033259604) (lf 581639) (lf 581639)) (node (lf 135252682399894) (lf 122057602695262) (lf 135252682399894) (lf 135252682399894)) (lf 123710025179297) (lf 1035944471588290644)) (node (node (lf 14295670931) (lf 1117010367412633686) (lf 14295670931) (lf 14295670931)) (lf 13356277897) (lf 1630363545429098538) (lf 963872585039921176)) (node (node (lf 12819112095) (lf 9150621005030519259220) (lf 12819112095) (lf 12819112095)) (lf 132506252353743) (lf 7986667575) (lf 117659825045590)) (node (node (lf 57727112241189) (lf 972865490509299734) (lf 57727112241189) (lf 57727112241189)) (lf 48934106603545) (lf 3359079) (lf 8412670153098246389800))) (node (node (node (lf 221195) (lf 1035947772606201946) (lf 221195) (lf 221195)) (node (lf 105015911309487) (lf 118760007336024) (lf 105015911309487) (lf 105015911309487)) (lf 15772475619) (lf 810740302104297496)) (node (node (lf 954862087519273092) (lf 1117021362528911466) (lf 954862087519273092) (lf 954862087519273092)) (lf 99740291233317385788735498) (lf 1974445) (lf 8043744270026546003992)) (node (node (lf 8264866511433774596240) (lf 8412724223781565628506) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14698586323) (lf 2040024) (lf 116560716070996)) (node (node (lf 96768365985928) (lf 7969876230037792391194) (lf 96768365985928) (lf 96768365985928)) (lf 14564384921) (lf 3506545) (lf 8486511172588747358248))) (node (node (node (lf 1433735) (lf 981884786405228598) (lf 1433735) (lf 1433735)) (node (lf 15235342531) (lf 999917871512141912) (lf 15235342531) (lf 15235342531)) (lf 61029942616103) (lf 954857689203769368)) (node (node (lf 1253401) (lf 9150666024534118629430) (lf 1253401) (lf 1253401)) (lf 1495239061920104516) (lf 131407411994799) (lf 9150593950447406153752)) (node (node (lf 99517413499043) (lf 9150639029324633423974) (lf 99517413499043) (lf 99517413499043)) (lf 14295916741) (lf 3277079) (lf 98967590600744)) (node (node (lf 11879686309) (lf 108862389420102) (lf 11879686309) (lf 11879686309)) (lf 1558297154224209946) (lf 3506559) (lf 112162267037772)))) (node (node (node (node (lf 9463472261) (lf 126456320852070) (lf 9463472261) (lf 9463472261)) (node (lf 797232803100295312) (lf 8781650069469870669862) (lf 797232803100295312) (lf 797232803100295312)) (lf 122610245099679) (lf 136350985674872)) (node (node (lf 1812127763) (lf 1008922876843917396) (lf 1812127763) (lf 1812127763)) (lf 98531217821735768159698950) (lf 57731273498665) (lf 1116991673835913240)) (node (node (lf 981871590655615122) (lf 8634040113371674230868) (lf 981871590655615122) (lf 981871590655615122)) (lf 14966972619) (lf 2023651) (lf 112161730035788)) (node (node (lf 127005875314855) (lf 1071961174046523400) (lf 127005875314855) (lf 127005875314855)) (lf 118211661586583) (lf 3490139) (lf 8412535045109425029160))) (node (node (node (lf 1630343) (lf 1035944474071318612) (lf 1630343) (lf 1630343)) (node (lf 450585) (lf 999906882167226436) (lf 450585) (lf 450585)) (lf 123709958062240) (lf 1035945571099918422)) (node (node (lf 12147957893) (lf 1117012566435889242) (lf 12147957893) (lf 12147957893)) (lf 14564335813) (lf 15772442795) (lf 7896125281440327368728)) (node (node (lf 14966579355) (lf 8486484176279750525014) (lf 14966579355) (lf 14966579355)) (lf 132506252353741) (lf 16577781975) (lf 126455918067814)) (node (node (lf 2751766537) (lf 7969741119849947774998) (lf 2751766537) (lf 2751766537)) (lf 66526963769429) (lf 3309929) (lf 9150539916047970631720))) (node (node (node (lf 95118293082253) (lf 1026943871886327904) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015844126878) (lf 130854635290728) (lf 105015844126878) (lf 105015844126878)) (lf 15772442787) (lf 7822176175558769311768)) (node (node (lf 84023517438318590189256710) (lf 8265096208204882935862) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 120410416439491) (lf 1080992568731861164) (lf 8634040080386325397528)) (node (node (lf 1008894837687255184) (lf 9150612001129799385178) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14430134467) (lf 25636487262) (lf 136351925371000)) (node (node (lf 129204227498147) (lf 12752126112) (lf 129204227498147) (lf 129204227498147)) (lf 16711885013) (lf 3424633) (lf 8486529186987256873000))) (node (node (node (lf 1695919) (lf 1053942380443287606) (lf 1695919) (lf 1695919)) (lf 1613893) (lf 108203214782563847118798886) (lf 1026915283241828376)) (node (node (lf 10805780631) (lf 1008923976758198358) (lf 10805780631) (lf 10805780631)) (lf 13758980237) (lf 1080995317645164718) (lf 8634112137980363456536)) (node (node (lf 125905692598437) (lf 7305586267904576503816) (lf 125905692598437) (lf 125905692598437)) (lf 52232775721031) (lf 3260743) (lf 1080958479844114472)) (node (node (lf 11879702695) (lf 122056528953438) (lf 11879702695) (lf 11879702695)) (lf 122060489244874) (lf 819738704125280280) (lf 123157383315552))))) (node (node (node (node (node (lf 1335429) (lf 136351522848888) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 104465417158694) (lf 16040452267) (lf 16040452267)) (lf 53332690034775) (lf 12080873607)) (node (node (lf 9731940489) (lf 128655344173162) (lf 9731940489) (lf 9731940489)) (lf 14295867589) (lf 135805726941351) (lf 819754098428919832)) (node (node (lf 14563877001) (lf 9150566957436944203852) (lf 14563877001) (lf 14563877001)) (lf 5436465223) (lf 202317723713640) (lf 94569275555880)) (node (node (lf 125906229502117) (lf 87970057879560) (lf 125906229502117) (lf 125906229502117)) (lf 103367511432038939215151126) (lf 3391829) (lf 954862088324022312))) (node (node (node (lf 11074117765) (lf 963882481986748492) (lf 11074117765) (lf 11074117765)) (node (lf 1482916) (lf 1071965574777389126) (lf 1482916) (lf 1482916)) (lf 1004422578034032798) (lf 136351522545784)) (node (node (lf 14161207443) (lf 1117009267901005908) (lf 14161207443) (lf 14161207443)) (lf 15503843527) (lf 62129454227497) (lf 8264961083723387158552)) (node (node (lf 10805813389) (lf 8486511196778003169364) (lf 10805813389) (lf 10805813389)) (lf 8781650092566125297862) (lf 991351) (lf 128654404452458)) (node (node (lf 8486285992611741450374) (lf 972881982512627724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9076798002144061571222) (lf 3490145) (lf 7822338313941447966760))) (node (node (node (lf 11342520453) (lf 1008923975818674262) (lf 11342520453) (lf 11342520453)) (node (lf 991273) (lf 1071965575716913222) (lf 991273) (lf 991273)) (lf 6913040483) (lf 756690509506084888)) (node (node (lf 14295670941) (lf 1117015864970772576) (lf 14295670941) (lf 14295670941)) (lf 972891882010476680) (lf 1071985919098699946) (lf 7896161310237346398232)) (node (node (lf 123705863954589) (lf 8855446079352376918102) (lf 123705863954589) (lf 123705863954589)) (lf 132506252353681) (lf 8121147497) (lf 954863187030343734)) (node (node (lf 92919941079177) (lf 999903580947988502) (lf 92919941079177) (lf 92919941079177)) (lf 14564384981) (lf 3506539) (lf 8634040089182418419752))) (node (node (node (lf 918828892453707908) (lf 1080990365949755494) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 5033746499) (lf 7674755370644922777670) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 8486258962213521129496)) (node (node (lf 118209782161559) (lf 9150548930943806783542) (lf 118209782161559) (lf 118209782161559)) (lf 1053962173398221003) (lf 62129856897071) (lf 8486484142194890063896)) (node (node (lf 15235080355) (lf 9150621011627589025888) (lf 15235080355) (lf 15235080355)) (lf 1744981) (lf 3227913) (lf 1035953269090599012)) (node (node (lf 1053937981860438178) (lf 130853696176238) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 136904298930329) (lf 3219847) (lf 8855473075661373751336)))) (node (node (node (node (lf 1597575) (lf 981884785868357686) (lf 1597575) (lf 1597575)) (node (lf 97318524526761) (lf 972881984257458214) (lf 97318524526761) (lf 97318524526761)) (lf 105784551419033653416149022) (lf 136349911933048)) (node (node (lf 11879456905) (lf 963882482523619404) (lf 11879456905) (lf 11879456905)) (lf 14295801989) (lf 1108016365720846502) (lf 963869286505037848)) (node (node (lf 102815008792731) (lf 9150611993433217990732) (lf 102815008792731) (lf 102815008792731)) (lf 6375989319) (lf 16175194289) (lf 1026913084487008296)) (node (node (lf 8412526037914533249156) (lf 792724803009429512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 119311441748119) (lf 3359063) (lf 1035926881616838696))) (node (node (node (lf 13221798021) (lf 1035940076024807500) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322647) (lf 1071971072335528016) (lf 135802505322647) (lf 135802505322647)) (lf 193520556818512) (lf 1035927978913873974)) (node (node (lf 14295441555) (lf 1035945574119817302) (lf 14295441555) (lf 14295441555)) (lf 8486466157489704943750) (lf 1925227) (lf 8855256894083166552088)) (node (node (lf 6375596055) (lf 8855464092651374805076) (lf 6375596055) (lf 6375596055)) (lf 123709085573325) (lf 974935) (lf 12483723420)) (node (node (lf 1384489) (lf 747685509140365334) (lf 1384489) (lf 1384489)) (lf 1777753) (lf 3424613) (lf 9150503887250951602216))) (node (node (node (lf 11342651529) (lf 1117010366875762774) (lf 11342651529) (lf 11342651529)) (node (lf 12752216234) (lf 999913479236993104) (lf 12752216234) (lf 12752216234)) (lf 15772459235) (lf 1080949682677350424)) (node (node (lf 954862087519273106) (lf 1117018063994028132) (lf 954862087519273106) (lf 954862087519273106)) (lf 118761216049288) (lf 1925293) (lf 8634031073187070640152)) (node (node (lf 123705863938193) (lf 9150621006130030886998) (lf 123705863938193) (lf 123705863938193)) (lf 6107603027) (lf 2040054) (lf 1080963976596946998)) (node (node (lf 792726454291169416) (lf 8191327228716233981974) (lf 792726454291169416) (lf 792726454291169416)) (lf 136904298930391) (lf 3441009) (lf 8855419032465845207080))) (node (node (node (lf 1433745) (lf 918834391621926966) (lf 1433745) (lf 1433745)) (node (lf 15235326147) (lf 8781650087062056714310) (lf 15235326147) (lf 15235326147)) (lf 125909249589412) (lf 98967590469656)) (node (node (lf 7895918115861830975622) (lf 9150611981338590085174) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 44535388921925) (lf 132507192058063) (lf 8486511163792654336024)) (node (node (lf 95119098552483) (lf 9150621013826612281444) (lf 95119098552483) (lf 95119098552483)) (lf 186922681647172) (lf 3244303) (lf 1117019161895043174)) (node (node (lf 11611234469) (lf 12751994984) (lf 11611234469) (lf 11611234469)) (lf 52232909840411) (lf 3408255) (lf 9150666016837537234984)))) (node (node (node (node (lf 873787397950718084) (lf 112162669690956) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132503030833321) (lf 8191291208715307974694) (lf 132503030833321) (lf 132503030833321)) (lf 123710025162959) (lf 1116985075625295912)) (node (node (lf 14027202705) (lf 1080976072835465292) (lf 14027202705) (lf 14027202705)) (lf 12027664488512300269574) (lf 9076870067985174806694) (lf 1035926880543096856)) (node (node (lf 120409073885339) (lf 8265105231896812109908) (lf 120409073885339) (lf 120409073885339)) (lf 14966989007) (lf 974947) (lf 12081004700)) (node (node (lf 127004935774371) (lf 999895883427069960) (lf 127004935774371) (lf 127004935774371)) (lf 135804250415255) (lf 3391835) (lf 7896026211044618059816))) (node (node (node (lf 1122439) (lf 981901278542774356) (lf 1122439) (lf 1122439)) (node (lf 135252212498582) (lf 1071978768916922462) (lf 135252212498582) (lf 135252212498582)) (lf 123710025113761) (lf 1117009264881107028)) (node (node (lf 10537345157) (lf 1008926175378800730) (lf 10537345157) (lf 10537345157)) (lf 14564335815) (lf 1630361895557480490) (lf 1026922979823222808)) (node (node (lf 14966595743) (lf 9150639019429028773972) (lf 14966595743) (lf 14966595743)) (lf 15101206733) (lf 16712130791) (lf 119858848301146)) (node (node (lf 2751782921) (lf 999887088273571862) (lf 2751782921) (lf 2751782921)) (lf 66526963769431) (lf 3408231) (lf 8486457129393218813992))) (node (node (node (lf 614411) (lf 1053962171115716698) (lf 614411) (lf 614411)) (node (lf 105015911309471) (lf 1071975471321563224) (lf 105015911309471) (lf 105015911309471)) (lf 15504007363) (lf 6715371531134182948888)) (node (node (lf 1237015) (lf 1117024661063794800) (lf 1237015) (lf 1237015)) (lf 120410416455883) (lf 1876173) (lf 8265105198911463276568)) (node (node (lf 1008894837821505688) (lf 8486511200076538052698) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14295916739) (lf 210014640652382) (lf 125356809093220)) (node (node (lf 1400875) (lf 8191327230915257237530) (lf 1400875) (lf 1400875)) (lf 136903762043033) (lf 3252619) (lf 8634085125178692206632))) (node (node (node (lf 1695879) (lf 1008906384169500726) (lf 1695879) (lf 1695879)) (node (lf 14161633475) (lf 1071975465952804952) (lf 14161633475) (lf 14161633475)) (lf 57731273252903) (lf 963864888458526744)) (node (node (lf 1677910025) (lf 1117004870257147980) (lf 1677910025) (lf 1677910025)) (lf 1495237412451287052) (lf 1080995317913796814) (lf 8486529178191163850776)) (node (node (lf 125906229436579) (lf 9150666050922397696102) (lf 125906229436579) (lf 125906229436579)) (lf 14564368581) (lf 3195163) (lf 819749701456150568)) (node (node (lf 792728653582860428) (lf 114359947558992) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558295504352788506) (lf 756688309341978648) (lf 116560313548884)))) (node (node (node (node (lf 1122437) (lf 128655344107626) (lf 1122437) (lf 1122437)) (node (lf 1080961229026328744) (lf 1071947978162110502) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1008928926708973774) (lf 100067638829110)) (node (node (lf 1237139) (lf 1026937275353432148) (lf 1237139) (lf 1237139)) (lf 13893165251) (lf 66528037642343) (lf 7527091320773662916632)) (node (node (lf 981886983952621714) (lf 8855401042256591503444) (lf 981886983952621714) (lf 981886983952621714)) (lf 16040714443) (lf 2023635) (lf 116559776546900)) (node (node (lf 100617059360931) (lf 8191246156226359771144) (lf 100617059360931) (lf 100617059360931)) (lf 135804653068487) (lf 3211615) (lf 8486322021404397453352))) (node (node (node (lf 79790579942186610048679940) (lf 1053958872580833364) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 991287) (lf 107764891058244) (lf 991287) (lf 991287)) (lf 123709957996704) (lf 1117010364392734806)) (node (node (lf 14295441541) (lf 1026943872423198816) (lf 14295441541) (lf 14295441541)) (lf 14027366537) (lf 15772246187) (lf 8043699234030272217112)) (node (node (lf 12819095703) (lf 8855419057754612645974) (lf 12819095703) (lf 12819095703)) (lf 123709085556881) (lf 16577781943) (lf 128654941323370)) (node (node (lf 7046766629) (lf 8191102048734865047574) (lf 7046766629) (lf 7046766629)) (lf 53332287332377) (lf 3359083) (lf 8043744278822639026216))) (node (node (node (lf 112710479126669) (lf 1053965469650600032) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015575691422) (lf 7969885260326791331908) (lf 105015575691422) (lf 105015575691422)) (lf 8634112179769926238370) (lf 7895963151853741735960)) (node (node (lf 84023517546404981246148614) (lf 8412670160794827784246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 129206509461699) (lf 1957999) (lf 8855401009271242670104)) (node (node (lf 11208532131) (lf 9150639022727563657306) (lf 11208532131) (lf 11208532131)) (lf 14430134419) (lf 210014640652382) (lf 1026937273742819412)) (node (node (lf 129205167038635) (lf 108863463620678) (lf 129205167038635) (lf 129205167038635)) (lf 14564368537) (lf 3449251) (lf 8634103139577201721384))) (node (node (node (lf 927837191354318982) (lf 1080963978207559734) (lf 927837191354318982) (lf 927837191354318982)) (lf 55531042086981) (lf 131407143526599) (lf 1035922482496585752)) (node (node (lf 10268893321) (lf 1117018064396681316) (lf 10268893321) (lf 10268893321)) (lf 14027432133) (lf 1076488969238724782) (lf 8855473066865280729112)) (node (node (lf 99517145063557) (lf 8191029983444245594120) (lf 99517145063557) (lf 99517145063557)) (lf 52232775720983) (lf 3293511) (lf 1116987276863143976)) (node (node (lf 12819243183) (lf 130852622024808) (lf 12819243183) (lf 12819243183)) (lf 122060489244826) (lf 963853892201398296) (lf 125356406571108))))) (node (node (node (node (node (lf 1597573) (lf 102266796605494) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 96768164167718) (lf 12819226791) (lf 12819226791)) (lf 6510338139) (lf 100066028216374)) (node (node (lf 11879456909) (lf 131953879056496) (lf 11879456909) (lf 11879456909)) (lf 15369609413) (lf 131407143297191) (lf 102266662223896)) (node (node (lf 972865490711134344) (lf 9150593979034708475980) (lf 972865490711134344) (lf 972865490711134344)) (lf 6376005711) (lf 202317723713616) (lf 98967322066984)) (node (node (lf 125906229436549) (lf 6125057697579801018376) (lf 125906229436549) (lf 125906229436549)) (lf 103367511405016791359471638) (lf 3424597) (lf 963869287578779688))) (node (node (node (lf 13221601413) (lf 981896880496263244) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1071967773800644682) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 954863185621057590)) (node (node (lf 14161240211) (lf 981902378591273046) (lf 14161240211) (lf 14161240211)) (lf 15503909063) (lf 66527500738601) (lf 8412535036313332006936)) (node (node (lf 87971467575436) (lf 8855446078252865290324) (lf 87971467575436) (lf 87971467575436)) (lf 1712209) (lf 8121147495) (lf 131952939335792)) (node (node (lf 8486322021408760414342) (lf 999903580276899852) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9076770979996205891734) (lf 3514795) (lf 8043699242826365239336))) (node (node (node (lf 92919001391241) (lf 1035945573582946390) (lf 92919001391241) (lf 92919001391241)) (node (lf 991257) (lf 972888582937837642) (lf 991257) (lf 991257)) (lf 7181475939) (lf 94568470216728)) (node (node (lf 14295670917) (lf 1035953270701211748) (lf 14295670917) (lf 14295670917)) (lf 114362498449544) (lf 1974507) (lf 8265096191712208519192)) (node (node (lf 123705863954585) (lf 9150593984532266614870) (lf 123705863954585) (lf 123705863954585)) (lf 8855446076609906966672) (lf 8121032793) (lf 1008906382558887990)) (node (node (lf 97318121824393) (lf 104463671820310) (lf 97318121824393) (lf 97318121824393)) (lf 136903762043093) (lf 3285391) (lf 8855401018067335692328))) (node (node (node (lf 81605370723245044590002182) (lf 1117019162968784998) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 13356277955) (lf 8191264204709729747014) (lf 13356277955) (lf 13356277955)) (lf 1603338648727093284) (lf 8633832914803465977880)) (node (node (lf 118209782145171) (lf 9150566945342316298294) (lf 118209782145171) (lf 118209782145171)) (lf 1053962173263995074) (lf 7449960551) (lf 8855419023669752184856)) (node (node (lf 15235113123) (lf 9150639026026098540640) (lf 15235113123) (lf 15235113123)) (lf 1531272257522516036) (lf 3178765) (lf 1080989265364385892)) (node (node (lf 1053944578930204834) (lf 107764891516996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 16711884953) (lf 3416479) (lf 9150620980841263448104)))) (node (node (node (node (lf 1335443) (lf 1008906383632629814) (lf 1335443) (lf 1335443)) (node (lf 132503030849709) (lf 999903582021730342) (lf 132503030849709) (lf 132503030849709)) (lf 123710025195735) (lf 819747500218302504)) (node (node (lf 14026940553) (lf 1008918478797406284) (lf 14026940553) (lf 14026940553)) (lf 15369543813) (lf 1071983720075411622) (lf 981883685014552600)) (node (node (lf 120407194837147) (lf 8855473095452583051340) (lf 120407194837147) (lf 120407194837147)) (lf 7449731143) (lf 132507191877809) (lf 1035920283741765672)) (node (node (lf 8412526040113556504708) (lf 8191102041038283653128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 135804653084887) (lf 3424599) (lf 1053941280126353448))) (node (node (node (lf 73735) (lf 1080976072298594380) (lf 73735) (lf 73735)) (node (lf 104465886920854) (lf 118759067811928) (lf 104465886920854) (lf 104465886920854)) (lf 1585320401457315920) (lf 963886877550231636)) (node (node (lf 12147990675) (lf 1053959972629332054) (lf 12147990675) (lf 12147990675)) (lf 14027382981) (lf 61030076604459) (lf 9150404799263056248856)) (node (node (lf 10805829787) (lf 9150611997831264501844) (lf 10805829787) (lf 10805829787)) (lf 15101206735) (lf 974903) (lf 112162266906700)) (node (node (lf 2751782949) (lf 96767761891350) (lf 2751782949) (lf 2751782949)) (lf 53332287348821) (lf 3457381) (lf 7896161319033439420456))) (node (node (node (lf 6198790635083801870468) (lf 1008926174841929818) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12752216218) (lf 114361960824912) (lf 12752216218) (lf 12752216218)) (lf 15369789635) (lf 1116978479696379928)) (node (node (lf 954862087250788484) (lf 1080990366486626406) (lf 954862087250788484) (lf 954862087250788484)) (lf 1663051) (lf 1974501) (lf 8855392002071987912728)) (node (node (lf 123705863905425) (lf 9150639020528540401750) (lf 123705863905425) (lf 123705863905425)) (lf 6107619411) (lf 16712122584) (lf 1116992773615976502)) (node (node (lf 92919873962120) (lf 104463940255770) (lf 92919873962120) (lf 92919873962120)) (lf 123709622509721) (lf 3457393) (lf 9150566937645734903848))) (node (node (node (lf 1695889) (lf 954863188640956470) (lf 1695889) (lf 1695889)) (node (lf 13624729795) (lf 8191291228506517274698) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 102266125352984)) (node (node (lf 7896026202252887867526) (lf 9150620988537844842550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 44535388921869) (lf 132507192058031) (lf 8634085116382599184408)) (node (node (lf 99517145063587) (lf 9150639028225121796196) (lf 99517145063587) (lf 99517145063587)) (lf 186922882998340) (lf 3162391) (lf 1117021360918298730)) (node (node (lf 11611234445) (lf 130854635700334) (lf 11611234445) (lf 11611234445)) (lf 1558297154224275530) (lf 3441023) (lf 100067639132214)))) (node (node (node (node (lf 872488965) (lf 116560716202068) (lf 872488965) (lf 872488965)) (node (lf 132503030833297) (lf 8191327237512327004198) (lf 132503030833297) (lf 132503030833297)) (lf 123710025162911) (lf 112161729863756)) (node (node (lf 7674638256168252833928) (lf 1117004869854494796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12027736546106338197510) (lf 62129454243941) (lf 1053941279052611608)) (node (node (lf 120409073901723) (lf 8412679184486756958292) (lf 120409073901723) (lf 120409073901723)) (lf 16040730831) (lf 974931) (lf 100067102130230)) (node (node (lf 100617059377319) (lf 96766150901768) (lf 100617059377319) (lf 100617059377319)) (lf 122609976631495) (lf 3440987) (lf 8043600163634562908200))) (node (node (node (lf 1237127) (lf 1008922876307046484) (lf 1237127) (lf 1237127)) (node (lf 1107989974220062870) (lf 130853695766632) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123709622460577) (lf 981902375571374166)) (node (node (lf 12147990681) (lf 1053962171652587610) (lf 12147990681) (lf 12147990681)) (lf 14027382921) (lf 16040943819) (lf 1116994972370796568)) (node (node (lf 10671579287) (lf 9150666041026793046100) (lf 10671579287) (lf 10671579287)) (lf 16174948557) (lf 16712130775) (lf 123157383184480)) (node (node (lf 7046766631) (lf 87970997403670) (lf 7046766631) (lf 7046766631)) (lf 53332287348761) (lf 3424615) (lf 8634031081983163662376))) (node (node (node (lf 1155085) (lf 1080983768879988826) (lf 1155085) (lf 1155085)) (node (lf 105015844192430) (lf 122058542219358) (lf 105015844192430) (lf 105015844192430)) (lf 15504007331) (lf 837761899868520472)) (node (node (lf 47832447000599) (lf 9150503894947532996662) (lf 47832447000599) (lf 47832447000599)) (lf 120410282221763) (lf 1876141) (lf 8412679151501408124952)) (node (node (lf 1008894837821505680) (lf 8855446081551400173658) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14295916691) (lf 25636552814) (lf 126456320720998)) (node (node (lf 102816082665643) (lf 972868789715271718) (lf 102816082665643) (lf 102816082665643)) (lf 15101272277) (lf 3375481) (lf 8855446054063609479208))) (node (node (node (lf 1433759) (lf 1026920782679015478) (lf 1433759) (lf 1433759)) (node (lf 15235375299) (lf 1071978764487688286) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 981879286968041496)) (node (node (lf 5972893719) (lf 963886880972783700) (lf 5972893719) (lf 5972893719)) (lf 114912724082885) (lf 1080995317913796782) (lf 8855464059666025971736)) (node (node (lf 99517413531813) (lf 9150666053121420951658) (lf 99517413531813) (lf 99517413531813)) (lf 118761551708356) (lf 3211591) (lf 102266125484072)) (node (node (lf 1433647) (lf 999917875270238296) (lf 1433647) (lf 1433647)) (lf 122610245066907) (lf 94568201642008) (lf 117659825176662)))) (node (node (node (node (lf 11074084997) (lf 131953878990960) (lf 11074084997) (lf 11074084997)) (node (lf 1080961229026328720) (lf 104465013997610) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008928926708973726) (lf 117659824873558)) (node (node (lf 1269907) (lf 1035944474608189524) (lf 1269907) (lf 1269907)) (lf 14430036163) (lf 62129454243881) (lf 7822239225953552613400)) (node (node (lf 10805813403) (lf 9150548947436481200212) (lf 10805813403) (lf 10805813403)) (lf 14966972615) (lf 1859795) (lf 117659288174678)) (node (node (lf 127005875298467) (lf 8191327221019652587528) (lf 127005875298467) (lf 127005875298467)) (lf 122609976533143) (lf 3318163) (lf 8855256902879259574312))) (node (node (node (lf 9740061028098951421958) (lf 1080980470345105492) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8120623145) (lf 972886383914582086) (lf 8120623145) (lf 8120623145)) (lf 1013431976446263456) (lf 1026943869403299936)) (node (node (lf 14295670937) (lf 1035951071677956192) (lf 14295670937) (lf 14295670937)) (lf 14564237449) (lf 131407411962059) (lf 8265060162915189489688)) (node (node (lf 14966579351) (lf 9150566962934502342742) (lf 14966579351) (lf 14966579351)) (lf 16175079633) (lf 16577650871) (lf 131953476206704)) (node (node (lf 57727112224777) (lf 891817189890899990) (lf 57727112224777) (lf 57727112224777)) (lf 66526426865689) (lf 3391851) (lf 8265105207707556298792))) (node (node (node (lf 774704907479523460) (lf 1080987067414872160) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 860289795624386718) (lf 7969903274725300846660) (lf 860289795624386718) (lf 860289795624386718)) (lf 1876069) (lf 8043537104443686584344)) (node (node (lf 100615582834835) (lf 8855392018564662329398) (lf 100615582834835) (lf 100615582834835)) (lf 129207314768067) (lf 62129856929895) (lf 9150548914451132366872)) (node (node (lf 11476967587) (lf 9150666044325327929434) (lf 11476967587) (lf 11476967587)) (lf 14698569923) (lf 3482023) (lf 1026938373254447190)) (node (node (lf 129205167055019) (lf 114361021759568) (lf 129205167055019) (lf 129205167055019)) (lf 136903762026649) (lf 3473785) (lf 8855464068462118993960))) (node (node (node (lf 1187857) (lf 1116992775226589238) (lf 1187857) (lf 1187857)) (lf 13758931139) (lf 131407143526567) (lf 1053936881006100504)) (node (node (lf 14563877015) (lf 1117024661466447984) (lf 14563877015) (lf 14563877015)) (lf 14027432077) (lf 1974385) (lf 9150620972045170425880)) (node (node (lf 125906229469349) (lf 104464343171080) (lf 125906229469349) (lf 125906229469349)) (lf 48934106488855) (lf 3244363) (lf 819754099502661672)) (node (node (lf 16040468655) (lf 747687705076613156) (lf 16040468655) (lf 16040468655)) (lf 122060489179290) (lf 981868290710913048) (lf 126455918198886))))))
set_option maxRecDepth 524288 in
private def p21710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ea601d83a2974f121c0d54067840601f2018c03100cd2e960168014974711545d0c53d0a412e7e037806d09f103c609b80a301e1088e2cd85f30b3216f427084b10a2a1552043c08700c50876111806d04392e761f1843a97372e6c5ce8793094a23325cec4a909461e2a5cdc8d50f22129c465425f83fa097a5cccb8f08122e5e2c18b95950e15525c9c3e50aa52e462228462971f0d2c1d78368971b0ebc5c5c40917132c0c5c3c42b170b16942f94b838b0e17ba5c0c5390a99034e1ac83fc819b034c00180cc96ff13842ab4b7d8b2a2b525bdc35315b92de6101825c96ef10441714b7586a60dda044c089068d2dce1bb8b718a3a152a5b7c4610b4e17025b6c08900c52dae08a825096d316142d584610a320d9a5b3c53f07552d9629f823296c7100c2aa4b618b0e0d9a5afc40315ad2d761eb837696b714fc072823296b3061411241dd83ba09425abc04d05992d5629f80e507920e925a9c11507f92d461458376969f101c1f94b4d869a2b2c2cb4b4b88a2113c00a420f86a60fea030c20f00c12d260a6814500f92d1e0bf8224968b0f5c21c4b4383ba0932598c15f03c9282e2ed85c0938327041148a0a96030d1403e4577888e12d21fac34d07e9092e101824b160115a62b48576961f04d40498b0e96570fdc5424a6f87c610fa533c359081e0fea00cc08300322cc2532c45b16550c1e5338307061a2992533ca6f060a299a241c47d090614825a0c1fd043d2cfe13982710a412cf611280ce96770d341f74b39806e04f403e4b3784a2096a552c14115492cd61e2835115b9098e1318294966702740784afb827a00dc57d422d845a1482552c20b15492cc61788058965f082c27d4b11815e05bc00a45eb84ce0ab22f1caa9031d177618982ac8ac704f404e80ea81b3164c1f7402f805e158c06c45d184160972080c08b0202007457745c38b4a10a22dbc0ed0a7e08c220fc0bb083d0a6e185829a807b00ec588402f805e00f2085c05302150a5e0198296852b00cc14a429980660a6206ec03101b90166028805885a70ca4179405580aa0b4a2d6c5dd0b6d163e2ee858e8b4f17742d6456b8bc615aa2d2c5a70b49166e2d3859a8b17169c2c545bd8ba2170a2dcc5d10b7116062e885808b5f17442d745bb8bd616f22d9c5eb0b65167e2cf85ba81b3026c01880d8965b021400d8aee8a9f14dc2a741a38072068a0d5c0390355069e01c81a6834b00e40d241a9807206a2075c03701d503c601b80f081df00dc07740ed806e03b253ec03914f92bee1058afa8adf04c401b80fb0add2cae22c801496530f44593c5370a950ab601d82ac964b04d42124b238842108c590c35908012c7e2048842955b007c5564b1d80220a4258dc01305212c660ae818a962f0a9c1d34b15840a13f2589c2ef12112c4604a831300f92c3e18a807c961b0cfc220456d811a01f210bc2a50649036e2ba857680c3085c03e4027804e0182033c0670ada036a585c7e509ce1fa2584c02500c90ce619c807c84cb0c0c0178264856b0ad4083456b8ad6019a01fc02f007d2c1e014815d03112c16035821a880b0d3c20283f095cb00e4572404f80d601c402745618ac2162a572c1fb15c9179e2f685958bce16522edc5dd0bb516462c885a70be516162f38584960714b42048558960304e412f4aff8416096a2f4c5eb0bd22b5a57ec8590816213257dc31700f92bce19184208bab021457945658baa15922f2c07904bd15a62f2856895f32a1c2d44af782da072a57ac02700c52bce00d805e8af317542bc426584ca0a5a14dc26507020a6a2b8c13304b5013e00e804e8adb15c42ea856c95e304e412d40d982520362577c035009d15d62f2857495c301ac570456f813a03aa2b1c56f0bc6158a576c20704692bae2f685bf8bce16fa574c06b00da097a573c039040e2b960ae81a295c700e4103815d0349173e282855f8abe173a570c06d04b52b7e292855715132a242a44259800e004c0c4425784b201dc12b4add850a0dda2a7c3c70a9d05960b2852095b70f6c2a545618ac2178256cc0e504692b5e292855895ab168c2154ad3848e19ea568c5390aa12b3e5548014959b0edc2154acb8b0e0da2564c52f0ab12b1e1a683688b0f17742c34ac58a6a1532561c5830b2717ac2c94ac18b0616362f5858c88bb003c008845c957f01740a68126957b059c10281e4957714cc1db8ab981ae0e1255bc20103c92ad62f485eb0b912ace0af82509563093c128815f155f080c0f24aad806a02340e4804e92170c6413782e892132424485849709462442485c9130932243a484c90d1216127448445c780d601bc21045738b8e15ca555c07500292aa60b08520954f0c6c1744aa5864601f2551c0a106c52a8629a855084db09ac136852082b70274065415780d201c40ab415582b601ac0aa4a9f87c2154a54ec07702ad2a6e048821e883f02ac0b98014875307fc27d43a3875214741d1441d883e01e420e4a99862a108254bc35b06ba089454ac18702ea0052549c16303c52a462ec85ab8bce16aa547c51d026e04e41194a8d85a20fd2545c32f068201f2544c5d7150f17ac2f44a85814e046a541c51f0a3a1244245820903452a06540892707622512540c3b5077624721abc35506ae005253fc3dd0d3129f60b18201035529ee202834f07dd29e611e82450f3d) (ReplayFast.packedGroup 6 0x446124cbf89322fe265ec19b092132ee12e824c9973162c1b74c3796d230da436c23d10d91e0e1228782996f0d8408c83fc996b32bc39d4cb384fa18b2658c26f06320b8a657c4e7177532b61618021059532ae3c9823910fd32a608d8250994f093409c8250994b09541264ca386ae0ddc1348ca18162005264fc40b07dd327603c825c9937138420589bc9933102449c4c978b82169c5f84785848a1e1264ac005001e033a649c00703190ba600682e89923147c2454c8f86b60052646c0e51829322e46a8c6311893226297855690df229411e886e990f08f44394c85828601f2641c19b091d32060a480ce98ff043409342e980ea0ba263ec2470d2531ee0a58c79848e1a5a63bc1af08f531d62c585b098e714f41184c71893a2fe2637c53b091531b628f851b074131ae271849d15bd21e611e887898d308f443a4c67847a21f2632c4a30a09318e5f688ba97572eac1b44b4d969a2f92630c5bf18bf172c2814c5d8a56138c2aa4c5b84aa08ca62cc5350915315e27084e7119d2f961a68be498ab0d742904367869a0d9c1fa4c53950e2c0a561c8b71182234c1a683bb17ca0d9e56183669287102c4a14c51813a08d23c4c789048a2312627c35d01ce2d9a626ca871591312e122878a9893004400380d08f1f1e3c4694b339666041a623c335188b0f8421c4c43950e18ea620c4e115bd30fe11a825c987b2c0c4574c3b8b7a17c42ab4c39847a21da61bc5d917d5282e5058bf8986b17642a44c33840a144a618c23d0e5530be04f80d0985b08f443d4c2b90fa08f446a46c5876a1b12613c20509f1301611e861c8f1f09143c74b1182fa2c42560c529158125e62958978973314b45cc4bbd862a2ef2544c52915112fb62708bec87db04ac1f64bb9848e30124cfc1fd17710a6e019829a826304ec4cf40fb826203ea5d3c49717212cae1048ba68ba305042e84abd82762caa260c4c115792a4e1008a92983f307c613806298530b94171801304ea2d4c0f34c27800a001c612c1e500f60b8a611c4490969308608a83fe983f01b403781e500260b8a60ec323040a01f260dc115142530661f3855287f30fe42624c17878a0dda5b9c3db16e530561e983a2834f05740d34ae583862b92609c323182305042104baf80520342560c34b15120ec45604b958b0a0da255dc2470d0d2ade13e8bae95130ec41a5838694db14f4225848a94d709440f48ab0873f14fc1cf8234922324cc13e891094d3119c50dcbdf0a09286638d872104fa1c7250ac15f0315284e1a983fc93f7148413689d988ae00524dec525151215520b1c163156d267e18d83f90841024604882218436134c11044f782ba06aa27ac4f500f613da4cec3b3076e0ee4494462f933a18c41da862e933b0eec1d88638931f0d341b3497d8a7e08da4bcc4e308f118ee2718bba8ac315842a446338a3e146c1d34493888a1182247c4930a36123a094c5250aa900c60948030885f10bc1e886330c7603d403880690c6603cc0ac8075006e108c4da463b80e201a431980f302b201d401a8423130518ce308807100e609742178075007200dc1e883e7084627142fd4153818a054a02cc56900b118b61a58366885f10bc193803b006a0b2a23bc07500e200ec01b842308ee1082307c03b006e00d44cf897d06fe2672217c42f0aa511de1ac83a688e703dc4bc442f88ee27ec1ed807100ea0f44211898f075a00ec01c80350c222b142178a1508e6143c0e8862d13b2183a316c0f300e201a40ac447793f601c403a83d108460f6c1d684770c222b14217c62d0c8218cc31d834b085d263e01c8037006a263c07a89bc88ef01d4039803b007211bc27d84731432284c2388a1a88e711dc535847314d911de23a847714ed285601d803914e229a423a8a1493f70f9c4fd45a1972a16824fdc6110bf618041d68ac90b87170c2f94611807200dc29c8234885f10bc3088aba93b300e401a89d9130606e44fd4c0f807200dc11a4c0d807600e45f0c44b092118462c685a08c1f1844309807500e601c401c80370a9a14e4307825d08462f82605c06f00da13f21f6c3ed021530261ad8c0784ee148207dc0fb01d9301612187929807091c35644bf863a12fc13b82e298032d2421e4bff8b7a16625fec03900f92fee35484990d4d2fe6293854897ef0d445fac53f0a41177616485dd05992fce1ed8adc97e3111c2304bef8266019a5f6c40717da146428b84b115d615525f6c40704462f925f5c5250a91008e093802300c52fa629f83a097cf13845b7c44716de12c25f2c40707dd2f8e141828f00292c760018b1c97c310244e24bdf8b4e1732507c04d03a527164e28229141d2d8613d8b6097bb0f842a543cd879a2c9a5edc33508812f66543855697af162c1b34bd5809a041a5e9c53b162d2f462238462979f0b441f74bcd877a2b1a5e5c34b07660da2560cac106d12f2616884b4885b17cc2d2842c87ab0f545934bc7880e0fc25e2c56106d12f0e100816303492f060fd815d038606920b3c1670a412efe290816704a12ef6211806b068d00c604d803093470bb417889a2977714ac2ab4bb981222ede099807c940f00445d183570195265e4cb81b5140d2ed6045801f15dd17a62f485d697670a7c00a4ba9806e2ea25d8c35916a52ebe2238464975b157c2ef4bab8b0e17022f3c5e707e1)) (q (ReplayFast.packedGroup 6 0x22d405b8b470dc2090c3e5443189aa1ae43fc8181099e20d45a380b70d7610c419487a704861af2218c4e1016e19dc1de85070ba610c235dc7cd04861b9a35cc4d50d7221843fd8181106e133c5a380b70d761e943d482430d7d1e961a682d11a02102c59488448d771f5c12186f08d73135435c86bb099e21aa35dc6b917da0b4441846b983021ae43fa8ad5075e2ca43fb46b9816e2d1c35d84cf0d721e9468787b88d731ae4687883e8d73090c35c46bb816e2b541de83af099e1a045f682d116521aea56ac407172a2b5269ac17f08d934ce1ad85209a630c441724a978a762a5c29045ff848e02dc2ff4d2f880e0d341dd8acb0bde2b5a5cac34d172934b655882249a57102462e45d38b4a174a216c115085904a65c0812896f309445bc824e9a530a3c236442d86c22abc00280ce825320143fd8c7109aa133c66a840310021fcc4018329085a04a2682c31b05c5335608a8cd507fd31c669487f8975b34145d68c709a43112c6904d298ff6200426a84cf1006343c3f94d27854e0b2a692c15f1a25348e225846c9a430a9c6374d1f8a7a0a9c2484d1d85e616042c44d19869a0fc2684c0e512f9326e1a68a8c9933112c5d04bc7869a2f1a645c451089e345a3bfc23d048a1dfa61ec4a10ffd2dce18d842294ff00d401b810683030a2c0c048b98d3608ec43f418183020d4c60d811506ee1004681831b078a108a453c4910916066427c418196e60602311c409080e229a0c0cc1709aa031426780b9191608fc60680c3016206043118a7f08da30f445c4a7f88a2113c2258d0915560ab401a8d1c91730ddc23685211562043445c85d914fe31c42548695193214f464d48b98b2a22e424e84a90ffe14f43b98c9b82e23464126816303ca01cc1028c9a9a330974039820b040e326e00a8c638542123a311c0b909aa031426786228303147c0c0846d187b04245584c0d848e1a4211fc23f0d220ee445446239916188c11f87fa8c47326c6318beb0bae2a1c61e8c41100506061a484cf018a02e426a8d1f18c6060411fc3c1076a1a320c0c4d5018a133c1a48d1f18c634642ec80b90a3e14740588beb08da188c5588c0d021a06040768b071932334c254823f10f9347e45a88a9111e23044618d1f05a2102c1114d1f916a223c54688c09a3b01a41a382c6830305c40c083569933091c3294a7f848e29fa311cd1b0c4631c434a48b99162101445c4c6391aa234c45d889705a2318a311c79103021e443118c989a3712a425088ce9917234c45d889705a2322a64dc8b5115223044628c9b118534662ca88010fe62a343fc4d17802a34560888aae9a2707e40f24d1184d20b8a094c4e10251343e1688bec982f0d4460b4d0d88120ed42e181289a1714f40cd844b09193426228844f1941341e1688cfc87bf0f7c2a843c786a20f1c1bb4d0589c612742814d038282093a680c22307dd33fe10484f8993f0d3c64f4cfd89c212c428a855699cb0f9c5504cd596d6135460f45b3888a2e9c2d485af150e16cc2ef8c5d12f20dec6384cc78b1e165a64cc17106ad242e08f811a84eb134c13a4893817231e213ac27510010f6607583aa8677101c64c4275912609d4174c3db0aa509d64498cd504ea0cec21e843907b2134417282e700f601e40098011000e3394064427599aa1344173827704ea0b9418e82e912160b3c45d88c5080e31a44688ba3091621fc29d88b314f6166c2f98ac89977331c1264ca9880e2b22651c53d08ae1482505c40b080e251a342c23d048e1a12174c4d319aa13441738275000e004400982e500f201ec1748893059e133c0f287fd1952328c1d680b9141632ec34ac2470d2932a603c8ca899ef147c28e8cf68f0f09143c34ca5994a027c1284aaf84a22abc1274cfb80f63272672c11f09a607946724cf9809a0b1a67bc19f09292506205894099eb0cfc5a24cf399221cea678c53b0a4133be129824c99db14f44fd4c9189ce30fc5758bba98f732441d04a0b987e126450548939126134c3fa4c69987e2bac6754c4597e22f5e5eb85b098470d345f2c34b127d232663488c49127224c6228cd509a20b941888893119231ec46948c9859e335426984d105ca0b9c03d801303ca09d403c8cbb1191224e66a84d105ce0b944858893000e09a4008831105862b0e1f380ce91931fe461187fe9127335426884cf059e2f944648ac304fa224a5f2ccd509a6134417282e700f601e400981e504ea2f9465dcba3197531ee39e8c7b0879308e273852b184617b42ab433b86220cea347c2470d1d2f961678be4984716542df83f519ba308a670c1d504a12f963fc87fb17ca101c670859b11a217cc675c4e70a561552674c27d16d1339e0cd8c7299cb2cdc1274ce3809a0b2a670cbe5080e166c2f98ad686770cec1724cdd83aa3372652c251194a046a66fc5370a413376084825099b713742894cd983aa15da65cccb90b61335626984d119aa1c5266bc4090aa9335660f8b6a99a714f411a4cd186b22fa265ec53d1979320603b815080bb01746408126999f08141264ccd8432084403e4ccb8a760a9c1d04cc98a7a1532663c163046133161d68aa0980f09d46034c45867e3112661c3b107762502660c23d0fdd30fe22484e70961309626e848a983f309460f8163185204545d8812700f601e41fe824f0a3a03ec61f4c25801e) (q (ReplayFast.packedGroup 6 0x944002820305aa104c0a28c21024e0be45378b3c8a5f14b429788e48d7b14d45ee4121901a1af402e812110791af602e880d0d7a048641a8539069a0fac19a8c471086100c09a8b79084a0424090831b07e20c045b085968d7b134441f88350a46138441985e78816179c2aa81090d79179e296840b069e179c2aa484387c22f6a41acbdd00b9209e037842487cb0f942a5480d80ba203429c8bdc901b209c41a880d157e0d2c4214abf80ba210c3fc80b70cee2ffc2c84835970220d216ac05d022a2abc55f800b00fa0b542088c20906b209c41a4bff8806311a1efc34d069e247a19ec33d065a01f20b3cbff151904a608a83590dca2abc128853f02cd01761ef805d02521ff405b8ad29917330c641c3b5122d0f7e02e83df0252218a61dc53b0a42276622a89d8970f115c0ca84908ddf328c00a442b822a093a02ec05d08561fea2ffc193179910ae215805d016e091c33c442b80ba0f7c21588c48b2314b406b8ac9070b16441c2442b818a10aa02ec6ef0bfe01741e083bb0fea02e43364855848e19b23eac0b90d09017602e86ef080e1a3e5c38ad680bb215402e87d50bfe1bbc1a8853f16e6045405c868e80bb21543ea85ff0ff217cc08a83591762093c55784010836106412980050016004c171805d00f92f3602681ce90ab1bbc2ff87f7076a2e2a372c1150dca2ec23eac6ef0bfe321c08a824f04a22de4681813307fe1f5442946ef87be17fc40246e588362de22ffc0c5085617fc5e646a382de05f400a45ff8ba634bc42a83bb0a4a1bbc3518499094e02dc2e98d2f187608942ff8b1118e2091c3724c718a7a066c22a82a1092130ee123865e8d47174c69780b7047a1a8a60fc23d0f2d2fb608f8ab0979b10ac5c4c0b7048e19ca5bec25d0416081c247442b87be10ac4024ad98a7e2b62215c3df0856218256ac35b08aa33c255bc27d19722ada215cad507be02dc34183bd0ba62164203842b0b4616145e64aeb86b62e8a56ac3df10812b3612386ea9523013416445a184a207542d046ef8dde213a50dcc971729238e2ca83f290bb126425387d290b708641a18512909f15245488bd090930efc1d886d4908f2f142a446a3848e1a8a422c23d04761b4223bcc75156d036606c85a887bf0f7c094885b07be21745948476901f129450d8bd0901714b41a7840b0bce15622f9c00f1a2911de23b83df0ff511de062880b016e11dc1ef884f105217cc41b480b818a134423b83df170234b4084884f106e203c422885f09c232241a6840b0bcd17ce422867907661b9a2d2c23b0d2111de23b8359022a14dc5b94477822a0f7c23b84d104a207542d280b71152230c29684e1177d169608a8ad50f99156e5c38558885b2e54575855a87bf10b41ef85a516521fcc40087f705a22fb453d442d8b4a10b43fc45a587be238c59480b7080e2e242d2867f05a231a4562867c8b4b101c2d28acd1091169620382d118d2169456485f31016332442345f3876e2df453d45a58bda17cc2ca85a514f610ac6628846971302dc3388407104a2b361db8b8891c72ca405b842d11c62b345c0880c959b2b242f988430b4a2b3433b48e388121b4c5c0823b11c52fce0148b18978f145c1f84bab854e320a58fc4a50a0916865d58b9487bf2ca41ef8109085a168405b87f9183e1fda425c53907ce15422d0c3df021213442168b1f0b42212c42b8681080a0edc5be45a1963e168460f884909c2156c2f68595178e0fc4419834917e5307e2028bed8b3617cc58145a1963e19dc4218855076e14b427085a108552a5e203840912790f7e1ef8a97016e04a43fe43df885a0f7c54b4b7189c22e5258fc407163d0f7e1ef80b70c46134440087ef10062b2427086bd8bda16fc6708b9487bf14e41ef86bc8da7101c20486d2952f2dc45588225152d2efe61d8b95888e12ca5b8c42d155e004c007836306e22dc25b9cbbf155d2b56557800515620d841a98b3c885b045421684770a6e2ec41ac8419080230241714477822a04a43e6851d06a60d7c5578251049e11dc002800b02c6080c1f3829110a6340c0c08b7908460c7c11a80fd0589214e08a8c1f07fd1f3608a8b530802340c5b94477822a2ac411287cc885b045421683e7016a214c29b8bb106b211dc20082d7177e345a429c853085a0f9c5b8442d822a174c2168a9797e61f32216c3530859214e08a840116a60b546818422904f04541278b791a0604cc1ff87d585f6049a3e6cc95155d0ce619583388f970fd43d4cbff09611e9e09183008f4b0b4417946ef82d60892373c2d104fa263c1b38589021216f466c82508d7b2abc128800f0d791afe59f82ac8d7b004c1b181668d7709f44c78c7508cd18661d283a7063e10820c0cb6d161e049a094c6190252060235cc06f084504a608a8cd51a0604a45bc46198302174e08a8d2c8a0f0d6c54a4431848e1a020c0c4d5099e141c427850710ba141c0c088370a0e10c4638885f016e0d344148679077e2b2c2e085ef1a0d141e26a84310302141c42a8d2f1079141e2678181086231c428385d309c220d41dd80c1104e18641948c8b175a34344298a971085174e12380b70dcd141e0c084311a5e20fc5f682d1104510c62188507118202dc5a386ef04861f52283c43110aa20045a380b70302141c3db82430d99141e05b8ad5077a19fa218c6b90862) (ReplayFast.packedGroup 6 0x55a1e8c039006e01a408189ac82a705fc3104069806e00e4039864306f218041dc89bb07d200dc01c807100d226b40a9862080e701cc308862b085e100c1e88639175200ec01c838106fa035c6a08a10975334f4114807287a30f445d44073885e100c0398071007600dc6a386010c2235241f38c150c7209741bd89c29a9318440398071007600dc12e89be9a8f184411d862a9a8b14f411b4d438c5614f46074d4187ce180269fc2450472190c69ec6110c5518d61bc862f0c6a0ebc3214a07890e25f2183c403060d03ee04e80fa87cb14e41f240538026281a018c05300612e162148b850ab134ee15383d305951aae12386aa9a7305dc11245e98bd22faa69bc07700f213e2699c0e70c6534b606f823485570aac2768c6e9a2f084427785129a2b07242894085810a018a45cc6851171343629f83a69a0f096c1184d0181ce2d9267ac51b046533560c98168998f12142904cab869a0db264bc10503a132560a0825a941714f424849598056033a49fca0b127e2562642c35b04f1306e29f8d328ca7194c60d4c5f849e04cc5bc4c47831231060ae8ad881a7103c0694c3785a23242098c4210262340a18ac31508451a0605b81588227044c3404bf586b22fd210dc07b043530a60fc81e2826f04dc0764b0580ee2c1210dc06f0435302609b80a301d50c2e1348014860f0c2c1834bed846a08c4564c13d01d9141e5fa891b0a0d1b562ac8ac90da9209e035882697cb146c31980b7074204fc05780ea9773039456c8b651713081c0d24b77841613f2333c0b7045d16de2738666845f16dc117492187be2f944904b67815e2a525afc231167208d2598c235154f02942904997815e00521c6c395071a14824c6c4fd0a2525f610481a4927f102449f491b8a7e3152434cc130842107409f897c8dc3052c21f46d58a5623ba369c6d30dc2102c36a484d8a821482329cbb9048a194a3d0c7a1047208ec33547a18d5e090c3d04845908a238241ec247047a091432a483581d22d9a419c997038206dc4c647f781421482297c5250a5d1dfe037807902b11b6e0a48c848d9b04fc117468186c20ff233fc77f19550bf65f682248303134400583ad00ba0bf40c044318fee16a20c0c00b03021b6c29f8431107a1a041df867f016e2002340c3ad0a9621a2218c00b086220d41df86810d9a200a3fbca8716fd1a0605b86810d9b13842928c65156a2dfa218c1810db6002c36688050a7e10c236dc00b0d9a1b6c3fa83b10fed1fe618f82ca8db7002c0c086cd100a0eb456845338a660ec41df86da8dcf0ee436746cd875a017419a822518522ac233ac6cd07620efc33a46cd90660ee4339453392360ee43664431875a152a17ecb7b05f90f1e29d848c8303002c1d6805d066a060217fc29f0595060602e8441065a0172094cb3104990486420884d07661a0a048c533069e0b4420582ff198e0fba005c121030213441e3812908622e243ea87f90dce02445f585d7150e047c02e86e7028a093c5578253001619dc5af84388123126404847f980ba0d443fc409180ba13441e386e7028a33d419f842506460c7c289807b059602440e3848f0ffd0606094843103022002467c4990946233a17ec285066a2b741aa84410872049455383008253048402e812918122ddc1a882fd0ff314fc3fc8b7285fb10c40908b7716520bf25bbc431100a3024094812100ba13441e386e715a20cb2373c05d087611044068333084904a6218812910090f1e02e8353022a2abc0098b76865b051408f8b7885fb02e445c412998122b4402e84db18120484094832d078e047c17e8440865b017460484db02521b9c08a810d084a0cb4614c11f0881306e5dc869a96ef306c5bb8400981304845c4c3d700b92c06036806b04b904a602e8b791a06051409447f9823e2c323e5c14b08811b9e08f843a8cef0ccc58045d3888e12c2218c0c502410bfe20582fe83031f2c4014121824206044008247016e19fa0c0c43102422e242e981810ff21b9c26887f28ba713442e980b70cee1b9c5ffc2470ce12e26090883597121fd20c0c11509a20604128883516f12f760fe825c978b08f440444318862200c090843117892f6e29e848c978b1f2c40044318242174c218485384fa30da218c43110a52afe351822488632afc05b843096c32f145f54abf816e2afc33bc2470ced2cf61ad8c0904f12afe292834d0946211a429c853016e2ae612386cc90a720fc3e5c4a318810bfe1a78ab8825304a4093420387c62c32094c2ff087904860908203025221a22f9c3cb161904a60908129040617cc02e85a110b21b9c41845f38242080c42045a1881e2ec2094c121040604a216ac5ab18bd04a643484d1108204a440284470be6017430d885910d60d3427085a102120f2c19a87cb059e214c29f8abf0efa089409182d50d452afe2528c4504f61e9a429c109102632242f6859507e2047c201843e85ab09b41804203879a0172090c12105aa2104101885910621b9c4344203822a2ac4128883516f208940c0c05d022a2abc002824f04a2080c0b1801300163254429814b0822060422082e301fe1004421c51d046920d602e8079082630a461042d5953e0172090c12105a920360868d028bcf01341f182cc85ab21a426882d510b221ac270884d0a5a179a16ac5f300ba0454558824f155e)))) (q (q (ReplayFast.packedGroup 6 0x71c0d24a038142323a500c415087e0c4c1d149a1962a2ddc12646ef97461bba0b2c29f0a7e0d4414680ad15b2059400a4989813e046a0dcc36106be2a520dbc3d3162d06d60db81b8835f06e40da81af13110e0e23883829327003c001818a85cf0ca428141bf84ee0b9a0d9c3d3152106c60d98a1d140606c44d041b38366264c0df8a0098b7038462d4d4784fa1182694c44b1a51350e1128b650306039c00a4a3381ca0f3c56c819f044a28cc1ad82a9074d28ce01485fc94571154154848a933b0a9c5f04957829e29ba492c011000e032248ac99d12ae0efc1e089148ddb1bb449249b5838a2ed24abc99d128e26741de891e92ab28ac49dc5011465212649d840912a91b1e54b89568d8b1b1437986d1075e1b7a09dc13b02391b1636288490d8d1b161dd86c4930726d407a89829a8314741194d3f80ee06925efc497088a140c5ef84609a7b00e46304d118a3a2d42681c4a70f7d33de1d88cb2998f0504211490b8996136402e412f825e027c4854cbf8a3608c25dbc20b176d143e0ff850f043d31860ae8ba4988705940d24c41840a123a613c48109121482607c47f198d301667b8ca28adb00d42b64ba584da2e9231bc15d038a069217bc2f70c6d2ffe0e28b18979f01141664bc7844a2f1601480ca9753091c37a4b838d12091c44b4b6d877e0f0449144f787a62f52239c397073a05920d4c4f7035103e607c898101ea26ca07cc0f908e513de27b81d28aeb10342ba4b698a7e0e921a7c34f07dd27fe1908a07090e004c1564991922225b24c5c02d0521261e01580d08bf7253425387c287270e4c5b241bd822e093a0ddc4e90bf506e60dc89ff0382261a0dcc1bb037a26420d9c1b30372262a5b0cb83131d2d561a88cf09637052c1014af986960ec41b44ac387ae2c32560c28b182d1ea62a1865287df0b443d483ee9533131c27e43ed8336074214dc2210a25036e14d80db07d929fe0ec824c8cf319e400a4a2584fa2fc250bc6f306521b0a504ca091149284624c86fc941309f444b49d585460e9a492c92507821b2a376c3bb077e1bb2378c3bb077e1bc24e6c497126526ee4968499126126b6108819703a126ae1df86d692e32dfc57c8bd092d71fdc00a4861846208d409e8b3117ee03b241bcb69186920be0ec8250905b246c00a482b8276340a414c3d705210c261828309144920961a888238a7e03941d343858a5a0e142ac4085869614b45818409075e0e1200dc01b010900960128b6c90130d445aa40d9869a111c13e846105a203623f2c3c30fb700ac1bb4779869e2f3a33cc119049d19ce19186388ce3253437f83b31265190e28e82308c8314ec5c3861f002918fe0cd81ca8c7b101c5438593178e155224fc63d093e1f843f684970fcd18f631e863f0fbe12743ed463f8932128c3f2463d8942129c254896a893f18f44b8849f12d918f624d84a512e918e610584f88c6f0c44688463584522822318c01f031a135c0c4462f827e2a6209bc081003e01b457740a3814604da067c01d019d18ae045815886330c6413782ac8c530274077462781ca041a310c2a51671183e0168b1b031d18063f9860f10621804404854d0aa614dc1d68825153e0f9c1ed88290ce2208c204834b0b21183e5e286018c022e0441846018c1e2d1c41584a3105e18045ff460f8c1e1de230fc45505521242307c4a90c1e20ba30bc34b07622d82309cc411771183e25384cf105518065c088310c2e133c4158499105a14f40cd8c71009a08d40e780df0d4517f605580148b3b147c1fe840104ee3412206c40d0cf20eec3394575908221841de8682881b0f041df8836824319d4090410b881a042c2ba859c8bf7114c24645b3893a16ca2d1c35706ed130e26e8ade8853310c2d443d185be0fea1bec63b15f22e9a17cc3e30dc1080663084b081130be404441a38b4617b421485010aa904960ef81d700b902060e2815d034501d6100807c80e3130c613402f805e17ec01c8037047a08d430e402f805e01c431e800900020f6c56140718c4a01a4204842e805f01d4038842300d20024000837d01a2033c30f84090c1e10bc31a8037139a00e450b80f3006a041c0da8229023e04944ea89ab0102005c017437d8c3e17f41be807500e2108c307842f00d200dc31283b5139a181405c83d08bfb01a403a807108460d4c1fe85fd085e187c31283b50c0a047c4fb45fb8bf614dc21785fd8c2601a22fdc5fb02ae18041d68009000229fc06445fb8c0218942fd806907820ed431780b90bf917ee03486010c4a0f041dd853f047a189c05c85fa8c031804310842f0c49188630086210c4a14dc30f4621881201a2300c60100d2301429f86138812187a300c68f00d10f4607a85f886fb01a420484070c6d054e20485fc80e71024314406980d218e41e8862b0a7e303a034c0690c820f446a14069807234fc3098035039e05ac03480730c86054c31f84450932118c2d485af150e177c56b837d197d054e69f81530c25178628d823487a301cc11e864280d301cc32186010c4226b41e883ad00d201cc3218529007200dc05f863106960da42c585e1047a15243158475046a14f432049ad80e6190c31080bf158218c21e8c0730c860f44300c2470c010f4601b8035020e188405b815680d30de40398643007200dc01a806907a2041c4dd862f0172) (q (ReplayFast.packedGroup 6 0x2c642698137010203540ae81c5013218c46b2801f044e2c640558105006a27c429e84cd053118de47d8af911f10a664ec801505420b0c24583170c71089e0ae81c50c6204dc05b81051ac20c2404c815d038a04dc0808049020a020406a89f1044e281c6ae42278992133c26a82c314da0c5c1a38673173904de00f81c515de023c0828099044e0b0a082c01f038a0574082813715de01b431b853d0102035411986c5163207b42a6829904a22b82362cd5d099e13245cf41a78c6603f660d882c81bb2454362408181ba03f406e81c502ba277404081c7034e2e244be884b020204144dc89b7093e13244ba8547144102060e28101010227c457289ae810302040ae81c50c62037400f803515ce26d46b3408193e6071404c89dd01ba012400f8487041212141618081062e08cc08089f509aa13241a38673087527d6243820916320b0c18b84cd09f127ce08280dc93e314f411949dd838a007c26784d3163126d615085fc8e1314a45d9457b8a4215ce1b0835f002911a623488ed048a1e6a234c23d04721f821bfc3bb0f710c261848239048a1d3a184c709047a1c4a06ec0dd026e007c0e28aef00da18dc0ae8035013a013c57580148533007c0e28aef00da18dc01a8299013e276214cc01f038a2bbc09b806d0c6e14f404789b50132057401a852106ae25ac50182a106be0b0c413843d07d1089e09b801f038a2bbc03686370a7a057424082a112d5037655689b5135d02660e2801f006a11a44da8aad026e2bbc03686370a7a318404c809d135d026623482b3057e04dc00f81c515de01b431b853d08de089c55689b5057a00d463080990fee11fc06e8299061227c214cc305061e28b206ec9dd13c20dfc14c857b0ae603dc06e4469838a04040ae803513e607146b481a710960af44be81c70a26127c5f184691712069403d828b13ea01dc04f891b10960af428982bf13be028453783af144135ae0998b368f7f0ec41dd87be9ad300d400f81c5056635946b3847f0a7a057465c4d678a7a0574536848b031a11546a64d65838a35945738ae513b535960e2810094df29bc20084249ac32a8442581a69abf091432249f584d20a1c26482e2809f03f404e804f01d927ce0e2810113e62b944f149f3857e071408089f9056627cc6af80fd136e0dfc07982bd13ea0c140ae80351ac2358e0e389e29ac3089c237853d053215ec2b980dd01322e926afc1c502022ab44f14d5d8a7a29b42258b3f12d5356e2208135087135661b98aa29aab0cfc1614a81899a1c52373c14f012d0ebe540896912a20ebc49b456987621b9a131c2630ad20062258c40b11510bb617684b08edb09d4107470f8eda1c4c24c870e8edb126c253876c92d700d400e896a804300841484d5390c621ac1be88669aa3116416f84c491b323646a886af07621a826a8c3b3077e239246cc69f11b20ee4470403181ee00c266acb7904ad32e629080a11749116e13e8cb91a8d076e0ed845b19a935260c981ce9773076c22d81688a1314ac203855886bb0ca428440d187a6039431380d1009a003c1ae81b7177133b61a883c90fca255c133837689ef039427b4cd7854e1f92068c627003a034255dcabb111131e60b6817900292bb629f8aed16c931d61a883769777091c34549e5950e2eea4efc9df0a022792629c969077a24da5ffc649048e1d025c2c86d112d2b3e01381f48d33091c34c4a2b98fa23324abc0ad017a0052469c0df19d923060498d52836f14ec0db48b78a5a335a0c0c45f0301002e22f800a90d30d044ab4263860a098a0e3c1fb038d20f629d8a2a904b007c5ff450f812a143a3f2c3c91049187e29d861e81130c440444071863a01c203ac03900e90c6e1a887e482630c6c09846d595ae1b52191c32310d11e8641e87a0915f321c45d48a186a202e41fd811a912700a456740cd819203340158b74910b030c05889d88c5b111424c83b10c5920de13e83bb106d0f5622281b5092e31d46a34385910a1cf41c288c1112622bc1ea8403080e2ec445b4893870a230420483d490f710245c2462d9a9218b202dc04900b6025a34bc2cd0bd60b2a1eac3d510f608f411d88d318321a5a1eac38507aa230439e8b8d11422e0444988d297ab314c2eb43d597aa1a5c45783d511a631e41c288c1077635644504c79870a1a3c4604bd5848e354446943e188962f84245820918f50e161c28a9f11a50e1663c83e30a860e14457878f047a21ec072804d1aaa041a1c2cd551ab222841d8834b0a861e3c1c280d517a90e161f084030709356605c873c9aaf0a041bb4c7b864613e22a5c53b054e31ea1f0c3e111a6355c63c43e187c2152a1d0c2a70a760d441d0454b9aae1a5c12388d30476152c29c887a85ef2dd417b820e9aaf0f8c21d8d5582961cf26a9c317176d35465c0823b10f532ce13e8cb31a9331d42304a7d9a9229f412649759aa225d427389769aa3138427189729a9f14ec1d34137838a04da6a6c0bb0bf90b5627082d517e1352e08a8aae988708cc11a82071885352610381aa991f04e412e416785a2059c2584c478052311a640c40318b92fa611280bb16312ece1da884e96d332fc24641b5875e32ca0d7c1b5035d2c560cf823484cb0d04220405996d22fa40738bb2802f020c00b805904c90016002800f01952a460368c80943b030405789d8838f) (ReplayFast.packedGroup 6 0x3540424389871202641d784a3048e19321d7c0090132128c34c438998e2066c29e80990946013469681cf0c4a1cfc29e819b1a5a31c402681cf0c4a026425180b91146066c02683ed150614f46968c71039e267c10f806f00d6108c2a1852501720ebc1c4805d19a6114c21780d51416123414984dd0aae17b42f785850b1e2b1c544893c871301340cd81cf0a7a34b46388625110d02662a1809907122a2c3ef849f153a2dee1e5804d0c4e053c0a38b6f032e2b625b7c3cb0c0a01f45b5c2a319c52d9e1e5804d0296189a3efca8b071202641e589fb0dee2d4c3ef4a8b893a2a2c5d483890132150c54583cb093e127429f80e5009a231c05d876714062cfc0d34a8b81320e244fd84a907962a2c5a9c2a70a7e066c6388a1d17562e1c2298d3318da005463d804503fe0b2401681cc96a3103c66849fb81ca06dc153851f191a282c20b8415034201f430280491a751d9e0268a03132d0e261c489fb0ecd2d2e059801493f712744fd83890ec92d26123864a9623012c1f64b0f888210ec2098604957f0ee41d886c8955b091c36b4a3394662afa4fdc389155a27ea573c28112ad2ab604c8aad157e2a9a570c29301aa0e1a565c231154b2a9411a4abf98e2066c29e804d1a5a0fb40e7899f1506087c434c82710d12a0e29e8a82955b0e2455640cd87ae2dec066809f0fee114c2ce4aad94662a9e0cd853d046a339c552c13d006928ce638819b0a7a01340e78a331a5a18945d74a8383fa07fc5b44a3386a602b44494389871228cc54e80b7119528ce24e8ba9093a02dc463438995060e245194a8389520e245458a238a8602dc5cd4389801231f404c803d8296066c29e8c7107c6013408383ed039e02d405480e110a600541188a0b091a057c1058389054a00f459b807d087e0454413409981322a0c51180b7153b091c37b47df84921f7a54ac19f1415002629e80b7001208940cd860b046208d430f8ac89507232c04cca2301322a0c54a41a388122f2c2c281a2952b12a405b8a8b848e198a541ca23013202dc24e82250c1631c45d44a6f8336187c29e8a1d054e2eac2298457197e19cc31c8317189e2aac02281cf104a0b1a2f1c0290bc50e260cd8c71009a0fb41c481ce81330264440438995c207f410f80a9133d02662a18b9b093a288c2a38545118e31f429e819b19ce31c40268c5b15b208d412983ed039e035406f899f043e017403784530846282c246842f0526137404c85570bde163c1c488aa94cb08940be853d033608d404e807310a62cfc5054a2393f629940cd853d18e2091c39c8a230c9528b629e848d145a282a532c767093a1d92519c2450fbd28b615284f89447013405d82351406037c00a4a1f96622fb250ec19b1a3d281e1128d3d058d280e0c9816f039d107e20f822493f71d9c254870c93eb23e467849f38c4a27c61ad883693bb027c06542e789c20b9a01dc115085600ec0a08b7887870f0c63a45cf89c2173a4ecc4f109e601f2492c9251a0926fe2d485bb1729084e106821300f926e60368a9c82a301bc03c81508003000460e41a78002069a2bdc0010af515ce000857281fb000407e49b5800233b2449c001112526be0008cb8933f000463c49578002255a469c00111a522160008884918300044604997800235324c2c001199905960008164922b000451941b9800206e247dc0011a8523e60008a02916b000460048538002276241bc001187520b60008a1c80b3000402c46ef80021bba412c00117491b6e0008bb68cf3000433c46c580022d2a2d1c0010b45190600086408bfb00042fe46a380021b6a185c001061519de0008b668a0f000428346318002328219ec001067918b600086768673000419c462580021a8a311c00113f518760008be28c3700045f740538002014a033c00100cd1856000899e80c30004030461180022d22306c001161d182e0008b108c130004552441f8002107a303c001152901f6000807c8c0b00045454015800200521abc00106ad180e0008a828bf3134c263800a8bef0d2c1d88aca8beb09f431645158946214a281c27d106e145428b8bd708c112f66748c3489630b445b744af869631120f0c001022a2d4c06081e087a300042b983d1002910be61084bd16d50bb62908157800229920a9c0ab00e500ee060803a80e7000455f4069800205bc35184590af500ee0008b6b16a607642b94039800203044cb4037833e2f6a01ac09d01d900be55380ec801b03d44c24001801a01cc11e80010c3a02dc3034001801a00e401b8843007600041ee83e300d200bc05b860b171a1822000c00d006a00dc0838153016e02fc112800102ad054e01a800d006e041c01c8843007600bc0a5860480e701cc0a98624807700ec01b83d31a19054e039800d016e1832006c073001a091c12186150c4a34e430d400d80e6180c12285f50bf234e42fb4001807600d4006800105960b2419a846b052101ce3088a9f165201a42178073183208ec0a942998c6a26fa113c445092e11820f0c57303c209420e3c2ed0a05071628e83db16a104de52d8a49095e287a004c01100122c4411241058a0228c204cc623096222d2040c9dd02ba07140408b89020204dc31881c712fa04146b08099104a13241138a2312ea151c4f04227838a0404040815d1ac502660c2849f13c502060e2801f044e))) (q (ReplayFast.packedGroup 6 0x20d449184dd0aae17b4385887b0b0a18da385c2450e15281e29e8233046203840d0855a92d7020416349398a7a28cc2464923833e14f4511848a916b14f411a8d2d15f6123405d8852906b067c15089968c6703fc165455b86620d0c03e43f7807a00240108041055614942a18787037a1e241d7c4090ab5085e6078512837f13b41528217037e122a1d5c3ab1271016e02d805c842f13b410b405b8d4601f4030805a8757129c3de436385420d8c61342ab837a0aaa1c8c009004201042a187890f0a0ebc3c342ab85560e2c2538c8312450e2e3d783b50f610ad615b82b48557330c1d883bb1a0506f619f809987c610e2020c53d054e03944fd86328043002429e803d0a860fdc010804100f60cc427682a50432131c289848b0a3e11540de83e907221ea45b28c95044a29ac04f889280830fdc2a1804107d202640cf8021001214f401e838b037a0aac4ff841d195a15ea1c5c3f7008202640d080210a7a00f41a18cc700fa029609f82328083026401080a500820a9c29e848b033e303c07e838b1959010605280990042002429e803d0a3e115423f8513083601040a0822500c2264c4494041814a00840208b64814b02640d080210a7a00f41a1807d01d20504119409980420fdc04c8cc70d9a108a04cc03d0a7a0a9c2478a0b09de026403e8343046a010615380e7072232b4429402187ee002429e803d0a8601041f48021066213b41528219037a122a010c3f70a8601041f4803d001214f40528021033e06f415589ff058632b42bd8c0f04da2a8a155c53d09160a843fb896b0556005213ac7f70029008601e83f70a86010413a83e9014a008429e8a1e855700ac166402188aa11f416582c309a2008213ac03d0a7a02940048041154d06f6240847f059632b4289808d15dd029601e84c7083600f41a1833707ee150c02083e9001214f41d588350342067c03e81bd014a27fc155852115e6001c13a40a58342010429e848b0a420a8465880a515e20ffc55140a58a7a122c65882a10a4201045478233014a0ffc1b141bd8a7a086c290824f037a029c1b18007054209d61358274906b0eac01e83430a7a12342778b5e8757106c01e8343066e0fdc2a1804107d2002429e845708aa0eac24082ab15e50eae5528cbe8557000c58e827595de0b2210dc25304aa01f2020c03d0012010403d806f066213b414d4041843600f4153841b008211fc0cf80fd189e2a2a020c53d054e067c0d08c4f107a31bc00a851f106a01f41a18041140d086e01e800904360a9c29e848f141613bc28f88351a0d086e153853d116a0cc415584ed0432131c192851308ae11541d58275043608ac47d48b5854e313c3d48aeb116a067c579c015151703045e348b5854e313c2478a0b09de147c429883500fa0d0c020802b058d0fde29e803d15162bcc27788b5168a067c23f83f7192a2c342098b04961b00f429e800915162bcc45a8b45033e11fc27789ff07ee3254607833f16190fde27484ed1056134c1fb8c0e968b22d401e8af309de14f45a28c95046122d601e8af3083622d45ca4b0d961a08ca45ac47f09da13bc19f88b50a7a2e763fb8bc680a7001c0294b95807a2bcc20d84ed09de0cfc45a8b4b8a7a31445e34b45807a2a2c29e8a9d968a095454e4b45846e028c1274b1193fe3512586c02f014a01ac1b1800704d62bbc1634af3807a0024269841b15e62fcc1124b05805e08ca579c03d067e14f40048a8b154f144c2698b05153b00d411a43f7884a0fdc5574a8b867e0a9c1e582cb058632b42688021163a27c2544c455140529be5058a3388ae288e22a89969407031c5a548cf86aa255a442c45708aa255a243c06f06660a6a20dc0090f510eae28f848107550e7e0a3810686470d44191848708fe353c0748bf515e50c8e1a88cd317ee1f6c44280e7019103360cf883d06a2039c3ed8014805b0e7c2474009807a00240cd8bab043213bc016809900fa26145884099882e106c191402d975613bc50e851f033608641538c4f106a190403e8985008a0d0c0e6802d058d002601e80090a7a066c19f8a651a2e026410c88cf075a1934066893d927a1a2c1dc8898927b0ec41df868c919f00f42698a650e2a00f4532800909a6066c04c853d0376091c349800b0d0d19363088b0c819b0cfc5a28ac3019a2c9210cc4ed054a123a04cc33f1a2e0f8c673804d19c60fb415282190c2a2ce4083400981321934123800914ca1922004c19b00121a2c29e888510c11d9e167820e8bc70d4c2f1464d94ca193204cc0990079193601e80990336091c34683af0d210266638819b0a7a013469689ad07da073c10a862519ce026410a8714813314f404c84c700b9026612d80e1046900f62a1864d093e00f404c84a30932233c49e80e507a6013405d876714060a7c0d3464d807a026451189fb094e128c326842e9447026425384a30c9a10bc01e87df854e14fc072863387a606dc646863306b2122c6098b5a8c9b29bc01ec0990932128c01e893d007a026425184990c9900f601e809909461f7c253842e8fbf150c01e80990946129c5cd80b70e2100f601e8aa6871314f4565403d871200f451983898132126425183890fbe24f612386fc8fbf026424c84a3071219363b580b7119d0e2604c84a709460e243888099094e128c511842f848e19a21d7c53d046a) (q (ReplayFast.packedGroup 6 0xa3214dc29b12320ee436542ab89a200f2010cb1b067e0f2c21c8d5b082a19344c284c7032e144c11b8b770cce008214dc3bf07621b62149c33f07c6338c5ab85eb063e10e2146c4990d290a1604082c8846f117448d421984da2cfc16340df87ba2b9c5ba40a58432029406f8b49045b031463e4219814a02e405280df017e1ce2052c0df014a2b3406f80a50432037c0528760843302dc45e40a5845a037c14280df04320294645822d046e2ab2116c0df014a322c11682190a4e037c14680b7075e22aa146c219046e037c3af42378696102429385f7171e17bc2c188b70b1a0e0a116c89d016e1d7209fcd390e31029606f805b001200f4052822d027e2b32116c22d014a037c02d823718fa089469c817d02de182c02e845901f908de11b8285848e1b2211bc24700b6002401e8693044a34e4697817d02de2f1c37180fd0a7e004408c80e70cf22bb4128823504aa156c2608bc10a2508b6052805b001204fc01e42218dd60eec36440a581be029412386b4814b016c01e804d135a029210cc0df0012231c5d480b70ec907f6140863081bf037c24c805b00121a5469c82470cf906fe12386ca81bf151c004849901be1d8c05b88be81bf037c01e800900b604fc0de80b70932002445684090d1d06f624c805b00121cec69c8722827f01344d6853f07a62d6c62d855b19c60a8c10d885b098e302a06fc4990012037c05b888281bf12640048756814b01341e986270ae22d6a02dc00900b60294122813f00b7002406f8009007a016c2a18b1b0e1d016e004805b014a002406f805b848a016c09fc009027e02dc386405b8012217424c8009094e04fc11280bf0c261ed45c6805a827f04fc46384a10f1504fe24c84a70f19037e24c84a7019f091c33240a5848e0292066c3bb0f69032600980070315029633184a10de9022e4a0895280b7150c24c85fa80871f6c064402192b2033c166401d80d61ae2004c021003a02fc00e8021001200f402180c70166214c29e808b16aa10745618b2500f613b42434043803a0084004853d007a010c0528343018e02cc577885301be03341d082c900b627fc57d823481bf031c059885305020abc54a8a02814b0024010801d014a14f406380b310a6037c29e8021003a031c059885300d62fdc020802f1629037e57780cd0599029629e80c70166214c1b985208087008429e8043014a03361b885208087010c01083a1014a0074004853d018e14841b98357059a067c0278236814b00740168020808700f4285804281170d4c29040438a7a008400e8043033e016c544848a80b714f4021819f0542280a021c48d005b115c544401d804200f4016841b011600740a08219019a04fa00ec08b0042106c1ee803d001200b400e804300b6067c4ff8ae70585016e010841b014a00f4010841b0116007423e805b01c2334a02dc043007a106c010808b003a13b40de84e909de0f7429e807d04b6012402d876d059a1484542828d06ae09440ec8714808700f40048021005a106c045801d09d213bc27683dd066e0d0c46082f705ca2ce4021819f08fe27fc06f810706ae0af413c89568087008420d8043014b037c50580ad10a5010e01e80210836022c00e84ed068613bc59c83dd11820adc083401d87ba029407081330086221400e80370081010e1ee853d020e0adc02180ad10a6122a052c3dd03fa14f412d855b0a2604fc052848b05860b2c22982850ada1db40df413f8a7a04fa0fec53d034204fe442848c8117008420d83dd007a0024016808b0a1604fc0708b11195a35140cf847f008104fe01e8009004200b420d808b0a1613b427783dd00fa012416582cd13fe2c44146864311a5037e1ee8043051a0b22045c41b0042022c066c53d014a221424540a5833e0a844ab408b8a7a123411b80bd01be214a020c35717410076146801d059900b61538cd706a20f146a78ccb01d200b427684ef00fa156c693808b15860c8a016c351078a332c1538d4f019a00b2010c03d0042010411680a5027e05040fe821989da0a4a0fec13f028207f41528923043107f61b581a1127104fe29e8233046204fc0d0883506d613b449140a5845a00f4010804103fa06840528141044213b41b54221807a07f40d0822d014a008400481410ab6144c020836b00de0882052c1fd034208b401e8021008214f414d84ed014a0daa14dc009007a07f40d082ab00de0cc414d42ab801200f4010804103fa0684116836b00d60a6c1168021008207f40d0836b026a04fc29e8cf5056a122a0fec22d007a00840208219055605040fe829389de0daa0fec22d05560504149803d04320084020851303fa0daa155c03d043208b40108041055613bc366836b8846109403e83e3029e2c3a155c53d16d10a4e01e833f072108b6010853d07ee18dc116819f106a248c23f8293009208944d782c6852714f401083f70c6e08b40d0803d0012010441a892309da0a4c29284dd0aae17b42c2847f033e02dc155821b017615ec1b58af90ea50dae1d58245158e1eba149c23301c201f40248632845b00f4010863707ee002402082ab0a4a14f410c8231046a24e406a84dd09de29bc59c829308fa012411680ff06920b3413d850d1066155c2f685ef0b0a163c1b583870f5d18de01083f7016e00f4004804105561494193833f06620d0c50388b50436) (ReplayFast.packedGroup 6 0x144a189c53b13390ad60048811094e1dd2158c23d0f39096620187668087096402142ad89da144a155c23d1805096608c825884eb0024342425986a6284c4928400849300ac0654139849a2ac409c8b7c845b091c35341b9844a05bc0be80ab035f214c4fa41a590a612320d1c15d03490626037821e830b07fc0e841518fee032a04cc3ad059100f63bb84a9103d007e02281ce801300242648009003e02640a8849d168e00f20a8c0090646007c5a384d71005026600f8323001214f40cd8d0b17c20c8431c8ce7003d01065338cb116a100f626b87fe805f1bc449383c10d9d007e004801f01320544017828b07ae2d740d18d1106aa1774040804f046900be00484c900120c8c00f809902a200f4225802f018e08b4020402f80120c8c04c801f02a200f426b828b1a462c1c017403d8992112c1458b5d017a00f41ab41519582002204cc185064602640a88323013206bc0c2c3230132062400f8009044a0f8c0c286130992087412284f50492096451840998312007c19180090a7a02642648c9904ea00bc0cf82ab08d606e415682a115450ab60d0844b14da0d0c19784f88557112c6918d2904da15ec5514099801214f40c4801f064608940ba8187099232642fe827114da2f841f0820909f20ccc04c42758a7a0a9c15a8a6d17c20cbc67f4189848a062212cc2ab09c22c2a0c4c32303120ab2124c249093a1ed41d887c284931ee41d887c6845b067c017c44b0a7a2f8424682a5005d0626124800909ae13242258323045a00f40c4422d80520922115cd2304560aec11642498012348c22584d709920c8c5d0803d0c3a029c5578780845b348c2648441056210f2115cd230992110421d82af07c100f629e819f006e28b41058230803f0c8c00f803d045609d20a8c4a9094208b201ec345001209d40c2801f0646054401e422d84921bf201ec0090646007c13a8345007a02041c5836b093a1f4c3da8b8d0f85054625480cd8942219201ec323003e00240a883ad019a0a2c68882cd05920c4c0d1822d007a1afa116c28b03462b041c185dc834711b428f8376819b068c116849d019a1f4a116c37f0fad068e25484a112c60eec498415183460544191801f045702fc062822b095212843b5422b8646007c0d7c24706e500f6059803c8347068c004801f02a21ea414583dd09ae311c12c85dc8347002400f8151051611b428f837715820f7428d851f188602740768077027a08b20a8c323045606bc0a881a30012061410e883286e7199424e86688347002426483730646007c0d7800902a208ac1c5852506d6127433287d30f6a068c3e1436b86d61ee21c5c53f046a039c01e43738646007c15581af001205440c28613016e1c9c24e84e10fa61ed45cc87c286d71f5c5c687c682a305443d442ad8f1a12743c842ab85561fa20a8c22b0a8a2b640a841af844a06ba155c49d0fc506be11581af0012135c26482ab0f0108ae00f834502ba2e2411580090a860ab41b9861d0156007c1a2815d1712150c004822b055a0dcc30e8bc3049a02a439642ad803e2f0c1a2815d034a01ec5c4822b0a860b3416382ad049a0e2c1c9836a871700240c28387816e1c62156c01f0a8600241c182ad07a6194a1c1c4d704b10dce0d2861d00f634041b5c3e90d2d0d16112827580120c8c00f84c909ae09d4155c05d0e2909d668d878084570c8c00f800904ea0a1c05281a502ba09d415d822b044a1ea2115c01f044a08ac00484d7055508ae5e18b890456081c0078107130e047c6b542ab803e2f0c12682aa84eb007c191800904ea05740d2806d00f613541a3427589aa11b422881a5014b01b403d8346803f0c8c004853d0896029413a828b099211b41a2801f00120c8c0528275068a112c14584c9056a14f416382a506d600bc246436b84ea0024145844b08da02940cf8041030e0c8c3d4834585160dac1ee82cc805f14f469b8639005e3512147c7bf071509d6004832304ea14f45f0844b091a0a94264863918e509d60048345051e0a0c225853d033e09d21a2c0090646029415a844b0a7a150c264846d068a0fa4166801f803e2bbc0408b9f09190d161918009068a0dae225846d099214f40408be1091a0a941b543458012112c2648323014a14f416382a5068a12341b5c63904610d1605282c70012112c26b846d0542067c4cb8189016a1c5215ac44b0a7a0a9c5f0819f0686187415a83e1189d0d0e4b5846c85630ac41f040a58012135c004833308960c8c26a84c9068e01b45cf8a2d14da00dc15082af08da0d0c3d480a50c0d0d0e4cb8b0686670c4c18b8a6c8647133c00442f7868a0ccc59c42b5889a246a0fcc1e503f230ca155cc3d0f010a360738c42845b11440d28cbe837b0f4c4ea41518a861e241d78786814b112c29e87f680b714f427781a1091900f6303844f0a0d008622e87f68013008400481bd045a00f2004c0210012126401e80c501721a5201ec021014a016c004803d037a0cfc56183d71ab605444c2833f1586144c5488a98837b00f4004805b014a2dec1494021804206f401e80a51636134c56941bd804200f4052805b001206f41498b48837f2afc4d58916837b091c052805b00422dec3254021807a029402d8009093206f458d802105560a3411284c702d60a6c0df82470d822adc37d428d801200f405281bd1636))))) (q (q (q (ReplayFast.packedGroup 6 0x894014815a8903120411a445b892e111422d40418796010223cc44909ce33ac1bd84788b1f039429f8ad904a2064c03a88f903790806100823d0e9612c62c780b7185a080611e8643096219ec10046438b1e02dc258c23d0fde135c100c23d040212c42c745eb867e2d5a258c0b70cf21c5a100c6770a8621bc2f5823d0b1e00f4100886d047a1cac26c8642840330e42a1827d144a16c4395858b19ee21c458d8201185612c46434671866a179a2f5c23d0bd619c42c786798a8602dc69c83088bd717ac38b46718ce2136428b46718ce208f42c78679016e19ee5ac87168cf319c426b85168cef08f42c780b9017e1caa338c23d0b1e00f43388677017e1d1c3a1874906d61d1233bc58f016e19c611e872b007a1f542a188c910da30e41b5886e8ccf16ac2c284610a320db22cec1150b39192e1d884bc8c871fc40c087fc8b430c9c17c44b189c212c2100cb1b0b42299c2078881110e0b3c17c844709c20c9c10046378e3a0ec438f4487890e22641da889a8c6702e44ab81d90c17094465389888c070ec41a5c34b108d163e2c7823d048e182c30186a68c17091c11e8543007a1a143d081190d52139c112816b17a2181e4f285a88c07150c3428b470f4117f613e84b08163030c05886c48bd70174403410b958e042a010c0210195177616081a88b1f08f4355456d83f606aa28bc58f0e29140e0fd8a8286d70eec281403788ae00da1aac26b1ab1063629d8914825717f40c6410b8256042a158c51f17c9005e177801685370a6c338421190f2234208cc2111a720e1c1088d3902a631c408c42118a86084469c82b106d60d5438c80c50ae90d561d685dd0a2e150c1aa45178bba14ec1a88b7318122c5a1b5c2b11a7200f41b5805d0a2d0dae69c82110bba15b2158cd3904220dac15880c50bd617de40b83bf0cdd0ac669c82110e321774158436b9a7200f41b587190a2f20740628817044a05ac0bf881917a2213c2d885170b160da21b5cd39042217741b585eb844a05f4558811113e517761a1822486d734e415882119a72084438c836b0a7a066c1188235015e2b22108cd39042219d41d6822502de05f4257c3570773355c50142498c8e0ee438f42118bd634e410884d5095e060412444af9a7217ac32382410e2d084669c85eb0bba08445a3800b049319ec1208810842300f439284af0e42112c0028d3504220922257c45f0e3e2864257871c8bd714f40cd8a9c8bbb031469c856d847a1c5a254c4a907620efc35944a98d620ee447b41b384fe06ca253c2790a3a1242235c26d071700ac1484383819a2d7218dc351063602cc41b435580ba0eb41c180dc868714f40cd823501ce2bac3124313875a110406e411982a6046411242b187960e0a141c23d11b109d611e838a82330a841b9813903323102066c2811405029e1aa8a02807b09d42b680090a8611ac13a8119007a200c2548772807b046413a8313001215b401e881f044a2ac40608677015e045436280cd09aa0a0c053403d8012046413a83130ada1274254803d044a2ac40608677015e0454362828309aa0ac4053c0a705420d0c13c446b96b219fa189c72709521c12082c105145109d608c8009094e319c253846b0ada0464004849d04ea21e426a84d70fe2163c1f1814b06261f2c21d8341065e20340118115084909d625382748b1f01743f844a7968e15b20cac195094d15b608c8009047a15b443e823d001204642b6858f016e300a2c7c11900121d322b6c23d0012128c43b8009094608f4254879b045a02dc2518d390e410f660cc8d3718f60f622b4c05d10310d0e2258d3105ca0d0c18e848e86b30f2c1ac4547809a0bfc1f0c5fd001e01ca195c3d306562daa189c3130a760a9c1f082f88a8b01345ab82ff05210a1e1f18335050d07c613f8332810f07c404340a7814e181c00982710c050336066877a8a17284437b43a1878a0e82276cb33098304f40834187830e34a2235c46b09ae1c52253c1d902d10d661ac840f19950f062b4891d077e1b72143c28716ad0e2e1c583bb07821a7a250c89f076222b224cc46d089e1772189cd210626082423e448787760ec4454447f8012237c25188dc88d70464235447d862e13e2235c0090a8630ac2518c3888bb0f746ab895688a308940b98038889b0a9c32043918676022a092c24f049a0434092807c81b7026c06d411989a60462166c2cb059a0a841484117822e1002071c0e3105630520d4c1a903a10466267811887171a941df88da856b212420389428233046415a841a85ff0f4c17f411982322c6c1c54119899e0ad408c8391017e106e004823d048e2fea1fbcc0b10b50e4600483f682330e4438c8009056a046438a4211813e2aba08cc373044a00a403b821102de2ac453e89890232074402680ca87ef30e424c887887230ad4004854307221264267846887230914158422196da08821bfc4ed0c210cce3058224856b002419982b506fe0daa199c33307222c6c13a42b5899e0ad21d5c141027a0e8a1c9c51315ca123a1c8c33307170174004836b847a201a15ac23d05690cce1b5833300120dfc38c43838a760a9c5c38aaf1812353c55e83a286ff08941b98ab1013e13bc0cc8c630c490dce1128129191e2ac2094c12904490dae004854306110d16112899317890cce0048c30831f00a40c743238ab6) (ReplayFast.packedGroup 6 0xbe00e813f005a054c0088d3901760f8416b837300ee046a00ec02d02a6007454f8079005a00745a380bf1a7202ec04a82e109b600b405d813f044a007454f802f012a15041f1804d02a6004403480f10235025601680bb027e089400e802f07c601340a98d3908aa0a1416482cb04d20d04197807f033212143788373022e03c203fc48f0a1e0742017c3e3009a054c0088013005e046c533830b059100760168c19005a054c00e8079853e09c4366401d803a00b4026813f02a6004c69c807f05960b24198826d00f229f42a081d1005e261203cc22500f2131c2478163027101fe00e802d009a04fc0a9801307a601fc53e854103a209b428882c680ff00b409f83ad003a2d1c05f822502a634e422a80790726122c19382bb0a3a09e4167871d0e421c6c13e8d1d06dd01e627484ef06e500760168c19003900fe29b8b3c803b04fc01681530026007453e8d39007e029402681d100cb025410f403f805a054c00e804d05fe150410c402f853e038a00ec02d183204fc0168153037200440098d39017600bc00e80a5177a0f441b9401d827e00b40a9801301761154017857b07d60a840268b47017e06e469c8065044a098407982cd058e0eb408180ff04f609a438b801d192e025c0cc848506e6045c19284030e3a0dbc6268582803b11bc0d6870b03862df4247824d040a344c10f84ad00fe007401f405588fe238201fc9c513820c1c02a857f0af2159414b803f0c6900be09f802d02a60a840268b47017e06e469c822502d6004408d806b00f21c2c0788347192e0eb4163827b04d609b4607852309da1c741b78583150e00bc37b8ad689db107437e893f14ee29c449d886a822f0d7c6a881df022e01f2078c0f1026613b22a2c4e1126d0dd65ec858285c30f8c19f854505250ade10088fc81b726ec49b40cb83a615b40e7402f927e1562016c02d005e04fc11285631a7205f44ee87451562093c41583750c8e34e4112817d019632dc099807902fe277433e824709962a7c0b58b1d05c21d1c07c843f056e0e8c3b883b90e421c6c38e837d04fa298452e89cb13a6036c52f4747953e0eb41e5852f0e42216438d871d04fa263c2c18a8715fa15621bacd39044a05f44ee83748e871c9c390871b0a2a1c72387c3110e1d17562ea86b18e061bfc1be86f88bab08f43a143b9847623621c1c20109ea25d452a80f7139100be112817d02ee00b41c1802f044a05fc0bb816b098e0ee2257c9f9011627da1dcc7210e4e0df4391402f958a00ba1c1c9dd15621d1a017c13f005a08940be89dd005e05dc1bac4c71561088620d8ade805f08940be817f02ee00b409f87450ac601dc03c882b0e1617541c184fb0c8e05ac0aa84af06ea0e8c15b83b9005e1b3c19d84e313be27f2017c6ed04420df401743b9820a091c1dc437582aa0eb416083750836277c1dc43759aa62fac2ec85ab06ea1c822eac13f044a05f4016874502ee01dc1b9870b02de055435c83e901ba2782257c0dd07d2055407c8081048e08a64eb89b30452035c4748b8d11c90f6e49b8969171a25421dcc23b11e50e0e03b870b03510dd65c8872286e3091c6a9431189460aaa0fcc0dd13d500b6112816f02fa00b4098c357070500b6112817d02de12bc188822502fa05dc0b783db078a04fc1ab80b3005a0b040e4851302620dcc0fc820b049904c60ab84e9109900b609f8375044a05f40b783571406158c1ed83c5062205dc36682c70a22074453e802d033209e41b982df0262191c0aa8983048e24fa188c22502fa05bc1ab8225062205bc1dc4311844a05f40bf817702de0f6c1e280b306e20dd418885d505820ae4040871914061ac426d8373060201dc16b811a8d63055c29086b10a810c461ba837101660f6c1e2822502fe05dc0b7813f14060c44265837300ee01ec211811b05ae083a188c4db0d9a1164163827906220b7c1a3806b02351d1e0bb87188dbf1c0c37986df142e14bc43d474593ba2de23a1c6ad0d520df4353472b8a2a1d4238fc9b101ea25fa387c6f9047a1a9a386c535083a260c045800c8e1701dc035821e8237046c5bc45639812158c12746bb8dd21b4437c86bb0d8504be689816303a103c612780f1025e041a37ec5490bb216ac2c2846706de20e2045c08b0c851bee4ec848e8def190c25183908deb18bc16246ab8d5e1aac4e246f180fa181415282ca8dc71b8c4b444c588b21312375c905169a2402371c929120e258422d89648dbb23844738b4d11d11b2e02581d08c831474150848904f20b0c02586ca850b0a84136828509210f6647c86410a761ae41ec883c8913074424482c88d9f1bfc49983bd12c90cee6298702867309fc19c82c68117022c15a84970675022e15a849701151b36150827310991b2e16c834686330c6413482dd068e0b0a24ec49d09461bd412088ea8d8f217c41f8b4d10ad120659f83a682a305440ad84808d8b14ec42984948d83047409346b988a627d235ac4c713191ace212843c812323b44a4809112b51ac625384b7091d1aae36f840b0dd10f8616c83e08d1f147413c4685941a08a44e1400d801a26da33ec011000e032a33dc97509ea29d20f4c1e91a4918d631a897a8cf316fc2e9467792a2102c4af4105820a28ba321ca970c85035e48f80d711c119ce339847d087d190e4a2840b0d8d179603d85e482b7)) (q (ReplayFast.packedGroup 6 0x301c29186c712aa00ca036c643056a0df41c840338aae17b42d5803314690196003822502de00741998d3900ba116400c84cb016e031401583e900d229f42b1817f0856093c08f806d00ca0ae43868b3e80cb10ac20e80b7018a0fa469c805d0666132c112817f00ca012c160812505ba0c92032cd3900ca1c34136406d883a1b4c4e286a10d3e1ab4354869d0d4e0f54352406985423162015c007003a0ccc69c805d08b20064112883d00d205fc0b580b7005500b601680db09462732034c35b19bd017e41c8ac710a100ae1b885d4803300740038d3900ba131c00e80071a7201740158011003100ce32182b5174e0e42015cac5000e007469c805d098e00aa017c00d0d7500ae00e80071a72017405b85630032004469c8b0112160ccc02e8459044a05f40bf816f016e031427889f507d2037414284850db627e408182290dbd006625c824c80232cbc1058c9c800f0074199800709a6001c267801d098e031400884d10aa60eb40654011803a001c26384b11041001e003827f0056001c265801d09b2006400884d504ae296c01780330116107452c403385ae0d7c200803307f500be26a84cb09622ca40174033821e0c543d3402f844a05ac6a94019800e00ac00e845504fe0a8402f8c590065001e69c801904ce09cc69a881904ae0064009806d053e0074015802f053a001c0f3806880db0a8400c402d9256138c4964011903e207426f881a800f001c0088013098a13340f1806d00ee018c016842307a101a60348093103d01a609b881c80cb0b1c05280650351017e22a868f0915014603681a8803334e45a3801909b500ce13480c504ee123c637848b044a02dc1f480810386122200cc0070056004400c84cd098a2a4c00981e300f601dc00e806d00c600b41e88423014a30a412b81d10a8e18ac4ed402d823a00b200cc4590056007402f8c59165201a40258319003a00ac22c805f18b201a416f8b2904d2132400883e701de0b04266841d04ae006c00c808b1482293451d8a59134e11c428082f1121d006620e8a5b1486293c51e89a914ae271c019830f00a2020c00c82b50c8604b42b384e50ad501a61348069058d017e13482dd00be0b0c164808f068d017e26683ad003a09a4264802b00be031416f82cf00d20b1c026801b04ae01e437186eb0112207c40c8093892e206a044c9a9149e0bc451e407988362fac2ec8819102e33a440a406985ba0b7c0088089068e01ac04986c080bf09a406282dd08b231bc11280b7180e123c0e183e90c8100ae00e833300560c840098b2b00be131c03c85530a9a14d427e82b90309017e01580131656017c19082a10752074415c855280bf01e4015402f84de0cca015c02b09a200ac01784cb158a13d2017c257005e00ac26584f5173e34dc02f801d03e200aa02fc01d016e007406281590666115464283e903f100be01584d1003a0ccc16c82d700222e7c69b811d05f600b63408126805700740178b470056154c1d68d39044a05ac06284c700bd00ae0178b47005a0074062806900560a4458e826b044a05dc08d8095057e154a08dc5350c4501a6112817d015e01a408d851d0a99045e23e82c680d3214c034406f80da01bc27d406982ae13d2017c01d016e34e400e8069018a00b408b801b005e0af42ba8138805f045c00e8069005e00b406282250102053c06e82b1190a0cca0a7c4cf018a0ccc12b814f098e12c451f8a3914a6283423a8990829f1154253411b84f20cca08bc01d00d2031416482cb0056143c0e881d3041205fc0d48291090a09b2017c01d00d20314016811b008a006c01782bd044a05ac0bf80810522053c06e861f022d053e12b814f148e292c5298b131349053e12b861f0c521a14403413f83fe087a09cc257148e292c52989a505de1802017c02f0585046e00e82c90596025403f848504da0cca08bc27506761b3c1be8818805f0c5c0174069803a0ccc69c806882070c443878241045901a61d6802d003a040c06283e906b601a415f8279099e1164065c117044901a600e80c5020601a400983ad019605fc263811782d6017a081c02d003a01a427a8459018a0fa464282bf012b02541048184812b13ec0c481a880d3001c008801d018a27c41f4402d803a02dc69c801d066609a4062831d097e0b3c112817f180e00b404a85530a4613742a082c300d2143c2748640812b05ac1d684b700bf15a401fc817103a2adc40a402d897e00741998c07044a05fc13480c5007e00b4161850f018a095c2ba8a20805b14ec1bc8523002609a413082cf09ba0eb41c7839500d20b7c02f84eb035600b428785dc805b06b4163801b039200b2034c4b10aae23f42f68679103900b627f82cf04ae00b420d86dd138a0a6418682950afa167c25584751409017e1d6816b09ba08846a9403f84d200fa017c34700960b22016c257149e290c51e82631351007601680bb027e34e40a9801d005e01a4133809509960dcc036805f01c70cd41804095827e00b40a98069167e09c4017801d002234e4265837300ee046c071839d07f501a600e802d02a601a404a80f1866a09fc16140018ba200041264047808e053c083409580d20f8c0164069805e007409f802d02a634e4034809501c7004408d835f07f6108c03d84cb06e5025609f8d3900ee0dcc265801c80d3007401681b302a5) (q (ReplayFast.packedGroup 6 0xae000802d0056066c5a5402d8002002405d8153015600ac29e819b10a62cfc261849480570004112816b004b002429285490bb216ac3908727174e1c8a011caaf1312007603b81e5194d005e00b875880370a245e740198426073200bc7530e561d52008c70109c21c0a003c3cb17a5000600e80070002131c008822509a62ac41b982fd021a045403d833f0be61aca008c00109a20004112817d02ee004400b8007153e15040bf801d018a131c258833f016e05bc0b580af0036072428984dd066600641368d55075a14bc0118c0706be15ec1fd8443080615742f685ab11ea0adc232827d1089008e297881718460dd41b4401b867e0064163826d10520b2a00ccb3f15561afa008c001000e0cfc68b801d044a05f40b780110032047c00d84110866193200dc57307f9006619f8d1702fa05bc21e85730822104c4c2807d042e1b2a008c01d015e00040628007067e005c112817d02fe05dc008801908720b3459281c90559006600e8007000208940bb8017067e02bc0088d1702fa05fc00d81c90a1a00641c982671051006e1bf8512803300740038001067e0b1c1508332802f001c000833f003a0f2c21c840f082a100c2f9856f028a089406283cd098e12c40bb881710b20d34199829f06b612044c282c30a46144c13d84dd172e0db2008c43d104e04ec0114001800e007400b8019044a0ccc69c8a9f00021504603826d00222ac409180e3003a006469c82250022005c05b816b02fe001c54f84b10d6225d40b78d4b09ea0004062832d13fa2424090800b012225ba008c019003a0ccc0038a9f002e00042a0826d180e0894196817d02fe34e42658011049e093408681df0c0a093c09189e913da24244d189e680232c04008806300d9000600c822502fe00740628007153e005c05b8563065a34e419986e506b60f2c14f848107462804291840310562de40848001096213d44ba89fd0aaa17b42ca801b121221641f983f105a20d3449a401b853e0f2c078400190562de40848403153e05ac00d804b000201f40ef84c5059e1754012802b083600b436a85ed0b2a0fd442c402b93f203dc4db402593fa106c2ab85ed11c6216200dca9f02d603e42ea4019803a006400380c5002e02dc01284b1153e095c4ba84f50c52272421386b70706006c07b80d705820ae44f7852f0aae2944522811f086617b418289d114b2161404d83810215009600e80190962001c54f8257002e13d44ba83cb0d6e0e0c2b789ee8037272407a899a8033001c54f801d002e006c05b80c5044a05fc0b58d39099600646a9401b803a0ccc1bc801d018a02bc112817d02fe05bc0b580b71a72095c00b800700560f2c14f84cb005e009416182690596006c02580330746105420b811d00fa07dc0288031149101466a9849d0a1612741df89ba8063293c4d489c7139e020c1818030804b009401983a3082e10d43604033981215bc093402f82d6294c20d8d528057103c1e8401b810e018c00d805080330a0c03c4017803a00ac1998d39002e0dcc0cc8c6300f618e46674017803a001c015832d018a1af45a380b7003218a4112817d02d634e41998069002e00cc26582a1091e01940cc80810386093c1268109021a048c30282cb058e025c1d6826900ea00bc192840310b20f7c1f885970b0e0da436880550b22247a019c019000e1af400e802b044a34e405b832d066601a400b817d099600cc1508064806713cc2788629049e043409189d9084a181402580970e3e070c3554017803a00ac1998007044a05f45a380b71a72031435e8019002e132c150832d02d6123c03281990102093c019810d075a181416540338a4a18a4032824f0e3e043430282c70e1e09ec0194017805608940be8b47003a02dc69c8333000e1af400c801704e2120a00bc62909e213cc308846f099601941278017021a012c4ec4017849e093438f810d024601c4302870f002d01965808b7d00c631fa019c5490bb216ac23386c90c2e1b5a015c01d06660a8400386bd003a00ac25882251a72031400c80b700fe019435b83b9006501fe69c801d044a00ac0328019000e1af405b8b470c5212c422a825700fe0204248851d13b6047c21983fd10262bf44e2407f83a2066435b871f028a0ce426d40658386123c5cf813e80570a8400e8225000e00ac04081c9091e13c4279861104ae276a015c2251a7200ac03f8a9308aa0a14164848500c901fe03f82ca8057007469c8007005605140a684370df627641638a9300cb09a4262402b8032007405b8d390c5200aa019c257144100ae015866e802f26645248a43149e005c4d4402b84ae1c7a00cc01d044a02dc0b7817d015e0ccc15483d8800f00740038d3900ba131c00e8007066634e402e8019099608940be817f016e0314015803300ca02245808cfb00c60c64262861b00d90226034841d049e047c257855301b901a608a835f05be1002032c02b003a001c05b80c500662a8406e8d3900ba00642658065160233ec5a08347020a0aac1ed40658056007405b80c500660ccc00c822505422a8406e848f03862882019c02b000e007469c805d066600642658459016e08940be817f02de05ac06283ad07d201a453e8065160233ec0318b41198e07440f08033026618aa019c4cb19f6331c5808347168200cc036c4c50496049a019c06d059e) (ReplayFast.packedGroup 6 0xddc0b4827b03aa286a0a7c00f03262fb20a6c1fd0b4505161ab845c827f1cfc1be873a8277004c649413984f6305a09bc08d06ba222a096c8a9113633dc4474129875a17a2092c2cf19b1048e45183b111610486000870481e3181c5c840ef8c2e1eca020c225008101fe123807e8083010403587388087064c56c4041808208943974041844a022400480410e6614a40218737076a026e5ea85488087002408d87310e2a1cb4269873f07ae14a4540873d088e1384077811d0e6a0d4c021810300461cec050812117e10106044800900821cdc078854317fe026c60b404195021cf4044854300822ffc122873515b21c1c168819b19e504862d48a8708f10476205834e823714a43254119848e091432c410f848e357a085c27d06d9041604d83c282070d4c65180de8113150c0448c3081ef08f443840f5888a169c2d68c77172103c6398836b0e5d03be22385b50b5a16ac2df85cd038e2fc2071c19b1799036e62e837b12f1035e1f185ea81a7115c0ca40cb8002184a058c1c515b502961538362813705943f240958f06225a021c353008502360468894811f1f1430b87b6811b230c1b588a2810f224413e889e80930d0402486e680d7135c01ec03d010e08942a1808d00d6194a046c087007a089426480950a7a145c267814b045501ae267863f0336342c0e7808d027d00f601e80a500d602c4236406b851600f626b803d044a034c01e83ad00d6021c267808f0136013427b8498811f0894048853f01ca023c236403d89ae00f2035c4d7044a132428b82250fe200f40528087044a01ac06580d397760efc33640cb875a0894054861d01a6035c2ff8090807b0894264803d01962faa06bc3e302962b643138415033a01245fe406b80d605140868af5024d034e0a5843a8197175c5438801195e1ffa050c5490bae2a1c05040a589ae025204bc5ed012d028665a873c813f14a429388ac8137013450781cf03f62a6a04bc5430f1e315c2ab4095844a1c52049c245051d02463c283b10f0d023e28f8c4281170d441e4853f01ca1862030c9a100c2144a044c001061100f6264803c810f132410040838cb62be432e407f848a198a03cc00100f101ee2b986ee80f3184c1124075894a19aa039c4a50ee101c60008c0f12f901b64df8bd080d3181421f40658f5a129448940638f7624bc25289368007000c4b7405f847223ba02ec0cd16e901463db87dd0f561f8c2fa87c4807f1814220403180621972019c22502e6280a018c3b10cb500ae080826515dd000e4b9849b0fd500060018a6500010086494827d120d0076105848c800700fc02f8b471a720074001803309960604431401d807e014403180af044a05f40bf816f016e34e419980c50002008429f80fd08d62cfc22c805d003a00c4129860507960b0a010c0010006018c69c822502fe0144057816f016e031403282fd00ba352c00e803100560084129862d062617e2032c051018a08940bf80031a7202dc263802182420084435406380022e0402fcd390006208202ac7f90d2d0146019803f97020002019cd3900061ca2015c92f121a252437c896f12da256c1688bcb089216242c185bd0b2612d466e8c9a804709ec5ae40219062219c420845b10c5000e69c80028017005447c809d0749000e5a3800300160464000853d033606ea005c00b000214fc015822500422ac404f817d02de00540018051004632ec00e8033007d014629f8cbb04a608940b7801d05fa0174316843d082a261435a400b8002000c0158021044a05bc00e8ab1013e05f400a800b018a02fc01180310067094c0b783f7019a156c10d82db053a083c16386091a29002e0108001005608940b7801d1562027c00180090a8600fc05b82fd00ba352c01882530c5a0c4c0058032807f0004001802b0a4a0084112816f003a2ac404f817d002a05ac4ee800907ee01344d6807d0ab60a746718cf9075a09ec37e402b800613440158021044a05ac38c80b70bee00fc40c402b818a1c62012c71d19d21c6a010c4c7000700040018021004a08940b780b30a7e20941a883ad06ed00860128021000603141244021817e000e00080030232066c29e8453166208946388624800700941d680010006014433a853f00aa08945588cbb046e01cc0be8021021a094c1368b3f0056017202ac0250bee01460018025075a000405b80bb070e08940a9816f004615cc028853f167e208a028c0b70c6e0092025c90f129633dc498402b8c0a0b0a001c0250002000c112816f02fa00ac025867501fa116419984bb1949012e0158025000608940be816b00a2012c206405180d20cca025c54313ba034c0df83c106fa0a6a015c025000202dc112817d02de054c22c80fd0c6d000e0008025070e12a4112816f02fa03f41d6815700060284073805916ca2bb464a4025800200ac012853d0336046422980bf10c10096015822502d600040628024806308940b7801d0252065c117402d88c616bc2ef802f0a9100ae000802b016e0894016853d0336334c118813d068600d2016c001005608940b7816b005a00e400480310016352c019cbeb0bb2161402f4031801201a429285490bb2161402f85ab08c62e4428c858506d220ea016c001044a05ac004802d0a4e206a016c5490bb216ac016402f8a4e14a412386d8805b207c40c8ba71035)))) (q (q (ReplayFast.packedGroup 6 0x18dc0254093909e131c392404b88be1d0a012c00b005a0094004845f0096024c020860f01ae04fc04dc0d7009a179c1f683410a06087a049c009005a012c012800b08be02a405a80931636048c5f585d9026e33a43f94093809a14f463880e30336214c4c585e707da143c246408f89c6124c5ef85a9064e2a1c64082f88097150c3c3809502361e12012c00b0012012c00080b70a4a024c2a480250bb1012e025800b090e00240b7853d0336145c22984c30919012e04f800b090e00243fa84bd0fe500b605f8017801602e438a400b89b2012c269800b044a00b400b816b0002061412280cf06fa10ba025c02d0016000408c84d3001600b4292809b044a05ac00484cd02fe14cc4b883c0805b13642668009001608940b9802d083e02ac04d801702d600a41f1809d09a61494000804b011d027629e88530509012e5e885b10b1616a45438caf12e2012a04dc0170016025e1128173005204c202ac53d0509005e00b800b000213642668055018a043a02ac00b002e1494112816b0002002408c817d02fe04a4049405181ba0fa44fc401789b213340058001017e00241128173005a024c055816b0052005c03d8158805b02ac01481af0195005e004800b000208940b580bf0a4a117c0658093109e0142005c5430016194c016801700aa021e26983cb16a50156005869509a604b434c4017805a150c0058653002e066c6388a1d0bc2039c429801f933e007a00bc00b181a00242a1869500aa2eec1b583bb1706005c2a1800b0ca6002410a83370986144a02ac00b005a150c32983c5166a015409c80c3042a05340c98af6805b150c00584d30d3200b45dd893d0a2a0592016c5430016194c043853d029e00b41eb80970186053204bc00b010e150c3298c7103361364020899f013a334a043c00b001205a4005869500aa00b41eb85430016194c00480c3029a064c0b6814f03b60e14273815280ab002c02a402d801600246068543005a2eec1b5816480ab150c5ff402d8016150c329802d17fe0116638853d029e030c318402d801600240b4800b047e150c3298055042a00b2017c4cb070900b634a8009047e2fe42ef85b90bb216ac222802f0a86194c230802d04f605ac0e581d30322064c02285a308f60b0466d405580161a5400bcc6b0d31002e005801713f6005c3ef800a802f134c00b4037876a10242f4401789b2005c02a8787001600242a1845f012a046c3c2810310d2021c442853d027600a40958037033e08d41188a0b0416188200bc05500121e1c29485430f120ed42a485d70b1a17642c2800b002e025c5c78784812f0f7456e88850692233c0cf884315c2282a00bc0550012002c0b78017010f02e402040558016011e29e819b1a5a31c44cf80e28017134c005809b0a4e111402a86130012150c02380b909b21e1404a8d470b56133404b404789b20102005c00b00aa2d9c26c800b00aa13dc0a3804d026a03941e78047008205b40bc80fc80ab134c02a8787010e13640048543012a046c05c878480ab002c043814b07c6013408380e1026a181402a86e0826b065c10681d0813709143c64087810e13643c3804102d61cec2d9873e810f136409f400b8012002c05c808709b205ba043c4d3010e002c04d80e515da0cac35184f68137021c00580b90285002e005808709b2026a068c0811085026e3098040811b0cac068809b141d002e22f8087011a002c19580d10136283c07289b902f22ebc6178b650ae2077411b409b8c2a2d6a005c45f010e0234004804102d605b40bc800b0a4a15242ec85ab02c5002e072853f075a03445768c490716002c3068b56811b2cd4020816d1369022e40487e5063e0f240458c11026a34240408626810f002404385430f121e1c1da809f0135021e26c8009011a08540c4848717d617642d58a0f02d6119c5c88086811b062426c808c831302e426c804102da05e40a2418587960a9c1128173030623e40d380e70ddd0566292884f0ac205640c2408f848a023a0c2c2450f6d05f6292811902fa05fe42784bd157105f637680f1048e09142db40cd8a7e08940b9867d02b623ec02ecae3046901661e2805d06a208940148a03019a016414f85c7034e2bbc37a4159958e2be412287bc80a309140284129844a05cc0c188f902b204a405786ee825308940b9818311f20a9c0048bc702b6313c5e9840302510566153853d078a0d441d080b300ba0e9c2e380e90c5e2bbc21082c505022aaa00bc53d001205640b780b7030605cc05581ed0126005c65288530af5005e22f801682ef14f46698231092a038457f416f8a8602543c4836b0f09056605f854302d600243c387890e1213343c7414981721cb20a1c00102862d9c34c812d0d29050e00080090a86056403ec4f7016a047c0a1814901ca2bb429f858f00fa06f412d8d4082d3150c04f8bbb127a12f40b2c4d91705036e2da85ed01b504de451812d113d048e09184a1025b138c6328ab50c75023604f8009090e15242eb8a870bbe157c2ec8585011a04b409b84bd111a34ac448416397221cea07ec3cb00fa10541518c6d01f904fe000804102d604fa0accbbb17060dac60641398172000400485430d321a545c18527181a0ca409c83ad0a92177c2af835c8273030c0008009029a064c0b68bb9070a137c0a98bdf0272053a0a9c51d0a36) (q (ReplayFast.packedGroup 6 0x2bc41b400d806a021c019800d012a08940c1817300061ae447c8b810016056c4ee8cd316ca2bb43ad8a6b04aa01c41914003810e02541128173030600cc47c853f02d62e0400d800b08be00d406680af05da00e403980030cd61f643dd83bd00a32adc26c87ac807300e403a8bd10b522a1c2dd80e501ae090c37986ff0a121ba201cc7e7019e1faa01ac087012a08940b9803300360162019c087012a08940b9818302d600345c0801b001600d429e8039016e107c05580bf098e115403d803300a2107449f805303821d6c3058b3f03d2282c040899480a711543ad860b167e0754612806c807300d40438095044a05cc5c0801b00160e24040805307d20374019809d0382028401c882d00a902860aa8980813b2e040058087012a08940b9803500a60fa406e8183013a02bc050409d82aa27e2029c0c500a500d60438b810036002c01a80a9017e0272054c0871702006c00580730152031401940a980e61c4a01ac087012a08940b58b81001600d405f84cd00a22f442d48a87019e02a44b24051926a253c5c68966806b021c04a822502e62e0400d800b006a147407183e901ba00cc06c805101cb090c35b40d99702021c06e83e9044a060c4ee80d903ba29ac51740e38036021c5c0800b018a1c4c121864e81ab090c3614073893601ca04ec033093617ec4b28b8d126502565c0800b010e024c05b872881272e0400d800b002300443be407584861c02039c2430dfd01463e6809c80671f6404a87ba8023090c341400d810e2e0400d800b08be00cc008800d018a0894014806300a211440398aeb093d01ce0578225005214fc228835b05da05ac0628aeb09ea25d426c826d14c60df4488405182d6117c58c818b142a05840288d1f093d01465fa853f046a03a4118821d00a20f1c26e820b0a0a29a459b825b0b92042448580210c7a2162031c7ed04861c0a028c38d145e0cec1be86ce80230394049841f044a0d6c0db80ca801b2e0400d800b00e600cc29f8b81010e006c0058051044a05ac014817300c61ae402c800d0cd61c0c3808011101d018e112817300b20332028c01b043a0352019c0871702006c22f8033093e14f402880b7018a0894057882d008a0fa40148173050a0052028c0331702021c00d800b08be018c0438051044a05cc00d8b8108be00cc24f800b02aa0e24040805307d2056c1ed80f900e9014e0298a0280a300cc5c080870036002c22f805100c702fc1ed8063094a1f6404acb8d0f91014600d8b810066117c24f838917e6028a019c0871702006c0058033016e031411280af07d20374014805102e60254050c07b0139014610e8a2e80672e04043800b018608940c18173014200cc055807b0eb607b430540338142021c0618b8102aa014c01980508143021c06182251702002c0f984cd09ea028206cc00b17021d6a06ac15513c5030e5c0800b0e51028e1128086814325d451b4095818a03741f484cd0cf5021e05180a11702006c005845f0f26030c58d8b9b11aa021c46889fb116614b440284d9012a02e445284cd0f1e10c451240a39702002c05080a300361e4c24d88d10fbe22cc46280e3014202e4061407380e61c4a051cb810146006c3c480a10016030c06a80e701722294266878f09b2025451285a90b76035c45d840701b1039e45980b901c72e3445240d7822a09440928b2081ab002c5c088888187002c5c0874081472e04005880481432e0400d8652810b021401a81730449017602e80ff0aa1017602e8232801b08940aa815b046a02040064087894a14ac27180f50b9a1412042c045000901de5f68ae3034608cc03b80ec808b089406080af16322fb2002c005006b00d45c48aca806b08cc1188d3f0069007e32c827d0cb5006e00580010186006c000800b170223544028abb099a0e1400f84e10142066c6698ce7027a094c04388b3014614b459b81d5177d007e005800100362e0440284cd070a035c0cd800119a62014638804501ce007c22640458002066c66980d5118a1d044598045010a229206bc00b0002028646a80a111a1033e27380f08143125c31d85cf0be1027620e893f14e5026e23b810a811f10a4113401b81420f94000800b100a134c0058001003602841f288d111aa125c3a0809d114a023c13d827d0ce2225a00dc0a108be0274000804701c6026c00d860e8143000400580a101872e0426988048143002c05080011096136440240a996062532050c09d0002002c4258a090016212c0508047000223544688497044e16ac2e588c506ba225a050c00b0002212c402409f81c20e7a04ec0b90002002c1ee8ad10e8101f60b68d48802f0a9c362400b802e01f4000800b048e09143284083848e0914041407d802e002c42a4017802e002c22f807d01272b64045c00117d101f6005802500fa002c38a407d80fa005a025c0e50a7e0f4c05480b5002a23e4240402f966a02e405f853f020a01042f1808a802f005c05b800b005b09140904025848a1dca00bc017048a002c3b94017805a005c012802f0526048c19a83e3013e002426587cb014100be005851709960092016c0e302d6005c0128009005a006e02683ed0a0614f40cd8d2d07c60cd42688ce300360a940d284cb09f100b62438beb0bb216ac5e8802e804b002c004802d004a02dc020816b0a4a012c31b80928097) (ReplayFast.packedGroup 6 0x1f9a017cb61195100b6001805e8057000c234400d80020032014c00310dd00960018c38803b10242e188b68027000c07b88b28023000c33f400d80061e82005c003117100262238a8d02ce165c2cc85a70b02118428087a4800f09f425282d4800b0e741cb8aa88007002400280070006112c283822480070014003800915d6000c56c841f011500260038009000a0894000802902ea00342834009800a001c03c8003800a001c000800316520072002c005099e0022002c0070006000400280091992007405d80bf00660cfc1f184d1059a040410140098022002c002853d000e004c4cb826d167e348c0048be0802705d41124011800e002c0028389044a0026040853d0896067c0c3857b034232643fb80a706aa0294004400b8016001c05580050176214c05f853d0002009420f80110066004c669823101fe03ec1508177092a133412986728027001c000800b017e004401980ab01760014012841f002601ec11281a1010200ac04f88690de100ae00080bf07c600ca012c007001602fc002800100060874008802f00560094669402b8116001a008c00b19ca0012005c003000e000400e8cc90009002653684c9022d001600580070002001405b80c50012091412380308013089405b8001015e01dc0048523018a15242ec85850105002e0038001000a02dc11280af00ee14e40058b59002100960278832800b001c002802516b200b2002c025000e00145ac8728800b009400380010a7202c44258004804b001c0008003004a00ac01782450ed100be3f08009005d00ce0018033048a25244978b8d12c100ce3e087d1171a1eca017c7c101de1f82015c007017e002a012c007001614e4000805d0449002e00080030016007603f87e104861be2005c0010a72021405980770449001e00384d70015003628f844f0a7e0a3400a400b801a000c625800a8037100c1f7400d800e007400d800d00060094021804b0e71009600e800318f9007600384d700062334594800d800e134c006401b82f6006a005cb810015006e26a806a801b001c26b8003001a001c00d8025113a22ac4658047118e138c00e8009076226f45d684030b421ce200ec003003900960068007009a02f403e81448037003401780b90006212c0038047118e000c4558531117a232c69585ef0bb6233400484870a91003600384d7001a2a7c0018a2a801b001c26b800318fa22f4455800d075a0edc56886f8801b000c455852d075e22f2003c003001a009401580070036312a003c00700562dec012402b801a00ac3c38529004a002438a80b90f0a02441a5402b8056009400383e3009a027c0068033007a05c438a814b099200fc0978cef0fe100ce012800d0012000c4558529005e02e4301889c805f000c39c402b804a001c00182870ff9009642a800c803b0f944664007800e0094006401b89aa311c01e40078ff6001c006800318fa006c021802f0096063c04680408037000c0048037115500365c088048017000c46640078992145a001c0870006001c0058225031a032a005c01b010e000c003800b001a02dc05580bb083e004c03d82250a7a00745d1860b18b609b459f81d707c61814162804f01a1007605580bb083e004c03d822508aa0f8c150886902ee0684040809f0de10036005853d000e000c043801b08be028c064800d0116265c669823102c203ec07f805b05ee1102006c45f1326032405b853d043a022c4cb8cd3046205840af804f01c203fc449800d1612012400e8cef0de1003666980ff01c203ec0b0853d0462003400ec01d04b500360af8ab319de2af419e843e801702542698b810016021c00d800701460254266816b016e25d4389876f101e1dc2003c003010e006c22f800d0056001c0198aeb08a100ce41680c1015e089429e80c9142a062c58c8cd3046203a429e8893071a0e6c1cc8c0504162cdc08f8068800f00ac0068003010e00cc112818302e623e404b815b000d00ce015800d0006021c00d845f06360d12015c00d0a7a021c5c0801b0016117c0158033018a089405780c1008a05ac0b9807b124200e403a84d9006a015201cc66b0f921fac3dd83b300a100ce015800d1702006c005803300721c4c03a800b17020154043853d0cfa08940c1816b0712020422f815109b2262c06a8099156d00e60438033044a060c0068389033e04c40014033810e006c22f8033068900d604d80d480670034043801b08be08941c480c7163100ae006853d010e006c22f802b099a0112015c00d010e14f42298a1f033e2e7422980a70a4100360438b810036002c112816b001a00e4049400d810e0034112816b018202bc001801b006a14fc5c0800b098e0bb40ab806306b623e4019845102ba087411a8833071a00aa01acb81010e006c005822502d6014c01a84d30021015612186d080a7117c00d8087001a0314042851b044a05ac0018b810016131c0318033099a131c0608b19142a08744198b2d00562ed45778127058210f403783f9104d00360068b810016021c00d80c3044a05ac01cc4d3006b018c4ba8033101e01d2006c4cd0006021c5c0801b0016117c112834502d6131c031800d00670df43f3400d898e08740148b1910660f5c0154003810e0254112818302e600cc47c8003083e2e8c0654003810e02541128173030600cc47c8003001a))) (q (ReplayFast.packedGroup 6 0x2e2598bc9005d0026093825103d60894003400592160014007824f099a0014007800903b207bc0938c5f0266008c00d8013164600340058020804700ac1678c91005a14f46038d0505c60104010c77f016a2aaa004c00f04a1001600481dd09a600ec008802b12160014004806d00ea101c1688c69005a09440ea81d90aee171401a859b0182008c41689f4800b242c004803b0022009401584e1006e01cc168804d0ba601f42e080050b0e00846558030806f00ac270803b0022101c12881d5085900960ee800989a60094036810909b2001c062803b002201cc0108031069a0024013c4cd0055009600184d30212133426c84070056009465485ed0b2a3464202803705a22d3c64f8c9b004e01f201dcb59000d00de03b800500f5006e007801a805f138403a402380da29ec03f401d87d60b9200dc3ff005d004e200802e801f0454017400d86be00ba005c361005d001e040806f09b20124003802f09fe135c008800b099a00a4027802b009630dc1a685fd088e014c168804d005a2e6c1f7800d001e004c20183ad0a760a9c2a5801b074631542488cbd173e34dc0cc8b6f01d5001e00384d90091001e175801d000e01ba00ec06f005a135c008800b009e023a005c04909fe135c00884cd0056012c2238005002614b408e802f000e00ec016803700461724173800c800f012400384ff010600140098353001609ec5ae8b75001a0eb400e400b89ae004427f8083000a004c29684cd005601745cd80590015001e26b8011099a00ac022804909fe00a426b8011099a00ac1ac82a7001a0ca4003805f00c214ec021859d114d0116009852d008a018200ec3290039011602285bd0be22dfa041c4cd00950136168840b0099014e26b806f0022343c02484ad00a60182040c4d3006900ee54385bb00750176223846117ce16a41678a8716c6083a011c3530046023a005c0df001500ae01c805d00020e12012c02500550146012805080cb0094032400f804a003a023c025008d00b6012802c80430094010407f804a254203ec025128d01ee012890080f3009446b4077804a240a03ac025122501ce012890680e30094389406f804a2222036c02512d101ae01287a280d300943d64067804a2012031c0250ef90186012874080bf00943c9405d804a1faa02dc0250e9d015e01287ba80ab009449b404b80aa00d2020c113005d0096012804100061334100404180063302015c8f311e2343c46b401b8886006c636401180560004008402f805e012c017804080ab13841c2403d807a3222017c055007208ec0174055983200e4001805700aa000460f405780aa000402b404b800200e4025405780721f3a029c4d9030100de24b803680a3151449a404f805209f4024403d8be2157c58f4039847200e4122803c8073306401c404b80061e5a020c00310e5003e007885912ba257c27080410b120dba020c5bd0ba6135c4ad400f86ce263c08485890b0616042de8a870b260bcc59d832708060104025897711fe19dc3b88c3f10d600b40608ad5015e003a025c2f505a6012c0278cfd12cd013e02b8109007e049a025ccfd0edd010646a874105a6231417c800a8077174c12c8554806700540194027800a00c2012c0030a86022405b800a803302e40054015847603cc01c4011804a2332002c54f0016305c266800515ce02fc53f8148801f20bc00a400581720f1459a8003000a0eac00780110bca009a008c005001e0f141d5828101722cd4001895703b22c045ee8ace801f0f145938281015a02fc4cf8010800b0f14159800502661302002c019166a32c4140800312ae003c00288a119a900660018b3501720a8c01d8027054e2ddc140895705460a9c1458b35055e018405c8041056632c413d800f03b20944450854f08e600b44ba80190362014c04787e0804f2ba412f802700ce07d201dcb3519620a040018141041e18cc12b4037894600b2017c0330002007e00f865b00660314322401f80ba19440288663003e1994025849709a6013a00fc0370cd62e0432a8033006e19ac32b86510c8a1af4330836500a2198c00f803b0cbe3314017404b809600dc335404b80b619441b280510cc6017432c801f0cce17b458186610d7a134c332804b009d017626c865080b72ca432e405189ae1942027c79100a21fb402787d716521f1c5c687b9018a1c4202cc16d01a5015600188ae809f0154334823b009d01565c980538fda01460018a78809f000c3cf404d84461de2006c04d0aa60f9c006404d80062322023c0350002011c3f6403f8296002a019c03300a22a7c02740338066014434480b10d262a7c01f804c80a300dc34d404f806e1a6c594868b0d1a2e34348404d8d1a1a4401b869b160617b42c281b505d21a2a025c27d088a125c1138cb30b56036a024c0031709011e11c803c808b04546708b70807b000c43f803d0d5e02dc3a7403d81e6002a006c03d007200342d2403d80720034000803d0472198201ec23b007300340018039007a21d412180010f31010e20c8bb0807f2ca4005403d801600e4001803d04862ca443880010f2900f601c83b7171500e600582e90016000c34f800d0d4a2ca45c686a0806f150c005400d953e002e006800a806b000c615403380162a7c324890b0d0d00c600188db0472226c00087b0805b000c108802d0002) (q (ReplayFast.packedGroup 3 0xe400a8c19003d000e002800300cd00160038003800200e40318001007201ac26984cd008e00ec0158011000a000c030800109c201c401e805a800b009c0028009001e0434269803b002212b40018cfb17ba18e426c801d001613840068079007a01a40008006801b13841688a2680170014004810d0006136412e8207095a134c67d86390222003c084807500160b446488007005a030400b400b901601fa004c019000a003c08484d3007600445a1824d005607542238009000e000426c800b0b8a16fc2cd85cb151a019403a802f0a090026015834d00aa01445b885bf0b962c7c02b800100510016002803f0011) (ReplayFast.packedGroup 0 0x2800100660f9c00140058aa6000a000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21710 : (runProg 6 (evenMask 217) (s21710,get4 s21710 0) p21710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h63 h64 h69 h74 h89 h94 h96 h100 h116 h118 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s21710 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5204 u22 22) u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1167 71),Z7500,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2346 u110 110) u125 125),Z4022⟩,⟨⟨(R u7 Z335 7),(R (R Z5334 u26 26) u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1740 100),Z2655,(R Z4781 u22 22)⟩,⟨⟨(R u74 Z583 74),Z5715,(R u74 Z583 74),(R u74 Z583 74)⟩,(R Z1972 u110 110),Z2884,Z4899⟩,⟨⟨Z906,(R Z6789 u16 16),Z906,Z906⟩,Z2207,Z3675,(R (R Z5074 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5233 u22 22) u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1233 u96 96),(R (R Z7701 u24 24) u31 31),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2451 u127 127),(R Z4286 u26 26)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5378 u26 26),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u100 Z1794 100),Z2675,Z4804⟩,⟨⟨Z680,Z5766,Z680,Z680⟩,(R u71 Z2022 71),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4931 u14 14) u22 22)⟩,⟨⟨Z961,(R Z6883 u116 116),Z961,Z961⟩,Z2236,Z3758,Z5100⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5275 u22 22),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u28 Z1404 28),(R Z7779 u31 31),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2506 u110 110) u128 128),Z4654⟩,⟨⟨(R u74 Z483 74),(R Z5399 u26 26),(R u74 Z483 74),(R u74 Z483 74)⟩,(R u100 Z1862 100),Z2758,Z4854⟩,⟨⟨(R u71 Z751 71),Z5796,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z2074 100),(R Z3069 u127 127),(R (R Z4950 u14 14) u26 26)⟩,⟨⟨(R u28 Z990 28),(R Z7259 u31 31),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2261,Z3805,Z5159⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5296 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1659,Z7812,Z1659,Z1659⟩,(R (R Z2581 u54 54) u58 58),Z4761⟩,⟨⟨Z525,Z5471,Z525,Z525⟩,(R Z1919 u69 69),(R u63 Z2827 63),Z4876⟩,⟨⟨(R u65 Z847 65),Z5841,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2128 121),Z3337,(R Z5036 u14 14)⟩,⟨⟨Z1067,(R (R Z7440 u16 16) u24 24),Z1067,Z1067⟩,(R u100 Z2285 100),Z3863,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5211 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),(R Z7598 u31 31),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 Z2407 63),(R Z4082 u14 14)⟩,⟨⟨(R u71 Z364 71),(R (R Z5338 u26 26) u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u100 Z1751 100),Z2659,(R Z4788 u26 26)⟩,⟨⟨Z599,Z5738,Z599,Z599⟩,(R u7 Z1987 7),(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z4906 u14 14)⟩,⟨⟨Z911,(R Z6804 u116 116),Z911,Z911⟩,Z2214,Z3712,(R Z5081 u26 26)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5261 u22 22),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u28 Z1349 28),(R Z7723 u24 24),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2475 u46 46) u64 64),Z4334⟩,⟨⟨(R u74 Z467 74),(R Z5383 u26 26),(R u74 Z467 74),(R u74 Z467 74)⟩,Z1805,Z2684,Z4808⟩,⟨⟨(R u7 Z716 7),Z5772,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2044,(R u57 Z3021 57),(R (R Z4935 u14 14) u22 22)⟩,⟨⟨Z968,(R (R Z7007 u31 31) u116 116),Z968,Z968⟩,Z2240,Z3775,Z5141⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5281 u22 22),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u28 Z1414 28),(R (R Z7785 u31 31) u116 116),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u57 Z2518 57),(R (R Z4735 u14 14) u26 26)⟩,⟨⟨(R u74 Z487 74),(R Z5404 u26 26),(R u74 Z487 74),(R u74 Z487 74)⟩,(R (R u100 Z1868 100) u116 116),(R u126 (R u118 Z2803 118) 126),Z4862⟩,⟨⟨Z795,Z5805,Z795,Z795⟩,Z2083,(R (R Z3092 u58 58) u64 64),(R Z4960 u14 14)⟩,⟨⟨Z1008,(R Z7264 u31 31),Z1008,Z1008⟩,Z2272,Z3826,Z5163⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5308 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1692 65),Z7824,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2596,Z4765⟩,⟨⟨Z538,Z5492,Z538,Z538⟩,(R Z1923 u69 69),Z2852,Z4881⟩,⟨⟨(R Z859 u89 89),Z5850,(R Z859 u89 89),(R Z859 u89 89)⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3373,(R Z5045 u14 14)⟩,⟨⟨Z1103,(R (R Z7456 u16 16) u31 31),Z1103,Z1103⟩,Z2291,Z3880,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5216 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1215,Z7614,Z1215,Z1215⟩,Z2429,Z4154⟩,⟨⟨(R u71 Z368 71),(R Z5368 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1763,(R Z2663 u116 116),(R Z4792 u26 26)⟩,⟨⟨Z631,Z5745,Z631,Z631⟩,(R u71 Z2007 71),(R u118 Z2920 118),(R Z4918 u14 14)⟩,⟨⟨Z917,(R Z6816 u116 116),Z917,Z917⟩,Z2222,Z3722,(R Z5085 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5266 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z7729 u24 24),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z4562⟩,⟨⟨(R u74 Z473 74),(R Z5387 u26 26),(R u74 Z473 74),(R u74 Z473 74)⟩,(R u100 Z1846 100),(R (R Z2740 u54 54) u61 61),(R Z4816 u29 29)⟩,⟨⟨(R u71 Z736 71),Z5780,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z2062 100),(R u57 Z3032 57),(R (R Z4942 u14 14) u26 26)⟩,⟨⟨Z973,(R (R Z7193 u16 16) u31 31),Z973,Z973⟩,Z2245,Z3782,Z5150⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5286 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z7790 u31 31),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R u121 Z2542 121),(R Z4751 u22 22)⟩,⟨⟨(R u74 Z491 74),(R Z5410 u26 26),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1879,(R u126 (R u118 Z2812 118) 126),Z4866⟩,⟨⟨(R Z805 u96 96),Z5814,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u121 Z2112 121),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z4968 u14 14) u29 29)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z7369 u31 31),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u100 Z2276 100),Z3830,Z5172⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5318 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1700 65),(R Z7846 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2619,(R Z4773 u22 22)⟩,⟨⟨Z545,Z5504,Z545,Z545⟩,Z1937,Z2863,Z4886⟩,⟨⟨Z894,Z5860,Z894,Z894⟩,(R u74 Z2166 74),Z3425,(R Z5054 u14 14)⟩,⟨⟨Z1114,(R Z7469 u16 16),Z1114,Z1114⟩,(R (R Z2318 u46 46) u61 61),Z3884,(R (R (R Z5194 u22 22) u26 26) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5229 u22 22) u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1227,(R Z7630 u116 116),Z1227,Z1227⟩,Z2438,(R Z4222 u22 22)⟩,⟨⟨Z387,(R Z5373 u26 26),Z387,Z387⟩,(R Z1790 u36 36),Z2668,(R Z4796 u26 26)⟩,⟨⟨Z644,Z5756,Z644,Z644⟩,(R u71 Z2016 71),(R u57 Z2945 57),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨Z950,(R (R Z6854 u31 31) u116 116),Z950,Z950⟩,Z2228,Z3738,Z5095⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5271 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7772 u31 31),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2501 u110 110) u128 128),Z4594⟩,⟨⟨(R u74 Z479 74),(R Z5394 u26 26),(R u74 Z479 74),(R u74 Z479 74)⟩,(R u100 Z1853 100),(R u118 Z2749 118),Z4849⟩,⟨⟨(R u71 Z745 71),Z5790,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z2069 100),(R u121 Z3048 121),(R (R Z4946 u14 14) u26 26)⟩,⟨⟨Z980,(R Z7201 u16 16),Z980,Z980⟩,Z2252,Z3789,Z5154⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5290 u22 22),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7795 u31 31),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u121 Z2550 121),Z4757⟩,⟨⟨Z514,Z5464,Z514,Z514⟩,Z1903,(R u126 (R u118 Z2818 118) 126),Z4871⟩,⟨⟨(R Z809 u96 96),Z5821,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u121 Z2121 121),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4976 u14 14) u29 29)⟩,⟨⟨Z1054,(R Z7420 u16 16),Z1054,Z1054⟩,Z2281,Z3859,Z5176⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5322 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1706,Z2634,(R Z4777 u22 22)⟩,⟨⟨(R u28 Z566 28),(R Z5544 u29 29),(R u28 Z566 28),(R u28 Z566 28)⟩,Z1954,(R Z2875 u127 127),Z4892⟩,⟨⟨Z902,(R Z6749 u16 16),Z902,Z902⟩,Z2189,Z3645,(R Z5062 u22 22)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7484 u16 16) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2336,(R Z3986 u26 26),(R (R Z5200 u22 22) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5205 u22 22) u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R Z7566 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,Z4042⟩,⟨⟨(R u7 Z338 7),(R (R Z5335 u26 26) u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u100 Z1741 100),Z2656,(R Z4782 u22 22)⟩,⟨⟨(R u74 Z585 74),Z5723,(R u74 Z585 74),(R u74 Z585 74)⟩,(R u7 Z1981 7),(R (R Z2899 u54 54) u64 64),Z4901⟩,⟨⟨Z907,(R Z6790 u16 16),Z907,Z907⟩,Z2210,Z3707,(R Z5077 u26 26)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5258 u22 22),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1234 u96 96),(R (R Z7704 u24 24) u31 31),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2452 u127 127),(R Z4302 u26 26)⟩,⟨⟨(R u65 Z424 65),(R Z5379 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1796 100),Z2677,Z4805⟩,⟨⟨(R u74 Z683 74),Z5768,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u71 Z2023 71),Z3018,(R (R Z4932 u14 14) u22 22)⟩,⟨⟨Z964,(R Z7003 u31 31),Z964,Z964⟩,Z2237,Z3759,(R Z5113 u29 29)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5277 u22 22),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z7780 u31 31) u116 116),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2507,Z4666⟩,⟨⟨(R u74 Z484 74),(R Z5400 u26 26),(R u74 Z484 74),(R u74 Z484 74)⟩,(R (R u100 Z1865 100) u116 116),Z2761,Z4857⟩,⟨⟨Z785,Z5797,Z785,Z785⟩,(R u100 Z2075 100),Z3071,(R Z4955 u14 14)⟩,⟨⟨Z997,(R Z7261 u31 31),Z997,Z997⟩,Z2269,Z3806,Z5160⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5301 u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u1 Z1663 1),(R Z7817 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2582 u54 54) u58 58),Z4762⟩,⟨⟨Z526,Z5473,Z526,Z526⟩,(R Z1920 u69 69),(R u63 Z2830 63),Z4877⟩,⟨⟨(R u65 Z849 65),Z5844,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2131,Z3351,(R Z5037 u14 14)⟩,⟨⟨(R Z1070 u69 69),(R (R (R Z7442 u16 16) u24 24) u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2286 100),Z3866,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5213 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),(R Z7599 u31 31),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 Z2413 63),(R Z4086 u14 14)⟩,⟨⟨(R u71 Z365 71),(R Z5363 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u100 Z1752 100),(R Z2660 u116 116),(R Z4789 u26 26)⟩,⟨⟨(R Z625 u29 29),Z5740,(R Z625 u29 29),(R Z625 u29 29)⟩,(R u7 Z1992 7),(R u118 Z2907 118),(R Z4912 u14 14)⟩,⟨⟨Z913,Z6805,Z913,Z913⟩,Z2216,Z3713,(R Z5082 u26 26)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5262 u22 22),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1384,(R Z7724 u24 24),Z1384,Z1384⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z4342⟩,⟨⟨(R u74 Z469 74),(R Z5384 u26 26),(R u74 Z469 74),(R u74 Z469 74)⟩,Z1808,(R Z2691 u36 36),Z4809⟩,⟨⟨(R u7 Z720 7),Z5774,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z2057 100),(R u63 (R u57 Z3029 57) 63),(R (R Z4937 u14 14) u26 26)⟩,⟨⟨Z969,Z7031,Z969,Z969⟩,Z2241,Z3776,Z5144⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5282 u22 22),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1487,(R Z7787 u31 31),Z1487,Z1487⟩,(R u121 Z2535 121),(R Z4745 u14 14)⟩,⟨⟨(R u74 Z488 74),(R Z5405 u26 26),(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R u100 Z1869 100) u116 116),(R u126 (R u118 Z2806 118) 126),Z4863⟩,⟨⟨Z797,Z5808,Z797,Z797⟩,(R u57 Z2086 57),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4962 u14 14)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z7268,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2273 100),Z3827,Z5165⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5310 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),(R Z7830 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u118 Z2605 118),Z4766⟩,⟨⟨Z540,Z5494,Z540,Z540⟩,Z1924,Z2855,Z4883⟩,⟨⟨Z864,Z5854,Z864,Z864⟩,(R (R Z2160 u10 10) u58 58),Z3382,(R Z5048 u14 14)⟩,⟨⟨Z1108,(R (R Z7457 u16 16) u31 31),Z1108,Z1108⟩,Z2295,Z3881,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5220 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1220,Z7615,Z1220,Z1220⟩,Z2431,Z4162⟩,⟨⟨(R u71 Z369 71),(R Z5369 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1765,(R Z2664 u116 116),(R Z4793 u26 26)⟩,⟨⟨Z632,Z5750,Z632,Z632⟩,(R u71 Z2010 71),(R (R Z2929 u116 116) u128 128),(R Z4919 u14 14)⟩,⟨⟨Z945,Z6817,Z945,Z945⟩,Z2224,Z3733,(R Z5086 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5268 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z7730 u24 24) u116 116),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2487,Z4570⟩,⟨⟨(R u74 Z476 74),(R Z5388 u26 26),(R u74 Z476 74),(R u74 Z476 74)⟩,(R u100 Z1848 100),(R (R Z2741 u54 54) u61 61),(R Z4817 u29 29)⟩,⟨⟨(R u71 Z739 71),Z5781,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2064,(R u57 Z3034 57),(R (R Z4943 u14 14) u26 26)⟩,⟨⟨Z974,(R Z7198 u16 16),Z974,Z974⟩,Z2246,Z3784,Z5151⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5287 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1590,(R (R Z7792 u31 31) u116 116),Z1590,Z1590⟩,(R u121 Z2544 121),(R Z4752 u26 26)⟩,⟨⟨(R u74 Z492 74),(R Z5413 u26 26),(R u74 Z492 74),(R u74 Z492 74)⟩,Z1897,(R u126 (R u118 Z2813 118) 126),Z4868⟩,⟨⟨Z806,Z5817,Z806,Z806⟩,(R u121 Z2115 121),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R Z4969 u14 14) u29 29)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z7373,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u100 Z2277 100),Z3831,Z5173⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5319 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1701 65),(R Z7849 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2620,(R Z4774 u22 22)⟩,⟨⟨Z546,Z5506,Z546,Z546⟩,(R (R Z1945 u46 46) u54 54),Z2864,Z4887⟩,⟨⟨Z895,Z5864,Z895,Z895⟩,(R u74 Z2171 74),Z3427,(R (R Z5057 u22 22) u26 26)⟩,⟨⟨(R u118 Z1115 118),(R (R Z7472 u16 16) u116 116),(R u118 Z1115 118),(R u118 Z1115 118)⟩,(R (R Z2319 u46 46) u61 61),Z3885,(R (R Z5197 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5230 u22 22) u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1229 u96 96),Z7631,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2440,(R Z4246 u22 22)⟩,⟨⟨(R u1 Z398 1),(R Z5375 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1791,Z2670,(R Z4797 u26 26)⟩,⟨⟨(R Z647 u69 69),Z5757,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u71 Z2018 71),(R u121 Z2955 121),(R (R Z4926 u14 14) u22 22)⟩,⟨⟨Z952,(R Z6855 u31 31),Z952,Z952⟩,Z2230,Z3739,Z5096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5272 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7773 u31 31),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R Z2503 u110 110) u128 128),Z4602⟩,⟨⟨(R u74 Z480 74),(R Z5395 u26 26),(R u74 Z480 74),(R u74 Z480 74)⟩,(R u100 Z1855 100),(R u118 Z2752 118),Z4850⟩,⟨⟨(R u71 Z746 71),Z5791,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2070,(R u121 Z3058 121),(R (R Z4947 u14 14) u26 26)⟩,⟨⟨(R u28 Z984 28),Z7223,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2254,Z3799,Z5155⟩⟩,⟨⟨⟨Z287,(R Z5292 u22 22),Z287,Z287⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z7796 u31 31) u116 116),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u121 Z2551 121),Z4758⟩,⟨⟨Z515,Z5466,Z515,Z515⟩,Z1908,(R u118 Z2821 118),Z4872⟩,⟨⟨(R Z810 u96 96),Z5826,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u121 Z2123 121),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4977 u14 14) u29 29)⟩,⟨⟨Z1056,(R (R (R Z7435 u16 16) u24 24) u31 31),Z1056,Z1056⟩,(R u100 Z2282 100),Z3860,Z5178⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5323 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1712,Z2635,(R Z4778 u22 22)⟩,⟨⟨(R u74 Z573 74),(R Z5552 u29 29),(R u74 Z573 74),(R u74 Z573 74)⟩,(R u118 Z1960 118),(R Z2876 u127 127),Z4894⟩,⟨⟨Z903,Z6757,Z903,Z903⟩,Z2194,Z3647,(R Z5070 u22 22)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7486 u16 16) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2342 u110 110) u125 125),Z3990,(R (R Z5201 u22 22) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5206 u22 22) u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),(R (R Z7579 u24 24) u31 31),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2402,(R (R Z4058 u14 14) u26 26)⟩,⟨⟨(R u71 Z361 71),(R (R Z5336 u26 26) u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u100 Z1749 100),Z2657,(R Z4784 u26 26)⟩,⟨⟨(R u74 Z587 74),Z5730,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u7 Z1984 7),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z4904 u14 14) u22 22)⟩,⟨⟨Z908,(R (R Z6791 u16 16) u116 116),Z908,Z908⟩,Z2212,Z3708,(R Z5078 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5259 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z7717 u24 24),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,(R Z2453 u127 127),(R Z4306 u26 26)⟩,⟨⟨(R u65 Z428 65),(R Z5380 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u100 Z1797 100),Z2679,Z4806⟩,⟨⟨(R u74 Z689 74),Z5769,(R u74 Z689 74),(R u74 Z689 74)⟩,Z2024,(R u63 (R u57 Z3019 57) 63),(R (R Z4933 u14 14) u22 22)⟩,⟨⟨Z966,(R Z7005 u31 31),Z966,Z966⟩,Z2238,Z3762,Z5138⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5278 u22 22),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z7781 u31 31),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u57 Z2509 57),(R Z4733 u14 14)⟩,⟨⟨(R u74 Z485 74),(R Z5401 u26 26),(R u74 Z485 74),(R u74 Z485 74)⟩,(R u100 Z1866 100),(R Z2771 u125 125),Z4859⟩,⟨⟨Z788,Z5799,Z788,Z788⟩,Z2076,(R u28 Z3080 28),(R Z4956 u14 14)⟩,⟨⟨Z999,(R Z7262 u31 31),Z999,Z999⟩,(R u100 Z2270 100),Z3808,Z5161⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5304 u22 22),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u1 Z1672 1),Z7818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2585 u54 54) u58 58),Z4763⟩,⟨⟨Z529,Z5479,Z529,Z529⟩,(R Z1921 u69 69),Z2832,Z4878⟩,⟨⟨(R u65 Z853 65),Z5845,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2136,Z3353,(R Z5042 u14 14)⟩,⟨⟨(R Z1072 u69 69),(R (R Z7443 u16 16) u24 24),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2287,Z3868,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5214 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1209,(R Z7601 u31 31),Z1209,Z1209⟩,Z2423,(R Z4114 u14 14)⟩,⟨⟨(R u71 Z366 71),(R Z5364 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u100 Z1753 100),(R Z2661 u116 116),(R Z4790 u26 26)⟩,⟨⟨Z628,Z5741,Z628,Z628⟩,(R u7 Z1995 7),(R u118 Z2908 118),(R Z4915 u14 14)⟩,⟨⟨Z914,(R Z6807 u24 24),Z914,Z914⟩,Z2219,Z3716,(R Z5083 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5263 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1386,(R Z7726 u24 24),Z1386,Z1386⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z4350⟩,⟨⟨(R u74 Z470 74),(R Z5385 u26 26),(R u74 Z470 74),(R u74 Z470 74)⟩,Z1817,Z2719,Z4810⟩,⟨⟨(R u7 Z723 7),Z5776,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2058,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨Z970,(R Z7189 u16 16),Z970,Z970⟩,Z2242,Z3778,Z5146⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5283 u22 22),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z7788 u31 31),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u121 Z2538 121),(R Z4748 u14 14)⟩,⟨⟨(R u74 Z489 74),(R Z5406 u26 26),(R u74 Z489 74),(R u74 Z489 74)⟩,(R (R u100 Z1870 100) u116 116),(R u126 (R u118 Z2807 118) 126),Z4864⟩,⟨⟨Z799,Z5809,Z799,Z799⟩,(R u57 Z2089 57),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z4963 u14 14)⟩,⟨⟨(R Z1019 u116 116),Z7287,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2274,Z3828,Z5169⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5316 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1695 65),Z7831,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4768 u22 22) u26 26)⟩,⟨⟨Z541,Z5497,Z541,Z541⟩,Z1925,Z2857,Z4884⟩,⟨⟨Z891,Z5855,Z891,Z891⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3385,(R Z5049 u14 14)⟩,⟨⟨(R u118 Z1109 118),(R (R (R Z7459 u16 16) u31 31) u116 116),(R u118 Z1109 118),(R u118 Z1109 118)⟩,Z2310,Z3882,Z5190⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5224 u22 22) u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1221,Z7624,Z1221,Z1221⟩,Z2432,Z4182⟩,⟨⟨(R u71 Z370 71),(R Z5370 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1787 u36 36),Z2665,(R Z4794 u26 26)⟩,⟨⟨Z635,Z5754,Z635,Z635⟩,(R u71 Z2012 71),(R u57 Z2939 57),(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨⟨Z947,(R Z6836 u24 24),Z947,Z947⟩,Z2225,Z3735,Z5093⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5269 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z7731 u24 24),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2489,Z4582⟩,⟨⟨(R u74 Z477 74),(R Z5390 u26 26),(R u74 Z477 74),(R u74 Z477 74)⟩,(R u100 Z1849 100),(R (R Z2744 u54 54) u61 61),(R Z4820 u29 29)⟩,⟨⟨(R u71 Z740 71),Z5784,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z2067 100),(R u121 Z3046 121),(R (R Z4944 u14 14) u26 26)⟩,⟨⟨(R u28 Z978 28),(R Z7199 u16 16),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2248,Z3786,Z5152⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5288 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1591,(R Z7793 u31 31),Z1591,Z1591⟩,(R u121 Z2547 121),Z4753⟩,⟨⟨Z493,(R Z5415 u26 26),Z493,Z493⟩,Z1899,(R u126 (R u118 Z2815 118) 126),Z4869⟩,⟨⟨(R Z807 u96 96),Z5818,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u121 Z2117 121),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4973 u14 14) u29 29)⟩,⟨⟨Z1023,Z7392,Z1023,Z1023⟩,Z2278,Z3854,Z5174⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5320 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1703 65),(R Z7851 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2623,(R Z4775 u22 22)⟩,⟨⟨(R u28 Z554 28),(R Z5540 u29 29),(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1949 u46 46) u54 54),(R Z2872 u127 127),Z4889⟩,⟨⟨Z899,Z5866,Z899,Z899⟩,(R u74 Z2177 74),Z3443,(R Z5058 u22 22)⟩,⟨⟨(R Z1123 u94 94),(R (R Z7481 u16 16) u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3978,(R (R Z5198 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5231 u22 22) u29 29),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1230 u96 96),(R Z7632 u116 116),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2448 u127 127),(R Z4254 u26 26)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5376 u26 26),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u100 Z1792 100),Z2671,Z4802⟩,⟨⟨(R Z651 u69 69),Z5758,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u71 Z2019 71),(R u121 Z2956 121),(R (R Z4927 u14 14) u22 22)⟩,⟨⟨Z954,Z6866,Z954,Z954⟩,Z2232,Z3752,Z5097⟩⟩,⟨⟨⟨Z162,(R Z5273 u22 22),Z162,Z162⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z7774 u31 31) u116 116),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R Z2504 u110 110) u128 128),Z4614⟩,⟨⟨(R u74 Z481 74),(R Z5397 u26 26),(R u74 Z481 74),(R u74 Z481 74)⟩,(R u100 Z1857 100),(R u118 Z2755 118),Z4851⟩,⟨⟨(R u71 Z748 71),Z5793,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2071,(R u121 Z3059 121),(R (R Z4948 u14 14) u26 26)⟩,⟨⟨(R u28 Z985 28),Z7224,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2255,Z3801,Z5157⟩⟩,⟨⟨⟨Z288,(R Z5294 u22 22),Z288,Z288⟩,⟨(R (R Z1604 u96 96) u127 127),Z7799,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2556,Z4759⟩,⟨⟨Z517,Z5467,Z517,Z517⟩,Z1909,Z2825,Z4873⟩,⟨⟨(R u65 Z840 65),Z5833,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2125 121),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z5015 u14 14)⟩,⟨⟨Z1058,(R (R Z7437 u16 16) u24 24),Z1058,Z1058⟩,(R u100 Z2283 100),Z3861,Z5179⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5324 u26 26),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1729,Z2651,(R Z4779 u22 22)⟩,⟨⟨(R u74 Z574 74),(R Z5575 u29 29),(R u74 Z574 74),(R u74 Z574 74)⟩,(R u118 Z1962 118),(R Z2877 u127 127),Z4895⟩,⟨⟨Z904,Z6761,Z904,Z904⟩,Z2196,Z3649,(R Z5071 u22 22)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7488 u16 16) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2344 u110 110) u125 125),Z4014,(R (R Z5202 u22 22) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5208 u22 22) u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R (R Z7586 u24 24) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u63 Z2404 63),(R Z4062 u14 14)⟩,⟨⟨(R u71 Z363 71),(R (R Z5337 u26 26) u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u100 Z1750 100),Z2658,(R (R Z4785 u26 26) u29 29)⟩,⟨⟨(R Z597 u92 92),Z5736,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u7 Z1986 7),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R Z4905 u14 14) u26 26)⟩,⟨⟨Z910,Z6793,Z910,Z910⟩,Z2213,Z3710,(R Z5079 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5260 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z7722 u24 24),Z1341,Z1341⟩,Z2454,Z4330⟩,⟨⟨(R u65 Z431 65),(R Z5382 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u100 Z1799 100),Z2681,Z4807⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5771,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z2030,(R u57 Z3020 57),(R (R Z4934 u14 14) u22 22)⟩,⟨⟨Z967,(R Z7006 u31 31),Z967,Z967⟩,Z2239,Z3763,Z5140⟩⟩,⟨⟨⟨Z184,(R Z5280 u22 22),Z184,Z184⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z7783 u31 31),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u57 Z2512 57),(R (R Z4734 u14 14) u22 22)⟩,⟨⟨(R u74 Z486 74),(R Z5403 u26 26),(R u74 Z486 74),(R u74 Z486 74)⟩,(R (R u100 Z1867 100) u116 116),(R u126 (R u118 Z2800 118) 126),Z4861⟩,⟨⟨Z791,Z5800,Z791,Z791⟩,Z2080,(R u28 Z3091 28),(R Z4959 u14 14)⟩,⟨⟨Z1002,(R (R Z7263 u31 31) u116 116),Z1002,Z1002⟩,Z2271,Z3823,Z5162⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5305 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1689 65),Z7820,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2586 u54 54) u58 58),Z4764⟩,⟨⟨Z535,Z5486,Z535,Z535⟩,(R Z1922 u69 69),(R u63 Z2836 63),Z4880⟩,⟨⟨(R u65 Z856 65),Z5848,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2157 u46 46) u58 58),Z3372,(R Z5044 u14 14)⟩,⟨⟨(R Z1074 u69 69),(R (R Z7453 u16 16) u31 31),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u100 Z2288 100),Z3875,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5215 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1212,(R Z7602 u31 31),Z1212,Z1212⟩,Z2428,Z4130⟩,⟨⟨(R u71 Z367 71),(R Z5366 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u100 Z1754 100),(R Z2662 u116 116),(R Z4791 u26 26)⟩,⟨⟨Z629,Z5744,Z629,Z629⟩,(R u7 Z1996 7),Z2914,(R Z4916 u14 14)⟩,⟨⟨Z915,Z6815,Z915,Z915⟩,Z2221,Z3719,(R Z5084 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5265 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z7728 u24 24) u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R (R Z2479 u16 16) u64 64),Z4554⟩,⟨⟨(R u74 Z472 74),(R Z5386 u26 26),(R u74 Z472 74),(R u74 Z472 74)⟩,(R u100 Z1845 100),Z2735,Z4811⟩,⟨⟨(R u71 Z733 71),Z5777,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z2061 100),(R u63 (R u57 Z3031 57) 63),(R (R Z4941 u14 14) u26 26)⟩,⟨⟨(R u28 Z972 28),(R (R Z7191 u16 16) u24 24),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2243,Z3780,Z5148⟩⟩,⟨⟨⟨Z188,(R Z5285 u22 22),Z188,Z188⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z7789 u31 31) u116 116),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R u121 Z2541 121),(R Z4749 u14 14)⟩,⟨⟨(R u74 Z490 74),(R Z5409 u26 26),(R u74 Z490 74),(R u74 Z490 74)⟩,Z1871,(R u126 (R u118 Z2809 118) 126),Z4865⟩,⟨⟨Z802,Z5812,Z802,Z802⟩,(R u57 Z2095 57),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z4964 u14 14)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R (R Z7368 u31 31) u116 116),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2275,Z3829,Z5170⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5317 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1698 65),Z7834,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,(R (R Z4770 u22 22) u29 29)⟩,⟨⟨Z543,Z5501,Z543,Z543⟩,Z1928,Z2858,Z4885⟩,⟨⟨Z892,Z5858,Z892,Z892⟩,(R (R (R Z2162 u10 10) u46 46) u58 58),Z3422,(R Z5052 u14 14)⟩,⟨⟨(R u118 Z1112 118),(R (R Z7460 u16 16) u31 31),(R u118 Z1112 118),(R u118 Z1112 118)⟩,(R (R Z2316 u46 46) u61 61),Z3883,(R (R Z5193 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5225 u22 22) u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1224,Z7627,Z1224,Z1224⟩,Z2434,(R Z4210 u22 22)⟩,⟨⟨Z386,(R Z5371 u26 26),Z386,Z386⟩,(R Z1788 u36 36),Z2667,(R Z4795 u26 26)⟩,⟨⟨Z641,Z5755,Z641,Z641⟩,(R u71 Z2013 71),(R u57 Z2940 57),(R (R Z4922 u14 14) u22 22)⟩,⟨⟨Z948,(R (R Z6837 u24 24) u116 116),Z948,Z948⟩,Z2226,Z3737,Z5094⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5270 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1393 u89 89),(R (R Z7732 u24 24) u116 116),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2498,Z4590⟩,⟨⟨(R u74 Z478 74),(R Z5393 u26 26),(R u74 Z478 74),(R u74 Z478 74)⟩,(R u100 Z1851 100),(R u118 Z2748 118),(R Z4824 u29 29)⟩,⟨⟨(R u71 Z742 71),Z5786,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z2068 100),(R u121 Z3047 121),(R (R Z4945 u14 14) u26 26)⟩,⟨⟨(R u28 Z979 28),(R (R Z7200 u16 16) u116 116),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2249,Z3787,Z5153⟩⟩,⟨⟨⟨Z247,(R Z5289 u22 22),Z247,Z247⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z7794 u31 31) u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u121 Z2548 121),(R Z4754 u29 29)⟩,⟨⟨Z503,Z5462,Z503,Z503⟩,Z1902,(R u126 (R u118 Z2816 118) 126),Z4870⟩,⟨⟨(R Z808 u96 96),Z5820,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u121 Z2119 121),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4974 u14 14) u29 29)⟩,⟨⟨Z1051,(R Z7419 u16 16),Z1051,Z1051⟩,(R u100 Z2279 100),Z3858,Z5175⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5321 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1704 65),(R Z7852 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,(R Z4776 u22 22)⟩,⟨⟨(R u28 Z556 28),(R Z5542 u29 29),(R u28 Z556 28),(R u28 Z556 28)⟩,Z1951,(R Z2873 u127 127),Z4891⟩,⟨⟨Z901,Z5869,Z901,Z901⟩,(R (R Z2183 u110 110) u122 122),Z3644,(R (R Z5059 u22 22) u29 29)⟩,⟨⟨Z1129,(R Z7483 u16 16),Z1129,Z1129⟩,Z2334,(R Z3982 u22 22),(R (R Z5199 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5232 u22 22) u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1232 u96 96),(R (R Z7658 u31 31) u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2450 u127 127),(R Z4278 u26 26)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5377 u26 26),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u100 Z1793 100),Z2673,Z4803⟩,⟨⟨(R u74 Z679 74),Z5759,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u71 Z2021 71),(R u121 Z2961 121),(R (R Z4928 u14 14) u22 22)⟩,⟨⟨Z958,Z6878,Z958,Z958⟩,Z2233,Z3756,Z5099⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5274 u22 22),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z1403 28),(R Z7778 u31 31),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2505 u128 128),Z4650⟩,⟨⟨(R u74 Z482 74),(R Z5398 u26 26),(R u74 Z482 74),(R u74 Z482 74)⟩,(R u100 Z1859 100),Z2757,Z4852⟩,⟨⟨(R u71 Z749 71),Z5794,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z2073 100),(R u121 Z3060 121),(R (R Z4949 u14 14) u26 26)⟩,⟨⟨Z986,(R Z7258 u31 31),Z986,Z986⟩,Z2258,Z3803,Z5158⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5295 u22 22),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1605 u127 127),Z7804,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2560,Z4760⟩,⟨⟨Z522,Z5470,Z522,Z522⟩,Z1914,Z2826,Z4874⟩,⟨⟨(R u65 Z843 65),Z5835,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2126 121),Z3335,(R Z5023 u14 14)⟩,⟨⟨Z1064,(R (R Z7439 u16 16) u24 24),Z1064,Z1064⟩,Z2284,Z3862,Z5180⟩⟩,⟨⟨⟨Z334,(R Z5325 u26 26),Z334,Z334⟩,(R u100 Z1739 100),Z2652,(R Z4780 u22 22)⟩,⟨⟨(R u74 Z576 74),(R Z5584 u29 29),(R u74 Z576 74),(R u74 Z576 74)⟩,(R u118 Z1966 118),Z2878,Z4896⟩,⟨⟨Z905,(R (R Z6784 u16 16) u31 31),Z905,Z905⟩,Z2198,Z3665,(R Z5073 u26 26)⟩,⟨⟨(R u71 Z1165 71),(R Z7499 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2345 u110 110) u125 125),Z4018,(R (R Z5203 u22 22) u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21710 ok21710)
