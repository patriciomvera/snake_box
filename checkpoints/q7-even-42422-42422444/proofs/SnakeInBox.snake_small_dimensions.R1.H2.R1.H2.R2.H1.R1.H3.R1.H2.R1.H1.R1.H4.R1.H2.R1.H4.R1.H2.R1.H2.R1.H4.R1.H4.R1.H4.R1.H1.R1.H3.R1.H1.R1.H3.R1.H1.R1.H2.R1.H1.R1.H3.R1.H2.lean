import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24889 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117009264881107028) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 1116991671687888948) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480325) (lf 1103503963892465676) (lf 15906480325) (lf 15906480325)) (node (lf 8523800663) (lf 909808495569223700) (lf 8523800663) (lf 8523800663))) (node (node (lf 352267) (lf 9150449837458353291292) (lf 352267) (lf 352267)) (node (lf 62125695672337) (lf 112158642372662) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070629994644) (lf 6493884492663606050824) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326235) (lf 972878680487821344) (lf 3326235) (lf 3326235))) (node (node (lf 7748434236364146507923) (lf 14362001462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 7896161336625625464904) (lf 16644571321) (lf 16644571321)) (node (lf 14967070935) (lf 7305703361494888349704) (lf 14967070935) (lf 14967070935)) (node (lf 3408215) (lf 8781560015069509140550) (lf 3408215) (lf 3408215))) (node (node (lf 1286173) (lf 16107044970) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 1080980467258097748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 6789149493632830849036) (lf 66527500738633) (lf 66527500738633)) (lf 442379))) (node (node (node (lf 1204359) (lf 1117019160485757030) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 8486421107193269551156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 134701985955872) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 738672809240461334) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7527046280383705464964) (lf 8412670146501176623132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 125352782102582) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631495) (lf 666607518621007880) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162411) (lf 6789194542823244169252) (lf 3162411) (lf 3162411))) (node (node (lf 954862087519248530) (lf 136352327729216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575599) (lf 9150611991234194735176) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 2214846491) (lf 94565113970732) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 1080981566769725526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 5682272796012252938260) (lf 62129856929895) (lf 62129856929895)) (lf 16107266160))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 8412697181293080428596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646737) (lf 1103483074916057126) (lf 1646737) (lf 1646737)) (node (lf 3227907) (lf 8781478923887937257494) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 9150666010240467468316) (lf 1302663) (lf 1302663)) (node (lf 1387139475112755220) (lf 900825487046672448) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5973385289) (lf 8781325793804024987656) (lf 5973385289) (lf 5973385289)) (node (lf 3473717) (lf 8781478932684030279718) (lf 3473717) (lf 3473717))) (node (node (lf 2214780937) (lf 136353133035596) (lf 2214780937) (lf 2214780937)) (node (lf 6644359235) (lf 963882478899740748) (lf 6644359235) (lf 6644359235)) (node (lf 1099004218327990436) (lf 6272559594774731063308) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935)) (node (node (lf 2214846493) (lf 7822338316140471222316) (lf 2214846493) (lf 2214846493)) (node (lf 13490512069) (lf 125352782151780) (lf 13490512069) (lf 13490512069)) (node (lf 7584161841) (lf 7969687075554907602964) (lf 7584161841) (lf 7584161841)) (lf 98965375664180))) (node (node (node (lf 319495) (lf 8043591149838238384156) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1080962875072053300) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1103500669115629636) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 891797393312579610) (lf 3244303) (lf 3244303))) (node (node (lf 1187981) (lf 105565196386356) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 9150611986836148224064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224275530) (lf 7231862342004387381256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408201) (lf 7305766438277950718008) (lf 3408201) (lf 3408201))) (node (node (lf 10330573028833030750228) (lf 14362329174) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 6789095450437302304780) (lf 131407143297191) (lf 131407143297191)) (lf 109960223064075)) (node (node (lf 12013887651) (lf 981879285223211052) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1103472077786349576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 7969732111551181389844) (lf 2023651) (lf 2023651)) (lf 963880280480464968)))) (node (node (node (node (lf 286731) (lf 1080981567373705302) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8043645206227906461748) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1103472078591655956) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 738672804677025814) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400971) (lf 7896107269240841109532) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 1117009263874179126) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 5534689829625983565832) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522845) (lf 891820483057057824) (lf 3522845) (lf 3522845))) (node (node (lf 5704687637) (lf 868406) (lf 5704687637) (lf 5704687637)) (node (lf 12013887643) (lf 954873080621727816) (lf 12013887643) (lf 12013887643)) (node (lf 14967038111) (lf 7231952413996934955016) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 1071965570348154950) (lf 3359067) (lf 3359067))) (node (node (lf 18143888187405) (lf 16107159664) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 6789194529629104635916) (lf 61030076604459) (lf 61030076604459)) (lf 13690830859))) (node (node (node (lf 1335435) (lf 1117024658043895920) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 918833288486420532) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 134703730999328) (lf 16040845519) (lf 16040845519)) (node (lf 1999084) (lf 7231889371298733047830) (lf 1999084) (lf 1999084))) (node (node (lf 647185) (lf 9150539909450900865052) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 126452293746742) (lf 3557187603) (lf 3557187603)) (node (lf 8191327264458147414166) (lf 6051207670890045292552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440941) (lf 7969822192339821985828) (lf 3440941) (lf 3440941))) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 9150620998433449492552) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264581) (lf 8781541966586139164680) (lf 57731139264581) (lf 57731139264581)) (lf 3457383)) (node (node (lf 2080595991) (lf 7379562415175108132908) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 8855473103149164445786) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 6789077440436839301140) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1032203))) (node (node (node (lf 10000343173) (lf 10469851164) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 9150566944242804670516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1103483075587145776) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7969876227838769135638) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 105564659515436) (lf 1695903) (lf 1695903)) (node (lf 101716973625493) (lf 7896161332227578953792) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 7453178234893030866952) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408183) (lf 8781559997477323096102) (lf 3408183) (lf 3408183))) (node (node (lf 5972877321) (lf 125358553464916) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 57731273482279) (lf 7231790286609372577804) (lf 57731273482279) (lf 57731273482279)) (lf 3424627)) (node (node (lf 2617548835) (lf 9150503889449974857772) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 1117019159479009382) (lf 13490512009) (lf 13490512009)) (node (lf 132507124990128) (lf 747678904554356756) (lf 132507124990128) (lf 132507124990128)) (lf 136348502523958))) (node (node (node (lf 1368199) (lf 8855247889082935050268) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 981890277923356726) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 134703462809670) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227925) (lf 828752495148040224) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 1116998268758081600) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 6272640657369000624136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375437) (lf 8781541992974418231352) (lf 3375437) (lf 3375437))) (node (node (lf 85232590831888008332066826) (lf 131956025983066) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 8855419056655101018196) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 7969687071156861091852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 774704906874748956)) (node (node (lf 29140078338083) (lf 1026915281496997932) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982089117834) (lf 1103489669972656136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 7969741118750436147220) (lf 1859763) (lf 1859763)) (lf 1026930675263766600)))) (node (node (node (node (lf 548899) (lf 1117012563415990362) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 7822320306140008218676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 134700107366420) (lf 6375989319) (lf 6375989319)) (node (lf 136356019618006) (lf 882787994900365334) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 80999653353768227677749252) (lf 900805695837372444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 1117010363385823286) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511405016791359471638) (lf 6272559592575707807752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277089) (lf 972886377069330464) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670547) (lf 109964048269376) (lf 117108525670547) (lf 117108525670547)) (node (lf 11946770586) (lf 963880279876485192) (lf 11946770586) (lf 11946770586)) (node (lf 1827033) (lf 828737105206640648) (lf 1827033) (lf 1827033)) (lf 3162463)) (node (node (lf 1279039888305586188) (lf 7822230229749414133804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217785703672605851654) (lf 1035945569153761366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 7453313345080875483148) (lf 16175177957) (lf 16175177957)) (lf 15301927012))) (node (node (node (lf 1597603) (lf 136348502573176) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 954862084163272756) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932169) (lf 1103483074781839396) (lf 16174932169) (lf 16174932169)) (node (lf 1040505) (lf 7969786155846221561878) (lf 1040505) (lf 1040505))) (node (node (lf 1187979) (lf 9150566931048665137180) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 1117024657037197366) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 6789077433839769534472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178801) (lf 6789167522324991524902) (lf 3178801) (lf 3178801))) (node (node (lf 86871553228934) (lf 131954818023496) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953567416) (lf 1080973870188331080) (lf 12953567416) (lf 12953567416)) (node (lf 1603336999258325028) (lf 8781623031379431981064) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359083)) (node (node (lf 6375596055) (lf 864785694911365164) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 119855224012890) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957436235950) (lf 8191029990041315360788) (lf 131957436235950) (lf 131957436235950)) (lf 918828887084204043))) (node (node (node (lf 11074117765) (lf 6641602571436743295004) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855464075059188760628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1103500667773452336) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 891795196571336726) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 117659287601196) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296204436) (lf 963875880487796800) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136903762043081) (lf 828737101985218568) (lf 136903762043081) (lf 136903762043081)) (node (lf 3547567) (lf 7453313361573549899818) (lf 3547567) (lf 3547567))) (node (node (lf 5972959253) (lf 136353669906516) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 112158642618444) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 8191020978444014092300) (lf 56631493189671) (lf 56631493189671)) (lf 3408249)) (node (node (lf 6644097059) (lf 8855392013067104190508) (lf 6644097059) (lf 6644097059)) (node (lf 14564270217) (lf 1117024657037197418) (lf 14564270217) (lf 14564270217)) (node (lf 811091) (lf 891794094777696276) (lf 811091) (lf 811091)) (lf 1035933476472012864))) (node (node (node (lf 9740205138888510980100) (lf 954848888547098652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 109958276907062) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 134704670769240) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 90166933094432) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 12080463924) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 1116998269160849472) (lf 4362543157) (lf 4362543157)) (node (lf 122060489179290) (lf 7969741112153366380552) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539277) (lf 1071957873766760504) (lf 3539277) (lf 3539277))) (node (node (lf 10671595675) (lf 15301689444) (lf 10671595675) (lf 10671595675)) (node (lf 117111478853765) (lf 9150611997831264501844) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243941) (lf 891789696731185164) (lf 62129454243941) (lf 62129454243941)) (lf 1035913685531148316)) (node (node (lf 125905692565667) (lf 9150666019036560490540) (lf 125905692565667) (lf 125905692565667)) (node (lf 182524098199564) (lf 1103503963624030216) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007269) (lf 8191183112428646236180) (lf 2007269) (lf 2007269)) (lf 954875280248963148)))) (node (node (node (node (lf 1204357) (lf 1080989262411497483) (lf 1204357) (lf 1204357)) (node (lf 126455515504774) (lf 9150485879449511854132) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695943) (lf 1103489670912180246) (lf 1695943) (lf 1695943)) (node (lf 66527500640313) (lf 82470351667222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 112710479126669) (lf 9150503880653881835548) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564880044) (lf 1117012562409111606) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881991) (lf 7305577260705321746440) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227943) (lf 6789167521225479897124) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956063) (lf 981894678385999944) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 10537353356) (lf 9150395803058917769260) (lf 10537353356) (lf 10537353356)) (node (lf 127007486189767) (lf 1080981565830152278) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 7305793435686459179020) (lf 15906676909) (lf 15906676909)) (lf 15436177510))) (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8043744285419708792884) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 1103500666968145956) (lf 1974477) (lf 1974477)) (node (lf 991297) (lf 7305739397988488773654) (lf 991297) (lf 991297))) (node (node (lf 1695889) (lf 1026906485403975708) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 7896107289032050409536) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5973401685) (lf 7453160220494521352200) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 7305739406784581795878) (lf 3309873) (lf 3309873))) (node (node (lf 2214780949) (lf 117661435084876) (lf 2214780949) (lf 2214780949)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 5682263784414951669772) (lf 125909316706469) (lf 125909316706469)) (lf 3506539)) (node (node (lf 14966579355) (lf 900814490588217388) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 1035953265735155812) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 6789095454835348815892) (lf 131407076245678) (lf 131407076245678)) (lf 900818890580885556))) (node (node (node (lf 13221798021) (lf 774704904928591900) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 9150620987438333214772) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1103490772705525816) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 8781623039076013375510) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 131952938975276) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 8855419045659984740416) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 972852292208558088) (lf 16711885001) (lf 16711885001)) (node (lf 3227975) (lf 1071950177185366058) (lf 3227975) (lf 3227975))) (node (node (lf 3825475593) (lf 126458199326806) (lf 3825475593) (lf 3825475593)) (node (lf 1613893) (lf 8043744303011894837332) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 7231799293808627335180) (lf 131407143526567) (lf 131407143526567)) (lf 3187075)) (node (node (lf 15235063971) (lf 8855401020266358947884) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1103458883646619656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1071938082556870676) (lf 2023669) (lf 2023669)) (lf 105561572507659))) (node (node (node (lf 109960357789828) (lf 1080949679992520732) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 954875276826345526) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 5460866824533992112136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195163) (lf 855785088431357984) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 12885426230) (lf 12013723795) (lf 12013723795)) (node (lf 12886417588) (lf 918844282260521032) (lf 12886417588) (lf 12886417588)) (node (lf 69825364451415) (lf 7231889363602151653384) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473749) (lf 972885278631592004) (lf 3473749) (lf 3473749))) (node (node (lf 14698127515) (lf 15435907174) (lf 14698127515) (lf 14698127515)) (node (lf 125907840311429) (lf 1080980466318524500) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 6789140486433576091660) (lf 62129454243913) (lf 62129454243913)) (lf 12080701492)) (node (node (lf 125905692565637) (lf 963869282075590708) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480331) (lf 1103472078054785036) (lf 15906480331) (lf 15906480331)) (node (lf 8523817079) (lf 7453376399873705295892) (lf 8523817079) (lf 8523817079)) (lf 112157300195339))))) (node (node (node (node (node (lf 286725) (lf 116557293273172) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 98964502659124) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931085) (lf 134699570495500) (lf 13758931085) (lf 13758931085)) (node (lf 8523800631) (lf 972858890352525332) (lf 8523800631) (lf 8523800631))) (node (node (lf 614411) (lf 864776898818342940) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 1026937269984591926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 3440925) (lf 999900278654697504) (lf 3440925) (lf 3440925))) (node (node (lf 1220629) (lf 14630469686) (lf 1220629) (lf 1220629)) (node (lf 136352328261812) (lf 954873079279550536) (lf 136352328261812) (lf 136352328261812)) (node (lf 14967070927) (lf 7969786148149640167432) (lf 14967070927) (lf 14967070927)) (node (lf 3424599) (lf 972886378143219782) (lf 3424599) (lf 3424599))) (node (node (lf 18143888236565) (lf 16643981418) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1117009264277127252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 6789167508031340363788) (lf 66528037642313) (lf 66528037642313)) (lf 12885426187))) (node (node (node (lf 1335431) (lf 131948912394251) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 918833287144243252) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 134702522892320) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521802424) (lf 6789149499130388987926) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980976582794) (lf 8486457122796149047324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 126450951569462) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 8781316786604770230280) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195179) (lf 7969786163542802956324) (lf 3195179) (lf 3195179))) (node (node (lf 954862087049461892) (lf 12885934144) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 1026930674659786824) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 7969885227341442498568) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 2214846487) (lf 1080958476085542956) (lf 2214846487) (lf 2214846487)) (node (lf 8486466154191170060422) (lf 1117010363788755030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574827) (lf 675621310113693716) (lf 69826572574827) (lf 69826572574827)) (lf 16643981323))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174882961) (lf 1103489671985922086) (lf 16174882961) (lf 16174882961)) (node (lf 3252619) (lf 7305766419586253045782) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 1080949680932519964) (lf 1433735) (lf 1433735)) (node (lf 101716973740197) (lf 7896125303430559924288) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901717) (lf 693629111553441800) (lf 8120901717) (lf 8120901717)) (node (lf 3506485) (lf 7305766428382346068006) (lf 3506485) (lf 3506485))) (node (node (lf 3825475607) (lf 13691240524) (lf 3825475607) (lf 3825475607)) (node (lf 97322144410151951708749891) (lf 9150566957436944203852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 6493920523659648335884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342703)) (node (node (lf 4362346525) (lf 8412634126500250615852) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125765) (lf 9150666049822886068324) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194349) (lf 8191048004439824875540) (lf 16175194349) (lf 16175194349)) (lf 105562176487478))) (node (node (node (lf 581639) (lf 8412526031313100505116) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1116991672091082804) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 134703328591940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260687) (lf 909811792090497050) (lf 3260687) (lf 3260687))) (node (node (lf 11879456905) (lf 109963242962996) (lf 11879456905) (lf 11879456905)) (node (lf 93696104703966975552176150) (lf 1026926276613275712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224275482) (lf 7453223270889304653832) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457353) (lf 7453340390867895566392) (lf 3457353) (lf 3457353))) (node (node (lf 10330573028832359645192) (lf 125358956118106) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 55531042086981) (lf 963886876946251860) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7231817308207136849932) (lf 135805189808295) (lf 135805189808295)) (lf 131950455947275)) (node (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1103478674856214536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 8191093040436098662420) (lf 2023635) (lf 2023635)) (lf 963880280748900424)))) (node (node (node (node (lf 548875) (lf 1117010364392734806) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 9150449850652492824628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 1103483073708097556) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 747680004065984534) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 8043681221830785957916) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 116556688949302) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 972885277557686304) (lf 3178785) (lf 3178785))) (node (node (lf 46732801187861) (lf 16107044918) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752142506) (lf 963880278534307912) (lf 12752142506) (lf 12752142506)) (node (lf 122610245099727) (lf 7305739390291907379208) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391835) (lf 1071967769371410506) (lf 3391835) (lf 3391835))) (node (node (lf 1279039888305635348) (lf 16644030584) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 47833655337027) (lf 9150566962934502342742) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098570) (lf 7969786150348663422988) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 14228185172))) (node (node (node (lf 1597579) (lf 131950456062064) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 8043735278220454035508) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214409) (lf 134704670638112) (lf 13893214409) (lf 13893214409)) (node (lf 8523735135) (lf 7969759134248457289750) (lf 8523735135) (lf 8523735135))) (node (node (lf 385055) (lf 954848891365916700) (lf 385055) (lf 385055)) (node (lf 3691405331) (lf 131948912394294) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571222) (lf 6124994647185017716744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457325) (lf 828752498369429540) (lf 3457325) (lf 3457325))) (node (node (lf 5838725143) (lf 119860189937736) (lf 5838725143) (lf 5838725143)) (node (lf 4362543137) (lf 1035937873914544200) (lf 4362543137) (lf 4362543137)) (node (lf 57731139018789) (lf 7969903241739952013320) (lf 57731139018789) (lf 57731139018789)) (lf 3178857)) (node (node (lf 4228112411) (lf 8043645201829859950636) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1035947769519194202) (lf 48933166964805) (lf 48933166964805)) (node (lf 110621361578709332299202606) (lf 7231799298206673846292) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1138814))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 981883683269722164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1103489672657010736) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 8191237156723686408214) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 109962706092076) (lf 1695919) (lf 1695919)) (node (lf 1098979476296319140) (lf 8855392024062220468288) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043093) (lf 7969687068957837836296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162431) (lf 6789194546121779052586) (lf 3162431) (lf 3162431))) (node (node (lf 5973155863) (lf 126458065109076) (lf 5973155863) (lf 5973155863)) (node (lf 15235326147) (lf 1026932873683042380) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 7305577262904345001996) (lf 61029942616135) (lf 61029942616135)) (lf 3506547)) (node (node (lf 2885984291) (lf 918828890439909420) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125705) (lf 9150666050922397696102) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 765693303332274196) (lf 974947) (lf 974947)) (lf 9060728886))) (node (node (node (lf 1630343) (lf 9150395794262824747036) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 105561572507702) (lf 11879702695) (lf 11879702695)) (node (lf 12544182333624451366932) (lf 1103500669518282826) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211543) (lf 882795691481792544) (lf 3211543) (lf 3211543))) (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 105561572851776) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 6789149491433807593480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440973) (lf 7969903268128231079992) (lf 3440973) (lf 3440973))) (node (node (lf 10404368998033204142090) (lf 136354072559706) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 765688905285763084) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 774704907143184412)) (node (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1103490769484300296) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7231952420594004721684) (lf 1728691) (lf 1728691)) (lf 109960491778120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267681312868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 8043681235024925491252) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449731143) (lf 134700240994326) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 891795194289324054) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 7822338307344378200092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 117656200593462) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 6493920521460625080328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293473) (lf 108858631045152) (lf 3293473) (lf 3293473))) (node (node (lf 117110136283283) (lf 116561118134336) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465551409306) (lf 981894677043822664) (lf 104465551409306) (lf 104465551409306)) (node (lf 1818840) (lf 8781478916191355863048) (lf 1818840) (lf 1818840)) (lf 3318163)) (node (node (lf 86322065875085) (lf 8412526040109193527340) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 8855473100950141190230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177933) (lf 828739304229896204) (lf 16175177933) (lf 16175177933)) (lf 15301640203))) (node (node (node (lf 7158066364012550996100) (lf 94568469331996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 8855392017465150701620) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1974479) (lf 1103489671851704356) (lf 1974479) (lf 1974479)) (node (lf 1040497) (lf 792716004769005590) (lf 1040497) (lf 1040497))) (node (node (lf 1187975) (lf 981870489130188828) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 131949851967542) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 7010438362724686807048) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 6789194543922755797030) (lf 3211569) (lf 3211569))) (node (node (lf 963857191810515078) (lf 136352864600136) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953567408) (lf 1117002667207360584) (lf 12953567408) (lf 12953567408)) (node (lf 1603338648727093284) (lf 999873891047030792) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391851)) (node (node (lf 6375858207) (lf 7527172396562072010796) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 9150666044325327929434) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317645164718) (lf 675621314945531924) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94565113888779))) (node (node (node (lf 13221601413) (lf 7822194192156302082076) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 9150611980239078457396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 134701986414640) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 8781541974282720559126) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 119858310889516) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 8855401031261475225664) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 855758700152094728) (lf 14564368585) (lf 14564368585)) (node (lf 3359043) (lf 882798992432857130) (lf 3359043) (lf 3359043))) (node (node (lf 3825377289) (lf 14228111444) (lf 3825377289) (lf 3825377289)) (node (lf 14161633475) (lf 9150666036628746534988) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 666609717644263436) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 131949851967594) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811059) (lf 909808493555613716) (lf 811059) (lf 811059)) (lf 1080969472745799744))) (node (node (node (lf 79174032212100) (lf 1026906483658768412) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 1080973869248479286) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 1103512765085892696) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408153) (lf 828753594659684384) (lf 3408153) (lf 3408153))) (node (node (lf 12013707411) (lf 131953475846196) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 7822338331533634011208) (lf 8120639541) (lf 8120639541)) (node (lf 120410617757850) (lf 747672311913824264) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445))) (node (node (lf 120407194837147) (lf 131956697071716) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571875973) (lf 1026937271729553492) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 909804095509102604) (lf 66527500755045) (lf 66527500755045)) (lf 1116978478823964700)) (node (node (lf 125906229436579) (lf 1080958477025542188) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495237412451287052) (lf 134699302060040) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007253) (lf 828743702276407316) (lf 2007253) (lf 2007253)) (lf 963882479503720524)))) (node (node (node (node (lf 1335429) (lf 1117018060974129252) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 900818889976905780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1827023) (lf 1103500666028621846) (lf 1827023) (lf 1827023)) (node (lf 13872496543862660726840) (lf 6789140491931134230550) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 95118293049477) (lf 918820094346887196) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080961229026328720) (lf 119855223881782) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 7453151213295266594824) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260711) (lf 7453250307880231714852) (lf 3260711) (lf 3260711))) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216672815) (lf 8486529204579442917448) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504023779) (lf 8191237149027105013768) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 86321998758028) (lf 810742499382820908) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023060679) (lf 1117010363385987158) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906480301) (lf 8191237151226128269324) (lf 15906480301) (lf 15906480301)) (lf 1138794))) (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 963869283418030132) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679505) (lf 1103503965503078436) (lf 1679505) (lf 1679505)) (node (lf 925761) (lf 7969822184643240591382) (lf 925761) (lf 925761))) (node (node (lf 1302667) (lf 9150620974244193681436) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 8043681241621995257920) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5973401673) (lf 7969669054559328321544) (lf 5973401673) (lf 5973401673)) (node (lf 3375413) (lf 7453313359374526644262) (lf 3375413) (lf 3375413))) (node (node (lf 1543675913) (lf 119860458373196) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 954875279644983372) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 666609712812425228) (lf 130307497435301) (lf 130307497435301)) (lf 3539307)) (node (node (lf 12819095703) (lf 8855337969871575646252) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 8855473108646722584676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 7231817312605183361044) (lf 1974385) (lf 1974385)) (lf 954862086377865268))) (node (node (node (lf 1105927) (lf 9150359765465805717532) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 1116991671688314932) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1103500668310323256) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 765696601867157530) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 9150566950839874437184) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962530504) (lf 999873890375434248) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260743) (lf 7453313364872084783152) (lf 3260743) (lf 3260743))) (node (node (lf 5972959241) (lf 14362165334) (lf 5972959241) (lf 5972959241)) (node (lf 46734143692867) (lf 8412679184486756958292) (lf 46734143692867) (lf 46734143692867)) (node (lf 127008828350631) (lf 7969669056758351577100) (lf 127008828350631) (lf 127008828350631)) (lf 3219847)) (node (node (lf 11476983971) (lf 9150548925446248644652) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1103463281693196296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 6789140490831622602772) (lf 2007267) (lf 2007267)) (lf 918844284206678088))) (node (node (node (lf 109960827576454) (lf 1116978477548355612) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040583343) (lf 1026932871938015286) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109332) (lf 5534653800828964536328) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244315) (lf 882806686598234144) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 13422362678) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 8855355999663247949896) (lf 136352328261812) (lf 136352328261812)) (node (lf 69825364418639) (lf 7305676339897124077576) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490133) (lf 999906876395864132) (lf 3490133) (lf 3490133))) (node (node (lf 14698143899) (lf 131956831289446) (lf 14698143899) (lf 14698143899)) (node (lf 125908377182341) (lf 1117009263874359380) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 7453223273088327909388) (lf 66527500755017) (lf 66527500755017)) (lf 12080021515)) (node (node (lf 125906229436549) (lf 981883680853508148) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980237) (lf 1103478675124649996) (lf 13758980237) (lf 13758980237)) (node (lf 8121147495) (lf 7969885233938512265236) (lf 8121147495) (lf 8121147495)) (lf 1080976068271767563))))) (node (node (node (node (node (lf 548869) (lf 1026938371845161046) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 7379562419573154644020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480269) (lf 1103464382010146836) (lf 15906480269) (lf 15906480269)) (node (lf 7986798679) (lf 999880488116797460) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155211) (lf 7527172387765978988572) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126800) (lf 116555346772022) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106587207) (lf 7969624018563054534664) (lf 48934106587207) (lf 48934106587207)) (node (lf 3473693) (lf 101162049536032) (lf 3473693) (lf 3473693))) (node (node (lf 3557007381) (lf 15301640246) (lf 3557007381) (lf 3557007381)) (node (lf 12819259547) (lf 8855392028460266979400) (lf 12819259547) (lf 12819259547)) (node (lf 14967070879) (lf 792708308187611144) (lf 14967070879) (lf 14967070879)) (node (lf 3473751) (lf 999907975907491910) (lf 3473751) (lf 3473751))) (node (node (lf 18143888236557) (lf 1032298) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 8412697199984778100822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 7969759128750899150860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 13422878792))) (node (node (node (lf 1597575) (lf 136348502524010) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 8855355988668131672116) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 134703328296992) (lf 14966972615) (lf 14966972615)) (node (lf 136905573990584) (lf 7305658333195195957270) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7527046286980775231620) (lf 954848890023739420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 1080990361923141686) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 5682272789415183171592) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309867) (lf 792723701350400036) (lf 3309867) (lf 3309867))) (node (node (lf 7822230220957683957892) (lf 112163608428616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935485086) (lf 1035937872572366920) (lf 105565935485086) (lf 105565935485086)) (node (lf 1035953273856082082) (lf 8191246156226359771144) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359079)) (node (node (lf 4228128799) (lf 1116987273641377836) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489772093574) (lf 9150612001129799385178) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574823) (lf 6124994653782087483412) (lf 69826572574823) (lf 69826572574823)) (lf 16644137080))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 981883681927544884) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974417) (lf 134701315325990) (lf 1974417) (lf 1974417)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 1116978477951549468) (lf 1695879) (lf 1695879)) (node (lf 101716973740181) (lf 9150503900445091135552) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901705) (lf 6051225685288554807304) (lf 8120901705) (lf 8120901705)) (node (lf 3522869) (lf 7453376409769309945894) (lf 3522869) (lf 3522869))) (node (node (lf 5972959255) (lf 117661971955796) (lf 5972959255) (lf 5972959255)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 6789068428839538032652) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3482023)) (node (node (lf 10625612834976808796176) (lf 8486421102795223040044) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 1080989263351119972) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194289) (lf 693635713455046676) (lf 16175194289) (lf 16175194289)) (lf 109960223064118))) (node (node (node (lf 1122439) (lf 8486313007608072929308) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 954868679756480566) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1103512763743715396) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 972862187813208090) (lf 3293455) (lf 3293455))) (node (node (lf 1187977) (lf 112162266251316) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 8855473088855513284672) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 7969732104954111623176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162443) (lf 882806689014251576) (lf 3162443) (lf 3162443))) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 8412697198885266473044) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846534) (lf 7305604284502109274124) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 136348502523915)) (node (node (lf 8338730055520019054755) (lf 1026915280154820652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 1103483072902791176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 738671709728833556) (lf 2023603) (lf 2023603)) (lf 981894678989979720)))) (node (node (node (node (lf 286739) (lf 117656804900950) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 864790092957876276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 828744798566613014) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 8412616103305648078876) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 981902372551442486) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 666607513789169672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211553) (lf 999906875724562464) (lf 3211553) (lf 3211553))) (node (node (lf 83418980840616371454885892) (lf 16643981366) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12752142490) (lf 8855401035659521736776) (lf 12752142490) (lf 12752142490)) (node (lf 122610245099679) (lf 7969822176946659196936) (lf 122610245099679) (lf 122610245099679)) (lf 3440987)) (node (node (lf 1279039888305635340) (lf 7379508371979579588652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687899719) (lf 981902374967394390) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 8191147079233580695564) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14228217940))) (node (node (node (lf 1335443) (lf 131949851967499) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8412670159695316156468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695949) (lf 16442523680) (lf 1695949) (lf 1695949)) (node (lf 8523604031) (lf 7231916392896497319958) (lf 8523604031) (lf 8523604031))) (node (node (lf 647215) (lf 8043744272225569259548) (lf 647215) (lf 647215)) (node (lf 1482931) (lf 136347495776310) (lf 1482931) (lf 1482931)) (node (lf 9076770979996205891734) (lf 6272568599774962565128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3506477) (lf 8781478931584518651940) (lf 3506477) (lf 3506477))) (node (node (lf 5838921751) (lf 125357748158536) (lf 5838921751) (lf 5838921751)) (node (lf 106115691389105) (lf 109959619362888) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339076) (lf 909801898499457032) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309929)) (node (node (lf 6375596059) (lf 8855301941074556616748) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1080983764853407834) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058031) (lf 7305586274501646270484) (lf 132507192058031) (lf 132507192058031)) (lf 864785695783780396))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 8486529193584326639668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1103490772168654896) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 882787997316579350) (lf 3227913) (lf 3227913))) (node (node (lf 7600842271574581133446) (lf 112161729380396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1098979476296319124) (lf 9150539929242110165056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384969) (lf 8191047997842755108872) (lf 14564384969) (lf 14564384969)) (node (lf 3309887) (lf 7969786166841337839658) (lf 3309887) (lf 3309887))) (node (node (lf 2214764553) (lf 14227947604) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 9150621000632472748108) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (lf 3252619)) (node (node (lf 2886000675) (lf 8412670155297269645356) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 1080990362862747750) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 828743699054985236) (lf 974931) (lf 974931)) (lf 900825487650652224))) (node (node (node (lf 1122313) (lf 810733703289798684) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 918844280247222326) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 134703731245130) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 909817289648668704) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (node (lf 4362543159) (lf 9150666030031676768320) (lf 4362543159) (lf 4362543159)) (node (lf 122060489244874) (lf 7231871349203642138632) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457357) (lf 972878681561825336) (lf 3457357) (lf 3457357))) (node (node (lf 10404368998033136959498) (lf 14630764634) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747322053) (lf 981901275455766612) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 828739301008474124) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 810733704162213916)) (node (node (lf 55528894275589) (lf 1116987273641803820) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 1103492968507588616) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 7305739396888977145876) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1117002667811340360)))) (node (node (node (node (lf 1106053) (lf 125351439925259) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 8412616116499787612212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1103472078725873686) (lf 7449862223) (lf 7449862223)) (node (lf 8121032793) (lf 972859988789952534) (lf 8121032793) (lf 8121032793))) (node (node (lf 81000834017446539126980612) (lf 7896125283639350624284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 1026940568519524406) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748167) (lf 6789068426640514777096) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162407) (lf 118754235842592) (lf 3162407) (lf 3162407))) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 8855419050058031251528) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 86321998758028) (lf 8486313016404165951532) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 9150621006130030886998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 7231979437793722482700) (lf 16175177901) (lf 16175177901)) (lf 15436144742))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 9150539922645040398388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679561) (lf 1103490771363348516) (lf 1679561) (lf 1679561)) (node (lf 1040449) (lf 7010591492808599076886) (lf 1040449) (lf 1040449))) (node (node (lf 1302673) (lf 1026906484061798428) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 136347898544182) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 7231799291609604079624) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 7010591501604692099110) (lf 3244337) (lf 3244337))) (node (node (lf 117657878806662) (lf 13422805064) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953518256) (lf 8412670172889455689804) (lf 12953518256) (lf 12953518256)) (node (lf 130307497681093) (lf 1071931485487693832) (lf 130307497681093) (lf 130307497681093)) (lf 3441003)) (node (node (lf 10671579287) (lf 7822320301741961707564) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 1080983765792981082) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436039342) (lf 6125012668180596998164) (lf 131957436039342) (lf 131957436039342)) (lf 1080958476085461003))) (node (node (node (lf 11074183301) (lf 8412490002516081475612) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1026919679543509044) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1103486374658949176) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7969903249436533407766) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 963875881829974080) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885013) (lf 882780298318970888) (lf 16711885013) (lf 16711885013)) (node (lf 3162439) (lf 891806191687614506) (lf 3162439) (lf 3162439))) (node (node (lf 5972860937) (lf 119861129461846) (lf 5972860937) (lf 5972860937)) (node (lf 15235375299) (lf 1080976069211586636) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785)) (node (node (lf 11476967587) (lf 954857687458938924) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 136347898544234) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 972858889278324756) (lf 679987) (lf 679987)) (lf 1116998269764829248))) (node (node (node (lf 900799099506311300) (lf 1035913683047727132) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 1117002666804314166) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 134705073422430) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522841) (lf 972868784883023904) (lf 3522841) (lf 3522841))) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 8043699260418551283784) (lf 8120705081) (lf 8120705081)) (node (lf 999919527894007962) (lf 8781397851398063046664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391829) (lf 891820485338775620) (lf 3391829) (lf 3391829))) (node (node (lf 10537361555) (lf 136354743648356) (lf 10537361555) (lf 10537361555)) (node (lf 125908377247941) (lf 8855473099850629562452) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 972854491231813644) (lf 57731273498697) (lf 57731273498697)) (lf 11543085067)) (node (node (lf 99517413499013) (lf 1116987274044571692) (lf 99517413499013) (lf 99517413499013)) (node (lf 182524098150412) (lf 1103512759717183496) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007221) (lf 7969876226739257507860) (lf 2007221) (lf 2007221)) (lf 1026932874287022156)))) (node (node (node (node (lf 1597573) (lf 125353386295396) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7822338320538517733428) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 134700241584150) (lf 1958095) (lf 1958095)) (node (lf 136905775325369) (lf 7231862349700968775702) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552966797) (lf 7896161312436369653788) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320592) (lf 125351439925302) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415303) (lf 7969660047360073564168) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309863) (lf 7969759141945038684196) (lf 3309863) (lf 3309863))) (node (node (lf 810733704834072708) (lf 12885770304) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11732417495893667069982) (lf 1026930673317609544) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 882780300735184904) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 10537304204) (lf 954857684640120876) (lf 10537304204) (lf 10537304204)) (node (lf 127008023044291) (lf 117656200757334) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080994217999302828) (lf 7969885229540465754124) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 16107233392))) (node (node (node (lf 4630585349) (lf 112160655638556) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8855401024664405458996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174915729) (lf 134701181108260) (lf 16174915729) (lf 16174915729)) (node (lf 3187075) (lf 8191183113528157863958) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 1116978477548781596) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 8855337980866691924032) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8120901719) (lf 8191029983444245594120) (lf 8120901719) (lf 8120901719)) (node (lf 3391797) (lf 7969822193439333613606) (lf 3391797) (lf 3391797))) (node (node (lf 3825393685) (lf 125358016593996) (lf 3825393685) (lf 3825393685)) (node (lf 5033746499) (lf 8412679180088710447180) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 6051198665889813790732) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244399)) (node (node (lf 14966579351) (lf 9150485875051465343020) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 9150621013826612281444) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211049) (lf 7305604288900155785236) (lf 7584211049) (lf 7584211049)) (lf 1116991672695062580))) (node (node (node (lf 73735) (lf 774704906270769180) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 98964503085108) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 134702523285560) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 828746997589868570) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 11543756844) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 981890280339488832) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 74773770272776) (lf 1794139) (lf 1794139)) (node (lf 3293511) (lf 972874283515314224) (lf 3293511) (lf 3293511))) (node (node (lf 5973155873) (lf 131955757547606) (lf 5973155873) (lf 5973155873)) (node (lf 46734412161093) (lf 963886875604074580) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 8781325796003048243212) (lf 135805726941383) (lf 135805726941383)) (lf 3416479)) (node (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 1103464381204840456) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 7231862348601457147924) (lf 2007251) (lf 2007251)) (lf 918844284475113544))) (node (node (node (lf 106507) (lf 85770363125788) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 112157300195382) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 5682227753418909384712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277083) (lf 891813885987192864) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 13690830902) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261812) (lf 9150503904843137646664) (lf 136352328261812) (lf 136352328261812)) (node (lf 12913288357382577569822) (lf 7969759126551875895304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3539285) (lf 1071964470836527172) (lf 3539285) (lf 3539285))) (node (node (lf 14698111123) (lf 136354877866086) (lf 14698111123) (lf 14698111123)) (node (lf 8412670172896167502018) (lf 116556689129556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642341) (lf 7969732107153134878732) (lf 66528037642341) (lf 66528037642341)) (lf 12080734260)) (node (node (lf 810742502000967812) (lf 98963160481844) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713566560397) (lf 1103483073171226636) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 8191246162823429537812) (lf 8121147479) (lf 8121147479)) (lf 963886877550231636))))) (node (node (node (node (node (lf 155659) (lf 1035945571099918422) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 7896071253637961613364) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886822541) (lf 134700106776596) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 7969687076654419230742) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269899) (lf 7822320292945868685340) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333678096) (lf 1080980466318344246) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775721031) (lf 630578721601978376) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490077) (lf 1071957873766367264) (lf 3490077) (lf 3490077))) (node (node (lf 5704491029) (lf 15435874358) (lf 5704491029) (lf 5704491029)) (node (lf 12819194011) (lf 9150539933640156676168) (lf 12819194011) (lf 12819194011)) (node (lf 14967038159) (lf 7010591485112017682440) (lf 14967038159) (lf 14967038159)) (node (lf 3490135) (lf 8781650087062056714310) (lf 3490135) (lf 3490135))) (node (node (lf 15944730714125) (lf 136355548954736) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167501956) (lf 981902373625217110) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196222757368004680) (lf 765688909446594572) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 13422911560))) (node (node (node (lf 1204363) (lf 136347495776267) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 9150503893848021368884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 134703462531104) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 8855392004271011168284) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 1117019159478976566) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571270) (lf 675614713043927048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375405) (lf 7453313358275015016484) (lf 3375405) (lf 3375405))) (node (node (lf 954862087519248516) (lf 116561655005256) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1581121) (lf 8855473093253559795784) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 891787499989942280) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 6375612447) (lf 94566456148012) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 1035947768177016922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324327) (lf 6493929535256949604372) (lf 69826438324327) (lf 69826438324327)) (lf 1106046))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 8855419039062914973748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080977173958426768) (lf 134701583761450) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 11543167020) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 918839885556187200) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 7305604282303086018568) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 909818391173873702) (lf 3359031) (lf 3359031))) (node (node (lf 3825393673) (lf 119860995244116) (lf 3825393673) (lf 3825393673)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 1335331) (lf 918828889097732140) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1117018060370149476) (lf 14564270279) (lf 14564270279)) (node (lf 16175177905) (lf 8781343814799604269076) (lf 16175177905) (lf 16175177905)) (lf 116557292929078))) (node (node (node (lf 1237127) (lf 810733701947621404) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 963875879145439286) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 1103500669249847366) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 6789149501329412243482) (lf 3326223) (lf 3326223))) (node (node (lf 1450129) (lf 116560312827956) (lf 1450129) (lf 1450129)) (node (lf 35737953558581) (lf 1080969471202246720) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558295504352788506) (lf 738665112659066888) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195211) (lf 8781532985775163473976) (lf 3195211) (lf 3195211))) (node (node (lf 10404098780955983101962) (lf 14630600794) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 117111747289283) (lf 981901274113589332) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 7453178237092054122508) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 10470121500)) (node (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 1103486371437723656) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 6789149498030877360148) (lf 1859795) (lf 1859795)) (lf 981894679258415176)))) (node (node (node (node (lf 548883) (lf 1026940571136852058) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 7527172400960118521908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 1103500665894404116) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 855766396733489174) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217805837) (lf 900805694495195164) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 1026938369496236086) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 6124985639985762959368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244321) (lf 107759119400992) (lf 3244321) (lf 3244321))) (node (node (lf 99516339626131) (lf 1032246) (lf 99516339626131) (lf 99516339626131)) (node (lf 12752076954) (lf 9150548940839411433544) (lf 12752076954) (lf 12752076954)) (node (lf 1004422578034032798) (lf 8191183105831576469512) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473755)) (node (node (lf 1279038238836817932) (lf 7527082324569524437036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98530627489893313900199942) (lf 1026938369899003990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 792710507210866700) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 14362402902))) (node (node (node (lf 1597587) (lf 131950724497520) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 8486457135990288580660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 1103478676735262756) (lf 1695945) (lf 1695945)) (node (lf 69826438225983) (lf 7305703369191469744150) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 9150548916650155622428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 8456585270) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 6493929528659879837704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522861) (lf 972867686445547556) (lf 3522861) (lf 3522861))) (node (node (lf 84023517546408279781031942) (lf 126457259802696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272048) (lf 9150666034429723279432) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603338648727339044) (lf 972852293282758664) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342697)) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1117012562409242714) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235982) (lf 7969669061156398088212) (lf 131957436235982) (lf 131957436235982)) (lf 900814492534374444))) (node (node (node (lf 10000375941) (lf 10470015004) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1026919678201331764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1103492971191943216) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 7969885235038023893014) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 954868682575216704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 738665108095631368) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 792726999885283370) (lf 3350935) (lf 3350935))) (node (node (lf 3825475605) (lf 131955623329876) (lf 3825475605) (lf 3825475605)) (node (lf 14161600707) (lf 1117004865827848268) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 7969660049559096819724) (lf 57731273252903) (lf 57731273252903)) (lf 3375481)) (node (node (lf 3422871587) (lf 954857686116761644) (lf 3422871587) (lf 3422871587)) (node (lf 119310502109321) (lf 1117019159881777254) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 882786895388737556) (lf 974899) (lf 974899)) (lf 963875882433953856))) (node (node (node (lf 4899020805) (lf 918820090991263772) (lf 4899020805) (lf 4899020805)) (node (lf 16040468655) (lf 954873077803057206) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522401300) (lf 1103503968992739416) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277079) (lf 972867685371379744) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 1080969472141819968) (lf 8120639543) (lf 8120639543)) (node (lf 122060489244826) (lf 7305658325498614562824) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490125) (lf 8781623057767711047736) (lf 3490125) (lf 3490125))) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377215173) (lf 1026937270387376212) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 882782497342226444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954848892238331932)) (node (node (lf 99517413499043) (lf 94566456573996) (lf 99517413499043) (lf 99517413499043)) (node (lf 182524098199620) (lf 1103500665089097736) (lf 182524098199620) (lf 182524098199620)) (node (lf 2040053) (lf 7969822183543728963604) (lf 2040053) (lf 2040053)) (lf 109960223506504)))) (node (node (node (node (lf 1138821) (lf 125353654567012) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 8855337974269622157364) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695947) (lf 1103483073842315286) (lf 1695947) (lf 1695947)) (node (lf 8121032761) (lf 999881586956828694) (lf 8121032761) (lf 8121032761))) (node (node (lf 95118293082253) (lf 8412634117704157593628) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1080983764853276726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 7231790284410349322248) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211559) (lf 1071975465952673824) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 119859653066816) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 9150566955237920948296) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 7453367386077380771848) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 10537353364) (lf 810742498040643628) (lf 10537353364) (lf 10537353364)) (node (lf 118210990497987) (lf 1035945570495938646) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676941) (lf 8191210129628363997196) (lf 15906676941) (lf 15906676941)) (lf 15435874315))) (node (node (node (lf 872488965) (lf 10469425180) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 954862085505450036) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758963857) (lf 1103492970386636836) (lf 13758963857) (lf 13758963857)) (node (lf 991345) (lf 7231952421693516349462) (lf 991345) (lf 991345))) (node (node (lf 1433745) (lf 9150611967044938924060) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 7822320312737077985344) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 7305586267904576503816) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260721) (lf 7231952430489609371686) (lf 3260721) (lf 3260721))) (node (node (lf 117658348609670) (lf 116561923440716) (lf 117658348609670) (lf 117658348609670)) (node (lf 1597507) (lf 954875278302806092) (lf 1597507) (lf 1597507)) (node (lf 130307497681061) (lf 5534689831825006821388) (lf 130307497681061) (lf 130307497681061)) (lf 3457387)) (node (node (lf 12819095707) (lf 8412616112101741101100) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 1117012562812010586) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317645164718) (lf 6272586620770541846548) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116987274648551468))) (node (node (node (lf 13221666949) (lf 8486276978811053899804) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 8855473082258443518004) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1103489673193881656) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 972859989864153110) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 31339772698647) (lf 981890278997311552) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762026697) (lf 891787497707929608) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211591) (lf 909820590197129258) (lf 3211591) (lf 3211591))) (node (node (lf 5973155861) (lf 125358687682646) (lf 5973155861) (lf 5973155861)) (node (lf 8338874188302428700867) (lf 1117004866230616140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 6789077436038792790028) (lf 131407143526599) (lf 131407143526599)) (lf 3539321)) (node (node (lf 12013838499) (lf 8412679162496524402732) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1117024657439916144) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 81370840039444) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105562176995392))) (node (node (node (lf 900799099506311300) (lf 85769020948508) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 109959619084342) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 134706147213416) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 972874282441244704) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 12080627764) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184565) (lf 8486421118188385828936) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911)) (node (lf 3424597) (lf 909834883848290372) (lf 3424597) (lf 3424597))) (node (node (lf 120407060603027) (lf 15301853284) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 1035944470984310868) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 6272631652368769122316) (lf 66528037642343) (lf 66528037642343)) (lf 11543863340)) (node (node (lf 125906229502117) (lf 900818886352879668) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980293) (lf 1103463281961631756) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 8191237155624174780436) (lf 2023543) (lf 2023543)) (lf 1026932874555457612)))) (node (node (node (node (lf 1138823) (lf 125352782102539) (lf 1138823) (lf 1138823)) (node (lf 10994466657705893576714) (lf 8412634130898297126964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 134701180551200) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437720) (lf 7969732112650693017622) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7526974222789667537028) (lf 8043735265026314502172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 1080989262411497526) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441649815) (lf 8191020976244990836744) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326247) (lf 765702103586127908) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 131954281152576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 8855464086054305038408) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 8781532959386884407304) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 1302559) (lf 1026915279751790636) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 9150666042126304673878) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 972854492306014220) (lf 1957999) (lf 1957999)) (lf 16107044875))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 9150548929844295155764) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974473) (lf 1103512761596231716) (lf 1974473) (lf 1974473)) (node (lf 3195139) (lf 828744801788035094) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 85770363551772) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 9150485886046581620800) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 675614717875765256) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 8191183122324250886182) (lf 3424565) (lf 3424565))) (node (node (lf 5972877333) (lf 126457528238156) (lf 5972877333) (lf 5972877333)) (node (lf 5570617411) (lf 9150548943038434689100) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820260004) (lf 6124985642184786214924) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391)) (node (node (lf 14966841503) (lf 900814491930394668) (lf 14966841503) (lf 14966841503)) (node (lf 12101532535098123534404) (lf 1117018059967381604) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856913457) (lf 7453178241490100633620) (lf 62129856913457) (lf 62129856913457)) (lf 1116991672963498036))) (node (node (node (lf 188423) (lf 7822230220953321111580) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 9150666023434607001652) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103490773510832196) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 882790193923620890) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 12080037940) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 8855464081656258527296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909840411) (lf 6789140484234552836104) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342663) (lf 1071953475720249392) (lf 3342663) (lf 3342663))) (node (node (lf 5973155849) (lf 136353804124246) (lf 5973155849) (lf 5973155849)) (node (lf 55530505183301) (lf 8855401042256591503444) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 6272586616372495335436) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 134699301470216) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 7453223277486374420500) (lf 2007219) (lf 2007219)) (lf 954873081225707592))) (node (node (node (lf 221195) (lf 8043645193033766928412) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 1117004865827602486) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 630578716770140168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293467) (lf 909828284765110304) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 14227767350) (lf 14161240211) (lf 14161240211)) (node (lf 16644513972) (lf 918844283602698312) (lf 16644513972) (lf 16644513972)) (node (lf 12913288357382309134366) (lf 765686710423339016) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3359063) (lf 909835983359918150) (lf 3359063) (lf 3359063))) (node (node (lf 8043492070650799079562) (lf 15436071014) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 9150666041026793046100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 738667311682322444) (lf 62129454227529) (lf 62129454227529)) (lf 1105974)) (node (node (lf 1026919682631049378) (lf 1080962874132054068) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130305886871693) (lf 1103492968776024076) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 891794097059708948) (lf 8121147447) (lf 8121147447)) (lf 1026937272333533268))))))
set_option maxRecDepth 524288 in
private def p24889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b92362c6d10d891abe36886ae8d131b4434446758da219d2383c7170e0d1bee38b86fa8ddf1c5c37746878e2e1a1a398c7450e6d1ca63a287288ddb1d1437646e38e8a1b8a38fc7450e3d19063af864086871d7c1a1472f8ebe1cc2392c75f0e491b3e36787428e5b1b3c39747158d9e1c52389c7130e811b4e389872c8d231cfc348463f8eb618fa2ebc74b0bad19063a385d686871b4c1a140138c82004a31fc63f00253dd60308f7482cf06840b3421380d2084a7b1c60b1ec53d360448f4c9e9302247a442c780aa0b1a78ec06b1e390f8604583e0814b021405240a1810a028229fc5f10a7d0b3e2fa82ce87c7022c1f143e781160f9a10bc069042d08560348214844f0224113447b8be611ea1d0c06b074104c60338130826f019c09b407b80ca01ea04fc085013d028e04280a2826b019c09a413380ce04ca29ec5f10a7915162f885448a8317c42a045438be2150a240c5f3090111f62f9847c88f317cc23c447f8be611fa03bc06500ed0b362fa82cc85a317d416842cb8bea0b2a311c5ef0c4503fe04380fe82ff021c0bf43a380d60e8a1d2c06b07490e7e035839e9eef182c7ab4f358bea3cd2798c34d1e61086e034821a9ba709ec7d24d7380ce3dda0b3c07f01d6060c0b346ab8e8a1aaa56bc5970c51187e268860d0c3d1b36366818503063532366cd73030e374a359c25b01b60ca414146a38d661a8a1d3c06b074d1a7638986cc8cff19fc34e46778eb219da459cfc315ad21fe43f863511653fae03e80d5046201040484fe9805e0e12039c0e300d201cc109466380ca012c03b40af8cc602ba34dc04700ca1a6a7f3c04b1e7d3f9631b8bb49fc7039c7f0c41b019901ce00d80728c8b191404a4fdf810219b236ac6d50c913f7633c86d69fb708a41414fc5867a3f1236cc6d9015d3dd612e8f749fb3039c7ea4fd78dae1b9e3ad86e69fab022413480cc87cb022c1f2465d80ba02bc32e87590c9201c4001820687d3022c1f44fd392f626042d389889fa301a413580cc9f9f106c2874fcd890619b27e5c2db0cd93f2605c829e9f8f149c100421980d20862333c667015d3f162c483da8c8701743214fc38c6a2ec27e0c65d015d081e103820c9f7f193435a4fbd86520a1a36cc6d9041d1a9638986a49f770ccc1814fb983aa093a36fc6cf0dbd19fe389867e8c8b1914057465f8cbe02ba7c0c0af1f02059a7dbc63117893ed630982fe9f6703bc7b54fb18c9a195a3aec0690eb9087e040821e8cb71a94389865a95d718cc575463d80ca066c31e869a9edb041408488a4842709ac109475d84d63db2385c75d0e15199633280ae8deb1d7437a4faf8c6226127d6c63b17a53eae31b8bd29f5318e45ea4fa784fa0cd27d2c41d01993e760328f9c9ed7019c7b54fa3859207f2350c7590d413e8628884ac9f3f019407283c900f51a663a686989f3b0394039464d8e9a1932336c05f015e19b40974ae995d218c457546558eb61952358c6b105093dee2eb8f7b0e313e5e0408061039a3e5c11086971f1f1d6c35146d99f1e1a6234ac0611f2d191632e87590ca518f602380490335001634a869d0c7a191432486dd0009198633080ae8c8702bc32e86610c7a190c32486d9000b00140384f9b8e9a1b627ccc69d0e261b727cbc1cd04193e5619e848b07293e4e04882830caa1ace3ad86b29f230124039466d8cda3e3e3a686608d73191435c4005800a0e427c6c5a713293e2e13b8f8980d2084a33ec73f0cf93e1e319896c9efb3df434a4f858eb21a5233cc75b0cf11b563ac86d49f0702bc7c0c6790eb6197a7bfc0b5052d1a6e06e80728cdf19bc39f869a9efb1d643244f7b8ebe1d1a7bcc6450d391cce3ae87329eef03bc09842078d3a02bc322866483ff07fc00d82069eeb07341054f7385061ac605786b10eb219727b8c8db0c6223727b7c06904ee3db60e982129ed706ec098407980ca01e27b4c01d006207f203ac04d00e93d9e31b89f29ecb17cc1b6847883bb07740ef85ec9ec717bc26b861e8d7b1d7435e4f618c0a0e342464f5f83ae00ca363c75f0d8d3d7622684689eb704b417047498e92175a37bc7530ded18862f786209eb31bcc384c75f0e113d5e2f7861e8c8f1c0c27086470e193d5637986ff8ebe1bfa7a9c10505753d46186830f0566089a341c2bb0d061afe3a986be852b0a5414680cc9e9f00b401785249e9b078c13a8226813302640cc4f4b825a123a7a4c271044d3d1e25a844b08cd3d1600c802f06fd3d0e18683111e8302240ea8273044d128625284a102013cfe03280e300e50b1e16380f302393cf6045841f069a0fa279dc11d005a080a79cc2850d2a1d6435846cb8eb21b2a79bc06b0742183c1cf46db8db61cfc3374f35855a0b2a799c0bf018a00ca0ebc1d703b217b2798c06b083e0e7a797c06b0c3e182c30683a69e5b10a40664f2b81ea118a794c5e10bce12aa793c06500e51c463ac87109e4b03bc08f462589b21892257c5ef0c4912a625785e309513c7e04583471e3d3c8e20c806b07820d141d04f2180ca10641e483a080eb019407283cd00e93c7e1fb841707c13c7620c83c9073d3c6e0fd81f300653c663a8871b8eba1c6a78bc59b0c513c561eb84e69e2710bc22080cc81ff03fc0bf4f118bce178c2b5856504f2084a787c45508ae00ca10dc1db04e2086a786c38d077d) (q (ReplayFast.packedGroup 6 0x1c3e398870e8a531aec36286410eae14a430d510da21a041408488a0a21b218c0838a2ca217145c28c8b449f7b3ef41e95109809201e215ec36108de1be437e871f0d8a14c42e982bca20f0d84865c5170a5917362e685cf219544161af85810a59440e0cc8197009e0282880c51b0a7943fe3778720a1fb0ac408982cea1f71cbc2c54fe980323fa287cc05301493b9e7738d13075e3ba287bcceb1d6e0ebc75c50f58a2e14bc83cd0790e4543ce04280890b3207dc1284f7d9efa01c2878c6f30dfe123a877c107219d43b6081846889a3134486150eb8c161882874c12d1c7a385c0ac8cbca1cf00a47c450e5899e430a871c3630baf175c870c6fb08cd437e2c88628a1bb37346dc81851a8920be31b8db70c6220ba86dc4d308f1436638f86c09b6f021404482911b6d3d4e1528f52a1af0a9415d50d5898e41a26e5c4c30c3535ae28b852e9abf02246af8d6b030a061c6e54d6b9abe02140448d41030635aa869c6370f41434626590c58c1a3d5a3ddc08b010e43123b6c76d020e04143dd476d8eda04243b74f5b8c123d6a867c44b097211a2866c609025a12e4083848f1eaa11a2865c46921930aec863c6c50df9431622984f2a043021404381989cb702ec8104db78b2a093a6afc0850112021c6af8e5b031236da820c40b20813e462fa862885c33e4417050c38c1a188a860c1871ae942fe02980a0a17b252449b835f124d42ee0f081e30bd93f5e04082570cc90f6e205833d072a3f5c1ed50b9881e0cf42a98394a16f049c1f450b58106103437241b384c606cc33050b381aa036c63f50b1809e037c11c80a0a15f13bc78f50ad884e0e92855c63121552c9e2c0857d164d42ae31b8bcc963f15dc2bd8573163d2bc631b863116612bb68548af10c6618d45764af197ae18ec57850a98c6e2bbe318863915dd427e033909ea14f1164831504b898e114482547f58a2e14c23f4d09b019a021c18847db8fd21f6c1b087f48fd30d8c1ae87e8953b145428c8a9ca14b353c0a48d36a1471834850c4cf1ead427e03584a89ca73944729854d1c490f6626f83d88cb708b432d509d80aa048a32dc0910cb6087a84dc08904e6033284cc63f0c95425e02c8032a12b072c117821e8d47095c14186a3043d424e209854b072142460da80f70265423e21283a4870f107c1c34685811e0fd4342818ea11b131c266837e8543091c06f80a085330a8405b8298813b02740ce508b91e623d42be88eca1133f8c19a50878a2a14ba392c7250e31049e22c84ee8243049c00c8120a10b09cc19250838a060f8a840c45308f141fe26a9070870f0d341d0437d86fa00741c3507d81c2028283dcf570bc214fa83cc6c5057141de2808512a0eb1bb41f850738dda0fca838c45308f541be1568310a0db1bd438d852d0ba2119a835c1f7059d41a6228847aa0cf1cbc353506586ea150a831c17909dd418628f8032a0bf045c23f505d8a3e1474019505b82320b3a343c68720b3042c0c750578d5e08ca82ac2910665414e0ea8226a0a3020c040904ca09f106c22280cca09b145c2c7504b823211ea273c44d09cd1a163768684a093018436e8f9b1ef21984004820ca08f00640fe43c3868a0f0c1cf504580a6027a821c2c900aa080a820c33d076a1b561c886d500e11b6e02f848b0e8e1b6c097503f8bea17c4101469d807a03641dd8070863b096c19486650d3a0c72274c4e901fd40f602c820103fe00c408c8384a07702e405b85b4a07306d4098503788b214042764ff9868a12947fc5035853640ce0658446a0630f4403d502f893e04d22aec03b00e1155e2ab855d0bd940b626e850ea0571c1c248435186a20d3c2f64f818102097c7c04f7d9efa0832814c34906fd409e20c83a0a04b1c7438684e0a04710941d35021804e04c280fc345093e3fd280ec0670376033280dc02d023940660de8130a01b09bc80650179ed6405600c8f26a027171c31450118a2a14c2807c4dd02d94036801829ca01716541285009864603327f1c26d037e3f8a796c1bf1e593d9626484511ec9401e19c838ea00b120c09950038b2618a2800c0ef02653ffe02c837e9ba706ec0338dd29ffb0d241c14ffb8dda0fba796c27b1e593fe6212839e9fef0e0401882029feb10641cf4ff3868a0dfa7f8c03107013fbe2f786289e7309642a685bf1e7208327f6c48b025d3f1601682049f87190435d4fc18a9e0ce41c84fbd88320e9a383c7070bad3e8e070840301413e661a283829f2f0c9c17c434b8c760a0a1a4c34b069217b27cac0510492101c0504f93849218a27c8c6c70d753cee0248f269e5f1a440e2475f84b21d6e06a804104621d323acc04b1e4d0c7e319831e8ea73e641c8474d80fa3e4a322c07d0c89081e03082068db3018436c400580c600123a5c25b1f791d260418fc48e8f10347ca47458bde3cba3a1c0551e751d0612e8f968e7f01547d146258bde1892038c05d00e1082e030820a812b01f404a4221810208820b4c07f02d105b603f816c8727018c1c9439180c60e42048c07d01210e3e031838e872b018c1ca416b80fe05aa108c06104210836030820c841f0184107412f80be04ba1ecc08307b1024e03e809287b7020c1ed461f8bde187a39bc0671f211c763a987488e071d4c38147178ea61c72009c74d002519a63a686688dcb1d647e046d18eb2) (ReplayFast.packedGroup 6 0x119a3b2c4eb02fd07f60fe85428ec7087c3528fd68c8b06240c18d688c7f0eec62f42d9816618fc081914b05b118fe059814d05b116de04081cd0c7d0b66032806b00ce32dc059813919ad0a767ab82818bc611ea059c76522a601ac03280b319ae01940e8ccd500ca0eb466e40c580fa096406a866681671d948a9806b00ca02cc4108d0a816733b43b2915303a201ac03287fd053a3454693806b00ca0ea40598c830b6e18a2059c1a70752034c0218629018601ac03280230166171c2ca85c3103634041138d291a42096467d84150a9a0a02059c0c5018602cc035806500b6008c22383eb0b360fe41138d2119f6103412e8645045a0a6c680429d9de6454c3b281d119da01ac0348805053a135426382d919e6153c2458807101615a42c185c310110b661d487650ffa074440285b7034e019c0328cbf190e034c16c45b7818a02cc2028d25088d0a768a9876500ca0a7464b83ad19410a76676876522a63bcc0e884f70752019c0328021002a048c164829d0a9e0eb465a848b0b6e136c8ad8541102601ac034860f0ad516de267878e853b1d940e8806700ca0a742458cbe853b454c3b280651a3a3bcc8a9876503a233b43f98021002a048c16288050822069c06180b300460ce43ed84390b3610143b18227061616dc640832d05393206032805b19ee199c85980d3190133de12c8cf68b6f104406280c300ca1b7c1ca85470aa616dc69a47db8752031405984470b221f6a402c7650ffa18a23edc3a90fb51ff60328021002a17d42f9812317b50b6603e8ef322a61d940e8848b0fe6104467684b300ca016c5f98ca10c521ff4263880b05b234d42e1863710111ff60328d1d008613dc1d48021002a136c091811f22b60b240c085410fb6030c059806500b60fac21c859b07f2024c14d8d2d0ca6341412c90b48fe701942f784cf09aa34743fe836106ba201456b87f299ef097467b4cf380ce019465a83ad197d33b63b2915300d601a40328cef19da0eb467947659c8e0eec8b0806b00ce39440a08e92812b08c404a47638ec618dc3b24e4780d6454c8b080671c8d45962c89100a2c30ed41d7915322c20ebc8a983b502823a3a8b1c1411c9945860338e4ca2bf32248aec3b51b6520262638808a2b701ac03385e70bc212c28a9c3a90682454a8acc6fd0d8a0b021dbc3b1076e345216ec2dd19393bd61da83b31c053bce78181d0867f0cfc77983bd1de90cfe1dc833ea2ab0ebc1da83b31df13c0e27b85128fff073410341d183a21ffc8aa8f02a2af4364299515587520ebc1d99155068231828aac3b3076a0ebc1d4862922a23be2781c1d10ffe0ea4035915518ce3c0c1dd91531de51a5612e8694a2ab1ffc1de83b9075201ac77a8c6922a718a48a8c0c5016610048a484469c97100431447ff83a20ea406280b300d601943ff84471c9645441d883b71a2a4524032806b17d618a28a8ce4b22a20ea41a080b3018a111c8a48628a2a301ac032914f9a4e0eac68e4e4b81660ea4062844700ca2fbc0358d23075218a46979149075a3462692c01520fa346e2ca86288fff07443ff806b00ca346c2b6c56d1a45346e03580651a3634541db8d269a3701941d583b11a391ffe1d484010c520d0601280150be617c41c141d183a20ea40358065004a005472585111a4a34cc1d683411a351fc601080150bea17cc09147db8fb61fc41af87fe9c97392c1d783bb00d614447824e4b9c960742746c025002a0e0c2cb837e868311dc1a04e4b8752009400a8e4b08ee0e0c1bf8e898be22b5a725c0671c95391e7448e469c97144472581411d19208668883ad1a1115b668c83ad1a5d0d061c1837f0b2e15b219fc3bb1e0507460e8806500d632646fe8dff077a14446fd41d183a20ed41d98e030a2238120e8c065193e01940e882dd876232820e8c0650a2232720e7c1d1039e190216cc55304ca19847cd8395001e0d0419f866d05ba0b6430d86410e9d204e4098820a29b146c29f48138af616044094e7b8bce1784256456d804200547c881228ad315b42f085689cc338dc0a08e7a9ae313b40bf4d659aca39840c38d709acb06240c18d649d130504744514b80d6019c709813b1ba1452601280150b2616441c0481b818a00948a347b78f6e1ef40f5881a98ff31fc661cc8d18f206146454c7fa29231fc0c38cc2a29306240c18c7ca28f164c1f146d58022000c36a51458b2214f28a1c5150a5945062258f60a27f0a4419a512d80ce0194896513d8b3218a289dc10908dd44de30691369f873f0c15c4fbf9f7e0a1289cce1f19ca0504737513780d6019c22884aca26b1e9c319879ca263329c0a58cd0a25b37348969131226732540a18c88a263019c032814f225f04e4658512d80ce37340328ca7191a04f46684dcd9b9a05640a0814d1b5137368968dcd028e368a896c13b02a63832895c2110cde04ba741c1411d0544a60bc8196a24f1af415d51258b321512891c51b0ad54486793801b1f110016002820ca23f072488ec2650419037602380dca2370074012802b00623c3c23e5119817202dc2dc5117868e0f820eec1dd1f11445626f816c8cb7095c32d4741835203b409746cf86aa17b22d4c25d0421037606e80768503020c2c481cd040e08343a0869f05021b3c2d4511385e223d284fc4cd213e3c4a888c42306aa0f8a887c7310b15))) (q (ReplayFast.packedGroup 6 0x444a8d1cfef115146867f78a34a33f201467651899fde21aa839c9ef2312023c83986c0a31327bc8c48aaea33b1b1415f518983d60a9415f511382f2048c0cd50518656105c1f1803120a2089a40ac02d005e20520fec355068e07f2195cfef08720cac8899188a337436415f5189a31246668cb898b0c6a24828cbc6390c62248a8cac7210e461b1437d8ae195c20afa8c4c291181b09341278ae380a2220a570c5d508d9220e070809e910333b487f83f2865710e41958fef159a105c1f1835309de0c1c82a432b9fde462421c91130656105c1f1802f003a0d1c0928883177e296c5a788811179220e3188bc114ba2d4445f8881981a18a2195c21d0872444c1ea86290bba13bc0b2830720aa45f44418ae30656231431a888086570cac570904d06c6464e39c91918dde0fba195c10b0c6a2f1c82683630e6a1cec35f86f70d1211b40c585d506560aea571cac50c6a2d5a441c6310c7245f4563888315c60d8c0858517209a1cd438b86f71bb314b430a846e9b8f371c6ec81851aa9463e230817d09dd46363078564a3170d3420f83e2a22705e488951898be218a2272c16509c9461e226844b170946160458f0f08f211ec1a3811100653c1e2d38f06a3070bac48543f1811600cc08e83f0a3030324192505f86ee417a8bfc0f102390b9e3f687c905ce02ca56dd17f0c6a18c456d517f95ba18e45db4fa99f5218cc3188b7e9f532e0431b8b82959f3fbc566cacf0c6a2b32567cacf0c722e0a574cae90c6a3ea28bed17b0c723a6a8bdca630c6a282a8bcc02f003a048a8bbc01d040510de21b80cca2eb116c0195173860630c28b8c4cf22df1834253516d8df61c828b5c6bd0dea0aec8b4c5d508d1459e28d915a9eb33d642364f0789f23c1a8b0c0e7053d456e30585649e0f0e3478351598b46169c5ba515580660ad48a9c45d0bd9139e22684e722973d6423350e989f243a289bc5d90c5144767ea8332a0a309a48284acba23a2b3c3198acaa23b18d431d8b809f5b28dc3198a3295d70e342aa4ae795ce18d47d64ae795d62b9a88ac38d1bf5444e27785dd0c51433617590d69f571b1486b4831906218cc3188bd090633eac5ea4829905218cc31b8830905320ac3188828a1831c7439a50b58c6218dc5305039a07218cc31b8a62a167456423750678afe441a566c6311599415e51b86311469414613a85c8a07329843188a5e9f0309d42da4ed78bf217fc5014e9b8c622832736c1ab1f011d3606a874c9bbf108c85b465b81aa196a0d9c06103651b6e0d886da812b010404a40c580c203122dbc0610b6d0cfe8aa833e9af706b488a4d7785ea444a593c573164d338e22590cc843f097c10f474b81b61d2a3a4c40b0e911d1e03187468ecb06e43b248278ae2421a3cfc0f720711e5e156830a8f13132c89b44e9837213a23bdc5950b261dd43bd80b9014602843d9801d07cd1dee2ca85930eea0f941f187b3003a02923bac79310460282119c0510409011e3c4879f008e08cc03e80830b2a16443bd877503fe35ea3bac5910b2a1dd2119c78904661e7a356c41707c91a9e1f283e308a60fc61a3847e846708cc023807d01021dec3c486ad0b2207fc3ba8d7684671dec3c486ad04661a9c1f5808300fa020440385c3082e0fc41f186e9069a1e5a411c01b003a205611380cb07c51e5e2b4872f0f2e14642c747fb8aa60012023c77b0f121fec0708233102a1e7c353859107d602840278051008e1dd40418ce31bbe0534736481982f213c240ac6a70c4e020c03e80810b3216547c9824110323a6c82887390dde0fcc2958ed68ff71dec3c480e10d4e0fac35680a1003a1fe620b83e28f6705e43c0c4ef0bd60c42356c2330d4e020c03e85990b2a20643c0905084671a9c041807d0102208c3d98591102a07ac35682328f2702dc05c822700620f8a3bac79303d61dd23d9c8230b2a1eca3dac17910251ec60e98f888f1318cc3d447818f021ce2356c6ad0f031bbc1f846a78d4e165c3c446a78f2601f404086a70f021ec42c988230f6a41440f590570e751ec63c0807d01021ec40f587f90466419c82847818b2a166c3fd46a78d4e1dd42cd87888d4f01f404081eb04661aa435386bf0e5e41443c085d30a2a0ae43cb863705ca43ac4134781810201f40f582330d4e1cbc82886a90e2e1afc29785710afa1e5c413860b0c420b9415c82a50f013d2608490ce9de711e4732c5e31ead391e13582189ad300b400c82029a4b074c10b4d158bd215aa682c2ad0619340619c839299ef03840514cf384561aca36ac2750b65001636a80048b5307342d44ced86c61fd2606c10b06c63032322c6452182399266bc6050bfa18045e7415782ae3222594c57f16512ef62bf85790b062ef2592cb25165616845964b258b4a168c5924c83926615dc4974c81925a2ca62c18974963f0d8c1b08924963715c42bf857d165120865908b1f1635206e0ea82009027114c27745238a4600ca404c3451fe9201e0ed8f48900b20cc42281eb10691ff614b8595053d16c62b2860f026516be2d780cb0b610d0664e81471b5d0b662a9911c83a30ec465f40b381660b641d481d1075e0ed41a080670c524544726434180ce0d0460c41d180ce019405982d917ba074431447f389be32e20e8c3a922a233ca059c0b30276454c05982d900ca04e40e847db889a) (q (ReplayFast.packedGroup 6 0x2cec21f8a7902422bcc152810505d20aec360871f0e621fd4297858b075a18ac6fe45d58a2e164c2c8859513aa270421f837d136a0d7c4ce8121054a041417482bb1bee1e0436043f38b2616442ca8b35139a023c541910d054a0ba415d90750d810fbe0fe85950b261dd416f85910ef60f544c88a1d1462217c51b8a2d011e145c21f837d14220d7c1f98d9b0dd218ac87d432b843a413216fc1fd0b2616443bd859507aa1dd416f832b116a219c42c81eb087e3db443b86eb111d0cae2c983ef0216175435781eb065610fc53e8af90dd70ba426082bc8d5f164c2c88b47011e2a841ae843f1639175608585930b2216544e389e506c610fc4d089b905d2130486b90c708dd0fbe2c985910b2a288c5278997011e0d8c21f837d0242041c6a442df8d5e0fbc16f85d503d60d8c67687210e461bec362810915c1175616f86af03fa16542c987750b22175421f8873111a0a941ae910d09820ba4367d0c908dd175616f86af07de07f41ea808f15420d742c8843f12590b7e1f786af03fa16542c987752316164416f88971136145c0f58631113210fc442886f06c20a9430187f50e321904224844b22e2225216fc6af07de07f42ca85930eea16441ea810b0d9e1bac28b81eb0baa0d8416f86ef0c161cec0ff86c102421cc445c8de28ddf18c437742df8b2610fc5368af7054a0b7c8d246ef887e2bf2375c10b23160f543188b4914f60a9430186eb0dde3ddc30584b30c4211a41728fab0df91bbe88588bf16891bae224844b22e22cf2367c5930b222d2c0f585d506c210fc57f45d5821646543fa43ef83fa16542c9877510661b3c377836303fa1abc1ea810b0e7218c43d985d50dd60fba3d9c59511b51e06315910e8e731ce40fe46ef83fa16542c988cc8d9f07f42ca85930eea1abc367918f0b22270c4f48855021618c44f38f77087e133c4cf837d136e275c09a812106ba04b46d546cf8b26462c2c8859507aa1bbc367878110ae214442e478186c616541ea810b0e7218c43c083630b2a175439a91a511ad175635f86f708de11b425985d5095e0b9415d4781a3261e0239cc59511b91b3e2c98595138a272c8d287350e2e10fc36789b28ddf164c2c88595138627a442a89e30216469439a86f70c62279c21f89b706ba3d1c237846d13ae12cc224916e8d5f07f42ca85930eea20d41ea81fd0b2a1dec2c8859323161dd435786ef11da1ce41b18517011e0fcc37586e90e2e1cbc676904d0b1608ac2cf856911ee18ac6cd8d8d068e0e1400d82128e73164c47246ef8b22165437787390f6621b44328851a34a1cd438b919e8f670d8c04783f30dd21cbc47b91a511dd1ce63778593145228848d287350e2e10fc3678a0e8ddf164c2c88a1f14aa293443191a5011e1ce43778a148d5f07f42ca85930eea16441ea8993131e266c42883630d5e18c44cc8f770966041c2378ffb0df11abe2ca85911326145c35789950b161cd438b852d0aea10fc4c647758eea1eca5b9ca290c62289a50ac3f306ba10fc50a4b4d83ce0d648594b23854a181c3204aeb8a32169c5754acf8a8a14fc1bc90608fbf02cc3ef49eba1b20b0245fd0c1234922f604682348fd30c843f441fd887207f239dc73b058122de8648f4890fb041c23746758dfa19d40b046cf8aea441a357cf8d13351a1e83c85308adf0fcc87f853086570d8c0478aa085bf1cd435f82be841313647ab41fda0a21ecc34381fd115618c48d141fd8d0e07f45be86311fde2dea0fec32b03fa1a1c828918b06560f5410491a105be2b3c2b785170d9e07ac7f786ae90471afc15c873b85ca1882357c6cf1046023c3d98a89054a18a4357858b0c56300461d805101491abe39a873b0d7e1abc15c823505ca3e9a411cfef16711b3e7f789d28adf3fbc5b842df8d0e0f54195918b20a208247f78b82841318c451b89d516e62a2c314851703d60a942ff82eb0bbe17642ed82b906161b0435d83150e3e1cc436382df0a5e162c104854d0b3e15bc5bb4687a0a21ecc34386cf117e18c47f788bc8d9f0cac0fe832b20a21ecc34386cf07aa208c43e89eb116e07ac1b18ced23221c8245bcfef116d27ae7f78898917318ac2c5487d9fde216a411c7b30c62217444d88b910fa07ac15282eb20f233b240ac63110d51b3e436863123111a1e19581fd06561a1c40a83d510461b3c4f5808f16463fbc5df4b2386c62a824f5cfef13d91b3e7f78b4e86a70d4c3674823821618c45a88bc106c641ca40aca5d0c623fbc52d4687865607f4343478193ea46944f546878656414440a8b231bb20f54343810b1046023c3c08aa106ba3fbc21f8b209047462c1ea90590a2e07ac3148fef0bb2176c53f82a5057e1b0439891a50b16208c5a650599fde2d22591cdd907aa0cac82888150d0e4164047878115420d7421f8b22a0b33fbc5ab4dd98656414440a83d50d0e3fbc46d4aa182160fcc37586f10dee1a242369059089222060b284ee8d0f18c46ec8943011e1a1c3c0c1eb06c62202343c10b15421e0486681650d0e1b0a6ecc631021627a44e5851706c6269c86686c10d861c7c37d8dd8902b0cac40a81fd8ff200c400e81fca34b14642d3858a902b20547f788f4a227023c1f948238b3e159240ac32b07aa205428b8631133628a4047836307e61bac38b9105087e286a40ac63114a91dd640a88230eea) (ReplayFast.packedGroup 6 0x2dd42ba838d1ec215543948704962b2d7c2278a8709ba17bc54181650e05200e21a8b3d133e200c2268b630bee182c58a886314ee1fbc4df8b2b0ae22d2c5b38a1a96c726244318bc114ee2c447a68a1a900710d459e8b0913aa2d8c4018b81151615fc2278609169628dc5b3c2f7142a0cc40b8832120992d2e28b81eb054a37da539cb0d14e62b9627c870295a713e422787028e4f2cf45738623167a1c9c2268ad30c1610d456e8b150c6a2af48308ae4962b2cc48308bcc95a71c9c22684dd167a17bc541816504122b744c4863515a62af427c83612296138a56ec63b0c662b04431c3610afe1cea393cb3d1595188e59e88630132188c2fb860b086a2b745898b8717622d9c5d68ba706c215fc1c685150b4a41b4393855495bb2b7458a8633171a2eac5a58b18962b2e245d48b15089641825a5c44b0ae21dd2311c623176218cc5d64a978172143a311cadd0c462a5c5c48bc11e9a291a311c633171a3db422582f70c4638cc26c8b1895bb2da43198b6c813305e4186832106460262431cfef10c62cf453cca7915b318d431d8bb494f32b741eec63315b102664cf817910a2026401180cd07ba140c40c486391a605e44318a7a94df1c0c5444a6d86c22bf24cec5170e2e37644ce8a79169629ba37bc4e30e1a1bdc3ed83610e0629b2839c2a506be3c6257ac36315e941861b085750e752bd61b08af485cf0b9c3ea5059889a113c5b0505181661f32826c43b085a033259dc5eb16753fee046819c9f8b2cec23f4f199e320ae2315c1eb23361fd22c7ca1b220a28a22c5c2950669139638687350b1e162c10e862b09ca0c4242ac8550a5d3d0e30785ed0a47148429145298bfe14a26bbc179061921ce1ac8872968b01641c08031040114360bc850d214d1afe38b86bf05820ae408185d3168a11fa0f2c99f02f23d0c4288311100e07924cdc99b1aee282a286c50d13c53f0e3418a489f5713248344ced9286400c4c4450b864a09ec13b856883cb05e418881e300620c3419190a708b2142c27981e501320f8a45ec36319da45b43ed476388d2119c081852b117a0672368c6d10ca51d3e12b87628a530a9417586410bae14a43a782b90a56186a7d3c2a505d63f0a381c609025a1c0a7c6c1eb11b93db65258b8d15362db47a6c2a505d222da78cd0d90fe91c0e38184e29e2b45b43fa4ed1857621642474e338afe0d84260873a91a700b44694df78c821c646b54de386c2175a6ecc2a50c121c726c6c165032d30ee3068451099621c423d8057070204441a283ef203212b2600c60d17830bdc3104b77a12204d401682b510a12dbe02a8fc4969707ac1af87f4968b0d642984a8f8c02180c54748b985e222e259ec5931fdd163628b858c87bf0f7c464486382f20ab44cf89e310c613c41ffc3ff03312cee82f836711912cde86c8d6a966b15fc15282e9160707ac87a4af9825a38ca57bc57f124d1c0e381848e886f10ac21b470f8e1e162a231c03108c52bce236916d2195139e2ba908686570f5c1b187db09ce1be40b2873106560c42570c34907012a8617c84d095072144188802d0062118c85d4a7d86c61cea4f4c01b005a27a250ac2ad05ee285253dc197033229560278122949f09e40ee4a2d82121b3a511c44b21e1288683e8198943f03ec09a4a1d88420f9250acf430595284627c870909c5283e08a81fb059d27a6091819693cf18cc4ea49e593c602d488149e386224214186437386e6150245bc109116d275e0e9856a939b10841f149c18c1e27024e3c51b0a8127162c8914c938716442a249c1873615aa4dcc2e9057126de2268f14936b006c018837e90030bbc46f47c78fbe1f1c17588008cb73b6c6c88ed10082196a4d9c0bb10c51ee605987b89343021c00f8990844b232418541e58046079411280cc933f021c014885093370bcc1788920932f14642d0858c932b17fc2fe89f89327037c14d4991861a0c3c04488c8931f021c044830e931b04b472a48d382ea2142464c2b3056a00ca45fc087010a066a45cc2e911f122d606580b90535229617c862291430c2c7a685ec912f17c486f48958fda1f2417480b291270d1c1f1488f8be20acc28f85ec911b135c77948858b223fba43bc1651e2921ce224847890e31144265847890df15ac2b38867884e0e7a431c0c7037e3d4242fcbc106c62d4242ec2b910b31af43804857868e0f9a1f7c45107dd1c0e381870c90ab173c83c43ef899645ba012c02507dd214e017801d02392146188830d106709cc11348158be6400a3d9c12d03d6386a341c1eb11a5063e152810505d21a0c0c747819e32186a0fec10321ad00960fe87b508a6463c21c80248ef7183c2f643f193d61fd2012c41707c600c4012801d07e11cee39d90ca8eeb0d84883873ba1c21c8239cc1eb11911bbe1b184e68dd7179431046e986c60d8457c46af821211a2343c81510d90fbe20b83ee8bab0d8c83643f38062089a1f7c43907c907f621c81fd0d590b7e2ec85db0ac907f616f81fd0b2616443bd85950eea0fbc1f989cf166e22945b7808f087e0df458181211eda0d7c6a443f387de07f42ca85930eea0b7c2c883f31126214c45081eb0a2e10fc4388887054a0d7c174868687e70fbc0fe85950b261dd416f918b0b221dec1ea83f30baa07ac357808f024204140ff8d3c8d5f17540f585170b26)))) (q (q (ReplayFast.packedGroup 6 0x7961958faf03c914a627c85d686570794318873b06560a8c2ef82b5055a400c41186230a52269c54d8a03117a2a02294c85f089a14a4495432b8e76079431b86310dee1c14311899f15360cac21c8a80933f217c195844d0a5210e4514485f93c2292c0f582eb054a3c641b0843f1631188e51b8a8b13aa0bac1528b030b02188a37bc9530dee17d44b6832b19d91f6e3a8861a8def17d480186f68e77079431b8631156607943098fa90c6e18c439d85eb0bbe0ab43148a610b3a14a41ff844d17691cee0f286131f5218dc318873b0e0a29843ed8bb48e7707943098fa90c6e18c442f8f910b3a02645da844d086a1cec598492b889a145c501892b145126760118226917b07ac45e492b8bfe438a459c12d1c751cee1b085810e75217e8cb81e4904b09b419247db889a14a628b85288e530a9458145d7889e3d2a233c7e9033107960f282a30bbe0ad415684670e52400c412882310be175c4f68b4f175e2ab40f583630fb61bf436289b88baf145c4b5844d087e218c4d485d703d627d430189a490c70d8c536485f944e296c5008a4914c60d8c28b844d0c06175a412c9d316f62ce451a81eb0a2e208c5b583d7087e2c1c1af862b0ade040c7fd482382f229ea394c1e508ce177c3948abe900702dc0504729855a1ca47d488310a1a28823f4c4050c511ca62ef82a30bd618a47d483ff1062145c538872714e6416432086f308d2040c202819c88cf119c7f7859d055a0ad42ef8729055a179417c86208ec717947ab472994f60c14354d0130665119e23385e521411a0e5258633148d119e2ef9003055a0ad423386a90e5210d40b2830502f2424419882e503fe1d8c3f48683089a200c4c2468396261a0c15ec10905791fa651d8a5d13fa27a4522476396ba2de44e78a31150a2bdc0f5812d1c411aa623385df20062b9a233c5df20060ab415a82a308ce1ca421a8165060a05e4198833305ca09f441287e910be1134354876313b227cc57289a28ec711344318633137d1aa62f282a303d6208c15c86a90d821b0c38f86fb0ec635aa42fc6831e320d8449547e98fd2113442f88630c66286a42fc989147a27a44ff48259f5a123c0f5894f05722bdc59b48118c6628da233c5df20060ab42f282a308ce2094459844d133a20444cf885f15ba18d44f9499f889a07ac4d4836115ba2cc431a8abc933b136445248b3916610d44ce8ad910bd26764ce8361021218aa4cecb190c6a2aea459c4350fd120967f785eb07ff05e41ff84f29023113428b8811147a285c4ff86091bc5204631d886314091fa628b8a39148e27ec509844b0c123dec8334703889e1902233c5df20062b2a0f2c99f08ce079485187e9104a2ba438188308fd322cc23381e521461fa419589408fd322cc0f2846721461434537899d133e20445398703886611143f4870302e20a54561c0cd06420cca3f4c445086617d48099103066605c43f44a6f8a1a29ba55fc59d0c5129be4ce8adb065618d456248b388ce428c4a8450d8a02429a0f2c4672146079421c883083cb22cc28681e513a210e4510c435135a11344d7836110c626a44f3c9f103d6297a4e8c4391f5122ce28685f520063e444cf8829087610b4202819902e222cc82649af966618cc59749ad94e62eda286cae90a1a26bc4d5c63513e914362868acd15da164c7c88adb22fa07ac21f89a906c22ccc31a8abe93533c543ed48b386424474185485f935626b44d4844d10c5155617c90e4891f279c4e842e785ce1ef2233c55508ce217c4598a2117362f545d784f9091e2ab2510c99d14420cac4b54a2196862cfc53f89e989f2123a4cecbb706562d5a459c5550def05e4428801b0ded217e2aa846716c22e0c384816502f22dac82c84f914dd1c264288199003641f2382c1790e0727a442846f782f22882233cfef0b3a1c0c459816502f22b0c21f84670e0a113437b86e910be1f6c379870909c613e44ad46f7887e0cac4ce8939089a13e437b499d8b7617bc67647058e0a25144a984f9089e138c386899d11cd119e4a3896712aa2bd422584670df21c7c3fa8ad18d0623aa561c7031fde16742f78a8385ee29968098334942b04b41c68e529167214450a89e890bf217c4f78a5d0fb607ac37c86fd0e3e1b1429885d302120afa381c70313ca05e40b28fef0b3a10fc45987050dd21f6c379870914ca2e7431a8ad094cb113c27184f913091c163828b7c8e0727940bc81651fde16745418aa5087e1c0c532832b0c6a2b0a532c63515911c0e27c844f0e060cac37b470389f218d4227870314c92a9631a8916950727940bc896d12a60cac4a14623887e2c222aac5550872188a4d9c1711365188e418862314e22a0c5528633173d2a9627c8fa90c66123c5584a83813229ce3198bb294e32e8c5c18bd70896218c21a8b32891f112c304812d0e06123c0b28701032e1bd487647278c02180c548462388722bb2104c60b0411155659e88d30c461c9c21a872902ca15544c28705089a200e401836108ce1bcc38484e309f218cc5cc480396162b94538470596ba2b4c54245558c461c9c469872902ca10d459e88030c66155422687050c1629cc1b0873b0aea2e4c5728aa4942310b42874729942a29ea382c555089a13742f78a8302ca29cc1b084670de628444ae45558a2e2d7c582860109f2113c58a860b22b2) (q (ReplayFast.packedGroup 6 0xbf625990c484672b2c26084b9161a18cc58841e596c212ec583419b83ca17cc42f819b0c5208cc17e859d07be17cc314902108a2131c21f851308f210cc22290131366452456143df87be0ffc39a84d305e618c42728b51155e27bc596835f054a07ac2c091570571139628b84e515022a4c2fe8a7689cb145c2ff82a509ca278430f89dd0e061c62272c2a50bfe145c0f58b031f4e1604588844f16310ffe2f986bf09a6131c40089950c62297450d85170b021e042c743df82f2111488142fd83ca17cc31482fd07e6131c801823310be0f7c30988310a2e18c47f28f6707fe18dc55943ff83d617fc7d38637089e2e821efd00321690c261778a0285fb114c1ff4233833607942f9862904660bf42ce90210612144c21f8445202626cc8818335066605e417283210e6a413c61d85d68613134c26384d50f5e0c2415184e507be27b45d78aad17aa2e6c0f586030f250f7e38383df0e521c9c3d644e58a221ed2184c30909c91ebe174890c89cb13944f68baf155a2f545cd81eb0c060a943c944e58a2e1c1c1ef87290f5a07ac39382a514fe0f5c1af85310e2e13923d6c9db1392191c4d247278e4e07ac15c8f190d760d7c37f8b3f0a5229fa394cb0f14ea191c57e43df93ea2ad459983df16ad1c1e5a189df15322c5c1efc1eb20e50bf61f984d5098e134c2f99003112a1c1c15183df133e040c3d682e505fa2ebc5568bd51736180c294885905750bf639482fc8f5b408419a833104da0c8c82647298e521c9c4d7863313e2145c58182bb0afe1aec3818b9e8e531ca4599470787e6135426380990e0e27b45d78aad17aa2e6c0f58603054a0ba43c9c85d0a511c1e26984d50be6400c17e8707131618cc1748ab08e0f145c26a84c709a617cc80189af0e521c9c3198ab1173e0a94294844f0e0d1ca64fa8bd7156a15fc39442fd9766277c54c8b35162d08ce0f285f3033618a442f82fd0b3a08cc35fd0210a2610fc2198445202626cc19a833305ca0c843dc80cc8467066c0f285f30c52217c17e859d2042134c26384d516ee296c4cc87bd147e280450c8a2714c604b41af86471492114c0bc87b522520c2428187b3220606644d9847705660a543c982331c3a38b41158e288c8f182422783d709f2191c29442fd85fa0fce2f986290a2610044d9847908a6114435f42fd8be6400c26a90388337066c45288bd03ca066c3d785eb11a611e423d88a50c26217c17e82b3022e08141798ea903d60fcc21f85f3157d0fce179836d0f5a0fcc59d47ad8c721eb24d5c4ad2032129a1efc5eb20be05e41ef47af8336184c42f81e50be61ebc8018309114a234c318863915d22b6c56389ab07ae0bf41798eea9357287401248d3914a07942f987af2006066c30984d3098e18c431c8ae915aa2b1c560851705e617f62fe85810f02441245ec61305e618c431c8ae914d626c456082a50b022c0a452c19b0c26217c8be4871875e058a403c5f90bfe2aca3dbc5730afa295a3d7d0a90335187e4e59105137d0fce05987ae8337217c0f285f303360fcc801861f0bd60a8c2f282b308f611e4081811706b2229410282fd13363aa43db89d9230a3bac3d9880713da07ac52d480787ae292431589de8f6705e4279461f90be07942f983f320061ecc86a81170336114423c861f11a60bf44cd85131d0226cc03a81311a1a200e0a08e3a8c3f187c3068ae08f6707942f983f320060c240cd87358a2626cc219850e87e70fcc576430988a605e4428803106111afe50885128cb7008c84d43f39fde16740f283f308cf100443843f383ca3fbc0cd859d07cb17cc233851302f205c450843098f6a0b9e84184f2833707942f98a052006135442f84c709a6266c1f285eb0546196c173847f06b244a48bd819b02ca0c2478c8ae8861307ac4ed89df13ea2b4c4d2419b861e0fcc0cd42e78cb60f94159885f03ca13544cd82fd098e2ddc26982e70be628143149003022e08143d986bf22f6408440181710612201c39a844503d601dc50989de900f143c210842513f91cd601285c313711afe0bc87bb1005196e1f281e50be628148018a17060a440a1f2c85f03ca13544cd82fd098e2ddc2f98a052006134c1f2917b117a067439d80dd12550f9642f81e509aa266c17e8a05098e134c08b847307ca0c34185817102f2064c8bd88bd0d7e1cd45748807043a2ddc0f285f30cb61634287859f019610942b482270c2242ea45ec8bd03d626aa32dc1e50be6400c42f8181004a1114809807703fe24ac4e789d487cb079442f84d513360bf42f98a05200627940b88179060e0c94065826d04f609dc1f2865b15d1200e0cc88031ea1285e05b80b50649284e4ed89f521d226921efc5eb0f760f7c2794a0583ca1354576465b8302064c0ff89b9139e196a4fec5e90bd6045c23b89e986ae23221f9c053217e0e0405b83f293b327240f58a2693ab3a9c6c88edb1dc63aec73f83290ebd273e7e183d7128126e674c8ead0b123a9a4d1c3450745196e75d81c90cb51ece4f68a5b155a1ecc5cd499f8bd622fc7e2492b99be386c0a08e68917b1ce4505485f83ca17cc1568119059e3e440ce885f102a1cea42fc7e90b391fb62ba8bca8e770674028907d03391bde2c0857d1261188e1eb8b3e865704642f986290b3a0cac1568119059a135418045d781661fb2195c4010901) (ReplayFast.packedGroup 6 0xc841959037203a284c0e086310f962074415880d025a15f425e8e56838301a402d81c10f9204b44054a1385ee12ba0e0c0d3038232ec7278e271cae395401b8a128383034c03e815b197e32dc6568cab1972153c12e833d08160e447cd81c10cc12b8628981bf030a04c44de49bf8d5211dc02b818100ea45fc02b89be95b30f044044ad38be618a24dfc1850302047407789bd937e26f2562c33d08160e424dfc15b028a32924decccb0282381a354c5f30d5218a24ddc9bf13791aa656c847b0a22134c03a90d50be62b4c35489bb080206240c28181158a26fc2ca8add15aa35c24dfc631137d2b7605a80c9088d26ee2008019005e0e042cc85910c6e2bec04789ba8d53100409b80b5019206ec354844695b301d40c48185030211c428984e91916056c6e04ad3a1aa06240c2818100ea2b4c26a851308f62b242748ac495ab105c4494ad3935e16542c989bd937a023c57e49bf937e023c57f4ac395a62b0c8488db895a70b940ac8ac32122322a566cfd50f2e0bfa564c1bd026d28860a78ac2939728844e58c92958f24fc04788d6958b36840a08c8a958737348994ac18a72081255ec1cb04561a8a55dc1390286351216ac2d51d720b6c77042d585ae0b547614ab981ca40c20edc1db04e23e2255bc7b1009602dc7934aad8092048a54dc137026a02d400c8076883f107c1a683a68e5b153488f869f0e5a161254cd0490722002e0058a978022081a1aac35509e613bc2a08a93868e2732545c0ef02692a1613c821894eb06ec09b4a738212449a538c503082e13b2537c32b0f2e3f541974a6d89de13cc21083470656264242ac10b21ad172e2e5885494bb03647df8070840b016410246eb8dd60b2a1aac5e709de13cc1aa89cc94b715841e94a4b861a177c18780890c52166c7a840259a0a00923bbc089010a092c3bb4a4981ca01940df8fe0948b0f047fc40eb81d606840b44a3b81ee1d92518c1b11fd928860a681411b4d1b8637a86e0943b050470f4a1981b201c2509c54f2081284671e8e831a1d281e225848c940b04246d749fd827604e466e49f7a13201c24fac595052217224f8c5f30bda11cc16740d58b2e419204ac0d501290c760d2831c8ea7154c3a982d893df10e41f149ed851e0a2406649e980ae3d1408f49e789a6144a4f2c1411c9d278602b837e93bf054c6f78d0d027638ea4eec05300ae06524ecc0c7019216d24eac087011613ca2b6c33f0ad927462f185e50201268605d80bd064a26824e7c51d06d614f24e5c14d027232ba3f1c4bd098a1f8a4e4c55f0bd91136226846c8d070dec34149b9833a0664078909c9367153c49749b180ae048a1abc45b06ad10b666b842c8e3b07ec38e49ad85de23e24cfc8eb07ae2392093c501024d26766e68cd1225e32524cdc3031d4126561b5845508fd234e3079152917b021c044831091733b2c74c82311b0520060458800914b06fc1864895912a3b346c5822f1d45225644a822b0462361244acd7d045a3a7214bc0b1017a0a5a271c57b12fd05de0bb84e2809b013403c485f818e3dfa42ec5910a7d0d0615682cc82a70d040a9813d1975216601690468c472e2c3118b9a90030d1c019430985e60c223fac7c71baa32740a08dae8fdf0a4412947c78f7a32ec0a68e148f7b04e409d8cd88f6b172421987808443162411047b38bd617a44f447ad816a2a5a3c9c43920f91e1613b82148f0309ec2dc4425884a0e8239ace951a5e1ca60a08e568e4f11840bb82e709da13bc1f181771e651c7678d8705021e0b3238bc53f0bd20b2a386c53f0bd2147428f82cf0e0f043c0194705855e0ac4019468386d61a0a381c0531f451afe05987848d07046432d416f82de065a32dd0fd059e0abc019461f82320b42301c44f09f23d822fecf0f0066044423d45d79242163e176890c8aab22e446f82ed11c1143607980f50bd9139604b819889c71184277448f941213e4503442d8bf62e5a1ffc99b07e70bcc400432b8642402217ec32b09820bf2195cac909762ada17ec4b9157108ce831881908be0f8a04cc19b096608cc21c82fd0c26026441884b30a260ffc30989b3086a10b421d843907e640841958581097e3eb43e3904d06420cc427182e505462c0c247432b8966144c1ff850d136613dc21a842d087610e41f9902106560cc427182e50546177c3148405033206740b281030dee1394581855489c70ccc1858269133a3f521ffc4b30a2613144d99021087610e419583330f2e0f96134829a865710d419086310fde413204cc513136610b41f9809907c90bf60cd823308720cac1ff82fd10610ffe0cd84b30466144c195850d087226cc27b8435085a10ec1f983ff05fa163c2ef8fa90c5226b4202844d033206744d7816502060d847ac84e28b1f14342c789d102ca26b422689af09c60d84386871720ce279c3fa4555937e18cc4dd44e58a2e1a0c7d6844d09c62bcc38683610e3a27dc3018a1a87ff066c2598233065610e421a83f318023ea4272863307fd0cae2598513136610b41f9832b07cb143c0bc87050332177c3f4432b8966026628989b3085a0ab404c850e83cb079426084b9161d08ce21c8aed0656066c119855509660f92119c32b0aaa066c21a82328b1f0c34428865b062113962608b2e87ff130459943df8c1e159a195c19b065610d41198aed0336))) (q (q (ReplayFast.packedGroup 6 0x34fc6a5841303920ce41d5875281fb35b40c18d60815702ac4ba89870ae225f2075c97511ea07ac46d40ab815625cc2bb896e815715cc2be897a8083439c066403f864e17cc03a80fd007e11dc07581e902d6046431480ab09fe0104196868b0cd101060698075007e11dc07580fd02d604642f986290a2602ac27f80410802106c19383330d52404c1d4836f03ae167411480910cb21a440e281a5034632ca0ebc1410c9d02ae200853b01560ccc122903c815707a4289841b00ae034c193832d1ede19a410282290b2a08fc0eb81c50156068c12b868d0d2700dc3a6468d995a32ac0e68cc11e7232fa12bc27b0b69075e11f82290cd2034c346865503ae024412b8259006e33a2102c53b0802081401883810d1f10fc2ce41d78d261ae433480d31fb505ae03a803f08ee03ac0f480fd064e17cc0b582290c5216640eb84ff09d30b243a143e5838a1a4435b41d781a6010404886530cb21a8434881c5015606940d081a3137a42540eb815b1c560c1c72241d799660c1c656416b80ea00fc23b80eb03d205ac0eb84fe83d307a41f28145028634321f2c1e91962057465d41e982b60564401416b89d200fc23b85130be607a419380d300ea03f401f84770a2603ac27480410d1e08bc073816b087e1b940a0814507ca33f2372c64f07ca32b2327c32702b6056471d832d00e2391432781a51e5d1a3e06987690ed602447f186590d2207140d281a31966056c72244e981d600fc23b80fd00ea0c9c334868f066a075e01f8057059213a20b5c0d300ea00fc23b80eb0a26106c23a80fd064e17cc1d486e502d60d1479b88090cd21c440d181c5066a1a340eb86551fd613fa388c3a9068a3cdc3888cbb02ba131465881d709fe08c4851885a8e23056c0ac81411c761a2c0eb84fe8cd319a40ad81411c6119a63348cae83af0b2416381d7158217b2372c3a903d3106c354416b83d20ea4193862908020cd40b5868f8d1613fe27f815b14391a2e0698feb0eb619640558f2e83d307a40a08669828a340a27fcce5028a32a2274c859023907a67188caf076638ba0b5c057059214ec7fb416780560e020a7c6310c6e230a086c3f715a903b6286811c81d700fc23b851301de406201fc07501da054401f85130e9e1fd201fc51108e2134c076814f01a601d407e803f064e04e40b590d500fa17cc404810d197a32dc4ce81a700c610440e2868d0d1619e432a86e5012203ac6528167195a0c1c659826704b633044e5841d0d51059e12f822d19660cb44e540eb997a059407590af0fe5043626990d5101211c407680d301fa0c9c84890af021a06840e2868d0cf2059a0e0c02d02690436069807521aa4244076816b007e03f403e83270be611946668cc71992069c031833d038a1a3c34686690caa024411481c1002604340e381e9056e331410282dd8a7618a20e0c0e9026905ae0a680ed80ea02340ce90d501fa03b40b581c105ba06840d387652122370a16ec0d300ea03f4046819d01da05ac01b8327038a1a3c326807083830504288874f02b636ba0b5c16b21aa144c64f84d308e220244448c99091632248488c8b102642bc405888a81db034c03a808d033a435407e832701da424427484d50a2207043b281c505ba1a2c6448c9f0e22104424584ff0c6222ba16ec1c1076a42440e8c1411b65070684883a9101232640a08dac81db43541d4880901a601d4046819d01fa0c9c0e081a1038a1a2c38880ed19320b7428988131bfa135478f8df9081a074216ec51102b637ea0b5c5110e9e0b72076c32701a603f403a90d5038206840e2868d0cf205ac07642dd993a05a60a28c8881db457c076816909ba3c7c3e585111dea0b720b5c32701a603f403a90d5038206840e2868d0cf21d3c4098f1f02d61f2e3e583b5193e202e26f8c9a8f97381426f8e008e9f435428881bd08f6115c09941d189be22c431884fc83830ea4404881c81fb03f40e083a903a24354404818503121d3c4064765834e068c6d8474f831242441d48809028245746d640fd83820ea40e890d51012034c03a80fd030206140c485f31932322c8488c89034613a426a8511193e122c56183a9101232642888c9f0822018c03e8327065a18a464984010e9e199c7b98715011e13fc3188b3e8e9f095c1838c9083a303f403a8181030a07041d483270be611dc289841b037e1aa419083351f661f2c078830702fe1d9481b880910161d3c0a281d1196d1d3e0698cbb1a4634ac6818cfd00be068c205822d0e9e071c0e68f8919e1202e7d98057101520ae1de83b31ca1202e0ad80d3028204747188e2b05922af470f44e98a2613a423d40fd80ea06040e083a90be6202c28984c708e211dc404882b066618a435484010196032420b84ed02fe00b400c802f01fa0e041858599044d20ae0c28189103b322c406cdbd076a3712405c5f303820ea420d86a906651f261c0802f02391aa63148401101507060c280750be61aa423b851308362b4c4df811303820cc4199901301ce1f2480c89bc8f930bdc0dc8acd0f2e030c11d829a83831aa44df8ad3080211dc289841b030a01d42f981c122a2202c19a82f70f921f2a405d01301ce111a3e5cfb313791f260468087060e3f8c19a89bb0592092a0e0c6a908ee144c0df89bf0226106c0c0807506de10fc22083c115c2021c183817f0eca) (ReplayFast.packedGroup 6 0x9cc524465d8b7e1534103808100fe35041838d38840f096403082070d62071c0e6822910663502000c54d00021972407c1a71a75000600080091ef91ff60d181a11a6e34e40ce8a3a876306ec09b849b1a9e0ec46a9443d882635547969111087a40ea3fbc79f0fd734e4359c1a11a750f962a9833908260e52194c6b3065206941f247e7812e06723f1c59322051f7602a811e893b12745ef8147182512760ac814317b903f607e90dc892b127424a85ec8f831f0466c8e81028e38523e0d1310292057c70647bb829205540ad8da28b8b113c27042939cc205640a38e1085170a4c2e2828a8f3317c42fa81d30405171621f807a85170a2c148878c851717bc2fa829106060a2c2e285ef0be617d414883ff14aa1eec611428b85161f0401d85f30bea0a4411487dd01a21adc32586550122060409087990ee110a624484288fbb17bc2fa830307fe2ff23b3c5ef0bea0c0c1ff8c3087fb014c2f885f307f9049602b812487fb0d1c1fe403980721d9a3e0c2910f82171414885ef0bea1f740ac91728fbb17cc2fa814d213a1dc23e0c5ef0bea0c0c1ff8c228f7705343b8465d84ca19723b3c9b1181117162f785f505220c0c2fa85ef05220ffc2e2876701de305c3cdc14118451d9e2e282910bea17bc3b34799852217d42f783ff0606053461147718bde17d418183ff1815171600c8293052217123b6c94912ea12de25b89568b8b3c9c3c6428b8eda0a2c2e28c6318be0ec41da8c6115722fa22e2c28b052217bc2fa8075060617bc2fa83ff18b231741da8be485171db41d485db0bb217bc2fa828b0522171417d83ff18ae26ec791801b0ff91db62f785f505220c0c3b683bb052217bc2fa87708edb0a443b6878d8bde17d418183ff17c91dc61ff8c5c8edf10e41be476d87520a4c03d476786060ffc611814d18151ce618881b706151cae451810910c91b3631a884e8c8b0424083886c8c2f185c44e84c11111185e25d84b9110d18564708739123104f66e6899d1442323409e8ca685e7038c03d421589721fd2102c4510ef5022e08c88be803f2c2c045801f0c621f020e2c6450409022e58c81c5002e009c15b82150302047404582f3017e02c4042802b010e0414102843921aa134c1cf807703ae1e6c30a83b5198518563dd83d70fb90bce00f90d5087e1f8a045c08b010a021c366872b1cc606246b34215810a021c0cc8766838b0adc0428027002e021c09181950ece007c30a8087056e021400b8027024606543b68205038a2c6415b8017004e048c0428087032a1db43958215003e184c21c843f010e1fac26d87dd024e0f5c3f34215803e184c04383a90b02136c40b8439024e1fdc1eb880e838b0adc0428087002e009c09181950eda2c6400f861300560bcc10a81c5075215ec3b7820509b610e484691650f31085630a801e838b185c2a382b7010a021c00b8027024606543b680bf017a00ac0148767040a1e1c10a81c50a9e075c26683a68e57022c04280870d9a36fa30bc527163216ec00f85850e563e1430b82b7010a021c00b8027024606543b6876f1abe1a540e2878d017a00a459582148edf1dc43b78b2ba2ca2d344e24b19a1a6007a3ddc7bb09a61f9a58bc0850112402a589c0170052080a387c4d308f513861eb870f09c1010605e80b10081007e00f80bf00561e94851839f04120e9a3fecf890acd1eae2f285e90ac90fd604783f48efb39e40a08e3485c3182409682e08b73113c59140418ffa3fba00fc01f017602fc05880bd0082021401380170112021c5858311162616e4810811d0f361eac3cc877d0ece169c0828dc6962b153c69441d79aca075a589c5e51a292c3e69e852b1a912c3623b838296170224043906e8e8f1d1c7ee8d7a959f165c567453d8b2e14f2584c5951fdd2c16582822304492c16019817d13212bfe06f809e95eb17c42fa8af494a318c450d4a4d9fce0cd23dbc63114c115de3db8a4d0aee294257ec5df11792bee7e8856695ef18c44a94af5848607fa15cc5d3057110a6214815118592ba61818c5c95cb27b419943fb87f6038420b844695c33dec29648bb9176033256acb7f0c662e0a561c1c904b208321fec3fd07092b061e98a1d81c2100c82249bf8782318a4dec5090a2526ee2f885f31f3122ee283909e916322a4084886a8ae7040c2f985f50ae5229645d8571118110a621488a50bde17d42618109147d10a62598429098612cc21485ef0bea042447a4573917e1db2214c5f10bb617642f785f30bba1e2c4a4878d12a215f42c08573129e249c4a5839b095a159425381bd085216b422180cc914b17cc4a2488b89323cc242cc2230621207600d8ff0901b013c01981110149202e13b81dc90130abc16548038b3207dc8a647fb8b3214fa3f9c37508f11f2e0dc88a48ed70e142698380892f125c0ee4023806200a4011801b04491da60e990428ecb014483e4711a1aa131c12bc05708f1061e214825681fb1c4407e81871cb91d6e2cb85448e8703c407a84ee8e23062407e46e588261fea35bc0d100e11a8620c83a48d2313547ab468d8d163b1c77f85531e151a2e3458ec50a963b22345c54f0a9a3c02327c64f030e060c6b7464f9ac6062472f41d783ae352a0e2c1c51a7d13fe7fa83ab803a01da102cd4f1b8206146ea41d79ba206146de41c59b6a06146e4416b9a92)) (q (ReplayFast.packedGroup 6 0x352c2ac821684e306b469f880f04e231e407b8d3901f203ec12e802d069a085a138c0af016e40520d6c1a1015e03dc69c807f04ba06b46a884150ffe34ec030880f0cca1ae41438d4104e60ec46a341ad901e09740178019005a06b4209840f083e352c6a68547094a3fd452287530752352463c8d530b7e1a7413886510d721b4c142858504523f1a0d6c061101e068407b8d3900fe097433286b9035a351c69d83b190661d2a0d6c80f0cba354a0d0c0f70fd502be69d81ad1a9a156c6aa843701ee34e40d083cf1a7e018407b8d3900fe097401380210002137c06680cf015e19f40d68d4d01d200bc39641ad8ab6355420780270042000426f80cd019e0f3c69f806101ee34e403f80f904ba03a41d88d4b07aa12840d68d5087ab156c6aa840f07aa009c010800109be033406783cf1a7e03dc69c80fb04ba03a427a88651aa10ec62ad8d55079e34fc2a983b08ab7137c2ad8d4701f603e40178bf70f0216d42a385571a960ec46a691470c510ec601380210002137c06680cf0ab6351c1e78d3f01ee34e412e80e9081613d46a886b307622a6227ac06100fe06b60d680af0cfa35ea26fc4df0e26350420480b90ab6351c1e78d3f01ee34e412e80270832374c20d8d4b1aaa35442a981ad050d137e1e780f701f6157c20d841709ea34e420b8d4d0836354426f84191aaa15a469f84191a96154c4b2471381ee34e43598409079e34fc03080f71a7201fc12e8bf7015e19f438980e9005e00b4113816d09ba3c5c1f3471381ee34e403f825d08120f3c69f8061015e19f40748d4d1af6106c6a841ab83560974074802f050e19de0b6840b09ba0fa46a646439bbe0e9a2b1c4a5074d157e01080270002033c7d2441f81f203dc20a8413081e35446a58d4d0942107a2adc0f7062a03e4186443781f203dc0178021004e0004204841508260f8c6a88d4b086e12847fa45598ab6158c2f6434d97ee0d346aa84130a8e01fc6a983b50fee190a27ec0e51139097612e8255079f00b47c4434d8ab2272212ecd3f004209946aa8001083a0972130c7fd113908860d18d3a841f099424585530e81077e213800104de205c3fe41c984f600040e0c32d064906f61378fa483670984110419f81ca01ea056cf790b5102a61d483cf1aa63f046a440019a76067c6a78001028a34da000c0ad1a86000463c80a91aa6070469f80b503763f9c6a38d3d1e4e098c0e4801d03be08320cfc0ad1a86000463c83d105e502a634f86df0152354c0008c79038234fc1d483d107920f346a78d4b1a92153c6808487091206cc6a840ad9aa6000463c8d3b038234fc0cf825901b602a41d483d107920f346a78d4b1a92153c19c8a99015a104434f8d510dbe06f41c984891a6d077e2a3854f1e42352a054c001015231e20d9c1bd1a6d02a605a807a8003354c00080d71a75000605481c11a7e067c0008d4b0a9e0ed454c82630abe351a000c1c11a7e1c4c6a880a9033e083c6a68083069a00040ef8d550abe351c0d9869909fa34dc24f8867005e40ba27ec26305b61b641058547001a3f3485643878c6a13f21a6c3c703bd083e10784352315083e1a6871301923cc479e817b216d02a606480b50e263544208840d1a9635341a680a907520eec6a483f713de111a054c0a90e2635442088d4b070e19242068d4d069a01c40ef8035007a0f1c6a48f3107ee4232056c0ad038234fc2a78411041e35440de81bf1a6e0b6c6a343879f0a19dc05681c11a7e0e1c2a3820d001a125c0cf80c9036a06f469c8d51081a35341a6872da01e0fa21c3c3871aa21c4e0de84968abf06ec24bc8bf1a750e1e06484f7081a35341c3834d083e0f1c85281b5216d07060e0871318f1070639680c717ee00040ef8d55043207042af84968e5b031c7c480b500363c9c69d88bf18f11c4e05a80c72241077e6a7815b1a7500066a98d3b02b6353c389859f018e000469f88891a6e3e2410c81c103be127c8c64713882610542078d4b1aa235341e3888a800309940cf88891a6e34ec06b800107520ed41dd8d4b203e35221d3c427074d07060e08f8887570f241d58f208b570b6c7ba869f0dbe122468042719a7a2c3c39642118a8e09c46a0826b1a8609e46aa805f04aa3f5c38982110b5620ce2df8d52842318bc6a88511106634ea004c1af00be0b6c00386610cda1a640068210800f001c004912a91ab0954135826d1a7e351c0e682db0e8308443378740917f050469b48a3828231e244ecc791113050469d4887828204c469b486589e6143a1e5cd3b079620ce0a28d4e8fff15346a947fd80ca038c06640818102097c330425d84b209746a18fd91a811d4e1a68f1c8e7b0d2484b46b1837a04ca326c54f1aa50c666a08d3d1a86092c11588d4850f02043ff420781ca081c1d48662840f203c6a985bf04ca104c2a987fd0e7a16ac35a80e500ca09f454c8287033e0c646a386b10c9a35443a9841b067a426c1038d4c8ffb154c2098f9b0d320e4400882d8840f350c6a0825d039a154c10686990d6a354c2df82071a8e1d2c69d42078826081c6a88d3b01b6069c32e4207840e1ff469d4817803e354a103c54f010216fc2098207101f036c69d46b1882a203c32e464d8b7e153400f8259038e002400181cd1a8209cc1138229060e0a1469c86b50c9a01c463c86b11aa210540d682068d63) (ReplayFast.packedGroup 6 0x17c6a5804b1aaa354c00f8065000e000420e8075019a352413c827504f60eb419c8d3f1a82351c55c86951a9e1a7c2d586df1a6e40141c9406181ca017c6a58d5300c234fc2a7804b1aaa007c03280070002107403a80cd1a9209d413d83ad1a82351c55c86951a9e1a7c2d586df1a6e4014680406180962a146aa405f81ca012c6aa81df1a86109c6a9801f1a76019400080cd04aa09e413a827b1a7e35046a381cd00be151c10686990d6a33cc69e83c90cc5012e6a9804b0a8e152c6a5805f81ca0eaa025cf9f00ea2ae46a7804b00be05ac69e405f9f3e352c2098d5300ea35241d6833907221b747bc819f009634fc07280650002081c6a1805f0d2a350202fcfd504d208dc218829a8097012c10d8d411c8e34946a1824b1a7a08ac46b404b9f3e352c2098d5300ea35241d6833907223e6c031859f003e34ec0328007000215a402f804b03a600cc29085b11a6e1d740ed8f6f0346350c6a08d47101e020202fc59f1f3e15a403a89c703b6354c03a8b0f1a7a067c7cf8d4b082635241d6833907221b5c7c780e5003e00046a0831903963f4413584170862353414d82290365004602580788017001c00088871a75002607381bc800f00bc0308d370356352c0088d39000e1024208840b1aa2353427583e11a7610d40cf88a2800f34ec004800b1aaa02bc0038d5101ee068469f81ab1a96018469b805f04ba00640d181410cc231e40a28f9b0151002e0d58d4b034234fc2a980071aa2002407b81a900c234dc12e8221001500260d481a11a7e06ac6a580611a6e097404180a7020235542a980091a8e09cc6a086950d3e1b7c85c83e51a9a3c7c6a440a7819606a40d08d3f000e35440d58d4b00c234dc07480a7101e350c0d6826f04d204bc6aa8d410ce2154c05641018352068469f80611a6e0974074827b04ea351c6a081af05b63f7a041c1a9034234fc0038d51002234e40308d3704ba03a42758d4d010604040e08d5504f6351c0d78fca838304040088d39000e35442758d4d09ba06a40d08d3f0356352c0308d3704ba154c00483db1a8e16241398d408203032c0d480071aa2018469b80e9014e203c6a181ad04de09a40978d551a8219ac37381008353001c6a881ab1a96018469b848905b106861e7831d04d6350c40780611a6e09dc6a381af042104060088d390356352c26e84eb0e92353207bc021004e00040678fe0800f00b40038d3f1f16351c0038d3f01ee350c40780611a6e06c4016821704223e22003c0611a6e001c16d81c11a8d001e0808d430356352c0d48d550aa606840308d370362122c12e80e9069a001c33641c18202350c0d58d4b035235542a981a100c234dc00082d7038235120d0c1ab1a96018469b80e904d209b46a08d4705b6068451841a9815e06a469d40af802234e40178083015e35320d4c1011a8609bc2af80611a6e06c40d58d4b09160974074866d15760b6c0e48d468153353c05480788203203c0308d37036206ac6a5848b04ba193400540af884605f41f4400ba092002c1ca40118356352c0308d3700be097403f81a904e234fc0088d43041e203c2a380af1aa2122c20886670dbe2a5c1ca40af8416351c01380110042083c138806102ca27440d58d4b015e102c6a6843d0ad502be01380111a8602bc0108001101e0a1406680611a6e06a403f816500be0974074802f0032197c33c88c902da040426e8312841700446a182711a7e018469b82db041500460088d5500c234dc013800104de0984142c011083a3552107c0111aaa107400080111aaa350c057802700424464066420b815e203c14380611a6e00840138001050902be40780111aaa09c469f806102ca274469b81a90356352c12e80e90002032c13d82751a8e350416d80af050e05b420884dd1aa2143c22e8fa0802309c469f80611a6e06a40d58d4b04ba154c2098011041e350c40783b105b6082c6a3420f802206ac6a582711a7e154c0308d3704d209b46a08d47039a235416d820f0912354416cc5111a9d00460d58d4b04e234fc2a980611a6e03a401080270002004406780cd0836105c6a887471a9900460d58d4b082609c469f855300c234dc0d4807f00be097433286671ef21b7c1d882d9002204b41ca43b18356352c20980611a6e06a412e807f04e234fc2a986d8869b06ac6a580611a6e03a401080270002033c066841b082e354436d8d4c84e309c418ec02d042d0c4e22e87ac850f018469b807f00be0c7469d4285881213f4066427180c206ac0b2827104f20f3a138c9d10f5615942f38100841709b41398d431a82203c14341ab80c234dc00c81ab18f20f2c03c41ad80c234dc010802700023f8c0738d471fa20b6c69f41ab80c2125a0d0c66f0b5103de13583ce815f19ec34c81cd05b6082a030c25d01d200bc07b8d3900fe02bc0d081ad1aaa09bc13c8d431a7e203c03081ab04e2352c2b18d510c8635346bd840d1f0509c605781ad1aaa09e469f827104ea35040e6825d0c9a0832138c0af035a355413c8d3f00c203dc69c826f1a86203c0d080cb00fe0974074802f0d2e1a6433c86770cc106ae05781ad1aaa09e469f82751a8207341378d43101e09ec6a380cb01ee34e407d80f904ba2fdc2a385571a9606ac33f820c835b02bc0d68d4301ee09b413480f9062506b607d80f9005a2fdc0d68d3f04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cae00a8b048e4f005482e471d802a2b3238bc0151019089600a82248e2700544f64711802a29b2386c01514dd1c1e00a87b28e0b005438646f7802a2002377c0150e390cae00a832a8bfb00542fe46eb802a1c12341c0150d051b9e00a904c8cb7005432d458b802a162a370c01511911b7600a89908db700547ea46d9802a426a14ac01505291afe00a8f1a819b005406646b7802a3c4a019c01500651abe00a8f0e8d4f005478846959a36066a2eac2ed11f5166e2cd8f908aaf3c5c04c44f58baa1f6a26bc59b1fdd12762ab86ae88c700b423142ab960e218c5904235802a04543834215997e056470c41cf828e050c66e40c183ee166438b40b38b2e3e42054c6a7059d01ae08c86a720b501a608c86b720b5019e2c98f9080cb1adc1674015a26a005417280c100ce019424e8a6480b7023c11a4021825a0a947684015802a1b6435f4015802a439400a862509ae1f7c05987e108961d8400a80c100d601a4033806500b61f1409686091c4638e4658912d02063fbc86783311d1a1bcc70683151c6e1b1c0e780d7067200f47ad82ab13ed005626b80b301820bdc85180150fc21f7c3e280a90f71005626b878b09ae030417b90a309b20054010812300ce019410a878e89af1afc31286bf1ec61e5406082f70d7e137426b843f09ea1e243c8878f0efe1e743bc85150ae218141528b2315c21aec1ac8695057513d689a8789016610fc3f0844f0fca1b6c27a907e8db710fc8a484d521011b6621f88288d6f17ac23d46b3823211fa140c69109aa0a02353c5eb08fd065605081948d3f166456940c181821e9a09fcca7027e323234ec1190901030631a80c08d2f16647f7467d823211fc16ac5eb05990a4e1498d0885a70a4c65a814319a9030e2ca8f908183030431887d6818319f406180c100d601a403387d50d2e41443e690e50f9e1a7430583250fa21f0c1c682d51c860b4c712469d8cfa18843ea46978faa189433ec67d0fad1a5608184808cff14542b8852c8cfb18cc3e982e5087e414233cc5e90bca17ac2b58a4f0f5519de7ab85e10a8119c62f8888f22a912b62f9850d08ea12b2337c66f0dee32044b9466f930e2ca4499422b845635e2336c1db0f2d19ae1eb86ee8ccf134c240465f8c6218dc5aa44618bda118422f80328cbb261c46d827f1241138628c85a109c1193677e8ed30b123bda2cfc59f1e5119160d381b11c31190e7c688f68bf3231431988c0881f06ec198885e8817103c20545b190a61a9a1dfc4b51e8e1b841df40d58fe6179c06a4167802e059a2d5c6451156041451b45a9804e04722cfc4251cf5163e74d8a0a8b0b114423c45639162041c0828a348abf131c83b455b9bae27f470c426384c6097c7584559a08a092a2abd0c7057d123622784f9091906f62bc81bc80830bdc02042058be60812290c02d0a41026629380988337149c0cd4553806e1ada211c4231f0110b6015842c87b7184c1ed45438b2a1fba297c3d1221114a622887108a43006439344fd8c0214a227ac7f10c5113ae06c904089bf04fc3de442d802e26821edc5f9085907961ed81e485eb0bd42c744dd86de2232265c345069e11fa256c0551ebd129608e812100ae420210cc27704310dde2658376869b1654148834d0fdd128630591672246453413c87b081f7135409980ef01f611ea24bd089066112262cd8ad288bb040c6c6443d897a22ca21bcf550921107e085846e882b042c0c5440f881e2f2c2d38bd0881f168c2d28bc888172f3c5eb85a117a910263be8d0687d33a1c72081411a250f8621f84da87b7131425e84c316010f6602b8b0c87ab146c3bd43cf895a03bc4d543cb80ae11dc7a28122876305e442843ab93d6209a1cace731c460504675439385ee1baa1c8c4d5095d0dde228906908f2015c1c0802f068a26aa15cc1eb0e361af415c852e86e70d64081862a869b07fc10185951f710c764c383198c622622189c6370c66262a16dc1790a1d0b660a081451909095642985251e9e006c08e422d84aa09c449e408d811a08b445c42d786a20e7a143c01b005a047a142c02d006226d4567838284e703c40cc4271a17a09541ae892c84d70454087852284c3015c7fe425d8592427212acb1f217909463958107020a28ba11bc10b2165088620683d884370664027819681eb03d48ba42118a0e1064254420f8b2a2b4a105d05d03ee02b2103c0f102fd07a60278882813f013c04f41df86a20e8a0e6c5f50c420b0c2f641cb8bea1c142f641c9839215c42bc892c839324bc2bf896e837b15d44b9405f80be2ef40de85810af62eea0decbbd037a2f0a0e0c5d91e2d06f62938bbd0fd906ce2ca87e2835f00b400c8200835b41742a041ab8e0a0b3a0d4c5410bd20b3a0d1c37708fd068628d837282d705ac083810910d105ae45381051465055e0ab889f020a28aa0abc10702122182030c0611b1e35fc1158d8682a723040828a5e8107277c04181531b5205546584153829204fc64a412f942204bc70b814719b504be0ac8143197904062f8913c81ef16542cd8446815f07a43e040ad8b32150a054c2a5116d029e0fa811b059d020e0a9814b02be055a031c121133901860308ecf045e3a92030c231045a3a7a02fc821164e2c6c597404b855a0b3a005cf17088d001e0ed875d04a10006000800b18f1000607280610a8e) (q (ReplayFast.packedGroup 6 0x26bc2c483ad1375162667c8d1f0b12345a4ddcd211a52162467d49b380ae016416849af9a5a33fc2c48d34935b0cfc8a746a98d52200e20d85128383070440189a09003179c2f1880093430c4c4c3499d92be24344ce812d1ca126764af838d12f9265607390349323337401f8c86931f3c2477f85891da925163198b5686cf364c01f8e84834711dc1b381a2904317ac23e480389aa284a1bfc5a30b422e5a0e0c1c106260dfa374c12d12bd13464a083d712d50f662bc897c86ff261c0e0c2f703820dfc87586210b5e2c942f28ef105960b3402a811f005e0e8c7748d2513663b021bfc1c105ee230c87584af0c4216bc2f282cb059a004402a811f005e0e8c268837f01660f62268cee709a216842d18b97025a2aa229fc8ff025a2512268ce3f1c6e0eb471c41c185ee230c1a0910921d616bc7e983e881832b9c0e080c0877f0b2c16680551e49070641882f7038212cc25741c185ee134487584d90382230c2d78e3b1dde0efc2d28aaf025a2e721dfcaa3025a2e42060cae7018220c20e0c2f72186230c55588b31731030617b84af130213544a682f721ca263c0e084d50dd20efc0608820877f2ee45a38b8f163a14fc2bc835d077d1ba629386e906fa072477241c189aa02cc17b86210bca0704401498f85ee43aa499c6311285248622982e7068e13ca439c127206e140445340a9932a02a41bd865a8a5b145c29688730c81029e87981f7014e41ac4ca837b0dd50ace159822311c30c4439c82068347068c16642e788a60b9c40948d58dd60b2a458c12d11a11bbe33e808b06d61bba411c521104521c606e91090339208645882ad1e6a0d0442881fb0f3919b67b7866c902f179441047058bca20841cb86ea8a7f2ee41c68b1c88d711ac248420ba1e6166429f85e9041511ae438846a8c03395c5458a9b117d082e5078704832b04dc8488a8b016a06520b7c13502de04da053d0fd041602b42f480a6834717ac0d1459f8a36167a246c60109190a1601482848d071a0c3fec08b0ff91fde04587f68e3b0ba47a94521805e14821b4c51d06d11c5e195871c8e23275438843778c1a0dda386cb0b0e1909c61f58270811b09f4046428580360a12194c0db06511b96042871684cb0994372420ba1e6082a395c98f0e551bbe377881691932b7409b48c3951604d415882cc8d07022c34148c19df63c141d78d329177015c1c247478c1e0e6c22884c913550d262f6834908ea278222dc8bb21b50e762fa845121aa14a40898746855f00bc1ce845a83470abc3c481a30dd522fe7018e95029a34ba45dc37106ca1e24357870e84e709cc0ce489d89a62272458c1f30e95229e3cf88268ffb0464035847f03f61ff2451c17913c5227617f8496911f134c08c80690cce06743f68f910fce3e52446c3310b0709b42c1434f80620d3c353443d85de10f222bc1351516115c23d488b94ea0cc2444c4c3150d06860fd81a0910f2e842278bb4910718c4461486984f216d2432c4e30631218e07884a48b6b10742da485f84b22972419c37100aa120233cc5df0cf120a608c8faa904f462c25443cf8c1e0e6c2648451079e3eaa271c43f09c50bd630982f51359116e22d89aa904317ac15889aa902f0b2c16881150dd5203e11a82ce901b06fc0dd84a890070b2c16681af0fb91d2e157874a9003275c35345d18ba214c21bcc3790e09063e0b2818e8d9f042c367458186560cca271c58109c51ffe0658f888ffb07cc35747f782322654034847b08ae1afa338d0d510a61f122c2c51b0c1e114426385290b0a0dac33847f38c622aca2c0c58106311fc628487908d6303c44f145818b021ac42f990de8fdf3f3c28947ed8e060672358c319232e1ac42c0861310061f4e17f913e8d6316042c88f910b02271428d8f6908721f4a29ec5230acd14e607786b088e317c429c847086d30da429e47eb8a1a047a3f2c05100aa06723f1c51b22460d1443747e18c263ea23efca2511e20f5c52347dba06e29c41f143198c6e0c623ebc5410bce11e23eac0c7016a0a6a2c1c0e7053515ee2bd8613190624c22bdc5830af625ea0e2d09103891f4e2c891451ffe14fa238c4710bd9167e28e859e89c718c427189348fa312f42618b5a840300c400e82008b0318c42c044318862110c06647b9a12234123c4c11b0f7109361268789049d16062c089348f9f0a2c42f47cd813606722c0c58112ed1f1629487c484af095c23d47c5870216123e1c4c516211f0620c82d68f7b1dec2be8aee8f73044c01947b38a26141435b47ab8c6e18e456f477b8c6e3eda0e2c0ef03891276225810b093903d607a877a8f4f116c3a3479d81e2047a112c32b04491e3e3c789328f2b131c2c24791898e144a3c7c63112691e2e57889ae892f408424b85128b6316c44e6478980a2080a3c0c0590d5d1dfe3a184a48e7b0b0c39e477d88fe02a422b845503ea07bc0194779816e40ca010c60905d200823b0c2ff066919a63348e768ebb037c14f4753836e2b7420281988e970a1c167474982fe081c0d7804a895b136c63840a381be028a00ac0150959118600a84608ce300543384497802a125a0d6c015035906ae00a81aa841700541054285802a0a1207ac01501e9148e00a85228e8f00547a1426b802a09aa0e5c01503951cf600a873c801300540044741802a22ea396c01515c9) (ReplayFast.packedGroup 6 0x22c2fa8127021e18a444b81010a7614d402585f500a6412c4da83331f163d1458582f7022a0b144f080f50dee0d1481b85af0346059c83e8199060e01820d1c865130625f4268868a821f049c045810f02020f6c025410f8116049c585810f0359059e46c863711b5049e04580530346049c0b341a38116014c58585f50c521d542ce81a3033a1f9c3e6824907f6002c0d582cf0bd210641ab41a385ee014c04581c108a21aca045c1a30b36068c0458b0b05ee039c21c88b503a30a6c06387168347068c0eb82010422074483581f70bd21fea108c47713d108060eb81d103ee44920ebc0530346075c093c4c706f9031609380c483af022c07382f70bea0744148800b0cde105c20c841d0c5208ec3c7864d1061074604585f5202626520d1c08b0bea1aa404582f701ce068c20c89d5088d068e059878e830f1424283829482ff13444c1408b81160cca093c1270ab5022e0458b0b0401049e0a681d0818b1ffc65040b38ada0cfc1db89ac81170ccc045812703ee17d402982f705860b247b781fb014a2c2c0f981a30906061c428879f02fe18a4288853b0a6e12542d7878f016621941ec89868167230432280a7018a0ebc0598e50818b031466e417f80a62c2c19981270bea022c16181fb03e607dc0d182f70592061c56e8f4121aa41dc35685af0f1e0c440bf802f1e8a409c19f856d0b1227444d641878b221ed2093c2f716160ccc04581d70cde0b2402990d50f160df40f38ae306f212cc190849f0f3e049c0c3821086f3022c17b82c900a60ccc58581d70f1619bc86a88bf0982131456a432186fa06ca108c22d108a20fc42489a91085075e22284330655068e28d81a2830f075c63f83af0c9e00040c381851b75068e46987a7006502ce09d80b3030d03164e581a3027232f465b8cab196a330463d84110189068e0008c8f1946325c64c8413018b0f9436f80c4830f373c1d78dd0816705340a08dab075e36b2045c08b0166012c0458053030e131c4f489c70a82179c2f0851d06663ecc81380530a2212c20c3c053011621cc1628b0b05ee0ccc7d9859f042221742a087fb222e27a487c879106d60e74212818704320c840d1878e86430bdc4e8857b09a21a344be41a39322068c39a408b81162c2c150c33304030c8419186e681170bdc3aa866f00a6022c2638201059e0ac41be83331ed606ca100c0530116131c17b81c18eaa19bc1be83331f6606ce11680a68117012c17b875503660df433783331f6608b40458d1d029239320d9c2f70eaa19bc02987f10f2a1f146b98345143a264439a878b0347052441540c1805e0e0a053ce8f22c63472045ce491a320504745405380a621c406040538116014c17b839306620cd413680a70486264a053c0c100a6029c17b8335066209b48108199036e1b9a053c05305ee0cd404585f5072618a412289ba80a706cc06085f500a6408419a84db023219f40ce89b30c52068c1504053818206cc26d8053023206742fa87e880a703040d984db0232067402987fd014e1c0a029c0c10366136c08c8197033a2c2c04585f50402014c3b5881d03823e4c5a241c189b6046426583590cde1e7c17284b320b61e3c1e181c084030464035877d0ec906ce50980c1092e08041c081b301820b242714201818201a40f281b30702022c58583790cde0804271c19d013a1c0a1bcc59706f10e060d980c10bea059c16e80c10366059c105808b0a26106c3818add070206620b3c37d02ce207408c80690f0211ea16ccd5b05b235d20d9c0c1092e06cc74480c10366022c27142358a8206a428f851d0469138e58585130836111c070819d04e606b608a82c903590f6e3b282c903390e0616d85128367030434e808b03ca06cc7c884050cde0674100cd2f0e523a520d9c0c10d3a0794045866f045a3be2045c1b304020e0444281b3018208041c0808b167a0df2045c2f70116187c0d18b0916890e0606084db102a225c2fa83811a362d121c0c119009508060d980c1112e080408c8069070211ea100c8970366019c1be41b3836617d454180c109b6022c08c806b033a1df43f287928367030424b8a13112e06cc164848103ca030c100871a8367030450985f500d607947c8878f0ada06cc16785eb0bca17a480986a10b860ccc405856683670304509806b03ca17d40618f910b2604545458445202641f40d9833307b60c1c271488d81862d121e1c679068a0f0a271c4e3112a236a3ffc9fd197d1d5658585f50ea903062fa80c116161d5621984452026160238dc9d70f1d0e0622a8059102a0e02374c6e912191b8e318897687b7367c76e8eaf1cae08c445843c38bd2179433c886f0ffe0f0a0e0c99d03820f6c30d41c18eaa1b8c3a8871b0382450c85541c192de3c344ab40c18632223417281c10181223644689f78bea2992446c9f7111a0cd2505c26d053527de79a833513e717d4122862893df27bc2a6854f1dd127be75c854b1d81085610a8cef0a9633d24f6c1cf02b2051c709854f1c151ca6545872893d70c644d047b994ea1ee2499c933128122c645888c68427084c7c5833293bf015c1c149d79fea15b24eac5f5202508562a68b14839f073c10a49d190ca260a4e4d1090022012a4d7c02f003a047a21ec6370c622acc21e8ba0931f18dc31889f28c9b26bc32683af131d26ee4ca83348b13))) (q (ReplayFast.packedGroup 6 0x16244c2415991b207ac479414782b2333c0a38e0885a70b9416941598286056465444cb90a6132a23fc11713ba11fa2c4c575096915f63028575220e1c94575455f94be15c452c44b5889612d43ba455381ce0334219829a8a6b028c8cb44bd897a0662293c175062113d67d885528147160c43281d100a610fc05181d109ea138c2c444f583a20c2621a805283a321941f981d10be6028c2ab8308897b03c44d841d18612184c0e88f1705730bfc62e41d189ea0c2430981d1086a12f457841d189ea074427a90b483a307443a882b9131d13d621c830883a318c430d85ff03a2269a25fc03122ed0c261848318887b3e4c4dc43098c261f4c29381ff00c9028e051843906310bae21c903883a307ac2e540a38a4e465c43286310afa028c029859705d6134c419830903de20bc0e8430985d6028c029859709a620cc40d87550a6a157c8388457059210f2175c6470147219405182eb0612028c2cb81e7097e0a9431890f516a112fe3188a808613028c3188a288147219431883090c6212fc2cb80a30632083c0ff40a38b2e079c0518952897f18c42cb861303fe12fc1079038897f184c81c8ed7146e13d421f8a1b097e28da2e2c4f90b8911b61b1846c8b2f165c8cb42eb91ca0bac47e45b1898e19c22cbc58300c9095e23d82570f9211e2210c4210b6115ee22c87da82af06040ab453395ea18a2261c77f20e10de631885aa80cb21942618065041e0c62032c0650c62250c1bc895281470adc1b185330e461b142cb40658c62019415b84c30146184c3e985ce80cb181c0298631014615ec032888f087e162432245fb860e06622bdc43f0af625da032c60700a6130c32784d300ca07a42fd464f8c0e1914323c7550b13184c31b88070b11191631880a30b9e1d54303c4c30c261f4c81c45fb80a6134c032811b1e6a2c2c0ae80310566088c395832d04950d9e3f6848081130d9c21f80888b2f16ac16044c390ca165c261437986f2243a261c0a30c260bfc318897711ee3e34755437989860de22e7c637178912f625f8fa888bb0cac303441f83d6235a0bec17d12410d9e25e87c2857713cc54984ee83fb18cc47b40a38b2e028c44b83668147028c44b86370fe5028e0fe80a30b2e12cc8cb8fb5092d07f631b81fd01460aec81088650bfe186c3a88733112e165c20f86310e161af45e98bb516aa435c08190d5032e221c43b441f8fbe291c5128a6111e246943238a570b0a28f20fec8650bfe186c3a8863701461af444b859711e607f489442bb8146225c43285ff0c361d4438586f5083e18dc30987e10c6220c432f82bb1769107e2cb882301450aee4db845d1eb9028e2c182bb01462bda15dc41f097e191415d8631087e29da20fc64f0c8a0aec4e28865083e0d644e1441f883e1d4430d85cf0bf61b3c43a441f8dea107c41b464f8c8a165c3188a028c8b191432785971069193e2cb86450bfe0aec432864f0c361d4437a843f11ca238c1ae887c8c9f165c25f843f14a1191615d80a30b2e2194261843f0c6217fc30d87510d7a215437a889111360d7432242bb8146165c43286370c9e2a1c4ff88790216201c444861b0ea21af437a82ba8c9f028c3f085970c6e1edc31b888310ca17fc42a86c50eae372a1b3c63706cd19360718252814704042c180a286cf460c47940a38c9a028c8cb83190b2e219430982ff06ce270a326d1970b2e184c3b042bba1ae0aec8b48a868c8b21b489d88aa8c3f06e406646078e2e0cca28fc5e90a3a147c40743d9818e0f622cbc597232d16263188fa9098616222cbc7550631162631b8b8109ea197a2c1c6310afb0bbc487457b8afa2622044c4bd174101860448060838307044884061803e021403043db87b64422030c0610eed15be4268941011e236a1ecc0b507b115b65a48ba507ae2efa2adc2ad0ab6214207fc851044e03fa2adc2270e9114d615683110e721d2228cc1db1c4d1426723833289c7223c02944718d061bbc3fb87fd058611c2268c3d70add131628b851912dd12c610b8d251011125653a9054884b10945488605154d109630386091729104e4ed808f167d10260248f9c87cb39c4710814119cd0f6e2208f2687b30a6c19943c3a1fa1d1a1dbc5170c810aae29189f08297075c15540678296019a1cec9d31672023c45443938d4202ca1a4c2c5069103d628987ad01e90e0e74b8d31028239621c0c3e107a50de62ff84f48317070c0c541e391c2078c4288207044f031c113873886af1e7c4f1833f83760c32192d05306430c2c39c832485b311dc10542a187663c8c78442958c5214441fc84ec842b0b6489c82310cd1082e4d789de82bb046c0e8406780ce3a140a28e3e8297019c0a5815d1c310806065918083af075c5b8835d06c22d220ebc35f06c22ce2045c08b0345019e72b80671dd90746357845a838318ec31a8b30835b10240d68159028632ca0d6ce0f028e334a0d5c79f1f660c320afc15b02be3a1208ac1710229068e0e78d111d0a050471f411586463412045c21513da27ba033c1431d29014e4e4805313ee014c19a808b13e6014c19a858300cd022e0298f3480cf0cc4029cb0b05ee014c033859b011622d407381d081172c2c15080538116014c08a8897132a049e0fb820a822b17d402990130c520cb455f823b0f2d043e28980e7202603d620d844680a7) (q (ReplayFast.packedGroup 6 0xdcc3ca426b85fe30c2130c5430fca0d3211ac43d03fd08ce88685350ac5088617488e881270cec1f682210da2024a113cd1b15b9085623b89b0841704b4105421187521a82105c3a90d4239445458a9b1d2637fc0a68d26840f157c52941f98036406a0e8cab103a22a7a085c10b133107c60ff80eb187907060e0805311c6078e17488fa83bb06fc36c410f8bde144c087841b15ba3f3c199832b02f203840cc41cd8b3a3fba0e4c44f09f240920dec51b0c1621bc3d880cb04f20e7c8b341b38c160044310416983f207c4019413f943e13ba093c30100a60bfa08cc2f50bad03d60ce819901e22ab2061c1eb202102f631a89108083031c02040b38fea1eec05984df02a2329a059c7bb02d23232056c8a30a1d01a63198960808302d414f401180820b0c02983010022182c2fa87c10022014c180860b00820b0c03485f5100219b42b489d90a161e5c450823f0c5101a6029866d0ad216b406183248083010402540618ef23e22020c0530602004416282c9008217d4305806100d23fbc3e0915b0b8621a2034c5f50bce09ac05e81dc80c3014c056826b00d20182056c5f50bda0d3c437407983b60c8413b879680830b24029830100820b241628053060200443058079016602b487e811b055502b630585f50e9626bc0568ff50a221a9c07a859b052a156a07ac5f50c161d2c4d78ff50d4e014c56e811909da081c4f140ad935e1d2c05640b3859208444e340b18532458407381bc815b17d47fa84450866144431486a7016603dc276855a80f3014c1808f77002101ae0658fc880d302f40588297162e0a7a008c011004e04d400b8079003e0314029830100220b24020c04100c10046035806900a60c0400882c90bea346c093401180a60c0400884d500a602b406081b30c6a244c48c89151236162448e401180d2014c180806b015a2cf444680690592004402983490601004603487b905920044029813e8167400c1a983e280d3014c18080f50166135403440b381ea014c18080b32212013426a82dc82330d4c3fc40b381ea014c180828100d610e405680c101ea014c18084d50d4202cc40e821706b2030c67b84570bea040c1628ad32026170c428816503c612ec10a88c7142a235a07ac0ad00d603d40298301167a0df443880c11fde0e4c35084b30bea10cc28885c30d2a08cc30d40f58096014c180806b018202b40618287135e0b1408185f5200603d430e84330a2218a48a38525045a17b479584f102ca078c08c81b392ee172c4a941198c6a244c48c891b0afa247207ac0c1015a082c4d783a3221202ca060c053122218d449a406b818202b40358053060203d42fa862905020df4203819c81eb17d4162811904c20df4200913680d703040568053060201ac1648fef01ea049e7f7819d080a1d9207ac249033901ae025806b10e203d454581b3024d06f606580f6824f03d44388053060217d41628a8b072618740ef81271fdd008e0ed82190046085a093c1af00d621c428884b3014e08b41fc85af0336206430d40f5809603d4545887100d6166c498822d0392029a07ac0530532049c16782b1026a03d2093c05305322a2c07ac8cb126223ec4888929039209fc57c40c1815a0a140d78127009a03d40de8227003203020dec05305020c0207ac05306022a2c10582d9022603d402681af0bea122408785af039a1cd41508d3481eb0b64105847500ae040c02681af06b23fbc200881d01ea1bdc2798165046a1cd2093c0ad024e06f2113c135018906f60de82848367166c0d781b2837b014c0d78acb0bfe12d432f41af837a07244bd412780a60c0426a80ad024e014c1808227069206bc2cd801100a6232409f41af8022014c0d783548693399423e422780a6089c18042dd90420b3a093c127221226bc1d180b3050b014c0e0412780a63bcc18040ff8bc61a42056c053060222140568053060203fc093861d1d1211c44da8f450822147c02585f50691049e09380ad00a60c04113853b1fdd089e3b182ce824f03fc3fb80ad058a0b2409382850762089c3f740ff815a03fc0298301042218742fa84d5009607ec1618ad7205108462fa8ad7042103fe05685f505ba03fa1aac135027d03fe025805306020b2407f859920f503fe0568a8b059217d407f8ad713d103fe0298299020616bc026835906ea11d407a835502ca03fc0e68383046b12ec0f1c84112721a1446841cd9fa6073425d87350b7e19a20e6c37f12b503fe08188cb10761a1449240ad81fe078c11a80ad1d121cea07fc1e300a60c0428e861d03520b0c05685f5035207cc0fd86290a6e17d40e6846101fd147602981e3046a07ec0f982fd058600441ab813e85fb1abc23e42358352078e164823505920b1417e85450a821d6c2cc85e70a3a14443fc84ed03c50bf616480530cee0c020fbc69b033902b683581f70bd202b209fc7f505fa1eec30b81c3027d16ae47c812d122910462fa873c829f053c2fc42519d72104475f416b82d616ac2d282508d3b42440cc468b871a023c6ce437986f2158a341c21d132d19f6172862107fd19c61b790da8cbf25cc327c63312ed191e4a28b528c8b3d547ae461b92ee25c4496896f12ae3c1c4b146138b5e102c76f410b93a6042c42d4607931218d448f44b592ba12d44c045ff8c6618ec49145cf8c66254a2e5c96112fe) (ReplayFast.packedGroup 6 0x11040bc871080af0c74128831d03c60adc090890b054a058c4ae860902060ba486b86bb00ae25a422786410d8e04b41718f5b0dfe1a44305898912f618b42a8849280af0c740f18103056e048448582e921ae1aec36382a502c625747ad831509aa214c840822100ae1b72131c90b054a22dc0b1895c83c7242c42590a303c6094606088f283c7257438e86c30df643bc4a784d508ae12040dec0750165058e851831c81830bdc3128052817b0824018d0a300210016128892911f6182409680c111c60a940f18935017a249c084844b1e9212e453980310de619cc364870109f619040b081631eb60b8c24880d70636154400240bd926a1e3c2f781bd04c609443c380bd021f1354087889704b5098e2ab8e8912590946851878e837b24d405e878f00a6238c12881bd124e133c4948f4d11f506f60de8251926a09443c788fb00a6238c41d871d0d761b0438f88971eee24b449785151646112413188cb01860d6421c84790459098e584878e837b13543c741a7837a0da47b48599139e069a12dc4d50a26106c2f78629001e05e40b88fcf08ce0dda128c633126108e630587e30a81089e15282e121ad088683f84d510c5087e20988ae84372fcc103cc69075e318a0fac2f90c49076653a8332839f433c89d835d1251014619183328097013c028804a82df17c41ea413191be231c0f58904823f190c4bb411981d630c205fc32b0615022e0758eaa810718a42ef830a80f72a2c0b7403194463d2200ac015214600c41f987af11e900c600a90a302320b9402984cd00620b3416882b1102e29341cb8b0b01061bac09881f5081e0cd2018c0152146046402984cd00f60b940458a4d058e00c4057408ba1460464029843f086a165c4d0403185ca03bc1df901913cd00560e784b30062022c03d811f0b06005405f82e5121a257c374898b12a2182422590ef19c61bcc27b84f90dfe25ac24883890cf20b3416587430fb9073e018808b00f6160c05f890d12be25440a1cf0319c500c608f814305ca230c02984d30062046c1ed80ae823f160c045811f05d223d20bbc4571ab5047e2c1808b1219005600a808b023e05761f9890c823f022c0a18053002a160c55a843f040d0056045814305ca0ba4177897d084a23d43d280530962184408f801500630b54387401589a6046c0ae83db00623ef446a81d90029047e04582ef00f60ba447a898b02860b94461805312be1ba405f89510896041c87784b919c61bcc27b84f90dfe25ac248838902ee1d0c08f89b30c66261c024838082ef36cc2a78da4817f20dc177884c811701ec045883705ca0e440a1862500a6022c87588fb0c4217dc2f184af0966237c480890711fe243c877838d08961bcc37e86ff0d124504301849109ee02fc481408b85ca050c312805305d2238c03d82e50722050c31280530c4217dc25784b321d60ba441a88ef0442022c473414380f60b9408c8625095e0e44310860b0966178c2fb814305da20e448a891b122616ac10f90ef071a112c21b414391f6240441b890711fe243c47c90ef071a041c37986fd0dfe1a24503848d031613dc4408902817f050c27781650829022e22590ef025a0e3421b407b85ca02fc08c8625043e0b9405f81190c4a086c05b82270cc6428c063813700f6188430583a5095e14441c881cf027a04bc0bb8fef096208e448385790116170c485423985ca0bb448d85790116170c48f4177847242740bb825105da123c506425193f2280c27c89fa84730adc17482f1213a299c535817709f229a2113c0bf02320b9431085e50596155210dc0bf044d003e0cc821b01c2003a0e0c1bf05b502fe1728331066a408403d80e7065501ee11c80c9019602fc35b805307e610cc4d0823905ca03241988335019602fc2a981010d6e01ec21981c1214643ac53a81af039d08e6065822785ca046431085e50aaa3fbc1658321047e414a03dc0cb017e032435b80b900f5087e2ea8910840f18cc4c341e18aee081a0d3d101229a128402c8ff2827f1e7c564813e82b3069c31b81a70f560c0c1ff81e102b207fc75541e18f7a069e14c865d03fe03ac1ff899a830b05346f94093866a282c198408188863c9a03fc0b704de2bea03ec86512e9009620c8629001f101407b907c801b39cc14f800d19d6003c71181391e76379a007c00d19d6003c6f381511d7a0f4414f807a801f0034675829f0e6d0036006806d072a003c19f806d0529003e036879f072900360068d8100da056c75e82971d7e069c0a68de7072a03bc06b82951f661e7c545902f018e399c2418eb904a20614007802521ed003e0078eb7004b015c23b82ad0245003e7338eb5006e01f475f805d053e024c8038ebb0dae3e6c32a86610122096c1148eb3004a0a6a006c5e90bca01b40ad8ebd052e3afc0d3814d1bce0e5407780d700ba31040278295037606d47338a8b205e00343f5847709920fbc87b878e801b094475c848300fe3ad40278085053e31040c0800d03c200cc19b800f071e3e6c330825b04ce3acc76090b104720cc4806400f98820ea487b87030806089a006ceb900fe3ac41318e6d01021994007800d1f361a9410f838f04521c0c87b42979ce60a5c675429f81ca02d414a4297872a053424d85391bcd0a567398ceb072a05346b98de6850b3044314427f907e04144734277a1aa)))) (q (q (ReplayFast.packedGroup 6 0x3ee319890e81cf01a4241813503b2071206dc263024214fc6d780d39592144a05bc069097612e40028953005f18cc011c43f00ad000e257806909060bdc00184bb09720014011853f086a144c21f820900f613dc02b894b016e45e42049023005e1214069827313620f4a069c93714aa14844a684e1128d02de034848300f602da05fc69b0165008e14e840900d2000c25d80051ec6008c21f80570c6625fa017ce1302b632da011c02300d2120c03d80030976001426e843f00ae00bc2b8864e805f32fc0ad8e18804701a400184bb000a3d8c26e812d029205144828907087e110414c80571e7615c466e400380d2120c12d80031eee008c26e807b10e2001434f889706ce040c017812d120e0e3407d402f9976084472783b5009d008e7bb84af00d20bdc01188df11de04b410c802f1cae0b6c7138daf0a9e15348bc8e4f1cb2109c3a2402f80d2120c03d40239eee008c0698103005e02fc1498e74805f00bc03484830a7e036c53a8e5681b701a424180f91cad02fe0698103005e23fc1528f77129601a4241853f005a02fc2279129128d034e0018f77004600bc47f82a5129601a4241853f005a17bc7ab85e5009e034c2a680bf089e251c314813f1aee16440b18e5881a7389c5458de8817f153c2a4902a809f395c5458e02805f01a42578f490df21cc40018f7705ca22dc15289070546225c401805712120b8c34180be805b18143048906800701a424181d504b6000c49e8129005a015c72b85711eae182c49f402d895e0bdc12d81290006034c016802f041e013a069c93d11ca07fc46681eb1c3d013e4728123140a24da017c25b095e000c7bb893f005a04a417b88e501a601a4241801d01b624dc0848daf05622ab445d8fbd0009000e001802f009e036e107811706cd013e0178003005a01a4241825b006a04a4027827106fa3922027c4af00d2120c01a8f7705ee02dc556804f059d02de0fb80b2805f000c01684af00d2120c12d803505ee00bc05b89b1037902de09484af00d2120c12d80351eee034c17b820f03fe0d9c70f81030086020621f80048087120c15881e3006f107c4b7402f800600b409480690906096c01a8e491de612bc17b8123045a0204059402d80d2120c12d80351eee04a4810802d003200bc2fe8fe91c9208b40408fbc806b04d424a8194800701a4241807b0252060425783271c2a039c1968e3101b606940018e1f03823fbc1208abd1c55000e19384af05ee096c094832d1c2a38c406d8003045206047b787591c4e32ec7f7825904920b72001c2291c62060405b80971ab6070470f87b11c4e09643a68283006a000c02180370d6a080c7248699103a083414b8e568383356c71881e70ebe146412541a584b60732073c33301ce070409484af0666015c0d287d505ee40840048e5904b6265445a820901ce07fc70f80b303da235c2d288dc83db1b6c8818e2b032608bc6ad41a586660a3c0d281c18d363cec0ce41a582520ccc14781c10452385472281a503020c9c65d80d71fde091c6ad80911e5e19620e0c0351e4e32ec01d80371c3e090c6ad40d38252096c257806909060bdc46f89050382089411d833301a607b470f82451fdd08ee09484af00d20bdc112848304b607042f78d1b02c6242448780570b463962069c129095e01a417b82251c2a120c12d81c104520604193833320aa391402b81a51fde091c11d8d5b1c56034c048825f0ca61b2c18f42258906075653a80f9a12203e418641c183fe04c470f8135032b00640ca4129895e0bdc810806909060b840ff8129016a02e4396851303821392094c4af05ee0b8425f812920421d64059904300aa0754401822485c301a4257812d05ee408412d880305c60b84174833320aa0a2422387b304120942174d02106550b8e401851300d2120c07380e1066607040cc42e1825a04a409891391cde3cec09c82d885bb1a4c6ad425b9d120b742f78557129210d412d42dd895e119417b8069090601ec74485ef1e2e0b6c16c9179086a10ec7258f3b13ae001216dc10303ee1f1a16cc1ff1b5e3784096813080d301a425782f7218a23a448082a505ca3ddc4ac895b087e0014584889711a2255c2ba8b0280d3015c862806885570aac4bf41d9826a076400c8afe85ab0e8c4d1911a85a71f54028421984321422167d179097a3ef2166c69b08120672163c5fb04950b1634d875904a50b0e6b4825c856304b41c684bb0422393c5458dfa8557213c4bb871d21b219fa150c4cb073d0a7e4cf88f0811318dc318808885333eac0cb90910cce134c0de42979976389c1e2854f1c9d0a562e08056852737a409c814d1c4e33c43cf863c84ff384466a813b1b9d09ee1be822d04df0b4c14942678962003211cc51b0471098e13f8107021220d2128c90f11fa240c4838a9d1212169c2e240ff81fe014c366883881ff1354128889701fe095a128c0570c66213a05ec0bd21d5082e31d805683c723b44778575071a082c46f40bf917a02fa058c5c7016106be1d481ae81f303e409a416384f616d2087c4e31139015e02b860681f71354289908f15ba348c74880fb13c9015e4c480570c62261a02bc10f02c6015a087c4d509b2253c02988f304c60ba4485405780ae17bc3d084970a260b9417b841b11e6098c4a786910502178c2f2811708f2392c3e5810f0a1e) (q (ReplayFast.packedGroup 6 0x18c408f4013805e004a067c02f1ee5028e051877a818f18d44b640c3898228b205fc015057902de152862a815f136400140a989aa000a052c2f90721027e53986c30ce61c0437d846a813b04248b5408d917202341178ea0809309741648b6e805b00b41798334805b027c89f80a9066a0a3c7f380a500ea3c9c02482d121162ae40578109005a01942408950805b02740168262815f376c6f5852b12ea10d403240a99d0a0cd41478f27009237cc0a88ab91dd902967f380752249027e89f862121d6178404f8335051e029431286630ff606bc00240a58c421834001888b09aa136426b869704f5027e310860d111638fc19a8e85051e027c7938049027237ca04fc6210c1a222c0d140798836187a03bc0c7064605c402881970332292c858830e80cf40840298115088210bc22e870c809f40842898803030e11142c0404b96160dbc02581130ce2115423986bf0fad012e1b780a903e607ec26982fc808f012c052403f944e21ac0478998805f00bc31c804f005e011c01f404f912e00bc31886371059011e0518631103d010e09085f301d900fe01786310fb100de28984d907f500ce35687f908be13ba017c02f0f5218d43c1402f8f46000c26c8053008e3fba015c2ad00f100a600b85a88047435422884c708f20444014847f005e139401190210065008e2288479022200ac1a289ab0bca06ac0118507095100be2168033068a26ac2f2830d101a278a014c0370052021c86a81170222148c1028087022e183c37084c7055d00a63ca803f041e43543cf802908ee010c86a8477007e044408b879f010e00a42cc836b02d200bc057404380be019a01fc029024d00de244802902020dda014c3cf1f5600a43ca83710086047407880f3006e00fc02780a306de0d647b285f31242238468d821d081601dc397858d106101de051897d0e321aec8a1867f03c2229438e81d0809f00fc01b80290fa6013a034cfb904a5013e7b2879506de00fc01b802906e20d9426485f321aa15ec28987f10a0e010c08e8255004e143438984a3009e1dec4be404f83f2215c2d783330f0a1a343bd856c808700fc01b810e807f00dc1078aec806f00a42648003154100a6585802903de114422d40298f2a0dc41b28b0b0cb62c2c3ca83650f1220a43ca83711eca00a457f809f05660f0c88c80cf038e3d942cb879506e20d941b784c904521cac1118a17064e431410780ab006d00a60148043078620a43ca837106ca0dbc2648f65009e0b9c395822302f6092c196803e809f165c42b90c50602150c05585af081605fc78540438992046c38282ca806700cc3708858807f285c4128558806f102c30986a31db100be06e864d00ed00b6240836d0099008e195830c8043048434d80f4800701a401084bb000a10d403484af00420bdc00184bb000a00bc47b4003895e01a405b8021097600147b1802d09ba000c1728037054a00fc021810521ae1b0435d871f004625bc4b28979089e0eda011c0b700d2008425d800509ba3d8c011896312e213142dc4023816e01a401084bb000a3d8c01682a50a2a16e44b3852d0ae2008a021c2a5108a211c41e8843109214541eb81c9109d00fe01b80b700d2008425d8005000642041ac8f6309ba10fc02b8633055500de05b84af00060bdc01b822108a60aec8404037816e01a401084bb000a3d8c26e8250804302dc00184af00d2120c17b8037007e040c54588530912036c02184491612015c1f3804f01f63c0c010404f91be0a7c4c64043895e000c01f80b7008613742748f63006e122406d806909062a2c08181e90a86015c12885af025a39642de804e808712bc05b80370912000c17b810104ad00fe05b80690906010c05b80bf00d2120c06180bf016e12bc17b88df020a02cc6ea869b000200fc2404037817e02dc257806909060bdc01b804301aa237c08282d91eee1374483800505aa445206ac069090602dc05f80370086030e0968daf1c2a02cc0c4869b02ed010e50f847a806f02fc05b8003095e01a424182f702062a2c0fc88530e7e0354061812d1c3e00dc0028f77008500de0fc873f09062a2c0968e1f10a603547b180e7006e23ba073c483151604b40fc8f63042e389c4298103009e153c2a68e4f074e3962061c4af00d202dc05f848315160bdc00181f910a61cfc06a810305ca237c463890502620b04360871f01ce3d8c48380c307560d6402b8fbd08863cea073c4af05ee237c081800305ca01a405b80bf09062a2c0fc88530e7e035409882c10d821c7c482800509ce3ddc48340d58206120c7bb84dd01aa00141d186e501ce23f4463868b120d039e241812d05622b1c6ad40db895e0bdc00180b7094a05f484040bf80d212bc0018837025a120c05f8a8b016e0bdc06d884309860884229908109e6039c2748e1f100a135c21040e789ba0dd407f40db817e040c257800305ee20d441b8069089e008427c884e817f0a0405bc4af05ee000c0348483016e036c05f88df028620d205fc4af05ee01a42418003016e036c13182e5017e135c7a6883721de1bf436282c11d1204c205fc4af05ee01a42418003016e036c131812105ca3d2437986c7017e20dc09682a51eb636bc18a80f8817f01a425782f70906000c05b80db1e921bf4362826302420b9486b82c111fa079c07380bf0002023c463854300ae) (ReplayFast.packedGroup 6 0x151c048402f80d20f04003802f008a00e403680d7184100e6013806b00d20f042f885f300923fa4022802f007200ec020815b184d00e61e085f30bea30d401c80418be217bc02084ea80db009c03580070be217bc6268c2f007601048204049886a01a2022c02f00d20ea40138007008a0fac1fb8403186e313c0248bfe808b00bc02283fd02b630a2022c02f004e01a41d48045004e165c313800704a617c42f785f500da03ac5fc406d804e165c2f7856e808b0114003818100da30dc6278bff0aba3ec47f5406d8be217cc1a388bb033900be013806b00d20f0403f802f0be217cc0368bed068e0ff41fb88bb033a02e2017c5db0bb209e42b2802e80db01ac0038be300d202241e0806d003e02540708ac10e0603340c0822917be144c19481bf17cd025604a806907822fac0138be1000e2f8c1d4806b0be217bc5ec80b903023fac32b8f9b00822b1205ccbe1000e2f8c5ec82310c4e094c2f885f31fd217bc2fa81250b2e042c5ed409580d20f045f5833d011201b40138be1000e2f8c03f83a900d60fac2018bd9012a195c7cd9093158a2fd42a382790b6501a6034806a811301ac2f885ef011219ba051cbe10a562fa2044c3c700fe21a40444091805e01aa044c3c700d617c42ed85d90bde1594055407f80d617c42ed85d90bde039a006c007001a30c45618c4880db2fac5f785d90bde177420b841b08562fb45f884a709da0224243862280d701ac3138bf3185a05340a082851f663072035c0070bb217d40358c5d065e19f2035c0070bde17d47dd40598bde17cc24f84da809313d404a4045800e03640688bfa807b01ac5f4804517c1009e02c8026805f17c42f780aa804f009c01e802f000e17c42ed85d90bde17d4055856b1ede3eea020c547015500be020803d005e009c2f983c717de0124607825d01de306c0a08c2a809317c42f785f30bea02ac119839b00f604ec60d4041804e01240208bdb02a22f7a024c5f10be617d4161815b02aa301a01ec02f0752009c00385f10be6189c03689bf17e6314c01e80d900fe0a143b48c4504b2286432886b9009208a41a5885e80ff00bc03683c718e205545f9406d805e0ea401380070c4e2fcc6298c6318d200f419c806d050a04ec60e809100fe192c50c4091800e17c431385f503a6076c12681fe80ff001c62980d918d217c42ed85d90bde17cc2fa856b188a099463b807f188e16dc074879f14f608ca03fc41d0da901b60038c5301b217c42f985f50ed201240908c4504ba08a40c08a1901d2192c2db8655188e024411e8c02808317c42f985f5058500be0028041004e001400385f10c4e17d420c806917e6314c02e808301b201cc0ff84bf04520e841cf8499093e31d460e81b1005e1584622806d081a31b41fd8423049d01b612c85f51f2e033a017c5db0bb2189c2b3802f02760a12034c5f10bde19ba02cc059000e17c42f986270bea07fc25f903f070a100c0344027802a317400382951891005e4a883631281001e00380170be217bc2fa82f317e619bc432828b03fe03ac5f04007804e001c56c807e804f005c00280070bde17cc0138c69076612b2013c5f3002e001400385ef077a0ed4013402d80da00b41034083877a0ee4631407f802e001400385ef0be6079426d807398c20eec638406b807a00ec6194041843600b6016863f17d500b61d683b517d1009e26d8c66802f00b405d8027002e001c2f985f50ae63cfc0998123180e2f6c0a08c04805f01543cc402d805a0054076886518b900b600a802d051603b4039402d80d60104017801500fe03b401683310376020a035c5ef005e17c42fa806b01d60a2c07880cd017202ac07c406b81e2028c14585ef005e001c2f885f30c4e17d406680db0a6635a43ac909d137204cc087856300d5036e2f885ef187a02ac05cc39900120b7a051c02f0bea17c40ff807f0ece0a34218402f8bde17d400a80070be202d405c80e301ea0a3c06d802f00e603ac60f8be1014605348008c08805f17d42f8802f01f503fe86b813081f717bc2fa801504d503d607180b5002a001c2f785f50606308c3c6814d010640043b840e78ad602aa03fc5f10bb617642f787d5116a0a6c07d807f0155001e00a800681b717c42fa8b130e2607fa051c5f10be617d40a68141180a0b0c60a408381ea305a039c5f10bde17d40ff811880d72f6c0a08c06800f020c07385db00d6001c03989c0800f01ac003828f05122bf405180c90e81028e003828f05122bf42f785f505fe2f941988c23203a050460b406b80d617c42f785f50cde0ae2041c00700d617c42f785f503fe020c075826a810717c4051406b8bde17d417f85f10bea0a2c0ff85ef01b5001e03581110516189c2fa85ef07fe039c2ed826d0eba001c4e080fe80d70444145806b01ce176c313808303b63e041ef4111808217d42f782fb07fe17c40ff8c310c2a04c4412811f062e3152020c7cf0081043e2f885ef0be617d41198c0481ff17bc2f885f50cde2ba2078c5df04da09a418540e781ce17c42f780ab01e2039c07c40fb8be217bc2fa81f081f317bc2d7840b18ed03d63cd8be481e3039c43285af18ee42ac2f880f10b4e168429a8bc481e317bc41840ed8bea17bc17f40e7851617bc2fa80150be207fc17f80db9862035601780ea811b22e4046822b1b11022e0ff808a805f))) (q (q (ReplayFast.packedGroup 6 0x33840a08e6a81e3465422685310dfa174c8ce40ed856a149a066c595000e36dc14889f508723034219844504ea01440664049809225d2045c049011500fe024803e81d701241ce40e98092087a073c04912f90396024864681b7012437440d98092054a06bc0490815034602487be819f01243b940c780922e7a061c049147d02fe0248a7e8177012442640b980922262055c04910b5028e0248a00813f0124544409d80922e8a04dc049156902660248a62812f01244d2409580922ac2048c04911890226024895e810701244cc4081809223d203fc049121901f602488ae80f3012443d407380922542038c049115101be024898280d7012404c8e8912e901a62ba800480cb114c00640498a6a1b8c44b8318806f13b4006401790260032005c59320420cc419a875304da1b9a004c35d0009001e08082cd000e00248108333088210bc195400985120a3c8108013048e066400480790a2500260038013048e0914057803b099a134c34e8009033a09cc79a8015042a24ac00b826e8013004c123800709a612cc1448199001200340b28245007602bc172806500d625444c1866b1281002681081730d6d001e004806f000e091c7f74007866601bc0018871000a00ec054837d0a22014c267800900d201ec30e809b012e40847f78045000e002c1208037083a208c3838311032605d4038821308c60122038c0c50a7a06ba037c05300120bfc034c335048e004a004c87100a600ec139826115ba00240118133015219bc09381a2801300ec11690210076014c1308add04e601bc00184cf026606748bc8ff510e200141be8123003601a41098009058e0cca004c0090ad206bc053406f8076014c00a806900ca0df4130819910e219bc0a5879f014d005e0f38065002e25d2036c04515d901ae5e38633008a2f0a012c4d9000a133c012835d16823d345404025804a0a944874025804a13544a94025802a136400280c311ed001e003802480d3001c11a405f800e077a02ec0070d29016600382d68017001c0054049800e202a022c0071a3500860038350803f001c8094013800e18a2006c021001a000c26a8947003e0054009800506ba011400f805311d5011600f800501860a9448140139276001c006800309aa004c26784b3003e014c002896d0aae3a245208a9516ca2e1454782a5230e042400a812d013e435a00fc00d09b2000c4b6843f003d01062bc8004807b001c2ab400d801a25aa01cc35f010100b60039002804f0d8400240138026001401c8027005a07d2009c013007300b456d40139086004c013802d0149004e01c8027024200f408280130752251c4b184c106c202fc6fa8ad100760df201cc02d112e29e2009c02d002600e40e18916807300b443f4013899e255426a803d0966010402e806f0072005401689171086251c7a488b7013a173422586f30dfa174c15382a90ce61c043448161031604ac0b6867b0d02004c38a838b06b60d0c503840d070d010601384d5024200f401c8c8d0752067a01ec027214628e425d802d141221840e189fb025a010426a8457007a225c7bb8a41148615d472b4041802a28ac0ab867521dd00f60138a47004e428c51c89fb025a12ec1d48f570c02182c2bc8a428077001c78b4039820a042444f402f86c61744236402d801a25ac01388eb1f0e000c26784d5015e0014259802d151a22b45ac8b89054a005444b86cf06c22e12016c02d1e9a240a016c00309aa251a013c02d004e13640018a79087e009a016c00d004e25b4319843f1765009e0298021954a25b200fc0c707b90036318896c800f00342fa85f3004200bc0168027003e003400385f10bde189c1e485c905be02ac6348c1d08520a12017c01f001a001c2f885ef0c4e17d42e480e5058a056480b8332805b067c0064027803e001c31385c9003e001c013802f005a31ca017c3d10019009e013801f001a17c42f785f30c4e17d401780dd09b6127c16f805f18ee14bc142819d02d500be2f885ef0cde31c2013c01f000e189c2e48027003e31cc003802d98a231c42df8056804f14440068ab9001a03942ec85dd183612ac6378027079213fa013cc71003e31cc63382df0916152c4ac401f81da0054013800d0be2176c2ec85ef005a0f2462e80e7001a00b462e801f079a315c1e88c5b156e09e461886b70a5626f42f885ef0be61db2016c5ef004e17c43378c5c804f17c42f785f3087e10e40028c5d06fa315c43281d6801b00b40178027001a10e400285f10be60df40418072805b00bc2f985f1005a1dbc006402d805e009c006802d0be617c421c822c805b3094016805902823062016c02d000900be21f800c804f17bc2fa801505fe2f92006c02700d60224034802f07a600345f780a300710036044806b00d200bc1e98027000e00346288c2f189614ac01cc5f10bde17cc055897512920e6c25b400d80d601a40178027007a0ea42f885ef0be6036403886491f0a00e401d80ab0a8e10d4006897512a225041b18c331586310a006c5ef0bea186403282fb001900ee01c80690752009c017803d01b201ac03886510da602241e985f10be602442a38a5b0736015c2df8c3f18ca14ac3e885868073009c0448c3900d600bc630852b0be217bc03e402f811200bc0868c6b00d202240178bef000e31440138c3900760f04633806b09d6) (ReplayFast.packedGroup 6 0x8600080310002439400082ad05960d0402a805300562c2c010860b074a032c1909053047e3e42010c02100be016443380c90d6214f2011c4af0001005e05480a4800346640148001005e008c00c803313d6225c0248017102a01bc28b80d5002a00e407c803f09a22dca01cc897009210e41f88039126500ce0118053086a004c014804a80470c4c019919900ae033401140338066466402b80cd00e6022444b801901aa005c25c8042802f225c00b40438896020405d8469093a1bf415286c502ba0b02019c03300ad00de25c864509f9003608c800c805f03344f54029808a27aa011c02913d600b48cc89eb0046000449988971ee20064024801f03d600bc152809f06c603c2017c04903d6006415b801f005e0afc03886c10d56016c13e8760805f0d8c15f91950d861bec017402393d6008c019c7552331008e00f80830d0e415c8be9039003200b40008b7301f2113437c86ed22260f5c037401f803e434401b80491ee201fc037804301020a9413b401fa1a200dc019801f041e19ba00fc043003e008c2448046803f010c8688037003d010e86880330085011e01b80330b61010e0299198806f43543ca80370a762b4a01bc043006e00cc02384770b3e2172023c9c300874344576803300a6011c86884510f2a14a408e812701e605bc02180e6808f408486887950066225c2c280e7024e010e0208100806f1e541ba837b0086011c16580ef0f3e35cc08e80b5006d011e01990d1024d010e3ca837506f6396c077836b0e4e35cc2f28451016a06d402180378046440a019c43f21a227aa014c017002616444f5401780660124014819b096600dc08a8017008e17ac156800d024627348bc8196808f04543844037809200a40cd84b3002616748cc8513009e01dc401902c802f019400b812308f2046c449403380d600a6003806c803f005417f808a80030004028801f05a500060008015003200a417f8033009207fc06a8ddb1ae6386c01b803d022a0cd408880e3021d00de03c8121025a01f408b8790806700a40008897029e045405c8198805300040298067087e053a000c015000200b4744802905fe10d40594029861200060c080130052000401f807500a6012c075803301d2338c27b851307c20132019c1170226133401b88a70019000601480010146026c0298633087e0252000c0290302005400c808500020bfc04c80330f3e011c3c8805c808f005409080d10c5a37c2000c1810032014c1568047000206ac0478113099a209c01b408f8032060402380010026012c156828710a21e74029868f0032000415681ab00a6225c04740858302004c00c81171592021402982ad008e0004025828710a21e7421f859d011f068406b85af01b63572025c05300961d542ce40858302005417f805d818604b467b8d568053060400a8019056e0bfc03f90d7054a1aec36380850236046408b833100520c542c5805c810b01fc15b82ff010a0134043c01f066902160c780338066049203ac097011e02fa02ec01500ba3d6c04e405d802a18cc81c8227018d01360b3808f01c900a600a8087010a033c01480fc8037006c6f9401d9cfa050471c401b803637ac4d18ded000a013464a401b826a1a846f640198032006c057805d087e3ea200cc01b087e006c0578019020e053a00dc053003201741314019820601d404880d9000e065c085819d01c201740098093080a1a6c050801b0032007405580af05ee04cc2238ff50426031420e85690082252c08488ee81570244081819d000e004c202876500ea1a6c06c8703032e017484880c5015601240d480730212020206cc19d0a261334267805301730bfc04940ab815602e409c8cd50a56333a05ccca90a5632d2055c103029a04ec13f852b1c110246081851101220ccc0ce81970372200c07084970006408438b4091833a038440182e880eb007c21984452042160202ec1030152024444b8049015601d4259805c815702ac04840b381aa07fc3378eaa8123040c05480b30172037406c809081270cd400980df048e024a06ed0d5033a03740cb9091027902ce05480b9024d01d6240851300ea1d3c05940b98206199c08680b901b3040c86a80530cce134c06981bc817302a4048c09101b102ae3aa80b9020a02aa05cc0a9010102ae3aa80a90d0e02a406680ab112e0124037801503d6205405c80391e320a9403c40918c6602640828090827f04a402b40438396010a020c04100ad040600a80751a2204040af8eec8203005403a8d111d0a11dc0c240f996e6225c01c804881a3040409f858f028640e40418687112e10e421f8433088a02640248b73007e33dc07c83f50de21a240c8818d02060de40b280d121aa005c06184f90656365a0a1d039112e012408082eb007e2dcc09f858f01a210fc2198cf7088a03e40a1837d065636520a1c04916e603e434387910a26030c1508143079601d40008183029a04e463e909118f5050e6ca8d9b1b3229d42458d58827f0c9c8be4005876a001209ac3ad000904c62608004825712ec00241298afe0012006c4ef00190496278800c824713cc006411b8a06003208cc5050019045e280800c822b05e4006411388b20032088c1471255043e0039102821b001c3f6410b836e0f62031c01500c5040681c80cd22f903ee18b890081f30d7c00240f59c3a)) (q (ReplayFast.packedGroup 5 0x1c00a80310a2206b4097800d0c5e004c27c83e9002e10742e18f80801b03ec00d40038026007c0108023001200c400e800d000e0054000800301ee04bc007813d02ea04540c98307213a13e404688d08007000c00840218006080200fc003142d000626c80008037000c48a401980060be200bc115061d00360018201142e06fc0ee800d01da0c1453d400d80060804056400b80ae18cc003400989aa0002003c01b0016001c0048953003e258409580168013002c000800911ee001c00681310c1a005a003c001099e258426a895308961364259800912862614003897714fa01a44bf860b0366003447b40078006001c49140098006248c003800b11ee00244bb400b8006248c00c8004801300f442784350012254c00a80270262002a00dc0031246006621f820a802f000c4b0801501a6243c17c88b280130adc004400d80020adc0128f5680170adc11b803b0c85002600b8000800f225c10540038002000c0058057001200a4851802d126e23f47a68938800700040048007001a04241f5800b00ae225c00182e50966008401490a3015e0df411681cf0dfa1b1406681ff003200d443880ff01e900660038021005204840058057112e0b9400481ff01fe3772006c029129a0004014800b00ae225c4a488ff07d6002400c80af045a02dc02288ce801700a42e78001000600240108633003202bc012803b001a047c0ff800b025225da006c0010006008431980091d120092005c001015e428c6f28a8b22120f92003c001015e000487580010c42183400380210052006400a81210035001e003804100160cd4043899480170004057800a801300040578029007e00241be88970065002601080290056048401c801911d2239c47b800911be00dc0968dab212204dc50f800c805700ac02b80010006001c01084b3112e066c476402b800200e4014803f004216ec01780430056069c4e38239136a0182021c039005201ec4388021007e03148bc89e1008500be01c802900f621c4010803f06fa00bc021c009014d002e000800b1fdd00fe01f8021008600ce01080328087225c476403f805a00fa020c0af000100fe00080af027e00a4010803f0082009c4084041800200a40018019004212cc47890cb0e421bec2378810807f00e40148019004228f4519844b004e2bcc47840398002133c001403383fa015a004c0290042239c013800911da3a244724031a1ca0002017c12911d900ae02088ee805302a400040218182000200ec0010c4a0012008c0b10025001600090a300022724156805306ae008400881a3017a005413380051962342c2a78959025a241a002c0050039) (ReplayFast.packedGroup 1 0x1610fc0028019006207540118ab9003a008c00480630046000443880030046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24889 : (runProg 6 (evenMask 217) (s24889,get4 s24889 0) p24889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h93 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24889 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z5325 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1962 104),Z6090,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3030 57),(R Z7161 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4989,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,(R (R Z5463 u91 91) u127 127),Z1198,Z1198⟩,⟨(R Z2188 u110 110),Z6720,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3449,(R Z7449 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z436,(R (R (R Z5093 u20 20) u84 84) u91 91),Z436,Z436⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5663,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u112 Z2428 112),Z6832,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3718,Z7822,Z3718,Z3718⟩⟩,⟨⟨Z652,(R (R (R Z5187 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨Z1761,(R Z5787 u127 127),Z1761,Z1761⟩,⟨Z2680,Z6961,Z2680,Z2680⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4702,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z5368,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6306 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7213 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z296,Z5015,Z296,Z296⟩,⟨(R Z1234 u84 84),(R (R Z5498 u91 91) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2226,(R Z6746 u116 116),Z2226,Z2226⟩,⟨Z3517,Z7512,Z3517,Z3517⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5125 u20 20) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u93 Z1581 93),Z5696,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨(R u7 Z707 7),(R (R Z5218 u91 91) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,(R Z5815 u127 127),Z1814,Z1814⟩,⟨Z2826,Z7037,Z2826,Z2826⟩,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4912 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5391,Z1112,Z1112⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6410,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3321,Z7256,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),Z5054,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5597 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2257 12),Z6763,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3568,Z7596,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5146 u20 20) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1675 1),(R Z5724 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2610 u116 116),Z6889,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3824⟩,⟨⟨(R u12 Z759 12),Z5258,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u104 Z1845 104),(R (R Z5859 u117 117) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u64 Z2896 64),Z7064,(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5416 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6614,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7300 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5075 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1364,Z5641,Z1364,Z1364⟩,⟨(R (R Z2316 u46 46) u61 61),Z6798,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3653,Z7734,Z3653,Z3653⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨Z2658,Z6922,Z2658,Z2658⟩,Z3927⟩,⟨⟨(R u65 Z854 65),(R Z5291 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5974,Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z7091,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4610,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5344,Z917,Z917⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z7188 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4993,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5471 u91 91),Z1210,Z1210⟩,⟨Z2198,Z6731,Z2198,Z2198⟩,⟨Z3458,(R Z7461 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u93 Z1490 93),(R Z5671 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2434 112),Z6840,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3733,(R Z7832 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z663,(R (R (R Z5191 u20 20) u84 84) u127 127),Z663,Z663⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨Z2735,Z6982,Z2735,Z2735⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5372 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z6326 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7230,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z5019,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),(R (R Z5502 u91 91) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2237,Z6750,Z2237,Z2237⟩,⟨Z3530,Z7527,Z3530,Z3530⟩⟩,⟨⟨Z493,(R (R Z5129 u20 20) u84 84),Z493,Z493⟩,⟨Z1614,Z5700,Z1614,Z1614⟩,⟨Z2563,Z6868,Z2563,Z2563⟩,Z3789⟩,⟨⟨(R u7 Z716 7),Z5235,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨Z2848,Z7043,Z2848,Z2848⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z5395,Z1121,Z1121⟩,⟨Z2083,Z6494,Z2083,Z2083⟩,⟨Z3351,Z7268,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5060 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1328,Z5608,Z1328,Z1328⟩,⟨Z2270,Z6773,Z2270,Z2270⟩,⟨Z3574,Z7622,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5151 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2617,Z6893,Z2617,Z2617⟩,Z3837⟩,⟨⟨(R u1 Z814 1),Z5266,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1851 104),(R Z5864 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7069 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5435 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6646 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3415,(R Z7401 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z387,(R (R Z5079 u20 20) u84 84),Z387,Z387⟩,⟨(R u12 Z1397 12),(R Z5648 u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2334,Z6806,Z2334,Z2334⟩,⟨Z3671,Z7753,Z3671,Z3671⟩⟩,⟨⟨Z621,(R (R Z5169 u20 20) u84 84),Z621,Z621⟩,⟨Z1744,Z5765,Z1744,Z1744⟩,⟨(R Z2662 u116 116),Z6928,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4054⟩,⟨⟨Z869,(R Z5302 u127 127),Z869,Z869⟩,⟨(R Z1923 u117 117),Z5998,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z7103,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5353,Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z6162 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7194 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z268,(R Z5001 u127 127),Z268,Z268⟩,⟨Z1223,(R Z5479 u91 91),Z1223,Z1223⟩,⟨Z2213,Z6736,Z2213,Z2213⟩,⟨Z3472,(R Z7470 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z473,(R (R Z5115 u20 20) u84 84),Z473,Z473⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5679 u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6846 u116 116),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3750⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5198,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1788,(R Z5807 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2809 126),Z6995,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4730 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5378 u117 117),Z1088,Z1088⟩,⟨(R u104 Z2062 104),Z6362,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7244,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z318 71),Z5034,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R Z5506 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6754,Z2241,Z2241⟩,⟨Z3545,Z7568,Z3545,Z3545⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5135 u20 20) u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5706 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6880,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u7 Z723 7),(R Z5246 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R (R Z5834 u117 117) u127 127),Z1826,Z1826⟩,⟨(R (R Z2873 u117 117) u127 127),Z7050,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4921,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),Z5405,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),Z6518,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,(R Z7276 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5064 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1340 u94 94),(R Z5621 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2276,(R Z6783 u80 80),Z2276,Z2276⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5155 u20 20) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6898,Z2629,Z2629⟩,Z3859⟩,⟨⟨(R u1 Z827 1),Z5274,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1862 104),(R Z5869 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2945 57),(R Z7075 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4450⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4956 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),(R (R Z5450 u91 91) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R Z6694 u116 116),Z2164,Z2164⟩,⟨Z3428,(R (R Z7409 u80 80) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u12 Z1406 12),(R Z5652 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6814,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3679,(R Z7768 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1753,Z5777,Z1753,Z1753⟩,⟨Z2667,(R Z6939 u80 80),Z2667,Z2667⟩,Z4104⟩,⟨⟨Z897,Z5310,Z897,Z897⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6018,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7134,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5361,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6202,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3091,(R (R Z7200 u80 80) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z288,Z5010,Z288,Z288⟩,⟨(R Z1230 u84 84),(R Z5486 u91 91),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2220,Z6741,Z2220,Z2220⟩,⟨Z3501,Z7502,Z3501,Z3501⟩⟩,⟨⟨Z485,(R (R Z5121 u20 20) u84 84),Z485,Z485⟩,⟨Z1563,(R Z5686 u127 127),Z1563,Z1563⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5206,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1797,(R Z5811 u117 117),Z1797,Z1797⟩,⟨(R u126 Z2816 126),Z7009,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4908 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5382,Z1105,Z1105⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6386,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7250,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5046 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5589,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2246 12),Z6758,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3550,Z7590,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5139 u20 20) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6885,Z2596,Z2596⟩,Z3808⟩,⟨⟨(R u71 Z746 71),(R Z5254 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z5853 u117 117),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),Z7058,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4933 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5410,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6542,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,Z7289,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5070 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z5629,Z1355,Z1355⟩,⟨(R u112 Z2285 112),(R Z6789 u80 80),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3645,(R Z7687 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5160 u20 20) u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1712,Z5753,Z1712,Z1712⟩,⟨Z2652,Z6909,Z2652,Z2652⟩,Z3866⟩,⟨⟨(R u65 Z847 65),Z5282,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5954,Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R Z7081 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4963 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5454 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),Z6713,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3443,(R Z7444 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5659 u117 117),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2413,Z6821,Z2413,Z2413⟩,⟨Z3712,(R Z7813 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1757,(R Z5783 u117 117),Z1757,Z1757⟩,⟨Z2672,Z6949,Z2672,Z2672⟩,(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z909,(R Z5318 u91 91),Z909,Z909⟩,⟨(R u104 Z1953 104),Z6046,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3019 57),Z7152,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4586 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R (R Z5326 u91 91) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1963 104),(R Z6094 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3031 57),(R Z7168 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4990 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5467 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨Z3454,(R Z7450 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z440,(R (R (R Z5094 u20 20) u84 84) u91 91),Z440,Z440⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5668 u117 117),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2429 112),Z6835,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3719,(R Z7828 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z653,(R (R (R Z5188 u20 20) u84 84) u117 117),Z653,Z653⟩,⟨Z1762,(R Z5788 u127 127),Z1762,Z1762⟩,⟨Z2683,Z6972,Z2683,Z2683⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4711 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),(R Z5369 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),(R Z6310 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u128 128),Z7217,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z297,Z5016,Z297,Z297⟩,⟨Z1235,(R (R Z5499 u91 91) u117 117),Z1235,Z1235⟩,⟨Z2232,Z6747,Z2232,Z2232⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5697 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2548 121),Z6865,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R u7 Z710 7),(R Z5219 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1815,(R Z5816 u127 127),Z1815,Z1815⟩,⟨Z2827,(R Z7038 u80 80),Z2827,Z2827⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4913 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨(R u104 Z2075 104),Z6418,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3322,Z7258,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R Z5055 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1316,Z5599,Z1316,Z1316⟩,⟨(R u12 Z2258 12),(R Z6764 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3569,Z7598,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z552 12),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1680,Z5730,Z1680,Z1680⟩,⟨Z2611,Z6890,Z2611,Z2611⟩,Z3825⟩,⟨⟨(R u12 Z770 12),Z5262,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1846,Z5860,Z1846,Z1846⟩,⟨(R u104 Z2907 104),Z7065,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5417 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,(R Z6622 u116 116),Z2131,Z2131⟩,⟨Z3386,(R Z7301 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5076 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1365,(R Z5642 u127 127),Z1365,Z1365⟩,⟨(R (R Z2318 u46 46) u61 61),Z6800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3656,Z7735,Z3656,Z3656⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z5166 u20 20) u84 84),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1729,(R Z5760 u127 127),Z1729,Z1729⟩,⟨Z2659,Z6924,Z2659,Z2659⟩,Z3963⟩,⟨⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5986,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z7092,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z5350,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),Z6130,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z7189 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4994,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R (R Z5472 u91 91) u127 127),Z1212,Z1212⟩,⟨Z2207,Z6732,Z2207,Z2207⟩,⟨Z3469,(R Z7464 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z459,(R (R (R Z5099 u20 20) u84 84) u91 91),Z459,Z459⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5676 u117 117),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2438,Z6841,Z2438,Z2438⟩,⟨Z3735,(R Z7842 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1767,Z5794,Z1767,Z1767⟩,⟨(R (R Z2740 u54 54) u61 61),Z6988,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4726 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5374,Z1077,Z1077⟩,⟨(R u104 Z2057 104),(R Z6334 u80 80),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u64 Z3219 64),Z7234,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5020 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R (R Z5503 u91 91) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2238,Z6751,Z2238,Z2238⟩,⟨Z3531,(R Z7529 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5130 u20 20) u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u64 Z1625 64),(R Z5701 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2576,Z6870,Z2576,Z2576⟩,Z3793⟩,⟨⟨(R u7 Z719 7),Z5239,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z5831 u127 127),Z1820,Z1820⟩,⟨Z2850,Z7045,Z2850,Z2850⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4918 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R Z5396 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z6502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,Z7269,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5061 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1336 u94 94),Z5614,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2271,Z6775,Z2271,Z2271⟩,⟨Z3606,Z7633,Z3606,Z3606⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5152 u20 20) u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1695 65),(R Z5742 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z6894,Z2619,Z2619⟩,Z3840⟩,⟨⟨(R u1 Z817 1),(R Z5267 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1853,Z5866,Z1853,Z1853⟩,⟨(R u57 Z2939 57),(R Z7070 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5442 u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u58 58),Z6658,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3424,(R Z7403 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5080 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,(R (R Z5649 u117 117) u127 127),Z1398,Z1398⟩,⟨Z2336,Z6808,Z2336,Z2336⟩,⟨Z3674,Z7755,Z3674,Z3674⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z5170 u20 20) u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R Z6934 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4056⟩,⟨⟨Z882,Z5305,Z882,Z882⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7129,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5355,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R Z6174 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7195 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z269,Z5002,Z269,Z269⟩,⟨Z1224,(R (R Z5480 u91 91) u127 127),Z1224,Z1224⟩,⟨Z2215,Z6737,Z2215,Z2215⟩,⟨Z3473,(R (R Z7472 u80 80) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z476,(R (R Z5117 u20 20) u84 84),Z476,Z476⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5683 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6847,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3756⟩,⟨⟨Z683,Z5202,Z683,Z683⟩,⟨Z1789,Z5808,Z1789,Z1789⟩,⟨(R u126 Z2812 126),(R Z6999 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4904 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5379,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6370,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7246 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5035 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5507 u91 91) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2242,Z6755,Z2242,Z2242⟩,⟨Z3546,Z7578,Z3546,Z3546⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5136 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5707 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6881 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u7 Z725 7),Z5247,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z5835,Z1827,Z1827⟩,⟨(R Z2874 u117 117),(R Z7051 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4927,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z5406,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6526 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7277,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5065 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1346,Z5622,Z1346,Z1346⟩,⟨(R u112 Z2279 112),(R Z6784 u80 80),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3621,(R Z7665 u116 116),Z3621,Z3621⟩⟩,⟨⟨(R u12 Z560 12),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1703 65),Z5750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6899 u116 116),Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),(R (R Z5870 u117 117) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2946 57),(R Z7076 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4458⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4960 u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z5451 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6698,Z2166,Z2166⟩,⟨Z3433,(R Z7413 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5085 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1410 12),Z5653,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6816 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3707,Z7799,Z3707,Z3707⟩⟩,⟨⟨Z629,(R (R Z5180 u20 20) u84 84),Z629,Z629⟩,⟨Z1754,(R Z5778 u127 127),Z1754,Z1754⟩,⟨Z2668,(R Z6940 u80 80),Z2668,Z2668⟩,Z4116⟩,⟨⟨Z899,(R Z5311 u127 127),Z899,Z899⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6022 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7135 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z5362 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6218,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3095 u58 58),Z7205,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z290,(R Z5011 u127 127),Z290,Z290⟩,⟨(R Z1231 u84 84),(R (R Z5487 u91 91) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,Z6742,Z2222,Z2222⟩,⟨Z3503,Z7506,Z3503,Z3503⟩⟩,⟨⟨Z486,(R (R Z5122 u20 20) u84 84),Z486,Z486⟩,⟨Z1571,Z5693,Z1571,Z1571⟩,⟨(R u121 Z2535 121),Z6860,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5207 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1799,(R Z5812 u117 117),Z1799,Z1799⟩,⟨(R u126 Z2818 126),Z7013,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4909 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,(R Z5386 u117 117),Z1106,Z1106⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6390,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7253,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),Z5049,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5590,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z6760,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3563,Z7591,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5140 u20 20) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),(R Z5716 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z6886 u80 80),Z2605,Z2605⟩,Z3809⟩,⟨⟨(R u71 Z748 71),Z5255,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,Z5854,Z1834,Z1834⟩,⟨Z2878,Z7060,Z2878,Z2878⟩,Z4276⟩⟩,⟨⟨⟨Z88,Z4935,Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5413 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6554,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,(R Z7295 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5071 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5630,Z1358,Z1358⟩,⟨(R Z2292 u76 76),(R Z6790 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3647,Z7691,Z3647,Z3647⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1714,Z5755,Z1714,Z1714⟩,⟨Z2655,Z6913,Z2655,Z2655⟩,Z3868⟩,⟨⟨(R u65 Z849 65),Z5283,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5958,Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z7085,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4470⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4964 u91 91),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5458 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u110 110),Z6714,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3445,(R Z7445 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u91 91),Z5660,(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2418,Z6822,Z2418,Z2418⟩,⟨Z3713,(R Z7815 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z5184 u20 20) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1758,(R Z5784 u117 117),Z1758,Z1758⟩,⟨Z2674,Z6953,Z2674,Z2674⟩,(R (R Z4127 u20 20) u84 84)⟩,⟨⟨Z910,(R Z5319 u91 91),Z910,Z910⟩,⟨(R u104 Z1954 104),Z6058,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3020 57),Z7154,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4598,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5340,Z915,Z915⟩,⟨(R u104 Z1966 104),Z6102,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3032 57),(R Z7170 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4991,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5469 u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2191,Z6727,Z2191,Z2191⟩,⟨Z3455,(R (R Z7451 u80 80) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u93 Z1485 93),Z5669,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2431 112),(R Z6837 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3721,(R Z7830 u116 116),Z3721,Z3721⟩⟩,⟨⟨Z654,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z654,Z654⟩,⟨Z1763,Z5790,Z1763,Z1763⟩,⟨(R Z2689 u20 20),Z6978,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4714 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1060 93),Z5370,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),(R Z6318 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7220,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z298,(R Z5017 u117 117),Z298,Z298⟩,⟨(R u57 Z1239 57),(R Z5500 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6748,Z2233,Z2233⟩,⟨Z3524,(R Z7520 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z491,(R (R Z5127 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5698 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),Z6866,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5220 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1816,Z5826,Z1816,Z1816⟩,⟨Z2830,Z7040,Z2830,Z2830⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4915 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R Z5393 u117 117),Z1115,Z1115⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6442 u116 116),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3326,Z7261,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),(R Z5056 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1317,Z5606,Z1317,Z1317⟩,⟨(R u12 Z2262 12),Z6765,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3570,Z7612,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5148 u20 20) u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),Z6891,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3830⟩,⟨⟨(R Z782 u48 48),Z5263,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1848,(R Z5861 u127 127),Z1848,Z1848⟩,⟨(R u104 Z2914 104),(R Z7066 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5433 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6626,Z2136,Z2136⟩,⟨Z3388,(R Z7303 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5077 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1394,Z5644,Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),Z6802,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3661,(R Z7746 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z599,(R (R Z5167 u20 20) u84 84),Z599,Z599⟩,⟨Z1740,Z5762,Z1740,Z1740⟩,⟨(R Z2660 u116 116),Z6925,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3967⟩,⟨⟨Z859,(R Z5299 u117 117),Z859,Z859⟩,⟨(R Z1921 u117 117),Z5990,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7093 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4618 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5351 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z7192 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z247,Z4996,Z247,Z247⟩,⟨Z1217,(R Z5473 u91 91),Z1217,Z1217⟩,⟨Z2210,(R Z6733 u80 80),Z2210,Z2210⟩,⟨Z3470,(R Z7465 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z465,(R (R (R Z5100 u20 20) u84 84) u91 91),Z465,Z465⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5677,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2440,Z6844,Z2440,Z2440⟩,Z3737⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5196,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1773,(R Z5795 u127 127),Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),Z6989,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4727 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5376,Z1079,Z1079⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R Z6342 u80 80) u116 116),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u64 Z3221 64),Z7240,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z316 7),Z5021,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5504 u91 91) u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2239,Z6752,Z2239,Z2239⟩,⟨Z3533,Z7530,Z3533,Z3533⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5132 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1637,(R (R Z5704 u117 117) u127 127),Z1637,Z1637⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6872 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3799⟩,⟨⟨(R u7 Z720 7),Z5244,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R Z5832 u117 117),Z1821,Z1821⟩,⟨Z2858,Z7046,Z2858,Z2858⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4919 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),Z5403,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R Z7270 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5062 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1337 u94 94),Z5615,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2273 112),Z6776,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3611,Z7639,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),Z5745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5271,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1857 104),(R Z5867 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2940 57),(R Z7072 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4422⟩⟩,⟨⟨⟨Z141,(R Z4951 u127 127),Z141,Z141⟩,⟨(R u71 Z1163 71),(R Z5443 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6666 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,(R Z7405 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5082 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1400 12),Z5650,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6810,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3675,(R Z7764 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1749,(R Z5767 u127 127),Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R Z6936 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4060⟩,⟨⟨Z884,(R Z5308 u117 117),Z884,Z884⟩,⟨Z1931,Z6006,Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),Z7130,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4679 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5357,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6178,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3088 64),(R Z7198 u80 80),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z270,Z5003,Z270,Z270⟩,⟨Z1228,(R Z5482 u91 91),Z1228,Z1228⟩,⟨Z2217,Z6738,Z2217,Z2217⟩,⟨Z3498,(R (R Z7484 u80 80) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z483,(R (R Z5118 u20 20) u84 84),Z483,Z483⟩,⟨Z1553,Z5684,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5203,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1791,Z5809,Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z7001,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4905 u20 20) u84 84),Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),Z5380,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6374,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7248,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5043 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5508 u91 91) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2244,Z6756,Z2244,Z2244⟩,⟨Z3547,Z7588,Z3547,Z3547⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5711,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2592,(R Z6883 u116 116),Z2592,Z2592⟩,Z3805⟩,⟨⟨(R u71 Z742 71),Z5248,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R Z5836 u127 127),Z1828,Z1828⟩,⟨(R (R Z2875 u117 117) u127 127),Z7055,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5407 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6534,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7279,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5067 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1347,(R Z5624 u127 127),Z1347,Z1347⟩,⟨(R u112 Z2280 112),(R Z6785 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3642,(R Z7671 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5157 u20 20) u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1704 65),(R Z5751 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z6900,Z2634,Z2634⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5276 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z5871 u117 117) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7078 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4462⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4961 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1171 71),(R Z5452 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6702 u116 116),Z2171,Z2171⟩,⟨Z3439,(R Z7419 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5086 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1413 12),Z5655,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2347 u125 125),Z6817,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3708,(R Z7801 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5181 u20 20) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1755,Z5780,Z1755,Z1755⟩,⟨Z2669,(R Z6942 u80 80),Z2669,Z2669⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z907,(R Z5312 u127 127),Z907,Z907⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6026,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7148,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4690 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5363,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6226 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3107,Z7207,Z3107,Z3107⟩⟩,⟨⟨Z293,Z5012,Z293,Z293⟩,⟨Z1232,(R (R Z5495 u91 91) u117 117),Z1232,Z1232⟩,⟨Z2223,Z6744,Z2223,Z2223⟩,⟨Z3505,Z7508,Z3505,Z3505⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1574 u29 29),(R Z5694 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),(R Z6861 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5212 u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1805,(R (R Z5813 u117 117) u127 127),Z1805,Z1805⟩,⟨(R Z2821 u117 117),Z7018,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4910 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5387,Z1108,Z1108⟩,⟨(R u104 Z2072 104),(R Z6394 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3318,Z7254,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),(R Z5052 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),Z5595,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2252 12),Z6761,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3564,Z7593,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5142 u20 20) u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u1 Z1672 1),Z5719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z6887,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3821⟩,⟨⟨(R u71 Z749 71),Z5256,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨(R u64 Z2883 64),Z7061,(R u64 Z2883 64),(R u64 Z2883 64)⟩,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5414 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z6562 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7297 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,(R Z5631 u127 127),Z1361,Z1361⟩,⟨Z2295,(R (R Z6791 u80 80) u116 116),Z2295,Z2295⟩,⟨Z3649,(R Z7728 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5162 u20 20) u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1723,(R Z5757 u117 117),Z1723,Z1723⟩,⟨Z2656,Z6916,Z2656,Z2656⟩,Z3875⟩,⟨⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5962,Z1899,Z1899⟩,⟨(R u121 Z2952 121),Z7087,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4965 u91 91) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5460 u91 91) u117 117),Z1182,Z1182⟩,⟨Z2186,Z6715,Z2186,Z2186⟩,⟨Z3446,(R Z7446 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5661,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2425 u48 48),Z6825,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3715,(R Z7817 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5185 u20 20) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1759,(R (R Z5785 u117 117) u127 127),Z1759,Z1759⟩,⟨Z2677,Z6955,Z2677,Z2677⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),(R (R Z5323 u91 91) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1957,Z6062,Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z7155,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),Z5343,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1969,(R Z6110 u80 80),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z7184,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4992,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5470 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2194,(R Z6729 u116 116),Z2194,Z2194⟩,⟨Z3456,(R Z7452 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u93 Z1487 93),Z5670,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2432 112),Z6839,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3722,Z7831,Z3722,Z3722⟩⟩,⟨⟨Z657,(R (R Z5190 u20 20) u84 84),Z657,Z657⟩,⟨Z1764,(R Z5792 u117 117),Z1764,Z1764⟩,⟨(R Z2690 u20 20),(R Z6980 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4715 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z5371,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R Z6322 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),Z5018,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R Z5501 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2236,(R Z6749 u80 80),Z2236,Z2236⟩,⟨Z3527,Z7525,Z3527,Z3527⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5128 u20 20) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1606,Z5699,Z1606,Z1606⟩,⟨Z2560,(R Z6867 u116 116),Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u7 Z714 7),(R (R Z5221 u91 91) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,(R Z5828 u117 117),Z1817,Z1817⟩,⟨Z2836,Z7042,Z2836,Z2836⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4916 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z5394,Z1118,Z1118⟩,⟨(R u104 Z2079 104),(R Z6486 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3333,Z7265,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,(R Z5607 u127 127),Z1322,Z1322⟩,⟨(R u112 Z2269 112),Z6772,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3572,(R Z7621 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5149 u20 20) u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6892,Z2613,Z2613⟩,Z3833⟩,⟨⟨Z811,(R Z5264 u117 117),Z811,Z811⟩,⟨(R u104 Z1849 104),(R Z5862 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u104 Z2920 104),Z7067,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4948 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5434 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6638,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,Z7322,Z3390,Z3390⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5078 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1395,(R Z5647 u117 117),Z1395,Z1395⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6804 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3663,Z7747,Z3663,Z3663⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1743,(R Z5764 u117 117),Z1743,Z1743⟩,⟨(R Z2661 u116 116),Z6926,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z864,Z5301,Z864,Z864⟩,⟨(R Z1922 u117 117),Z5994,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z7097,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4628,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5352,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z6154,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),(R Z7193 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z267,(R Z4998 u117 117),Z267,Z267⟩,⟨Z1222,(R Z5475 u91 91),Z1222,Z1222⟩,⟨Z2212,Z6735,Z2212,Z2212⟩,⟨Z3471,(R (R Z7466 u80 80) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z472,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),Z472,Z472⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5678,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z6845,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3738⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5197,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1787,(R Z5803 u117 117),Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6990 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4728 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5377,Z1082,Z1082⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6358,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z3231,Z7241,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),Z5027,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z6753,Z2240,Z2240⟩,⟨Z3534,(R Z7562 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z519,(R (R Z5133 u20 20) u84 84),Z519,Z519⟩,⟨(R (R Z1654 u94 94) u128 128),Z5705,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6879 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3800⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z5833 u117 117),Z1822,Z1822⟩,⟨(R (R Z2872 u117 117) u127 127),Z7049,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z5404 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z6510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨Z334,(R (R Z5063 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1339 u94 94),(R Z5616 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2274 112),(R Z6779 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3613,(R Z7641 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5154 u20 20) u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1700 65),(R Z5748 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6897,Z2623,Z2623⟩,Z3858⟩,⟨⟨(R u1 Z825 1),(R Z5273 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1859,(R Z5868 u127 127),Z1859,Z1859⟩,⟨(R u57 Z2941 57),(R Z7074 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4955 u91 91),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1165 71),(R Z5444 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6690,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3427,(R Z7407 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5083 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1404 12),(R Z5651 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6811,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3677,Z7765,Z3677,Z3677⟩⟩,⟨⟨Z626,(R (R Z5178 u20 20) u84 84),Z626,Z626⟩,⟨Z1752,(R Z5775 u117 117),Z1752,Z1752⟩,⟨Z2665,(R Z6938 u80 80),Z2665,Z2665⟩,Z4084⟩,⟨⟨Z895,(R (R Z5309 u117 117) u127 127),Z895,Z895⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6014,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7133,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4680 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5360,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6194,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u64 Z3089 64),(R Z7199 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z287,Z5006,Z287,Z287⟩,⟨(R Z1229 u84 84),(R Z5485 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,Z6740,Z2219,Z2219⟩,⟨Z3500,(R Z7485 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z484,(R (R Z5119 u20 20) u84 84),Z484,Z484⟩,⟨Z1560,Z5685,Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5204 u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1793,(R Z5810 u127 127),Z1793,Z1793⟩,⟨(R u126 Z2815 126),Z7006,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5381 u127 127),Z1103,Z1103⟩,⟨(R u104 Z2069 104),Z6378,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7249,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z321 71),Z5045,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,Z5588,Z1288,Z1288⟩,⟨Z2245,Z6757,Z2245,Z2245⟩,⟨Z3548,Z7589,Z3548,Z3548⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z5138 u20 20) u84 84),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1659,(R Z5713 u117 117),Z1659,Z1659⟩,⟨Z2593,Z6884,Z2593,Z2593⟩,Z3806⟩,⟨⟨(R u71 Z745 71),Z5252,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R Z5837 u127 127),Z1832,Z1832⟩,⟨(R Z2876 u127 127),Z7056,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4932,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z5409,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6538,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z7288 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5068 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1349,(R Z5628 u117 117),Z1349,Z1349⟩,⟨Z2282,(R Z6786 u80 80),Z2282,Z2282⟩,⟨Z3644,(R Z7676 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z5159 u20 20) u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1706,(R Z5752 u127 127),Z1706,Z1706⟩,⟨Z2651,Z6907,Z2651,Z2651⟩,Z3864⟩,⟨⟨(R u65 Z845 65),Z5279,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5872 u127 127),Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7080 u80 80) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4962 u91 91) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5453 u91 91) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R Z6710 u116 116),Z2177,Z2177⟩,⟨Z3441,(R Z7440 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1433,Z5658,Z1433,Z1433⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,⟨Z3710,(R Z7806 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z632,(R (R (R Z5182 u20 20) u84 84) u127 127),Z632,Z632⟩,⟨Z1756,(R Z5782 u127 127),Z1756,Z1756⟩,⟨Z2671,Z6947,Z2671,Z2671⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z908,(R Z5315 u91 91),Z908,Z908⟩,⟨(R u104 Z1951 104),Z6030,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3018,Z7149,Z3018,Z3018⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4691 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u29 29),Z5367,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R Z6294 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7211,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z295,Z5013,Z295,Z295⟩,⟨(R Z1233 u84 84),(R Z5496 u91 91),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2224,Z6745,Z2224,Z2224⟩,⟨Z3506,(R Z7510 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5124 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1578,Z5695,Z1578,Z1578⟩,⟨(R u121 Z2542 121),Z6862,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨Z705,(R Z5216 u91 91),Z705,Z705⟩,⟨Z1813,Z5814,Z1813,Z1813⟩,⟨Z2825,(R Z7032 u116 116),Z2825,Z2825⟩,(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4911 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,Z5388,Z1109,Z1109⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6398,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z3319,(R Z7255 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5053 u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5596,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2256,(R Z6762 u116 116),Z2256,Z2256⟩,⟨Z3566,Z7594,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5143 u20 20) u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1674 1),Z5723,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u116 116),Z6888,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z5257 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1839 u40 40),(R Z5858 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2885,Z7062,Z2885,Z2885⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5415,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z7299 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1363,Z5640,Z1363,Z1363⟩,⟨Z2310,Z6796,Z2310,Z2310⟩,⟨Z3651,(R Z7732 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5163 u20 20) u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1724,Z5758,Z1724,Z1724⟩,⟨Z2657,Z6920,Z2657,Z2657⟩,Z3881⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z5970 u80 80),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z7089,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4983,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5462 u91 91),Z1197,Z1197⟩,⟨(R Z2187 u110 110),(R Z6716 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3447,(R Z7447 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5662 u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2426 u48 48),(R Z6827 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3716,(R Z7821 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z647,(R (R (R Z5186 u20 20) u84 84) u127 127),Z647,Z647⟩,⟨Z1760,Z5786,Z1760,Z1760⟩,⟨Z2678,(R Z6957 u116 116),Z2678,Z2678⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z912 u84 84),(R Z5324 u91 91),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1960,Z6078,Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z7156 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24889 ok24889)
