import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s16243 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103489670912180246) (lf 155653) (lf 155653)) (lf 12685107373) (lf 3326223) (lf 123151745466396)) (node (node (lf 11611021453) (lf 5682263782215928414216) (lf 11611021453) (lf 11611021453)) (lf 14832722061) (lf 3359063) (lf 94563771940908)) (node (node (lf 972878685320429704) (lf 828755799320117260) (lf 972878685320429704) (lf 972878685320429704)) (lf 66526963769417) (lf 128651921014812) (lf 981886981401952314)) (node (node (lf 90067113590792198824411146) (lf 972867686848200740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7315742765) (lf 119855828107354) (lf 1053958869091172436))) (node (node (node (lf 7158066364012550996100) (lf 134700912476192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953559225) (lf 3244321) (lf 1008900880973791272)) (node (node (lf 5435957261) (lf 7305604282303086018568) (lf 5435957261) (lf 5435957261)) (lf 53331750412361) (lf 3391845) (lf 837769591081353270)) (node (node (lf 18143888187405) (lf 7305658332095684329492) (lf 18143888187405) (lf 18143888187405)) (lf 14832853205) (lf 1053936880133685292) (lf 954868680830386240)) (node (node (lf 11068532857727317475340) (lf 7969885260326791331908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1859795) (lf 116553870016540) (lf 1053965466160939104))) (node (node (node (lf 11074117765) (lf 1103490771766001706) (lf 11074117765) (lf 11074117765)) (lf 55531042021443) (lf 3473717) (lf 123151745351720)) (node (node (lf 7748434236364146507923) (lf 891813890416492552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14698569923) (lf 3375481) (lf 100062269718582)) (node (node (lf 2617548835) (lf 101165136740374) (lf 2617548835) (lf 2617548835)) (lf 15101272225) (lf 954865384912748602) (lf 1008922871206674504)) (node (lf 450611) (lf 1007709) (lf 837769590141796380) (lf 1103492968507588616))) (node (node (node (lf 9740205138888510980100) (lf 134703462858822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 44535120437257) (lf 3162439) (lf 6863008545114027376684)) (node (node (lf 12416376981) (lf 74774173319176) (lf 12416376981) (lf 12416376981)) (lf 9003002018649834291348) (lf 9060024331) (lf 8633941019886220738618)) (node (node (lf 94569074278532) (lf 738678305187987488) (lf 94569074278532) (lf 94569074278532)) (lf 1603336999258325028) (lf 9328951368) (lf 128649974808648)) (node (lf 12416639143) (lf 3178761) (lf 981890277923356700) (lf 1103464382010146836)))) (node (node (node (node (lf 1138821) (lf 134700241633302) (lf 1138821) (lf 1138821)) (lf 1581243) (lf 3162391) (lf 1008926169741606940)) (node (node (lf 385035) (lf 7305577260705321746440) (lf 385035) (lf 385035)) (lf 14765605004) (lf 3391835) (lf 1053936877918814252)) (node (node (lf 85231410240267290920763402) (lf 972854491232206860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12765696388745191374922) (lf 116557292929064) (lf 1053944574500438074)) (node (node (lf 129205167038635) (lf 7969885243834116915238) (lf 129205167038635) (lf 129205167038635)) (lf 974947) (lf 1053965467167572064) (lf 123152013983830))) (node (node (node (lf 2483101701) (lf 1103490771363348516) (lf 2483101701) (lf 2483101701)) (lf 5033746499) (lf 3211559) (lf 100062269456424)) (node (node (lf 9731940489) (lf 6125039683181291503624) (lf 9731940489) (lf 9731940489)) (lf 1513262256791076880) (lf 3539301) (lf 954863182198407222)) (node (node (lf 2214846487) (lf 7305793440084505690132) (lf 2214846487) (lf 2214846487)) (lf 1810645) (lf 954863185889493046) (lf 105559827857472)) (node (lf 95119232770189) (lf 2007253) (lf 6711214108) (lf 1103458883646619656))) (node (node (node (lf 13221798021) (lf 134703463465030) (lf 13221798021) (lf 13221798021)) (lf 116561454579844) (lf 3522871) (lf 1008922871206674472)) (node (node (lf 5704491029) (lf 101164197462024) (lf 5704491029) (lf 5704491029)) (lf 51132995510293) (lf 3473785) (lf 8634058111277509328950)) (node (node (lf 12013887651) (lf 972859988790345750) (lf 12013887651) (lf 12013887651)) (lf 6778806339) (lf 981886982677020730) (lf 119852807929928)) (node (lf 12550856883) (lf 2007229) (lf 981884780365135900) (lf 1103463281961631756))) (node (node (node (lf 221195) (lf 5534653800828964536328) (lf 221195) (lf 221195)) (lf 1663051) (lf 3244363) (lf 8043600165833586163756)) (node (node (lf 14563860617) (lf 7305577262904345001996) (lf 14563860617) (lf 14563860617)) (lf 12618104419557713788998) (lf 94567328481308) (lf 1008908577555415098)) (node (node (lf 30239321546787) (lf 891813892027105312) (lf 30239321546787) (lf 30239321546787)) (lf 15168225446) (lf 116557292945492) (lf 1008922871206690900)) (node (lf 12886417590) (lf 3326217) (lf 5771952156) (lf 1103473178103300116)))) (node (node (node (node (lf 1204359) (lf 1103490770692259866) (lf 1204359) (lf 1204359)) (lf 1581121) (lf 3293463) (lf 123153356161052)) (node (node (lf 81605370723245044590002182) (lf 5903633718300100444168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 5436465227) (lf 3318163) (lf 954857685714108460)) (node (node (lf 119857170497674) (lf 6051225691885624573972) (lf 119857170497674) (lf 119857170497674)) (lf 990912328639266970) (lf 9060515880) (lf 105558888218688)) (node (node (lf 1053944578930204810) (lf 891806190077001770) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1007667) (lf 128652189450340) (lf 8053882966))) (node (node (node (lf 2483200005) (lf 134701181157412) (lf 2483200005) (lf 2483200005)) (lf 15235326147) (lf 3195179) (lf 1053944574500093992)) (node (node (lf 1319057) (lf 7305649318299359805448) (lf 1319057) (lf 1319057)) (lf 5839167571) (lf 3244399) (lf 100063611781174)) (node (node (lf 53328528777233) (lf 7969885233938512265236) (lf 53328528777233) (lf 53328528777233)) (lf 1794255) (lf 1008906381418037302) (lf 981890279936835648)) (node (lf 846771849111306380) (lf 206716307161176) (lf 837764092583575580) (lf 1103466580228128776))) (node (node (node (lf 319495) (lf 16443179118) (lf 319495) (lf 319495)) (lf 113263053914246) (lf 3522875) (lf 123151745466408)) (node (node (lf 116558232961156) (lf 882780301137838088) (lf 116558232961156) (lf 116558232961156)) (lf 12544200348022960848916) (lf 3219847) (lf 100063612010550)) (node (node (lf 2751766563) (lf 828755800259641370) (lf 2751766563) (lf 2751766563)) (lf 1859747) (lf 102263642062906) (lf 8053768264)) (node (lf 20669939748) (lf 3195139) (lf 100063611633692) (lf 1103472078054785036))) (node (node (node (lf 1269899) (lf 6272523563778688778248) (lf 1269899) (lf 1269899)) (lf 15772278987) (lf 3244369) (lf 837764093523214380)) (node (node (lf 12416360585) (lf 7231817308207136849932) (lf 12416360585) (lf 12416360585)) (lf 48934106603593) (lf 116557292929052) (lf 8265096210403906191418)) (node (node (lf 10846892702916925472774) (lf 7969885240535582031904) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 61030076604459) (lf 116557561659476) (lf 8265123246295321624660)) (node (lf 1414197357163397146) (lf 3260685) (lf 128649974579228) (lf 1103490770289606676)))) (node (node (node (node (lf 1335435) (lf 1103475377931894816) (lf 1335435) (lf 1335435)) (lf 12953559225) (lf 3244315) (lf 819749693805658152)) (node (node (lf 1695879) (lf 675614716265152520) (lf 1695879) (lf 1695879)) (lf 7449731143) (lf 3490145) (lf 1008900881242652716)) (node (node (lf 18143888236557) (lf 828750302298767380) (lf 18143888236557) (lf 18143888236557)) (lf 6241869853) (lf 864785695515344940) (lf 1053947873035092032)) (node (node (lf 59926403964965) (lf 972886383511928902) (lf 59926403964965) (lf 59926403964965)) (lf 13651140118577370775602) (lf 94560953106460) (lf 1053962166686482522))) (node (node (node (lf 10000343173) (lf 134701315129382) (lf 10000343173) (lf 10000343173)) (lf 14161633475) (lf 3522861) (lf 981890277923356712)) (node (node (lf 1812127763) (lf 747672310303211528) (lf 1812127763) (lf 1812127763)) (lf 5839151123) (lf 3482023) (lf 954863183272247350)) (node (node (lf 10625756967207516225552) (lf 7305631311597431685142) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 53332287299617) (lf 100064887242806) (lf 105561170149440)) (node (lf 1581229) (lf 1007723) (lf 981879282806915100) (lf 1103475376321282056))) (node (node (node (lf 1368199) (lf 134703328641092) (lf 1368199) (lf 1368199)) (lf 48933703852103) (lf 3440961) (lf 1053965465221333032)) (node (node (lf 10256777044239291965446) (lf 891787500392595464) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 119311307415701) (lf 3441021) (lf 864793388808405050)) (node (node (lf 6778363941) (lf 101165405421594) (lf 6778363941) (lf 6778363941)) (lf 59930162520101) (lf 105559827677195) (lf 119854821228616)) (node (lf 1499191) (lf 3326211) (lf 1008908577555300380) (lf 1103490769752735756))) (node (node (node (lf 80999653353768227677749252) (lf 630578719991365640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 129207314768067) (lf 3424597) (lf 864785692227010604)) (node (node (lf 14564139145) (lf 7305631306099873546252) (lf 14564139145) (lf 14564139145)) (lf 66526426882121) (lf 123154362794012) (lf 1053944574500323386)) (node (node (lf 100066766635142) (lf 891802891542118436) (lf 100066766635142) (lf 100066766635142)) (lf 15772434602) (lf 9328951382) (lf 8634085149367948017748)) (node (lf 103916399583387) (lf 3211535) (lf 116554944118812) (lf 1103469879702585366))))) (node (node (node (node (node (lf 548883) (lf 1103490770423824406) (lf 548883) (lf 548883)) (lf 12953559213) (lf 3178773) (lf 6711590940)) (node (node (lf 11610988677) (lf 5903624711100845686792) (lf 11610988677) (lf 11610988677)) (lf 14832672909) (lf 3408215) (lf 981879282807144492)) (node (node (lf 972878685320413320) (lf 101164465651724) (lf 972878685320413320) (lf 972878685320413320)) (lf 15101272277) (lf 9060679708) (lf 1008908577824047162)) (node (node (lf 90068884478223274941366282) (lf 101166210482214) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7315693613) (lf 119856096542810) (lf 1008926169741606998))) (node (node (node (lf 1089541) (lf 1103475378200330276) (lf 1089541) (lf 1089541)) (lf 106115557171361) (lf 3277089) (lf 94566053412904)) (node (node (lf 2214731785) (lf 7453178234893030866952) (lf 2214731785) (lf 2214731785)) (lf 53331750363153) (lf 3424613) (lf 7822257256844736544822)) (node (node (lf 10478164982626875818004) (lf 747678907372978196) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1810651) (lf 94567060668460) (lf 954868682172563520)) (node (node (lf 11611234469) (lf 972885277557784644) (lf 11611234469) (lf 11611234469)) (lf 1859763) (lf 5771690012) (lf 128650914381924))) (node (node (node (lf 13221601413) (lf 134701583564842) (lf 13221601413) (lf 13221601413)) (lf 55531042054213) (lf 3506485) (lf 8053653544)) (node (node (lf 1220629) (lf 909828288926007304) (lf 1220629) (lf 1220629)) (lf 981901281160872082) (lf 3408249) (lf 1053942375477067830)) (node (node (lf 2885984291) (lf 882787995705966614) (lf 2885984291) (lf 2885984291)) (lf 123709823844512) (lf 102260353220615) (lf 116554944118856)) (node (lf 483379) (lf 893021) (lf 100060390408220) (lf 134699301863432))) (node (node (node (lf 79791760605864921497911300) (lf 134704670638160) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 48933166948361) (lf 3260743) (lf 819749695013699628)) (node (node (lf 12416458903) (lf 972852293685411848) (lf 12416458903) (lf 12416458903)) (lf 48934106488855) (lf 123154362793995) (lf 954865381221662778)) (node (node (lf 11074289796) (lf 7305658338692754096160) (lf 11074289796) (lf 11074289796)) (lf 13134568224772871192612) (lf 128651921014856) (lf 8053882952)) (node (lf 12416639127) (lf 3211529) (lf 1008911876090232860) (lf 1103466581033435156)))) (node (node (node (node (lf 1204357) (lf 1103472078994309146) (lf 1204357) (lf 1204357)) (lf 1581239) (lf 3211543) (lf 119853479051292)) (node (node (lf 647179) (lf 666607517010395144) (lf 647179) (lf 647179)) (lf 120959836651660) (lf 3440987) (lf 94566053642284)) (node (node (lf 85232590831888008332066826) (lf 76973196574732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12765696388745191374874) (lf 9060401192) (lf 102262635266106)) (node (node (lf 129205167022243) (lf 972868784883367974) (lf 129205167022243) (lf 129205167022243)) (lf 974931) (lf 1053965467436007520) (lf 1053965465221333078))) (node (node (node (lf 4630585349) (lf 1103492970386636836) (lf 4630585349) (lf 4630585349)) (lf 13356277955) (lf 3227943) (lf 100063611633704)) (node (node (lf 10805715085) (lf 7231844327605877866504) (lf 10805715085) (lf 10805715085)) (lf 12396644407632502259728) (lf 3391851) (lf 100061330079798)) (node (node (lf 2080595991) (lf 882786896194338836) (lf 2080595991) (lf 2080595991)) (lf 15101288655) (lf 100064886964278) (lf 1053947873035206720)) (node (lf 12684992677) (lf 8121147479) (lf 128649974317084) (lf 1103463281693196296))) (node (node (node (lf 1105927) (lf 134703731900490) (lf 1105927) (lf 1105927)) (lf 47833655337027) (lf 3359035) (lf 1053958868151468072)) (node (node (lf 10182981046450943836164) (lf 7305793433487435923464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12544200349672429731908) (lf 3506553) (lf 1008906378800791606)) (node (node (lf 15235113123) (lf 6051252716781923729434) (lf 15235113123) (lf 15235113123)) (lf 7181459523) (lf 1008908580441292858) (lf 123151745466440)) (node (lf 12282388643) (lf 1810621) (lf 1008906378532012060) (lf 1103464381473275916))) (node (node (node (lf 352267) (lf 5682227753418909384712) (lf 352267) (lf 352267)) (lf 12175256455500754599946) (lf 3342667) (lf 8264961094718503436332)) (node (node (lf 14564139159) (lf 675616915288408076) (lf 14564139159) (lf 14564139159)) (lf 103367511405016791359471638) (lf 100059182235655) (lf 102261292859450)) (node (node (lf 30239724216359) (lf 7305793446681575456800) (lf 30239724216359) (lf 30239724216359)) (lf 1925227) (lf 116557561380948) (lf 116554944135252)) (node (lf 1531963) (lf 3178765) (lf 119852807815196) (lf 1103475377126588436)))) (node (node (node (node (lf 1335431) (lf 1103500666297057306) (lf 1335431) (lf 1335431)) (lf 2621505) (lf 3326231) (lf 128649974808604)) (node (node (lf 1187979) (lf 828744803935240200) (lf 1187979) (lf 1187979)) (lf 5436465223) (lf 3375457) (lf 8634031084182186917932)) (node (node (lf 119859250946186) (lf 828747003763834900) (lf 119859250946186) (lf 119859250946186)) (lf 1810525) (lf 9060679720) (lf 981890277923422272)) (node (node (lf 1053944578863022218) (lf 891820490707484740) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 811091) (lf 9060679780) (lf 128650914381910))) (node (node (node (lf 4630683653) (lf 1103475378334548006) (lf 4630683653) (lf 4630683653)) (lf 13624729795) (lf 3244331) (lf 105557948629032)) (node (node (lf 1204243) (lf 828753600028393480) (lf 1204243) (lf 1204243)) (lf 6107603027) (lf 3285391) (lf 954863182332723254)) (node (node (lf 53330676293661) (lf 891794097462362132) (lf 53330676293661) (lf 53330676293661)) (lf 15034171598) (lf 100064887078966) (lf 1008911876358930496)) (node (lf 3154468903) (lf 25233924214) (lf 864785690750451740) (lf 1103469878763061256))) (node (node (node (lf 581639) (lf 1103490773510832196) (lf 581639) (lf 581639)) (lf 44535120453701) (lf 3350935) (lf 128649974693928)) (node (node (lf 10256632915856606773254) (lf 7453376393276635529224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12544200349672429617172) (lf 3375485) (lf 1053942376416755766)) (node (node (lf 3020234789) (lf 891813891624452122) (lf 3020234789) (lf 3020234789)) (lf 15772442819) (lf 102263910498362) (lf 1008926169741606984)) (node (lf 20669939732) (lf 3227907) (lf 102259413696540) (lf 1103473177566429196))) (node (node (node (lf 1400971) (lf 828739306377019400) (lf 1400971) (lf 1400971)) (lf 14698504387) (lf 3342673) (lf 8043618180232095678508)) (node (node (lf 14563844233) (lf 7305604284502109274124) (lf 14563844233) (lf 14563844233)) (lf 66526426882133) (lf 116557561364508) (lf 8634031091878768312378)) (node (node (lf 10846928731713944436742) (lf 7969759141945038684196) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 109412288176133265261609034) (lf 119855827861590) (lf 981901273710936148)) (node (lf 11585104749883086422042) (lf 3293453) (lf 8053653532) (lf 134700107169812)))) (node (node (node (node (lf 1597579) (lf 134702523744288) (lf 1597579) (lf 1597579)) (lf 1581245) (lf 3440925) (lf 864785690750451752)) (node (node (lf 113259362467974) (lf 7969669054559328321544) (lf 113259362467974) (lf 113259362467974)) (lf 13893198023) (lf 3514795) (lf 8634085127377715462188)) (node (node (lf 15944730714125) (lf 7305631310497920057364) (lf 15944730714125) (lf 15944730714125)) (lf 6510321749) (lf 954857688331354156) (lf 105561169920064)) (node (node (lf 59926403964941) (lf 111063023091786) (lf 59926403964941) (lf 59926403964941)) (lf 2007267) (lf 100059182333980) (lf 119854821310554))) (node (node (node (lf 11074084997) (lf 1103500667102363686) (lf 11074084997) (lf 11074084997)) (lf 1613893) (lf 3375413) (lf 105559827677224)) (node (node (lf 10134659219) (lf 7969741112153366380552) (lf 10134659219) (lf 10134659219)) (lf 14698586323) (lf 3359091) (lf 8634031089679745056822)) (node (node (lf 15100813457) (lf 720658409120333846) (lf 15100813457) (lf 15100813457)) (lf 1585320401323098192) (lf 864793392096739386) (lf 1053947873974894656)) (node (lf 1417361) (lf 1007707) (lf 1008900880973791260) (lf 134702523547656))) (node (node (node (lf 1630343) (lf 134703462613062) (lf 1630343) (lf 1630343)) (lf 44535120453641) (lf 3506497) (lf 123153356161064)) (node (node (lf 12282159251) (lf 909801896888844296) (lf 12282159251) (lf 12282159251)) (lf 9003002018649834406084) (lf 3506557) (lf 8043645209526441345082)) (node (node (lf 6778298373) (lf 7305793443383040573466) (lf 6778298373) (lf 6778298373)) (lf 59930162274341) (lf 105562445217856) (lf 123152013983816)) (node (lf 65424633159703) (lf 3449251) (lf 1053944574500093980) (lf 134699570298892))) (node (node (node (lf 9887580933094851559428) (lf 7969624018563054534664) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 8634058124478159274122) (lf 3473749) (lf 864785693166534700)) (node (node (lf 828750302433935496) (lf 720652911562194956) (lf 828750302433935496) (lf 828750302433935496)) (lf 53332287332425) (lf 123154631229468) (lf 8265123232001670463546)) (node (node (lf 22542605918217) (lf 7969885242734605287460) (lf 22542605918217) (lf 22542605918217)) (lf 15772237994) (lf 9060679766) (lf 1008922872817385556)) (node (lf 12550758555) (lf 3244303) (lf 1053958868151468060) (lf 1103472078725873686))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 134700241387542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105565801365676) (lf 3195157) (lf 128649974693916)) (node (node (lf 774698310208405636) (lf 828743704423596040) (lf 774698310208405636) (lf 774698310208405636)) (lf 14765605060) (lf 3490135) (lf 1008900880974020652)) (node (node (lf 1269787) (lf 882782498147827724) (lf 1269787) (lf 1269787)) (lf 15034163412) (lf 9329115164) (lf 8634085135074296856634)) (node (node (lf 102815948431523) (lf 882796791798988838) (lf 102815948431523) (lf 102815948431523)) (lf 201218077605934) (lf 123154362826848) (lf 119853479051350))) (node (node (node (lf 872488965) (lf 134702523777060) (lf 872488965) (lf 872488965)) (lf 12953526433) (lf 3326241) (lf 954863182198259752)) (node (node (lf 5435957257) (lf 693629114774667272) (lf 5435957257) (lf 5435957257)) (lf 12396644407632502259728) (lf 3457381) (lf 864791190724673590)) (node (node (lf 10478164982626875768844) (lf 891813891221798932) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 15101305045) (lf 94567329103916) (lf 981890277923536960)) (node (node (lf 12684992683) (lf 972886377069412422) (lf 12684992683) (lf 12684992683)) (lf 1728691) (lf 119852807553052) (lf 16443179131))) (node (node (node (lf 11074183301) (lf 134701583810602) (lf 11074183301) (lf 11074183301)) (lf 14295802051) (lf 3522869) (lf 116554004594728)) (node (node (lf 1946329107) (lf 101164197216264) (lf 1946329107) (lf 1946329107)) (lf 1744981) (lf 3424633) (lf 8265123229802647207990)) (node (node (lf 2886000675) (lf 891795194960723990) (lf 2886000675) (lf 2886000675)) (lf 1859683) (lf 102263641784378) (lf 1053958868151468104)) (node (lf 417811) (lf 208915397443676) (lf 954863182198259740) (lf 1103500665089097736))) (node (node (node (lf 79174032212100) (lf 16442572880) (lf 79174032212100) (lf 79174032212100)) (lf 48933703852041) (lf 3490121) (lf 7822239236948668891180)) (node (node (lf 14563942551) (lf 6051198665889813790732) (lf 14563942551) (lf 14563942551)) (lf 47834326425623) (lf 9060024348) (lf 102260353335354)) (node (node (lf 11544076420) (lf 747685504442744864) (lf 11544076420) (lf 11544076420)) (lf 1603340847750348836) (lf 9060679752) (lf 128650914381896)) (node (lf 101717107859607) (lf 3227913) (lf 105559827677212) (lf 1103469879568367636)))) (node (node (node (node (lf 1335429) (lf 134702523695130) (lf 1335429) (lf 1335429)) (lf 1532087) (lf 3227927) (lf 119854821228572)) (node (node (lf 385055) (lf 7969660047360073564168) (lf 385055) (lf 385055)) (lf 14765555852) (lf 3490139) (lf 8043735273822407524396)) (node (node (lf 120409073868947) (lf 7305586274501646270484) (lf 120409073868947) (lf 120409073868947)) (lf 14698569931) (lf 9328836648) (lf 1053944575440011322)) (node (node (lf 837764100167843978) (lf 909828291207708714) (lf 837764100167843978) (lf 837764100167843978)) (lf 974899) (lf 123154362990688) (lf 123153356161110))) (node (node (node (lf 1409392645) (lf 134701180911652) (lf 1409392645) (lf 1409392645)) (lf 13624713411) (lf 3309863) (lf 102259413696552)) (node (node (lf 1187981) (lf 7305631303900850290696) (lf 1187981) (lf 1187981)) (lf 1513262256791027728) (lf 3441003) (lf 981884780365283382)) (node (node (lf 1318945) (lf 7453376399873705295892) (lf 1318945) (lf 1318945)) (lf 1843419) (lf 981884783653765174) (lf 105561170034752)) (node (lf 11611185293) (lf 8121147447) (lf 8053391388) (lf 666607519896076296))) (node (node (node (lf 73735) (lf 16443179088) (lf 73735) (lf 73735)) (lf 47834058006599) (lf 3391803) (lf 116556286296104)) (node (node (lf 14295408787) (lf 882780299124572168) (lf 14295408787) (lf 14295408787)) (lf 12544200349672429731860) (lf 3539321) (lf 8634085132875273601078)) (node (node (lf 8338730055520019054755) (lf 7231844337501482516506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1925347) (lf 102263910334522) (lf 6711590984)) (node (lf 12282388627) (lf 16376365244) (lf 100062269456412) (lf 1103466580496564236))) (node (node (node (lf 614411) (lf 5903588682303826657288) (lf 614411) (lf 614411)) (lf 12175328513094792527882) (lf 3178833) (lf 819749696892747820)) (node (node (lf 12416458901) (lf 6051225687487578062860) (lf 12416458901) (lf 12416458901)) (lf 1777753) (lf 100064886702108) (lf 1053944574500208698)) (node (node (lf 30239724199971) (lf 882793493264105504) (lf 30239724199971) (lf 30239724199971)) (lf 59930565173323) (lf 1008922873824018516) (lf 1053958868151484500)) (node (lf 1414197357163462698) (lf 3195149) (lf 123151745351708) (lf 134702523645972)))) (node (node (node (node (lf 1597575) (lf 1103472079396962336) (lf 1597575) (lf 1597575)) (lf 21475368992) (lf 3162395) (lf 8053882908)) (node (node (lf 1187975) (lf 7231799291609604079624) (lf 1187975) (lf 1187975)) (lf 7449747535) (lf 3408225) (lf 981879282807259180)) (node (node (lf 981886983751221386) (lf 7305604288900155785236) (lf 981886983751221386) (lf 981886983751221386)) (lf 6510321755) (lf 819749699509993516) (lf 1008911876090298432)) (node (node (lf 1417261) (lf 107764488208452) (lf 1417261) (lf 1417261)) (lf 811059) (lf 9329115236) (lf 1008926170010091610))) (node (node (node (lf 4630814725) (lf 134702523793446) (lf 4630814725) (lf 4630814725)) (lf 14161600707) (lf 3309867) (lf 954868679756480552)) (node (node (lf 1543675923) (lf 7231871349203642138632) (lf 1543675923) (lf 1543675923)) (lf 6107619411) (lf 3309935) (lf 8043735279319965663286)) (node (node (lf 10625612834976808796176) (lf 972858889278717972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1843297) (lf 1053942377423388726) (lf 8634085138372831739968)) (node (lf 7449468971) (lf 206716307161176) (lf 94562832187420) (lf 1103472077786349576))) (node (node (node (lf 1122439) (lf 134703328395332) (lf 1122439) (lf 1122439)) (lf 48933166964805) (lf 3375425) (lf 119854821228584)) (node (node (lf 10256777031044682629126) (lf 891787498379329544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 119311307530437) (lf 3391869) (lf 864793387868880954)) (node (node (lf 55528357437477) (lf 909828290133966874) (lf 55528357437477) (lf 55528357437477)) (lf 15772442787) (lf 105562176667712) (lf 119853479051336)) (node (lf 169328146415636) (lf 3285391) (lf 954865381221548060) (lf 134702523580428))) (node (node (node (lf 1663115) (lf 7231754255613330292744) (lf 1663115) (lf 1663115)) (lf 15772246211) (lf 3375445) (lf 8264979109117012951084)) (node (node (lf 14564139157) (lf 6051252709085342334988) (lf 14564139157) (lf 14564139157)) (lf 53332287348809) (lf 9060401180) (lf 981886979388653626)) (node (node (lf 10846928735012479320070) (lf 101166076264484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 109412288167125515646877738) (lf 119856096297046) (lf 981901275053113428)) (node (lf 12685107371) (lf 3326221) (lf 981901273039798300) (lf 1103500665894404116)))) (node (node (node (node (lf 1335443) (lf 1103489671583268896) (lf 1335443) (lf 1335443)) (lf 1581241) (lf 3522845) (lf 94562832187432)) (node (node (lf 1140957193) (lf 5903651732698609958920) (lf 1140957193) (lf 1140957193)) (lf 1695947) (lf 3539297) (lf 94566053871660)) (node (node (lf 51129237069845) (lf 7305649324896429572116) (lf 51129237069845) (lf 51129237069845)) (lf 6510321693) (lf 981879286095626284) (lf 954868679890862144)) (node (node (lf 59926403915789) (lf 118759604551760) (lf 59926403915789) (lf 59926403915789)) (lf 2007251) (lf 102258474024988) (lf 1053962167626055770))) (node (node (node (lf 13221568645) (lf 134701315375142) (lf 13221568645) (lf 13221568645)) (lf 46734143692867) (lf 3391797) (lf 1053947873035026472)) (node (node (lf 10403094675) (lf 7305676339897124077576) (lf 10403094675) (lf 10403094675)) (lf 14295916739) (lf 3391859) (lf 981884780365398070)) (node (node (lf 15101075617) (lf 738672807629848598) (lf 15101075617) (lf 15101075617)) (lf 1585320401323098144) (lf 102263910105146) (lf 116554004594760)) (node (lf 1581201) (lf 1007675) (lf 94564711235612) (lf 1103489669972656136))) (node (node (node (lf 1122313) (lf 1103500669249847366) (lf 1122313) (lf 1122313)) (lf 48933166964745) (lf 3522881) (lf 8053882920)) (node (node (lf 100065692762246) (lf 7969903241739952013320) (lf 100065692762246) (lf 100065692762246)) (lf 9003002018649834406036) (lf 3539325) (lf 8265006138411358617658)) (node (node (lf 94569074278532) (lf 891797393983979546) (lf 94569074278532) (lf 94569074278532)) (lf 1603340847750594628) (lf 105562176946240) (lf 1053965465221333064)) (node (lf 1396180759362289702) (lf 3547567) (lf 105557948629020) (lf 1103500665357533196))) (node (node (node (lf 9887652990688889487364) (lf 630578722004631560) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 14832722117) (lf 3490133) (lf 8633941012189639344172)) (node (node (lf 972865490509791368) (lf 738667310071709708) (lf 972865490509791368) (lf 972865490509791368)) (lf 66526963769429) (lf 9060515868) (lf 981886980059775034)) (node (node (lf 1400875) (lf 7969903257133114802212) (lf 1400875) (lf 1400875)) (lf 129207784521898) (lf 1008926172627337306) (lf 1053958868151599188)) (node (lf 846779546229620890) (lf 3260687) (lf 116556286296092) (lf 1103473178237517846))))) (node (node (node (node (node (lf 1106053) (lf 1103500666028621846) (lf 1106053) (lf 1106053)) (lf 12953542839) (lf 3227925) (lf 8053768220)) (node (node (lf 253969) (lf 7231790284410349322248) (lf 253969) (lf 253969)) (lf 13557596300) (lf 3359067) (lf 94564711465004)) (node (node (lf 50031738724379) (lf 891789697402585100) (lf 50031738724379) (lf 50031738724379)) (lf 1794139) (lf 9060286504) (lf 1008908579166224442)) (node (node (lf 129204227498147) (lf 891803991053746214) (lf 129204227498147) (lf 129204227498147)) (lf 1007735) (lf 123154631262304) (lf 1053962166686400598))) (node (node (node (lf 1409359877) (lf 1103489671851704356) (lf 1409359877) (lf 1409359877)) (lf 4765294659) (lf 3162407) (lf 1008906378532012072)) (node (node (lf 5436088337) (lf 7969687068957837836296) (lf 5436088337) (lf 5436088337)) (lf 1513254010252492816) (lf 3506533) (lf 8633941017687197483062)) (node (node (lf 2214846491) (lf 101165002522644) (lf 2214846491) (lf 2214846491)) (lf 1843421) (lf 837769595577647158) (lf 1008911876090413120)) (node (lf 11611234445) (lf 134155586912434) (lf 123151745089564) (lf 134704670924888))) (node (node (node (lf 13221666949) (lf 134703329247300) (lf 13221666949) (lf 13221666949)) (lf 14295801989) (lf 3359031) (lf 981901273039798312)) (node (node (lf 46731190509573) (lf 972878683709308936) (lf 46731190509573) (lf 46731190509573)) (lf 51132995625029) (lf 3449251) (lf 981884781036519478)) (node (node (lf 11476983971) (lf 7969885235038023893014) (lf 11476983971) (lf 11476983971)) (lf 7181475939) (lf 102263910219834) (lf 116556286296136)) (node (lf 3959873587) (lf 2007261) (lf 100061329932316) (lf 134699302109192))) (node (node (node (lf 106507) (lf 5460866824533992112136) (lf 106507) (lf 106507)) (lf 12101460469257547055112) (lf 3195211) (lf 819749695953223724)) (node (node (lf 12416376969) (lf 828743704692031500) (lf 12416376969) (lf 12416376969)) (lf 65426780905495) (lf 94567060045852) (lf 981886979388538938)) (node (node (lf 1368103) (lf 7305676353091263610912) (lf 1368103) (lf 1368103)) (lf 1630375) (lf 9329115208) (lf 981901273039814740)) (node (lf 828762948696850582) (lf 3260681) (lf 116553870278684) (lf 1103472078591655956)))) (node (node (node (node (lf 1597573) (lf 1103489671180615706) (lf 1597573) (lf 1597573)) (lf 12886425782) (lf 3277079) (lf 123152013983772)) (node (node (lf 647215) (lf 5682272789415183171592) (lf 647215) (lf 647215)) (lf 1695823) (lf 3539291) (lf 8265096202707324796972)) (node (node (lf 102264984453258) (lf 675621313334919188) (lf 102264984453258) (lf 102264984453258)) (lf 14698504347) (lf 123154362794024) (lf 954868679756546112)) (node (node (lf 1053936882281627786) (lf 101166478917674) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1007715) (lf 123154631426144) (lf 128649974808662))) (node (node (node (lf 2483134469) (lf 1103500666968145956) (lf 2483134469) (lf 2483134469)) (lf 14161584323) (lf 3162411) (lf 1008908577555300392)) (node (node (lf 1187977) (lf 720650712538939400) (lf 1187977) (lf 1187977)) (lf 1728595) (lf 3162479) (lf 1008906378532159542)) (node (node (lf 53328528793629) (lf 891794095449096212) (lf 53328528793629) (lf 53328528793629)) (lf 1843407) (lf 1008906381149601846) (lf 981890278594658368)) (node (lf 12684992653) (lf 7986667575) (lf 819749693805658140) (lf 1103464381204840456))) (node (node (node (lf 188423) (lf 134704671424600) (lf 188423) (lf 188423)) (lf 12027628456416746422278) (lf 3506491) (lf 119852807929896)) (node (node (lf 14295408773) (lf 7969876220142187741192) (lf 14295408773) (lf 14295408773)) (lf 12544182333624451366932) (lf 3187075) (lf 1053942375477182518)) (node (node (lf 1351717) (lf 7305631313796454940698) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 1053944576715079738) (lf 128649974693960)) (node (lf 12550824099) (lf 3162371) (lf 1053942375476805660) (lf 1103469879031496716))) (node (node (node (lf 1155211) (lf 6124949611188743929864) (lf 1155211) (lf 1155211)) (lf 14698537163) (lf 3211601) (lf 8633895976193365557292)) (node (node (lf 14563942549) (lf 828747003226963980) (lf 14563942549) (lf 14563942549)) (lf 53332287348821) (lf 102263641554972) (lf 102262635036730)) (node (node (lf 88858040197222780681601030) (lf 891800692518862880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 59930565173291) (lf 1008922874092453972) (lf 116556286312532)) (node (lf 1414197357163462682) (lf 3244301) (lf 6711476252) (lf 1103489670777962516)))) (node (node (node (node (lf 1204363) (lf 1103473178908606496) (lf 1204363) (lf 1204363)) (lf 21475368992) (lf 3195163) (lf 128650914381852)) (node (node (lf 1695889) (lf 7305586267904576503816) (lf 1695889) (lf 1695889)) (lf 7449731147) (lf 3440993) (lf 981879284820557868)) (node (node (lf 18143888236565) (lf 6051252713483388846100) (lf 18143888236565) (lf 18143888236565)) (lf 6241869909) (lf 837764098019508268) (lf 105559827742784)) (node (node (lf 24741897609229) (lf 108863999836230) (lf 24741897609229) (lf 24741897609229)) (lf 679987) (lf 128652189565034) (lf 1008926171352268890))) (node (node (node (lf 9463472261) (lf 1103489671985922086) (lf 9463472261) (lf 9463472261)) (lf 15235342531) (lf 3457325) (lf 105558888153128)) (node (node (lf 1812111379) (lf 7305658325498614562824) (lf 1812111379) (lf 1812111379)) (lf 5839151171) (lf 3342703) (lf 8265096208204882935862)) (node (node (lf 10625756950164884652048) (lf 81371243085844) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 53332555735073) (lf 1053942377691824182) (lf 1053947873035321408)) (node (lf 7449468967) (lf 25233924184) (lf 954857684640038940) (lf 1103473177297993736))) (node (node (node (lf 1237127) (lf 1103500669115629636) (lf 1237127) (lf 1237127)) (lf 40136939708425) (lf 3408193) (lf 123152013983784)) (node (node (lf 10256777044238822162438) (lf 7969885227341442498568) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 121510599237829) (lf 3416479) (lf 7822284280641524072506)) (node (node (lf 6778331173) (lf 101165405175834) (lf 6778331173) (lf 6778331173)) (lf 59930162520133) (lf 1008911878707740736) (lf 1053962166686400584)) (node (lf 20669825044) (lf 3318163) (lf 981886979388424220) (lf 1103489670241091596))) (node (node (node (lf 1155085) (lf 7305541231908302716936) (lf 1155085) (lf 1155085)) (lf 15772377291) (lf 3391829) (lf 864785691287486508)) (node (node (lf 14564139169) (lf 7231844329804901122060) (lf 14564139169) (lf 14564139169)) (lf 66526963769431) (lf 119856096296988) (lf 1008908577555529786)) (node (node (lf 12282290339) (lf 882795692287361060) (lf 12282290339) (lf 12282290339)) (lf 15772434634) (lf 123154362794070) (lf 1008922871475208276)) (node (lf 12685107355) (lf 3162383) (lf 1008922871206674460) (lf 134700107415572)))) (node (node (node (node (lf 1597587) (lf 1103490771094913056) (lf 1597587) (lf 1597587)) (lf 1581217) (lf 3211553) (lf 954857684640038952)) (node (node (lf 2214731789) (lf 828747002958528520) (lf 2214731789) (lf 2214731789)) (lf 1695943) (lf 3375461) (lf 1053936878858616876)) (node (node (lf 51129237069837) (lf 738671708118220820) (lf 51129237069837) (lf 51129237069837)) (lf 6241820701) (lf 1008900883859898412) (lf 8265096213702441074752)) (node (node (lf 1351139264859291684) (lf 891820483728162884) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 2007219) (lf 4832165916) (lf 123153356193888))) (node (node (node (lf 10000375941) (lf 134702523826218) (lf 10000375941) (lf 10000375941)) (lf 55530236715075) (lf 3424565) (lf 119852807815208)) (node (node (lf 10403111059) (lf 882806691161735176) (lf 10403111059) (lf 10403111059)) (lf 14295916691) (lf 3252619) (lf 1008906378532274230)) (node (node (lf 123158188531856) (lf 747680006884605974) (lf 123158188531856) (lf 123158188531856)) (lf 1585320401054597152) (lf 954865381221548039) (lf 981901273039798344)) (node (lf 12886311056) (lf 1007725) (lf 1053936877918584860) (lf 1103490769484300296))) (node (node (node (lf 9740061023700435124228) (lf 972886379418288198) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 48933703852101) (lf 3547567) (lf 128650914381864)) (node (node (lf 10134659209) (lf 972852292208951304) (lf 10134659209) (lf 10134659209)) (lf 9003002017000365523092) (lf 3383707) (lf 864793389747929146)) (node (node (lf 11544076450) (lf 972862187813601306) (lf 11544076450) (lf 11544076450)) (lf 1603340847750594596) (lf 9060515912) (lf 123153356161096)) (node (lf 11437512780695877238806) (lf 3383707) (lf 954868679756480540) (lf 134699570544652))) (node (node (node (lf 9887652997285959254020) (lf 5534689829625983565832) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 13624713357) (lf 3539285) (lf 954857684640268332)) (node (node (lf 972878684649324680) (lf 747674509326467084) (lf 972878684649324680) (lf 972878684649324680)) (lf 66526426865737) (lf 9328951324) (lf 8634058113476532584506)) (node (node (lf 58827831877675) (lf 972867685371740196) (lf 58827831877675) (lf 58827831877675)) (lf 7315742821) (lf 1053962168901124186) (lf 116556286427220)) (node (lf 12953559227) (lf 3293455) (lf 119852807929884) (lf 134702523662358))))))
set_option maxRecDepth 524288 in
private def p16243 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbbc1664a6b864a0b6a534c0bd021d299e15d82da94cb070422281d094c70c5419e4a6186420aec16e4a4b86fe292a52fc2bb05bd297617982cd08fa296e26583b4891711e42454a5989860ed252bc201079929564ff821494a70bcc5244a5183120de2527c3c5070e0ed2526c3bd0892070c4f981f2949701b40358374949327ec1da4a47938a122c26283b486eb0d1c1ba429780da0a5c1fb4a4580de02ac04d4a4386460c42520c27b045a26fa51fc04502c528f6016804f013e28e41fe8a3b88120faa51cc12100f128de1a6837688c300ac12b824f08c2018251ac011022128a603c8a29026d289e057803d1375018e1f0806293cb0d54513423782f6279211ac237046a0e9a519c327050928c6159830882df050450c842702dd28be11083cc8557099403083e908e60aaa21ac05701350fce21a83f3092128b60d783cc945702ec06e4a2987da107a117c22f0491289620383ee93ef27dc09b4a1187de01ea507c1c303d927d621e8457042526b619c813689bf27cc22444dd83b207a2201c0d50812100a26dc01302b9136619483cc89af0e6421d41358172049c1f783eb07e2103420a842301a6042409a81d903d6084410744d184ca0ce4156422b84560922267c3c5098f117410a4231864e04fa117c231045e0e9a25fc9c313d512ee14a82a68973019c51244ab825212aa25bc067141d0ff609483fc80cb016c032449180ce1242259c3bd13e9018e026806280bf013402f4061809a01821bac3b906e90dce1dc837286130eec184410980d204220b7c05102dd01f6033807c80ff019c03f418380d6060a085c0690215093e029824e80f3019c03c426d80da09b20b9c05102e505d6028817482e301440b840d5809e035206bc04f01ad036602780d881a7013c069426b80da09aa03dc06700f507b61de81ec86170eec18544af877626b20f9c3bd03e507c61de81f083df0ef40f744a3898e128a24dc4d709750f4e25f83d2880f12fc20343f7899e0fda1e7c4cf079d117e26784ae88bb117c22e445188be1142222c45f088910e622f8438883b117c20e449989361262242c49b090911f624d847c88cb126c23244a5897212921ccc4df0731114e22984b688e7114c23944238966108a1e8c4d107a10f1626e83c489ab136c1e244bb89aa0f121ecc4d907890e6625d8398800b0f6400243d387a600121e8c3d100090f3e1e780049417028c0268a1093cb01444f249eb8172013c4f540b7824e02da4e2c3bb141505e602c8178832701cc0c9418d80e606320c7c073031d26de03989b685bb0ea416e40dd80ae0372042c06f01090b861d482e085b70ea416d42df87520b7a088c0710221043e038810e822b01c408a423384662712508ca1100bd02de03480b7022e0422513c353004110de25c843688db11b4154446b88a611aa20ac4cf08290ff605a80d2854b0ce4152403b80aa00ec032409187fa0242512c9ef00f9118623083e0944701bc03a828893cb06cc4f2446789a2119a510c073013512d60dd809a87f702441fd80d484f701d413d4491804a01f21ffc09107fe124425a8384943f0f9421944018802024250ec3e508e10fde1fb8090897b135c25e839894370cd41554a19809a05ec014805e942f06540df4a15881a10624f3c0050122279c1e84435892210d24f7c9ef01210fe61fc8090942702b40df4a1193ee04d2507c04d013a01e40308a0d87ca0fba505c315056a0c2a0c0c06b0301282606182ed01f9113626b844c940f11cc22983f4940b10d424883f2940702b40d681be808301bc05681ad0081280609e834293ff131422c49fd876627ee1e284c309ae135224bc4970679122626b8488898b131c262447789ae11da225c1c303a50f7e10983df089527e60e181d093eb070c4fa442f899e10ba215c4bf085527de21083e5897e0f924fac1d113ba07ba4f9c4df089527c622a83b287db13441f649b987320f144dc84ba80830104042443189a210c24f6c05113d927be1fb84cf07d527b60a2817089a70fec04843d587aa0242206c4bf08190fee20684bf07f50f561ea83fc8813133c20444ab809e00a4051805f0122134c1f0440f82ae1e221eac3d5081e034a213c4ab084d27ae09580d293d3133c213441789a2105a230c4cf08c1279e26883f8822701c408949c3881212ae26783e0880b1344202419180e60642216c07513850f5e1eb842c82cb135c255415f82be00340b249e5828a05ba269c4cf07ed112626983c487bb0f7422449dd93ba112a4f1c3a907991156261843d89ae10f21edc4c507b6116410943df87be115223cc4790599111e26f844693c311dc26b849493bf04cc10a443f887e08541ed845893bb137c21d49db83a6271e1e289c7087d123619183cc88f3131c23c444f891a126c227448789be121a240c4df0901106e20d89d9898e10fa4ebc1bd0135275619d8497898a131c24b49d385e20ac416549d1840207f24e7c0970665273610183cc84a3016c12849cb8966103a4e4c3c50946271e26384d8938b016c14d825093870a7413d49c1864e0a224dfc327051926f604a813e9377015403249b989be134a4dbc147031926d61d9835f1367130c250c4d7094126c61ce89af864e0f324d6c315061526ae1d683b493530af415f8020934f0eec15a83088e4f1c9c17b82f90e291c9e38883010e4d) (q (ReplayFast.packedGroup 6 0x24740d681608a47019c012807b07de0fac1f2840d07ee017c0b580d28a2b0ea402d851511d2046448a830f0511145604a8011000e021413f8a4314ae043a280c1210a9113f62008155066e120c18283a901ee0984132809906660c841e682bb06420b7c04a800709fa09fc04282010a2913f602d8289061e09dc27e84ff89fe253c08d88f889ff048408b88f289fb140c27e8501076e0d1c1bf84fe89070984132809900b6005400389a106662984124433781da100413281550546016c07a8971066e148c24182190aaa04cc27a45238132100413280f50666055402d832310ba0f32241c05b00b203d44c4885f00ae251c061854d0906130c1db856f03a611141e285030b2604cc1c1855d0406148a2b7c397071a0ba22a6c129018610f40eb81d3143207040e289c28a8306bc0df44018802114e18082f50af510060aa805500b6150402b889705420a8c02588d701ee22b4094854d0802114c1c288d88a9b016402d8055116e06dc46c454180aa016c036806911a622841878a348a770aec199415584a6096c12c809900aa055446788bf0a760ccc15d832101ea0b7a29dc05504a6096c12c8305119d145600884ef821e290a0aac015000e092412d825905420a8c04c805700aa0ea40aa889b118e0ccc5308321079a13bc1068a69114e01a4095805900aa22ec02588e3036e0ffa277c21903d105562a0825304b60552273c43d03a1055617682d905ae15341d483cd0a2a140c1db84c309fa128421e84e502aa139c10084ef0a33055c4fc4515812a04fc16c82ed00aa004428a8201021e14640d785528a33015444181330aba14ec55183b68a2b0254003808500aa081428a81f70aa5145618e805511061eb443381330aba146428a83b68a9b0ea41e6809500aa004400384fb0446080c042810f0a9a154c4418867023222022a9c55310da046c44e45538242045c435454d8a06139c1db84c309fa12842a3c15907060d922a0c25304b60ea415082a3012a016402b80550096004400388b3112622fc16c82d7110a151c2a6854109f60f341018085021e21cc44f802d023601ec09589ee8a9b015402b89bd01f5152603d8a250195151e02a806700da21cc13f88c28a8306dc46441558706055229cc05b0a72096c13089288a73016c02a888904a6221a298c25b04c2264a230c22708c114b602d805900aa096413288b689af135c0e8452b953e0742294c47f0895149e003801302c505361d083a5029914960a081b702e11486058821f0a3f04fc1a080fe8a3b02ac042451b836605d2089c30703d6041c08988a4815302a44dd451794aa0eda282ca41138113fe26184a106b913ee0ff83cc89ef090c279c34706b913b61c5838d152513a61818a6089bf2a3c0cc419d87b227640e841998332154c29385170a9a0dbc2a58547033a130c24d83b91512153a0cec31b062a1504548854883370c0418e8a4883330dbc0cc807500de0ca41444199833215c42c7831b0a4a066c03a806f05120c8c2c18505020e0674544859682ab05541b2445194ea0cf20cdc539033306640cd853106df0c9c511419b843a0dbc0cc84df152213a40cd8a9b0af9066e037807300e20c6408381c7077a2544477819b078a11440f744e9953613ea26fca2306de06641938313038e0eb41de807500e613ec2b783230afa0acc083819d0b160df42c38345070626e20cec1c70702137a0ccc36f09d2066454883bd09ee0c540ce83c5088a13fc0ac89f8833b0e0c27f4199843a13b41d683bd00de01cc279831b05fa0ed4261843d093627e40ce8199120113a61b783bd063a13a428d8a870a52112454884870a5a041c4e2852a8a3713a418e836f077a146c1c1849b098614744d582f70ad514761b7831d077a146c1c1849b09860f1422881c7152207bc08389ab05ee15d228dc3ad063a0ef428d849b09860ed417b85788a370e0428d44e986de0874274451b95121642274c31d05fa13a423e82c5077a01bc00b800901920344166838b076a239c28aca7f098513a61de84cb09aa26ac543436f843a14544aa851b09d20c7c0e383ad077a01bc00b800900e20dbc28f80d1019204f448c89130232239a1b7c07500e60bf41da84c30936147425e834506fa14841b6836f1319147603a8071055e0acc521851c92ab0874548851d09d201d40398071020e25444aa895906e20dec2904aa3898610f42254aa183a6111426683b4953f12942204a9d8382074a2a3c9ab05ee151a2a6c3830a992a6e1928a2291cb245c08c88e4938f271c4fc4a99898610f44fc44df82fe137a54bc34706bd2a5615982cc952301d4038832115212a4e16681d308ff111423f4a9185760c4226fc3bd09be07ca547c203003301bc00480730032058c0d84a8d8362002400c816295170ef424d4a8980ea01cc1bd43dd876a0f742664a87870614ca542c02500c22834248447988f20f62541c4a109360e3c1af49c39386034a540c38907260ba253fc43d093606740eb41498292052c1d343cf80a205041e74a7d816208940df4a7b83f6043a53cc0b1013526ce4d983b294ef27ec4d54a05828a01e45028180821304ac05c8108943b28741534a7589321352539c3d107c50fee02783fa942b02d408d812b0212285406a4a1f943e0602538c34f074d134e09484d301b129be0fd820e88b3276422c4a6d8562) (ReplayFast.packedGroup 6 0x21dc02a805b012a001c042819507f60f4445e43fb814e015402d8057112e04a405a80d5081a1084205843100b222dc008806b036605141fd8181054207ac09b810f022e22821e8c095000e069c0424219824208620d4c095000e06a4042423d80d605141e84223805a086604f807a80ff016c02a807f01ee235a03fc21905f60bfc111807f064e1632111c05500ae282203fc05500b61efc1e6805500b6088c11e807f03ee228203fc05500b6015c44b80b501aa102c1f68007012a01fc43b8267835e021203fc02d142a046c03f81eb032a081210cc05500b6030c008810904320444450421980aa016c0618109043221dc3df8095000e021427a82670ae6041c52b854484cf016c02a828311aa097c465421980aa016c02b8897016a28d4450812b0806105a084c2ed14c215a2045c00300aa016c133808b11ae0be417881090431105e016811b0195042602a805b03ee2284084832d0b02140c08385508213015402d8057112e02d404a800703d608040428877005a046c08480cb080e10620fbc01103ed08f602a805b00ae225c008812b114207de0fb810e8433015402d87bf135d022e001805500b62304133830301ee022a05bc05500b6015c44b8129009608f409b8421083e103420b83fd03b2086410781eb03ee02dc450423d80b6015411e408b80aa016c04588ac847b048411e88768117015402d87bf064e0f3402b88970252235419a80b500b222dc025810b11960a3411e808b0282149c458423d812a016c02a8011000e045c2418084811700cc053813708421094203847301960aa411e808b07a50cee04f850084cf015402d88d500b601542a688d70006030c04c800106660c142c682bb06420eac16f823b07620cec133454d85ea0be42c6454980b6015445588af04a622b229dc253117114e643c825310e914c602b8055112a094c44c44c989920eda296c095145e28b40df451588e60aa2289c3ab0769143e1d9845588aa074a27ec7c507990a8e02d84fd0546097412d899c8547266413289968173216c1308852800702e419385150a26097412d82a30172000c287899c8a47114c42b4513854602e4001851500b6148c1328513132d148e02d8513133114860d989ec82df05ec0b74515800602e415184fd0a270c9c287c0ed068513f602d80551182231c12c88c489072284236c201021d11964f88a9c88a7005400383a904910cde094829300960b9e1fb846c85cb0c5c54a400381720a8c1818002859f028c02c8057128626144bb812904d727dc50c40b984d60a8c05c82a308a609ac167805505ca22fc12988c485cb09ac07a82a2859f005400382cf05b30b6412442cf84b6016c07a816084d7114c13582a3059e096c12e8482859f0b3c229826b0b1a015c02a846511360cdc2bb829785ce0ec402d8059052d0b3e229826b0b1a01542b682ff09fa0b3c467825311bd0b3e135858d0ada0bfc02a84fd00ae226c229823b076e130c23b82cf05ca15da27ec26b0b1a15b417f84530216095c255c25b1345114e135858d00b6015422984ab0ada0bfc18284e191ae268413089a48957138415184ab08a6016c07a853102c1138615184ab00b6015407a88c08957114c19bc09906520cda229c26b0546016c02a801302160b6420a846508a5120e02c8013147e0f94287446b871a074a232c26b08ca1632234c4c3087a2a72232c2f90aed114e46b8a3f08ca0ae220ac05b00b226242968986857325ec1328978854709ac151805b00aa22244978265082a16342718261014a0164490804b0aee0ae42c244158546016c02a8889125e0994498853908030054003841485730eac1d884c3098212842408a8105d20d8415b82b9005205045398a1885471004135845304b60a8c02c892308cb05ec28744538802095c12e825b002a001c4958935082b0c0c124440180aa2214200888301ee223412c888a8803015402b8015000e04b407e84010606222c124853888030bb402b805510fe0164135809900b615dc199858d060a0b9c15d832105be0fd61d88297898612841b4823b068a0d342c2858906fe0d72135c055066a0004135888b066a0a5a19fc34706fe0d7a14bc26b052d0cee23284ca866f14ec16d42978002015414b845311bd0a5e02a800101ea2312135c297066e03d4135433780020cdc12e83f5076e130c26584cd087a126422e833f06760c74200814f03ad100602c83e500ae25244bf81290052084c50543f5866e097414b800100b2004c51f851307cb25fc0bd898a866f114c000805b13490b5621e81d6852f000402d892f0002097414b82a38a4e247a14bc0591246015c487817b09c2144c1db84cb126e126414c81b709560cfa135c001124e09ac077800108a62672135c05700aa040418282d900b600040b0c99704ae2652085c015000e0922001c011000e0342000c05b00aa055400088c104ca14c44cc8003124a02e616c83048007000402a80570186148407d400182aa016c02b8337000213f4486400185460554200833709060c1407b82a10132016c27e853912360b5416b8333060e14540858003000202e448a830f125a09ac234846b07ca0fd40b0807b11d1042e02d891b02520164490804b0a4623a40b083070252016402d892100960f8420a810b122a0c3c499892d036e0a5a0b0c05900b6248400380131432))) (q (ReplayFast.packedGroup 6 0x16402a802d00fe0cec454407f80aa012c457802d00ce02d4094809f00fe0862047c0990066114c084807b01ee000c05a804100b20154025827d04fe05740b08095117222bc0948121013e088c03fc3ef07da103408980d5011e092c03f4095800600cc2298109013201ec07b80a1005a28bc04a805500220f340df8195040201f40f4810f07de07642068a3d02a90586084809900f603dc020805900aa012c43c886d10de0a4c053807902520b9c0db887c82bb28bc04a805500d6019c43883cd034a06fa0aac9eb1139044e20583f9049a0352019c109013201ec07b804100061524019805507920f2c11083fb0116057429c403380820154084807b0132055414c811301ee15240948033119a1ef40538079079a058419384e282c306dc02583fe8067010402a810900f602640aa811301ee152412987c3079a0584019851104860ca4284416180aa019c03688790502236a019c0030082012c019415591c2094c4684033836e0a64113803302d212c41c2411380b2015429d88b48213010412d82570006026403d80f70212044c0aa852d0a4e0584051825b00b223fc47e817b14320f844f485251215058612b825b02120f34110808b02bb065420b415584ae096c0848027016a016402589650a5a23ec033809d0a4e25840a081551432092c5394155828205ec04e8a1907c210244f480d5011a05c2089c003008201ec04c811301320ca41824113864e0c0c19a825704b6042407b8113021625b41e683fb0a4e241409082ce822728bc084c45310a902de28480c909c90266001807b0082030c02b8055016e097412b825b0a46026419380fd00b2004429683cd14fa242410081ab021e0f944af811b09c9026602080b704b6097412b89a30006030c04c833314c2042a05bc041016e0b8c0848577060215ea084c041016e0b8c2bd8041016e0964193800305c6030c17f81090186025402a8011000e15a42b982dd09ea044408988a50a8a285443c8085040226c205bc0030186015c02a80b701f9032e1938342816f01ec020800300aa237c1298293119e032c0aa832702ba058405b80b500aa012c1ea806700da21ec13f88dc82c301543e280a10a5a21ea05bc05502aa0c9c09588a703ee02da0aec07b044a07641078155064e01ec1128095037e080405b415580f608944de40cb80b2015445d81b711c502de02a84fc80f711b403d80550082231412988bf05460bb402c805b00ae0d040aa80b70a5e079c1d18368816f163402a805711260164459805b03b60fd203fc02d00ce02d40948219013e0fbc1f5840d07a60fdc0b680d280f701ec04e804104b6025402d800702c22134481828304ce0f3203dc04104b6016403d89831432149c4ba407b87c602dc23682a301960d04001804104b6114c1f68027002209f413f890300f6046c4de807f12ad032e001804104b6015c4a080b500b2260c15183e307c2009c025899b00da08a41e7823d12ea263c08582d703520a2205bc04104ae096c4ca407f89f6043a020c041016e0d0403f805b008202dc4cb82ed00021634096821f0a2e155a05bc00300ae01fc02a80c301fd01fe020807f0006016c05b80cb044a016c0618099012a00540ae83cd14fa0a240d281ab027e03dc20a82b902f61394064850909d20b7413d83a106f1032e11280cb02bb025411840cb80b614b405bc4530171010603f800300b601044b480b700b6207c296828302b902de02d802711f2027405b8a11016e016c02b8939016a009c20380cb058a042c0aec96b04c225ba05bc05b11f213fc008810f03d6025402d821d14f6259c50b805900b6258c0a281b3013a0fcc0c04079866a0002020c04100fe000c061805b00ae015407d80fd02ba0ba44ae821d00ae016c4a28027016e015c02d894500b2261c0518095143225e40df81ad032a241c09a807882bb01fc001815d05d30ba426e415d8022043c0f5805b00b2261c0ae81b314f626420aec05700b6251402c89870146009c0038013016e28644bc815d032a06b40d18907140a264205bc129016a028c01383e307ce101421180cb026e0b1419a8304808301fc00180a3012a016c02c8011000e048408b80b7130e241c4ae8085021e06540f58041034e25e44c88a19028206cc50f448385060f3205bc003002201fc13084830222048405b805b090a1f6424644db86460a22242c0b700fe121400881110646016c13f80b907991216008811106460a1422983cc8907045c02d881109fe254c4ad8403850614b205bc00300b60f241e580b70906045c20184ff0a5a254a241c0b707960ba41a14403946a107c18789c085d30bb418184f109ea140c15883ab05d2121452d40b780fe000c236840309b6048427c8001090606ac05b44db88da100c001805b09b613fc48384dd800213e226dc3cb079228bc1fd448380b601644c3895d12f2045c0bd84e488db000c061805700aa03ea201c011021e080420144198002106220fc0950022001c23680848833048427c4169881a02d41fe816907a5105e26e8a3c88070f2c1e4808a87f702542a043d180b6001c0098163105102de00384da8117025451781be80ff016c02a80031182022c03f88ad07a2235419a805500b61efc05380b7135d0f4602a805b00ae225c00188c1011601fc4568129016a0354206842111aa029c00081370242) (q (ReplayFast.packedGroup 6 0xc2a219c5350d8614dc1938343065a0c0c36486bb0da60ad41d5843314b114de29a82ed06860c942a986d2886711dc2448327065a1b2418b800508660c2220dc41b089514d619785370a6a29e22abc30300d91556099831d0679154e35d82f30d850936126874506021de22a8c379136e0da22a6c06f00ea0a2a2a4c17f141d15160bf8a4c8a6314c417982ff0e2101c6038807303f914ee03a853a83db05fc0f64541812e06fa0f8c17f03e114ee1168020887f10fc0e84539874e07360e581cc81fb07a406d80fc839b073401045238a462702133c2670e8a0be43b645318e1e0be438e452f85660c5c293452d92e625f41b8898086e70d1c1b9452b868e0ee4201452787a61122291c29d148112c60e08a7705da12c416e4091852a06d404844b18186276a1a7c4b106bd01061a780408a37091416f451587061452264c4c906bd14560ac83d909fb128c4ec81d703a2030c1ca84fd05bd139617b84e48a2309a4184450987060dfc34f450385fa0c6c08944c9894a1322201c3ad080514061c1837f0d2513fe1e9843a89af070426b44fd84760d8a27cc15709f110561dc841489f30fdc54f8a9689ef05642958a9689e30eec1dc879889db0a74199419d82b20672272c3ab148d10ce134823b05090f4e243830a8303050c1e98433030112be1d58a5287fb27541da42f1856612ba118c1c1075a07720a2c2f1028a08c427242f189da0ff417844ed8ed21dec17c874085e31d7c178878c89cb1dbc17a874689c70eec1dc879c89bb133452744d387560eb435f4299855e0e5c14c44cf87560be452444b982a6074214cc29905bd085e22b821682db05b41c38391154112de4da84c3072a139a258c38d0a55089611283f6894f0bdc180874e87e70e0c1f944938c260e0c2df449182b2055c31043f382b20fca1a8c351074d12160ac81570c45120e241879706321842241c315063a1832236c3a9065213ea235c3010e9905b652483d9071a05b2234c2f90f1111560a9865688a70dfc1c085bc884b109418a83190bed10963b8831d0be910861ed83b2883f0dfc4d984f288330e0c24d441782b2055c30d4407863e101a20ac9c909e5102e0bc8368880f0c5c18d8608880b0c9c52b4403838212f452c44018636172a14bc2970eed0ffe54f81d687fb0bcc17f874a87f70bcc36043f982b20fde0e081d087eb0bcc17e878887e729941e243eb85fa0f96064813887c704cc2674375894e12a4222847d06ea07521efc2fd027313b409c4375872e0b4209bc13705a10cee0648478866f0ac423c427d84fa1e7a17dc1c914e10ba61bf849a85af0ee41a3837f13920d7a169c0f703cd0b3e18082f90f150b1619483a914ad0ae600085648547091c146410b8756042a14cc0c303a50a5e17b876a85030dfc1ba427d85de1e42133c2f305fe1d3a126c2fd05e61e2a09cc3b5098610f423b81388497126c1ec84c313b208f623583b284630bdc180873c844b055c32f4223842e27fc1d941f7856207da110c37f0e65087e243849283d70ac40f5407b80f604020f8c1f113ba27e210ec3df141d086612189d283ef03240f5c3ab14b9076e22281d283570bcc0c941a988d226aa0c9c1c1019211544d5417194aa26aa0b6c9d903a505a602784d282c30bec17e876482bb0324169847f03ad05560a38192828b0bec17e82ef0ea104e61668137872e074a089c9fb076d043e0f4884e82170bdc5244109813e28a202ac0a500a90216058808482070dfc27b40d5805a28e2012c025096d031e016821881530c6c5364099809e0ff2032c0af00c9025604e8490811f00dc054408b82b20682044c01d0016058a042c225027d01ee515810280f3051428d4045808a0342036c32505b9015e3a180c90bdd015613282a48097028414a84b880830d44010403386a609d41bb4015802a054c0ab85bc802b16640ac85a88007010c042400180ae01040008003002a097412d8948802b015c02a889b04b22262001c05700aa000403d80410006005407b8890802b096c02b80f71275000e03680010082000c12b804b079a0ca408580148007000c000805700aa01e443481210066137444c407980aa000402b87af00da0104241801480db01ec01980f700ae01540008041000601b4448889900aa000402b800300f20224434841f111e045c27c40898832000a036c0f707960f2402b8059004e096c49f8527127a24ec0518a1907c60fb4296808b11d6065451c404b80ae114c400403380820004200801580ae14c412b825b1285001e19482de800b0c5c15982ca80030264001807b0082015407b81090066001c0008077000a0c9c1918a350aa61372002c08f000201dc144400180f60424019845300b20154000840310dd000603d8099021200cc07b8015006602640008003008201ec084808f000e0c9c144833508a60154002804b00da01a4451841f0799012e0538336800b010400180b501320bb403d81090066001c0008303012a092c0538129066a012c04480d5082610941fe813702d605b400280c70a11035602080a7066a0a4c28a4095814e04a419a857b01aa1034210813900ff0f6c1db401588a60154201886c80030104001807b01320424019800700020264019804105da15dc14b858c800f114c07b8055002a001c12482d700fe14b443c407f800e005412482c5016a) (ReplayFast.packedGroup 6 0x6540228a850f92009c03083e908e60a9c147801681130ea440a88270fa2009409087e7008e0342043c02b035a209c13f802b035a209c0218011075220ac0438061004e03443f3408785222872015c02b010e06b4416826100c20fa40d6882d08e60a9c14a8830810f08ec30340638fc203543e54017879206ec25a8a2100de2a32008c1b9011204ac03180bb017a00440f480ed01ea076400b882f0ff6202c40a89eb082611cc41680a309a1005e1d4801700ab002c00f8248802f04ac0dc801103d2076403180ed017a02ec043801700aa203c40089eb13960f9c35f8588810f0294051882080ab06e400881e903b2018c07a80ed017604ac05983c7002e098c2c483e107d21024239834302ea035c3fc880510120a5402a4017837200440f481d900c603d405e80bb0256204c07e8807097e1622008c12b00220294426401180c602ec09581b90376022441280290022005c25a80bf051e017400f800b075204044268249108e021c13080d2817f0a3c077813f109e023619a80691099021e29b884c80c7021c031812b011200741d4808d01b6039407580bf02f2206c40688250f4a1fb441a8117024e05ec2d485a10b4609ac2d6859b05620ebc18d8a4906b2100a046c0890256021c0088017096a03fc00f800b011a20b414783a90492209c13080d30a6d02361cf839d018206e4059812b010e004400b84b501fe007c005801d0752093c124808c81a70fa42398a1b0609023614782ab011a0f842c48a190a6e096c41b836710a5023614783c70812117c0b982ad011a0a6c142408d8736102c0ec80d3011a0e12156c859107a11841b3886082e727a40bd81730a4a14840ec8a6f10890aae404880109ce14dc1b383e10ffa27a40bd8524849f04ac0438011002e12d407f801f00160a3c1d4824910aa118414f885a81ff0294051882101ee2132043c0630256017404480b3037220bc014810f03b2036c07f8807010e034c4e583e701fa0184052886281fb04ac00f800b0752092442b826110c5021e0ec808d010e05bc0f0883a80c704ac0dd81b905da02240088017078e03f419a834314f20a7c14e828f00c6038c12787e70fe600a4034424f804e13d4034885b05c62012034c0a50555018e176805d011202cc00e80ff01b602fc0bc880d109a2094424884b106a01a405282650452018a07ec05d027e03f2113c8250fda05060ba84f481fb0bb4044814102ea03f4412412b801606ec4dd812a82eb05d438882f30f3e055c32d417587520bbc17b856a828313d43f387f30fca0ce4207412b8f86002c00f83a90492050409581b903761ef43e382950f82036c3d781d9016605d43df8227049e118c4e580d705c604fc1a087c482eb004400b829f14f1050609581b900161f0406d801f073e0ea412487bd04a6097c3df87c506ce0b4a095c1b900161f0406d87af03b202243da80b3003e0ea43d9812b049204a406987bd0f8e104412983d70f7e0d9c3db81b7028205d2095c7b303721f040ec80b3086202ec05e87af0f6204ac069841308e60ab23e0c1e90f750ab605382ad06721f1407a87ba88631ecc05380890f6a06ec3e38295086211bc15344318f8e1eac0088017032a10c41f680d50f52069c3dc81b50286060c1b887c1053a026a04ac3ed0129195e021865690df0f1c1d48049051208b4124448b8566122c184486d86360c742d0486b882e18ea434c34709af0eb426b423d819208f2166c2b105e60b32186c0c90619219e18e83e290bf2394488481191ea252c08d89168f5b0274542420f8332083a039c07500e60df20d2c1a506f113e61bf84f883b713cc20f84a9071a076a160c01f058213ba2efc71f063a177a3ccc5fd063618423c5c3c30c351dbe18e831b0bf11dae0e280c503a51a6650680948c9b096c41444e7900a200c40080a508c10e5625084e7072a0d82303c3c7051905ce0a0817b02e513d61d484f5028915ae3bf81570c9913d630384f505fe03242f444f58ede181c27a813b07360ea43b5856b0f160d3c1bf876d01360dde14e837689230eb44f883f688ab124422a8698881f103c328478d872a07423c5c3a90c8a055c3b5476f8ede1dc61d481448edf0bb438ec3c706851c461d4877702ae1922364c3830c411afe131826510a91aee3a380c90be510561bf84148c0f0ea43b780c90c0d195e1d4822a8ad304ec1a144f5875215a406484f483e7070c0bf81f2861b0c7c4ed423984720c3413d462394d2290a310c159069d186e0ab834e8beb0a7451b45bd87520c841e64593869a0de22c8c32905c1163e18f849a8b1b163408d811711ed163647881211299162e0ab81530cd916260148060831b05240c6458784360f322c2c3ad07561aaa2c0c3250af515f60e381ee8af70c0c1a14579814e26b206ec08901b915de0a38178854b096415241df809e01440ef453584ee290a25bc3190a690d3e25b8389069d12de25b83b28aeb032418f81388ae70c74228444f889e0c2a0a5c191031a052c1bb40c7818e28ec04c406382f6018a2b8c34d14a10f7e18d83de8adf041c4e2456d81922a722b2c1c303dd15761de842583860e621e7c43d077a070c1cc849b06260a62031c029079e018a1b9c37f06e5101e203842489e70dfc27940d5813e03522a9c32114cd0f5602783d484d7028c135453784c200ac0304535820e)))) (q (q (ReplayFast.packedGroup 6 0xd7202fc2030b79017619e821f061101260ab804903ad014613b837a80970bf45244007848e001a01fc3ab0f06008e1d5878500960c941d483ab075a1af41058725007e0e34011861b0d2a0dfc1e68787009b0d340d2404b87561d9c1d5804b019217fa025c3ab075a1af41058725071a27d40e94049953e0d82022c28d051208b413d403f8756193a01ec31f0bd500ee1978569013500e60e1837f02b207cc0bf808b02360752017c02106aa062c13b837c805b1e6418f831d0ef500ae1dd852e804f02f40884025853a08e2011c21308b212e200bc0170956233a00bc25304ae237a009c3b907760ef437f40118026004401d87b3004603b407b80e30f561f143d784f505c61efc02d80168047004c01d87ba802f0a7c00b4011802600441d481b9004607643e080390372008c0ec81e90fda065401287d500261f0409683c7109a009c3ff80e9021e0d0c06e8226804f03541f88423024200b41d48129021215e419a8305021d00960dc802303b2004c0134023825a004c0dc8023004a00ec3e0802b03c203ea015c1b9002600ec3e08023002200ac0bb8a3f0046004c01d83c90f521f0c05380250f5e01640ca87b5036200bc00b85f502aa07ec03e87b1023204d2015c3a9005500ee1e381bb006f26ec01b803d05190096012801301d200fa012c12d078e0d0c0128771109d00960dc802303c207a2011c013032a008c3db883501e2039c3f487fd147a023c3e940238026008c012803b007f03ac3dd403b802604b41d487c50e3a0512012c02301be039c3f6812d004606e4074871d01ce213c0ca8141104a280c0d187d5107e03541f7842b00f1008e0ca8025007e008c01d80f90ffe28f407980f90fd900ee07c87d4804700fc0118025002206e40ca80490096011401d87d9100628f43f8403b814e00ec238846f081a0fb4031812905c60362025c3a9007300e40684049873e043c02480f103cd00fe011802500260e7c0dc81950f821ebc3df87a903ce04a404f8a3d0f5603d43e282e301b2104c23987c300770a4c1524023804a01440098195007e008c3d787a90252019c04f8a3d0f5603d43e287c306721f1c0db829505cd008e012803f01e203e40ca8049025a0f1c1d48343008a0ce401187cb0fc2048427a85f705e61842011c12d078e0d0c0288195025200ec3e480650fee008c0db804a807706ec0ca8141147a00ec3e840498fba201c51e87f4808b1f6c3f98a3d100900fe009839f037606e40ca81e70f821f543ff8a3d0fda00e44dd4025835a004c0228025007e1ed2022c013073e06e40f38027811e1f02012c025034e01340098027007f012401f4027825a0f1c3d787b90f86009c03580a7052a03d40b480450f89012601b8064807f0e6c1b440278f5e1ee43e187ab025201ac0538295016a0f52012c013011e1f1a009c0110372004c01281a7004e07a40ec81e103c600fc051804902de01360d981b710890126051804d10661ff40248839107a01ac09489cb012101261d487fd013200ac3f4403f804e06e40f481e1007e076401281a70026206440b81b302de02944104045868605d201fc1b9004e07a401281a700de004c00880ed01ee038c01f8045066a0ea40f08049016e0cbc53c4049805205ec41d8839107a0a5403440458fea1fac3f080450fc6044419581e114f21fa402d817b0fe20b8c285404583b227ac20883d703c208dc3f4403f810a009e013802500de004c01481bb037200fc0728435109e0a3c046813e807f0ea40088025004e00ac0dd81b900ba147a013c81b0146004c01281a7107e050c013817b106a01644268851008a0f842c4853704b600fc4234045836a0654217818306e2005c14e884a804f206c0518013004a00a402f83e908e6009c423827f1096213414882a704b600fe32b8848804f21344288261097500960098029029e00441e481b90362009c01f80a500c20f8420480250faa07a402281d90f92012407b80eb0f9e02643e54049808a1f241e387dd09ea05d41a181e903b2038c53d87cb13d61f32022c1e903b20f1c07a80e101da1f743e58343008a1f3a012c03f014a009c012404582ea04a406c403f807e009e1e48013029e06c400883c7032a009c3ed8865008a20e402c8367028e15dc42d81d904ae097442a8863051214ec02387f3109a079407b8805018e2082022c17b0a4a025421440278792004c0a781b103720654052826504b6009c0228a1900920d9c2bb885d109207640f280f501ee200c3f880c7103d012641a883b03d203d407580f703b21fa43fe8a3d102d01160ca8698804f1f7c3ec83670fa605ec50c84270a4900960ca8a848027009c0098024807f1f6c0ca87ac804f004c0ca87d1013a2a1400983c903620f1c0dd882d04b620a41e8828905362882009c083004e016c00983c7075208ac142829b148900ae01f80d0804f00ac0d6882904b60a4c01381a7104620c4024827f10560dc41148045054d01260d6802b10520a4c0138461104d0116237846704d900ae0d6882c804f06b4052882c802706e400980a3013a205450187ce802700ac0098027035a209c41686570c99009e1e38025105a096c1448233105100961e3886f0519004e0dc8195002620b45018a850fb5004e0158011075206540438089002620743eb8025024201143f740138092058c00983a90022) (q (ReplayFast.packedGroup 6 0x36c34580c704760b4423d84a50a8d031e193831f146626fc13480770612031c24782ed083a0d0c0968124807b042c196803c8217015c08581290706049c09fc1f70d0104a6017849b07b2130c4ec823c82170cbc01780db0bd216d41c184ae80af17bc18f805681bb055c16b400f801e03743a185e7011a1d141bf832d0e820c7408540dd801e0234196812901ba00bc0a28183027e1d443b282b106fe1aec23c413f825200bc0ba834706fe04fc224817302e302d42f4408d80022a2404684b502e1060e007832d0252015a0b9c02f05620eac212417184ee052c028410b8e821d1c017810b0e79025e1198368811b000404b808c80af1d8c3a6805703d505be085874c827f04a4017874b0bda032419b4129863e0c6c2f6411b8f161902088c61b0c81037600786ef0dc60cb409f40db80020dbc25a400f8222003c39f86e30e8619fc2f38089820e00ae0ac84b2801f003c015814505da0c9c500402b8222003c017802b080e02243aa87590d060e0c1ec84c5041626ac35640898222046c015840702e2037401781730b6900ae088811b00561d543ac86830bd6056418f80c90112110c23e82cd0e9100ae088811b00561d8c34586bb02b205ba015c2b3001e044408d802f02e2082c0948403068a036c064802b00660cbc1288550825300bc33181290b8505c602b80da82371bac377811b0ce104a61c1831705660cea08dc38300d104460dc800e81d300bc04e402b8be214ac2e1400f801e1d0c3a3802b017b1b2433f40a3863211244f981070146046a015c00f0e1e1b8c2f3802b024e0512015c73f020e1d1c015874109ca1cf2015c73f06321d1c3a1802f009a1d141bf8110801f04a40078171028a101c017802b0eaa1c4c34187530bd60e0c0998450805700bc1598183005619dc2ee8383013900ae01583830b6a03a4342402b817a00ac2f940bd856602f4017809d0bd9060e38b875b0bde03a608380e882e70e0c07c4171801e04a40b981710eb21d4c05a85ea82e3051418b817106fe060c0ba4171862e00bc0e1830d02e1060e00081bb146e164c14e8a2082e71d8c3ad80b50bdd003e094812702f2060c193817305da003a0c1c02f0eaa1d8c3438761062e0e04257874c81570c9c007c3430a4602ac28e80f5001e10b20bdc38306fe1a220bcc033065e09440bbc34d0aa105ce0b9803d862e00f20b9c02f02ea0dfc0b98759004629220bac5f107ca1d92026c011009a26ba093c00106de049a0b9c2b302e2041c06482e507a611d20b8c02f022617ca094c6ef0dce0c5c2e980c9025105be076808882bb08cc2a841558d921a0a042c08506ae00120a3c3ab0e99049e19784b4821b0bf4089402f805e0ee4086876504ce0ee4086802f0e8a057406485f0821b04340178145021a00bc1828126828707d42c94127824e1e9c0aa8146821b0cb40a340ff82b217ba017c14705762a44093814302de03fc0008535021a00ba07fc14705760c8407f851a82df051c07f82bb0642091c16f416982c60e9a0a1c0ff028e0aec2ab8a6105da050c1dc87190eca1d3c3ae8067099612642aa85f082c700044f2415d87820ee41df816d0ec903fe0a3832d02d200040a38a910186057407f83210576049c0b1831103f20df20b1c001024e051c54880c302ba03fc0b141698b7a051a0b1c27901a2062c1bc415d87820ee41df87650eba1d3c17b816c82ab0c8c13b837b03ea0f320a3c3bb0eb20eec0a18713070e10820a1c209024d05060008140824f00041de81270daa0eec373853d02830cc44eb4135892a1552093c3bd0dde049c1de8135027f1ba405a85d2826b0ef41dd812b865a1b9a094c1eb0dc9049e1dd83bd0dce0f041df812702da1b9417b832d0dd1049e1dd83bd0dce1b8c1e083bf0186298417684dd08ba084a08dc3190a4d022e0f0857680b7091404540598642297a000c0010a0e01640ab855e80b30ae4000850700b601642af878b05ae046c2b141238266027a090c3ad08c9046e1a683688073127c25489f30872111401c411990be2044090811711d901f603e82a88223292422484d50716121c24c830b0aaa00fa03eca0700f9043e19282e082130bcc17e865082030d540c3837881ff0d4c1aa80d081fb2a641d840fb8752136207cc159138d03de313862b05fa189207ac28900060a12079c5090d3a0e043d140f18bea0cca077c277146d03b623f82e4808b0f2c022402b820e00aa075c5ed06321d4a074c2f1043e1552073c60b02ae1692072c03f0a1d024608380c90121038e08384ff08950386227857c818f032406340df8b82032435140dd8192036e29482e481b304cc2b940d78bbe0c7c18d85e281ab1ddc1bf87788123106c04840d384421cd2068c0cd019e0082063c3170915030613982c0817f0ca428d40bd8776140a05dc38109ed02de0e58350816b0c7c1f540b384660a22053c30f09d90296187842c802f029400b825d04b2095446640a589c20294131825f11a902964cf82651195028e1cb81ee813f125c289409d8632041c293409984d20a1204ac57d022e05c2048c0c9063e048a046c3310135022e19482da808f011c16c408983860752043c3ad13f902161de81c7097901e61ac84bc80d70e0c0ac84a1087a1e341af40698c3618b2033c2f70a25019611a825080c70c7c0ae4043808608ba030c3d9071e) (ReplayFast.packedGroup 6 0x10f425083b9068e02f427941b3868e107c163839883630c5418e860a835b06b418f83170b9106b635a83190b8906962e683190d8d060e2f283190e5d05ee35c831b0d9505e62ed831f0de505d6196801282df0f644fe84a307120eac1d6835d0d8105761a582b7080505562e282f30b8d052e365831d0b99050e1fd86b8827b0eac1d686c081c3038435c412b87ea0a5a071c0e30d6e0c742e24123824619b41bf866e82470e041c186ce8223114c24941098a021a441c0877c80af1dbc02b877681f303e44368648820b0f7411840fd860226ac266845d13bd03e618f831b0b4d03a61c0854481c70c7c20040e1862e1b1a044c109011101a61de806881b7052c1bd40a3894e1d7204fc2bb0c4502761d482bb074d025e1d4810b027d022632282f70c910216194808505ba0b6c1228000810b0ca415e810b0002091c1704043850a010c14440798632038a034c3b90e11015e3b7831f0c1d00f61598084807304b4065402f812e28da015c3a90652161a007c079001e11b4015876300f21bbc017875f01fa1a2c1c185f3007a015c3b2834700720d7a02bc5f3063a1bbc105808d0d621d640838751056a0382017c09f005701e401581ff01b500ae02b802b01fa03fc0bd402b80f2082c034808900ae01e4007802f013a03a407c802b063a04141f986830642028a082c02f0d5a198c15d83210a2900ae34287530056056415d8321020a13f418884ad01fe09a40ba875c81f300bc37386a103060aec19084b081d3003c1d4802f00be27343568313010d027603c806900ae003c04e86c90b69028e0178683057612c204ec05f0bd501a603c820b00d2015c01780fd013a041c18c80a3089227cc2be402b80561a12051c02f01f2198a04ec0fd0112015c01785c30b6a17b418a83f280d301a402b408980ae01e405180890416003c04e80e90222071c0ac81d1087627cc19685490ead04461d48325139a03fe1a6815c81d30cb4356409d87520c944e6832d0d05022603c820b00ae028c00783a900f20c944e68123013a022407f810701d20ad43a7815903e103fe01785e901fe17c415a88688113028c02b800f064a0ea403c89cd02460274044802f0bd203fc15a8110813b00bc2e1809d0d55048e01785b50d02027615a809c814704ac00786e5075201e419289cd00ae0c1c15a81230416028a091c67102b200bc10586a10223135c1a2815c814700bc37286710dce1bb435082b502b221a202bc6eb014604442f780fd0d0e0e043b0808d0eaa041c02b40fd801e03f403c41118ac2029c00740a38dd6158403c802f01461d6c2f7831d0892121c08881410ea904462b7874c81fb080c07d40a380f2003c192813d0af501e603c8763014603f406d838304021a2a07ec0a300f21d8c007802f01fa1d7c2f9831d078a1114162868b07f2083435840fd8ace029e19280fc814701e43b180a702220dfc051876482231bbc017875f0be60c741e284450a32190a053c079013f1d8c3a8832d0be61d6408886ef056a03a203cc00f00f2029c38b809f01f60e0c1008676813f029c04f8716814f01e405380db0402048c0a1817a8247029c06d800f078615842f781ad079603f6181803a81b703ec00740a780f203f4091800f01b606dc30d80a7063a1902053c02f10ce00bc34283f3014d051e18e89fc81b70ea40178a5706260f1422e81b713be036c053412381fa00bc3ad816f0bdd03f603c800f01fa186c2cf8155041a069207ec32d0eaa17bc18c814680f301e438b809f07060dfc33b8719009a028e04680f0813f186c31940798366028c0bc837f0786027c03c80fd011a1d3c3ae84a7024503f61bf80f10eae1d3c0d8875c80f3070c1bf802f0be217b404685eb0bd20bdc1d58067056a03f403c84c2813f174c37481330dca0bdc04f41798366028c088c12702f1028e0d980a30c36188430e40a38366003c09381b7022206dc01783c509aa111424c81cd0146186c22580c314c219040eac2ed0aa9028e0db81cd0c3600bc051863e839b00bc43386e8836f186c2cf41b3801e06cc0db81cb840a03ea0dbc3c3024e17bc0d6c75b02661d3417b81ac836700bc2f781b30eb605be18e816e83671bac017832d01461d520d8c10709c906b63ad809f0e9905e60bc817a82bb057451b415586320c4c1d4832d0eb2295c0aa41a5805e16144fe4147805e051c4fe41a3856a12da088c31d022106262e1831d0d5d060e2e9831d0dd105d60bf828082e7001c0104171838602ea068c20b041e026a05ec23b0532100a01ec1590d15003e01e8209001d015e3ad874d09ca1d5201ec03d0e86015c0a28747024e02f202bc03d0e1e003c3a380570996126406887410aaa179a068c00f007a1d0c3a38057098600bc2f3832d0e7e0c6420c849b0cfe0dfc026874480af26ac10686a8807b00f402b87150e3602d42ee400180020342020c001008100ee000803a827f000429c413580020732094c00114f1049600084b4823700044eb409b8002026a010c0010041042e00089a881b700bc04340a7841a1aba02bc03d001e015c053831b02361d7a053c0a70ea205c43a540a7828a029c3af85f30d7602a423b8134814f0eac06d838306fe05d4053813f0b69029e528818907460dec05389d081b700bc52440c793c2298a01ec057007a17cc18f86bb0ea20ac4196832f0eb2))) (q (ReplayFast.packedGroup 6 0x209202bc4db0646043405680f4802b00540718455017601c402b808881f3080407c410d84020c8c07cc011079903563bb877b007203e406a80f90ef20ee4086877a81f303e40be859281f303e438f820d043a1bc2086c02d13fa0eac3b440f984161ddc01c877a80af038c0ab812a805b03e41e180570c3600b207bc47d025d028606480a081c7121432e81530d39037e23b843d0b1e0c7c09b40db85da025205dc41710d6054c33d40a186ea0d92048c61701921e02046c21f14c5021e08b89c480c309c406d403587520aec030803505f602dc000403587520aec0308007039200d200dc37701350026004801b04921532030c3a90576030405b800102e5012e0858168807b186c044402180660de40c58020807300e40178030807300ac104803d06fe0ee401c8061075a021c0a384f900961922043c4f900961682030c039007a0dfc1dc80e300c2021c35b80f703c1021e1bf836b0141018607185cb021a171201cc1270071012e1d6837f0772021c23282c9083d00e601e837f077200e402586c900c20eb40e08147061a1a3a030c66b016a1992025c37f077201841d681c1017616ec02585b680730c9c01e8175028600e40e084f90176044c30f808d07c900e601c80bb02b2070c19f80df07fd00e60d686690cc205bc332809105da00e20a1c143038213e405d8598828716bc0b885c0807b06e401e40ff819216aa020c78b008100f60158209007902361768a00807b060c01e80ff0d921a4c05a869a807b00f408886210b7d00f6030808d080e0eb436483b3028616c42db85b90b76130c01e8086830706640c0c32f023505ee0ab85aa82eb0dbc19381bd01ea09bc08d416f8b5e0f943324005848600120b5c269024104de06481d706b604da017c5930aee00ba0b1c6fb00b21bc20aec24b070e0e44287401f8576007a02dc2bd00b5055617f83e481470b3c0514151877a0ee4379414f856a1572050c0c9016a092c1dc86cc80fb028403e400585fe0012017c34d005d00f617e803c829b09f43bf414b8f3e185409987388083010418c831f0c8d050e1dd83bd0ce504160d88104827f185c18e87a081531e443bf80a90f3d04c61dd83bd0db5024e1de83b90e1901d603a809301e903f654880fc8227044c18f83190d19044e2db83170b7103f60b1809c813302643ba83190bf9007e00f827909dd03861dd83bd0df9026618f83170c190256193836f007501062d283170b4100d65388041027d00c60188035086600c401a86cd0b9e1a9c03882f70d8501c60998516806b00d4018809501fa01c419680e080e300d404a80310d820eac1d984c3087a03f40d284e90186075c038812701f9018636485ae806b00c401a806109861284038833e806b02541e183b90062044c01a83ab02621acc2ba85c6806b044c04a8031032a0d1c18983c307720ecc20f89b50986130411d8035087a05940f8831f059209040d984eb0896071404c81208227025407e803102260eac2e3832d0632008a089c0fd0606107c11d8a6b0aa60af42168a32812b00c404a83b902260dfc2e686b902860f92089c9fd022604c61d5838d02aa0c343594095806203f418183b9012a049c09140958496030c04a859081fb03f41e180310262052c0bd80f78c3603da0a5c2ed029a052c2e5831903ba1b120a6c301031104c61e181e481fb00c41dc80fd023a1b2c1bf84d313f90476180800e81fb00c41dc811306fe1a9436583b7099a11744ef85cc812b08ec0b740718b16079a030c3b307560732018c1e300621cdc01880610d9219f201ec4770079018601881c1075a05441d9850f098610f4030815d019207ba030c3ad0766130422384c3089a12840e0850f01861314248814f02ba03f418184e90aae1644157823b048e04c425e8071001e047403083590f1e1c2417c8094823b0c6408e85650dfd01c61d2820100e2053207ec1c1075a0ecc261844d0a1e0b1400782cf012a03f4382415d875a0ecc261843d0c2607ac2d541518e6e0eb41d984c3087a07ac31e4131877605d42bf814c80c305bc03084f0825f0e4c16840bd863e02f2090ca4b06e60a040da8180820b1e5418c860e81af277c2fc4027840201c401380008063078c01840d3818a11ac3c440c585f2003a05ec3170bc100c601883ad0766130c21e806d0a620742036c5e50ada1c82018c031075a0ecc2618489064a0c0c1dc8121018613a403682e1055e08ec20f87290e2e1cbc0c182f914ee100c1b689a680630eb439383b10986035c1d6872706520ee401883c3017a1ccc2f2819b0e2d00c61d687270762130c21e8a9d07ee00c426084470382077c19484cb09320ee424d80bd01a61ca42ac85e50e2e031431d8151067a0ff4098812f054204140ae89e6820b0eb40b5810481af035c0c281cf87720ba20c2c7330e4202d42f24027839e061401381fc83eb08ec20a41f18f1618920eeca610aa6030c11d81da82cf180418c8782829b05340b381dc83df1df432581eb82ae0fda0f3c6290d9218620f2c3b90226052c0f2862703c2166a0f2c34706fe055c26441e3875a10820f0c31d022507461d683b10986128419f837f09820ee40e0815714ee06cc31a414d821606140a641cd8d821b2433340d18412034205fc2bd017d017618a805c80970c6c02541c7877a271a0dbc23f06920d7205ec3b70986) (q (ReplayFast.packedGroup 6 0x1e6c00e8655001e00742c18011014e0074306809900821dd200ec00500220c0c04a400d8006295c4d7800d0155004601480110e621cbc00e801f098610f401b86db019a27e2008c0310f2e00fc3048029003a009c00f800b098610f42268010806300c4241860d00521e6c07884e30f3a0dfc0674031806200dc00e801f099a11744ef85d6806f00a40134031806227e422284cd006e007c00e40378062070c3068133087d00c602380e7023a01c200ec029003a00e4363402b80061012014c07503721a5c3068029040e1c043cd838302b227e4220843b086e27cc015879d02fe07cc05d81c680571e6c02d8696805300ac014879b0c1a1dd404c81b90d2e0e0c0ac80a10486003a014c02b00721b1c305877303820312013c20d000a007401c80310a66005400d80f0803b076401c81e30e52179401880290e660bdc03381a90986132c244849900f603bc397400d86aa007400681010042081200dc303010a0d54013801a805307640f180390bca1ca40d580ed0062156c0148a9d0186155c01383a1003500a60ec81e300721ca40e0855b00620eb421d8445099a03bc39783bb056a0ec41cc82ed068a03f40654011810e088a001c011006e057c045800304660f1c03b80b2800701b400783a900c6216c132885d060a004419a815f10c220a40018295005201f2031c00f0752096c008815f00c620b2036c19502be01b401bc0af006d01b60ca806d0006022e1d480630f69000e00783c700061f6c12d80b30fb1000e1e380b5011602b4007885b04ae000c42a40b5815a003c12d80b5000602e205ac3c7011708cc03bc657050901b60ca80b500ee0ea4045800500d9022e1e3839b0166022c1b440b5878e01dc05e80b3016a003c51380d504b6210c0cb882c81ab1ee40cb87b4817b01dc30340b59052065c420408982560532036c15f011100de1e3803680c70014071403d807a003c12180050f42185c0b0865f0162018a01ec0050f0100d60028781006a0efc00287a10e76185c09980df042d00d60168005006a115c3d0873b13be185a01ac43d09362a0c1c8815701fe074a002c075001e0014070801f099a117401e80350426179201ac075017a03ac01a80b500e203b201ec005017a003c0758075007a03540768071017a00b42fd80dd0b4100f600280e1003e130c23b84a1017a003c075802d043215d40818604800b02f400780eb005a00f400f84c3094211dc03680d7048600142ba82cb07260d840ab80ef0b49035e00f84cd08ba01d4072406d807a007c266845d00da01d405e80d501ae03b2036c0bd007a003c075802d0272032403a85e507b6007a01ec0bd007201b435c86cb007a0f7a036c075017a003c07583ad076a130c266843d08ba084c01c806c81d70bfc07540bd80ea042400f84cd08ba02f4072c21301d902f60848127065a039400f84cd08ba130c03a8213041a02f409885e5083216ca072c0e50ae9042601780e080930cbc1968049013503f609d801a81c301d401840d393f6007a03ac20b0412137c08d832f00ea082c01c81050412038426f811b037217d410d80d301f603f203ac3230662042403a814081fb00e409e80fd149104261018019023503f609181110326042207bc4990aa903d61bf8a8a81db1c8407a820d0dae1c8c00f84c3087a03b44fc40f58e4200e439140ed82ae18d2075c30101a9007e00f80e5076d007e1db8145076e008c544820d05da03c400f8a6081cb0cbc1768023151204a406540db848e042a02bc26900ad027e04f8058819f1e5c1f18730819b055c31c40c5816a032407240bb823e0682058c1570f45028e3ce86170e1a068c3c940798efe1e6c03c86d080b70e0c2c9817d033d012604085048083090c024403d81921732013c13b0b01008e06d80230256008c126837f0079008e01380c30046028c0ae837f01a5009e08e802305da1644051823b082a02c2011c0cd01d6010406280eb019a02ec1e182ed019e0d1c07683190046016c20f83b30476130c2608a6b021e0e9436483cf0d2a009c37a40ed81d61e2c2d140eb819a031430183190f09033e30283190f0d033619680bb823a02ec0b382f901d502ee01682ed14c2154c061823b0146076c058c469001d02964fc800a810f159408b844a80f7021c53140498192055c0eb804901ee110a00fc0cf019a007c09a80fc80f303b454e4057862e28c2028c0c9056601e201ac02d02aa0352005c6e90e0e002c17c86f680171c1c1db84c300160144381400b8e061c1c2ec80c901aa0ca437b83ab0762130c035867500161b7410189e280171ba438187070bb2032406a80c30dee002c11d816300b20eec18c84cf06fe03c4382400b8e061c1c01c80570bb2032406a80c30dee0eac1d884c300d619d425080bf0a9613cc382834d0202025c0058247010600d408a858c80af04b428b405185aa055c31740478f36055c32a4025840a0056086815f06460054028805704e6029401284fb021a011c106803101c5011e106832301ea0a3400a805100ae09cc052802509f600c4137810d0176289c04d80b103d201ec02381190c2e18542e884f90b5903d6086801500a2015c1918273014a009427d8a1281770c8c03a408981c62092012c3c9073e07f200ac0150792015c13b8025021a05240c740158646043407d83cd065a082410681e9002a) (ReplayFast.packedGroup 6 0x6800b000606ec00380fb005a000400c809b053a17d414381f50009001e1e58007053a0a22003c12506662a4400440038006086c2a0800b004a0cca001c00b01f6000c0de820901a201840c8829d000a0c140a2815f000e14b2001c00b0006273c0df400d80de023c00580ad01360a7c00680fb00520c141418016801b06bc10d8a12801700fc1b7832d00160cbc04d80ad0089002e0938a89007e0604017820d04090006000800c800f000407140058002197c05880070f420004002873b00160824386400b80020cb40088617020e12ca003c0010cbe02c400680050e76185c2cb8335007a001c38689f9087627cc10586d30afa041c0a08010800f0004002846d0e750016002820d0002001430b86d3000e1e04048856d088611f400587a1065a004417282ed065a00ac055400b8002001c1088335006a0032003c0010da6001400387a1027e0b1400086170d3e00040e0800d01e600740ac83f9071e138c2208443094a12641b1823b03aa154a003c001064a001400380f901e5001e00086d3001a0cb400886170632138c1e2844504490016000870d0386024c00680050d3e0564003813f0039001e000870d13f210ec243832d014500160008005024e1e82002c0010f26000430b8133042a116c24c800f05ea1552000c109000e17d41a68073024a001c000859303920e940234001800e0d34018801f09861224000800b000a027400882af146e09a408283088017001c2fa805b00160d340188013064e05dc0778033040e0b0c50980550519004e00385f500b60d34039800b00620afc0bb846d0042284c021400b800e01340038a89069a00c4157801f098612240008005057e02741948011020a040402580db010614441454007800a01d40138007064a0cbc196802906de011410280810135001e03a8001000e1ccc011807e800f006c01180e1003e130c24480750002009c03f85e50ab61b7c394856f00220cc40924001800a0004162801a800301940078039003e130424084c302ca10f4250801b032a004c191800b078606dc1a7815b000213cc11d8007002a016404f82990046030c13481d3071a0714090804f00a60bac2a14015800e000401c801f0986059400583c300360d3c25084f30476003c081815b036e10f40ca802d0baa14fc3b58014800f000401c801f09861284279823b002610f422580c300b20012000c00b0072007c261878b0782019402e8039003e130c21e80010896030c250800b0786001c0094001802600e400f84c30942019400583c30182153c0bc82bb00820004003400b801600dc0328039003e130c21e85db02f627e2005c0370016004c0328039003e130c21e801b00461be42ba89f908961db40ab80c300be018c274803a806f00e400f81cf0985002e007800b07720dfc267400b80ca00e400f84c3087a015c01c801f098611dc00782190026019421e80c3001627e401b400b801601940bd40378de6014402c823b0729002e0058039003e130c23b800f04320be4009806509420efc0a8816d0186001a005c00f05f2004c0328039003e130c024849b06fe00dc370832d00e2002a024c039003e130c07a8039003e130c21e89f902ae003c17c801300ca00dc31e832d007701c432c4037864600dc00d401380ca003c01c801f098610f426080110026019c4fc804900d200ec1ac84ce80d3012401c801f0986019c0328013000a01a407a860480d300e400f84c3087a019401189f902ae194c286837f014e078432840498072007c261843d00ce27e40ab801100ca128426083c306260c5418c806900760d7411d854d00360194024860080d3004418c83470b55019e033815700ca004c035863106fe01a2035c01106321672034c0d30071019e01c801f098601940028023087a128419f854f0bb6029c03a80a500e21b82032c005003600e41948a230b2628dc1a681a7030e09d4021809680bb192c06f85aa80af0b54225805182ae18c2021c3290545006e03a801a80770eac0a7400785762a4402c80bf000e08ec09a806506b9006e0028027039500560b58a32801b005430a832d00220034028870b0efe0324193859500760bb4172807908ea072424380570085003600a8595003600343858615065a004408387a3063203a4093869c801b0054196832706061654042806b00190056035879f00ba052c007801505ea1e4200ac615064601ac39c8029002a03bc102870b00d201b4033857280db112c07b844280bb0044035879f0c2a052c02e877f0192022406380a880bb01b40088791001e0ca430a83bb00d61e7c39c82f501b203e402e406d802201ac3cf870b0c2a052c007879105ea02342b7405180a21dfa035c06b041600ba035c1b90d3a1e8c104870b0386197425c843b13e607b2033c6150b2a03243bf8067014e1e7a033c61500ce03243bf80c314c20bb409983c3098e127419e40678c2a04cc00880670e161e442b784c7091d019e1008615019203ec3bf405d8f3e03cc236814b001e1e4415a82f500ba09a451b4065868a027200bc017001d018e394872d0212007c2618637087a055c4fc86d909420cfc035872b0ae219e2001c0030919012e001804a8087000c021405b80060192023c0030319010600180b6807f000c4d7403780062732018c003074d00a600183cc803b0e0c0ce4011803a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16243 : (runProg 6 (evenMask 217) (s16243,get4 s16243 0) p16243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h115 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u119 := (R u127 (R u120 (R u115 Z2856 115) 120) 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u115 Z3055 115) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u116 := (R (R u120 (R (R (R Z2925 u104 104) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u120 (R u116 (R u115 Z2693 115) 116) 120)
  have u124 := (R u120 (R u116 (R u115 Z2697 115) 116) 120)
  have u100 := (R u120 (R u116 (R u115 Z2698 115) 116) 120)
  have good : Claims4 f s16243 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6202,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u126 Z1535 126),Z3390,(R (R Z5022 u78 78) u107 107)⟩,⟨⟨(R u102 Z289 102),Z6732,(R u102 Z289 102),(R u102 Z289 102)⟩,(R u102 Z1959 102),Z3716,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R u76 Z597 76),(R Z6972 u28 28),(R u76 Z597 76),(R u76 Z597 76)⟩,Z2259,(R Z4106 u78 78),(R Z5564 u124 124)⟩,⟨⟨Z1044,(R Z7563 u119 119),Z1044,Z1044⟩,(R u62 Z2781 62),(R Z4642 u124 124),(R Z5784 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6330 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u88 Z1643 88),Z3471,(R Z5066 u84 84)⟩,⟨⟨(R u7 Z338 7),Z6772,(R u7 Z338 7),(R u7 Z338 7)⟩,Z2035,Z3776,(R Z5419 u100 100)⟩,⟨⟨Z663,Z7100,Z663,Z663⟩,(R u126 Z2380 126),Z4240,(R Z5611 u114 114)⟩,⟨⟨(R Z1101 u30 30),Z7799,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 Z2961 121),(R (R Z4911 u78 78) u84 84),(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6466,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1720,Z3568,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨Z436,(R Z6841 u28 28),Z436,Z436⟩,(R u121 Z2126 121),Z3858,(R (R Z5475 u107 107) u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R Z7252 u28 28) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u111 Z2487 111),Z4384,(R Z5665 u100 100)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u62 Z3182 62),(R Z4952 u78 78),Z6006⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6650 u119 119),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1831,Z3642,Z5208⟩,⟨⟨(R u76 Z575 76),(R (R Z6877 u104 104) u119 119),(R u76 Z575 76),(R u76 Z575 76)⟩,Z2188,(R Z3903 u84 84),Z5517⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z7406 u104 104),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4492 u100 100) u114 114),(R (R Z5694 u100 100) u114 114)⟩,⟨(R u95 Z1372 95),Z3351,(R Z4983 u78 78),Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6230 u119 119),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u127 (R u95 Z1583 95) 127),Z3422,(R Z5029 u78 78)⟩,⟨⟨(R u7 Z309 7),Z6741,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R u102 Z1974 102) u104 104) u118 118),Z3735,(R Z5254 u100 100)⟩,⟨⟨Z620,(R Z7027 u104 104),Z620,Z620⟩,(R Z2316 u47 47),(R Z4150 u84 84),(R Z5573 u114 114)⟩,⟨⟨Z1058,Z7614,Z1058,Z1058⟩,(R u57 Z2939 57),Z4658,(R (R Z5796 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6374,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z1672 1),Z3500,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u71 Z361 71),Z6780,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z2054 u38 38) u56 56),Z3783,(R Z5444 u100 100)⟩,⟨⟨(R u7 Z710 7),Z7145,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 (R u102 Z2391 102) 126),Z4332,(R (R Z5619 u107 107) u114 114)⟩,⟨Z1108,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4915 u78 78) u84 84) u114 114),Z5954⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6542 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1762 u100 100) u114 114),Z3579,(R Z5150 u84 84)⟩,⟨⟨(R u26 Z459 26),(R (R Z6847 u28 28) u119 119),(R u26 Z459 26),(R u26 Z459 26)⟩,Z2154,Z3862,Z5484⟩,⟨⟨(R u65 Z854 65),(R Z7283 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2515 57),Z4392,(R (R Z5672 u100 100) u107 107)⟩,⟨(R u121 Z1274 121),(R u126 Z3206 126),(R Z4958 u78 78),Z6030⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6714,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1871,Z3665,Z5214⟩,⟨⟨(R u76 Z581 76),Z6894,(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z2210 u47 47),(R Z4056 u78 78),(R Z5525 u100 100)⟩,⟨⟨Z919,(R Z7446 u28 28),Z919,Z919⟩,(R (R (R u115 Z2665 115) u119 119) u123 123),(R Z4554 u107 107),(R Z5754 u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z3359,(R (R (R Z4993 u78 78) u100 100) u107 107),Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6266,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1606,Z3428,(R (R Z5040 u78 78) u124 124)⟩,⟨⟨(R u7 Z317 7),Z6749,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1981 7),Z3756,(R Z5271 u114 114)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z7054,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R Z2346 u125 125),(R (R Z4166 u84 84) u114 114),(R (R Z5589 u100 100) u107 107)⟩,⟨⟨(R Z1073 u87 87),(R Z7668 u104 104),(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R u57 Z2944 57),(R Z4680 u114 114),(R (R (R Z5805 u107 107) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6398 u119 119),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z1695 65),Z3519,(R Z5111 u84 84)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z6799,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,(R u57 Z2086 57),Z3821,(R (R Z5452 u100 100) u124 124)⟩,⟨⟨Z773,Z7154,Z773,Z773⟩,(R u127 (R u111 Z2441 111) 127),Z4344,(R Z5630 u124 124)⟩,⟨(R Z1127 u118 118),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4923 u78 78),Z5966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6566 u28 28) u119 119),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1813 u100 100) u107 107),Z3596,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6862 u119 119),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R Z2161 u58 58),Z3868,(R (R Z5497 u114 114) u124 124)⟩,⟨⟨(R u26 Z866 26),(R Z7333 u28 28),(R u26 Z866 26),(R u26 Z866 26)⟩,(R u121 (R u115 Z2548 115) 121),(R Z4414 u124 124),(R (R (R Z5678 u100 100) u107 107) u124 124)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3319,(R (R Z4964 u78 78) u124 124),Z6046⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6719,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u102 Z1900 102),Z3691,(R Z5223 u100 100)⟩,⟨⟨(R u76 Z586 76),Z6924,(R u76 Z586 76),(R u76 Z586 76)⟩,Z2244,(R Z4082 u78 78),Z5544⟩,⟨⟨(R Z940 u51 51),Z7470,(R Z940 u51 51),(R Z940 u51 51)⟩,Z2735,(R Z4584 u124 124),Z5761⟩,⟨(R (R Z1471 u30 30) u31 31),Z3376,(R (R Z4998 u78 78) u100 100),Z6142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6302,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1633 95),Z3445,(R Z5058 u84 84)⟩,⟨⟨(R u71 Z329 71),(R Z6759 u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1996 7),Z3762,(R Z5292 u114 114)⟩,⟨⟨Z654,(R Z7072 u28 28),Z654,Z654⟩,(R u62 Z2358 62),Z4202,(R Z5594 u100 100)⟩,⟨⟨Z1083,(R Z7750 u28 28),Z1083,Z1083⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4904 u78 78) u84 84),(R Z5824 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6430 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1703 65),Z3534,(R Z5119 u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6813 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z2099 57),Z3830,(R Z5467 u114 114)⟩,⟨⟨(R Z783 u12 12),Z7195,(R Z783 u12 12),(R Z783 u12 12)⟩,Z2472,(R Z4364 u124 124),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R u62 (R u57 Z3129 57) 62),(R Z4929 u78 78),Z5982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6626 u119 119),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1823,Z3616,(R Z5174 u84 84)⟩,⟨⟨(R Z518 u12 12),(R Z6868 u119 119),(R Z518 u12 12),(R Z518 u12 12)⟩,Z2177,Z3876,(R Z5512 u107 107)⟩,⟨⟨(R u26 Z882 26),(R (R Z7361 u28 28) u119 119),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2567,(R Z4447 u114 114),(R (R Z5685 u100 100) u124 124)⟩,⟨Z1341,Z3327,(R Z4972 u78 78),Z6074⟩⟩,⟨⟨⟨Z268,(R Z6726 u104 104),Z268,Z268⟩,Z1914,Z3710,(R Z5238 u107 107)⟩,⟨⟨(R u76 Z592 76),Z6939,(R u76 Z592 76),(R u76 Z592 76)⟩,Z2250,(R Z4094 u78 78),(R Z5555 u107 107)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z7547 u104 104),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z4600 u107 107) u114 114),Z5770⟩,⟨Z1481,Z3384,(R (R Z5015 u78 78) u114 114),Z6174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6206,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u126 Z1541 126),Z3412,(R (R (R Z5023 u78 78) u107 107) u114 114)⟩,⟨⟨(R u102 Z292 102),Z6733,(R u102 Z292 102),(R u102 Z292 102)⟩,(R u102 Z1968 102),Z3718,(R Z5250 u100 100)⟩,⟨⟨(R u76 Z598 76),(R (R Z6996 u28 28) u104 104),(R u76 Z598 76),(R u76 Z598 76)⟩,(R u76 Z2281 76),(R (R Z4114 u78 78) u124 124),(R Z5566 u114 114)⟩,⟨⟨Z1046,(R (R Z7592 u28 28) u104 104),Z1046,Z1046⟩,(R u62 Z2790 62),(R Z4644 u124 124),(R Z5789 u107 107)⟩⟩,⟨⟨⟨Z35,Z6354,Z35,Z35⟩,Z1644,Z3472,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u7 Z339 7),Z6773,(R u7 Z339 7),(R u7 Z339 7)⟩,Z2048,Z3778,Z5421⟩,⟨⟨(R Z675 u30 30),(R Z7102 u104 104),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u126 (R u102 Z2382 102) 126),(R Z4246 u124 124),(R Z5615 u124 124)⟩,⟨⟨(R u88 Z1103 88),(R Z7808 u104 104),(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R u121 Z2962 121),(R (R (R Z4912 u78 78) u84 84) u107 107),(R (R Z5858 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6474 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1726,Z3569,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z440,(R Z6842 u28 28),Z440,Z440⟩,(R Z2131 u107 107),Z3859,(R Z5477 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z7267 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2506 u104 104) u128 128),(R Z4385 u107 107),(R (R Z5666 u100 100) u114 114)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u62 Z3191 62),(R (R Z4954 u78 78) u100 100),(R Z6010 u104 104)⟩⟩,⟨⟨⟨Z164,(R Z6674 u104 104),Z164,Z164⟩,Z1833,Z3647,(R Z5210 u100 100)⟩,⟨⟨(R u76 Z578 76),(R Z6880 u119 119),(R u76 Z578 76),(R u76 Z578 76)⟩,Z2198,Z3947,(R Z5522 u100 100)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z7416,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R Z2585 u58 58),(R Z4498 u100 100),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨(R u95 Z1373 95),Z3352,(R Z4984 u78 78),Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6238,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u127 (R u95 Z1586 95) 127),Z3424,(R (R Z5030 u78 78) u114 114)⟩,⟨⟨(R u7 Z310 7),(R Z6743 u104 104),(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R u102 Z1975 102) u118 118),Z3737,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z621,(R (R Z7030 u104 104) u119 119),Z621,Z621⟩,(R Z2318 u47 47),(R (R Z4154 u84 84) u107 107),(R (R Z5575 u114 114) u124 124)⟩,⟨⟨Z1067,(R Z7623 u104 104),Z1067,Z1067⟩,(R u57 Z2940 57),Z4660,(R Z5798 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6378,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1689 65),Z3501,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R u71 Z362 71),Z6785,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z2055 u56 56),Z3803,(R (R Z5445 u100 100) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7147 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u111 Z2429 111),(R Z4336 u107 107),(R Z5621 u107 107)⟩,⟨(R u88 Z1113 88),(R u57 Z3021 57),(R (R Z4917 u78 78) u84 84),Z5958⟩⟩,⟨⟨⟨Z88,(R Z6546 u28 28),Z88,Z88⟩,Z1767,Z3589,(R Z5153 u84 84)⟩,⟨⟨(R Z462 u12 12),Z6856,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z2157 u58 58),Z3863,(R Z5488 u114 114)⟩,⟨⟨(R u65 Z856 65),Z7293,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2524 57),Z4396,(R (R Z5673 u100 100) u107 107)⟩,⟨(R u121 Z1276 121),(R u126 Z3209 126),(R Z4959 u78 78),Z6034⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1893 u38 38),Z3670,Z5215⟩,⟨⟨(R u76 Z582 76),(R Z6912 u104 104),(R u76 Z582 76),(R u76 Z582 76)⟩,Z2213,(R Z4061 u78 78),(R (R Z5526 u100 100) u114 114)⟩,⟨⟨Z922,Z7461,Z922,Z922⟩,Z2719,(R Z4556 u107 107),(R (R Z5755 u107 107) u114 114)⟩,⟨Z1447,Z3372,(R (R Z4994 u78 78) u100 100),Z6122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6278,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),Z3430,(R (R Z5043 u78 78) u114 114)⟩,⟨⟨(R u71 Z318 71),(R Z6754 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u7 Z1984 7),Z3758,Z5273⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z7058 u28 28),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z2348,(R (R Z4182 u84 84) u124 124),(R Z5590 u100 100)⟩,⟨⟨(R Z1075 u87 87),(R Z7741 u28 28),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u57 Z2945 57),(R (R Z4686 u114 114) u124 124),(R (R Z5812 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6402,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z1698 65),Z3521,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨Z387,(R Z6808 u28 28),Z387,Z387⟩,(R u57 Z2089 57),Z3823,(R Z5464 u107 107)⟩,⟨⟨Z774,(R Z7157 u119 119),Z774,Z774⟩,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R Z4348 u114 114),(R Z5632 u114 114)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4924 u78 78),Z5970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6602,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1819,Z3613,(R (R Z5161 u84 84) u107 107)⟩,⟨⟨(R Z514 u12 12),Z6863,(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z2162 u58 58),Z3873,(R Z5504 u124 124)⟩,⟨⟨(R u26 Z875 26),(R Z7355 u28 28),(R u26 Z875 26),(R u26 Z875 26)⟩,(R u121 Z2550 121),(R Z4416 u124 124),(R Z5680 u100 100)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z3321,(R (R Z4967 u78 78) u100 100),Z6050⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6721 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u102 Z1902 102),Z3696,Z5227⟩,⟨⟨(R u76 Z587 76),Z6925,(R u76 Z587 76),(R u76 Z587 76)⟩,Z2245,(R Z4084 u78 78),Z5547⟩,⟨⟨(R Z941 u51 51),Z7508,(R Z941 u51 51),(R Z941 u51 51)⟩,Z2740,(R Z4590 u107 107),(R Z5762 u114 114)⟩,⟨(R Z1472 u30 30),Z3378,(R (R (R Z5000 u78 78) u100 100) u124 124),(R Z6150 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6310 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u95 (R u88 Z1634 88) 95),Z3454,(R Z5060 u84 84)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z6760,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,(R u71 Z2016 71),Z3763,Z5294⟩,⟨⟨Z657,Z7075,Z657,Z657⟩,(R u62 Z2360 62),Z4216,(R (R Z5596 u100 100) u124 124)⟩,⟨⟨Z1086,(R (R Z7754 u28 28) u104 104),Z1086,Z1086⟩,(R u121 Z2951 121),(R (R Z4906 u78 78) u84 84),(R (R Z5826 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6434,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1712,Z3563,(R (R Z5121 u84 84) u114 114)⟩,⟨⟨(R u65 Z415 65),Z6814,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z2115 121),Z3833,Z5469⟩,⟨⟨(R u76 Z802 76),(R Z7197 u104 104),(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z2475 u47 47) u64 64),Z4370,(R Z5648 u124 124)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R u62 (R u57 Z3130 57) 62),(R Z4930 u78 78),(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6634 u104 104),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1825,Z3618,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u76 Z522 76),(R Z6869 u104 104),(R u76 Z522 76),(R u76 Z522 76)⟩,Z2183,Z3878,Z5513⟩,⟨⟨(R u26 Z884 26),Z7370,(R u26 Z884 26),(R u26 Z884 26)⟩,Z2579,(R Z4448 u114 114),(R (R Z5687 u100 100) u114 114)⟩,⟨Z1361,Z3333,(R Z4975 u78 78),(R Z6082 u104 104)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6727,(R Z269 u38 38),(R Z269 u38 38)⟩,Z1923,Z3712,(R Z5241 u114 114)⟩,⟨⟨(R u76 Z593 76),(R Z6941 u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,Z2253,(R Z4096 u78 78),Z5559⟩,⟨⟨Z973,Z7548,Z973,Z973⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z4614 u107 107) u124 124),(R Z5772 u124 124)⟩,⟨(R u95 Z1487 95),Z3385,(R Z5017 u78 78),Z6178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6214 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1547 u78 78) u90 90),Z3413,(R (R Z5025 u78 78) u107 107)⟩,⟨⟨(R Z294 u78 78),(R Z6738 u28 28),(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R (R u102 Z1971 102) u104 104) u118 118),Z3722,(R Z5251 u100 100)⟩,⟨⟨Z599,(R Z7011 u104 104),Z599,Z599⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R Z4116 u78 78) u124 124),Z5568⟩,⟨⟨Z1054,(R Z7607 u104 104),Z1054,Z1054⟩,(R (R (R Z2850 u51 51) u56 56) u63 63),(R Z4650 u114 114),(R (R Z5790 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6362 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u88 Z1649 88),Z3475,(R Z5092 u84 84)⟩,⟨⟨(R u7 Z341 7),(R Z6774 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z2052 u38 38),Z3780,(R Z5437 u114 114)⟩,⟨⟨(R Z678 u30 30),(R Z7130 u28 28),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u126 Z2386 126),(R Z4248 u124 124),(R Z5617 u107 107)⟩,⟨⟨(R u88 Z1104 88),(R Z7823 u104 104),(R u88 Z1104 88),(R u88 Z1104 88)⟩,(R u121 Z2963 121),(R (R Z4913 u78 78) u84 84),(R Z5915 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6490 u119 119),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u102 Z1743 102),Z3570,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u26 Z446 26),(R (R Z6843 u28 28) u104 104),(R u26 Z446 26),(R u26 Z446 26)⟩,Z2136,Z3860,Z5481⟩,⟨⟨(R u1 Z823 1),(R Z7273 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2507,(R Z4386 u107 107),(R Z5668 u100 100)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4956 u78 78),Z6014⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z6686 u104 104) u119 119),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1836,Z3658,Z5212⟩,⟨⟨(R u76 Z579 76),Z6887,(R u76 Z579 76),(R u76 Z579 76)⟩,Z2204,(R (R Z4050 u78 78) u84 84),(R (R Z5523 u100 100) u107 107)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z7418 u104 104),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R (R Z2586 u52 52) u58 58),(R (R Z4506 u100 100) u124 124),(R (R Z5703 u100 100) u124 124)⟩,⟨Z1375,Z3353,(R (R Z4985 u78 78) u114 114),Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6254 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u127 (R u95 Z1592 95) 127),Z3425,(R (R Z5034 u78 78) u124 124)⟩,⟨⟨(R u7 Z314 7),Z6744,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u102 Z1976 102) u104 104) u118 118),Z3739,Z5269⟩,⟨⟨Z644,Z7046,Z644,Z644⟩,(R u111 Z2332 111),(R (R Z4156 u84 84) u107 107),(R Z5582 u124 124)⟩,⟨⟨(R Z1070 u87 87),(R Z7646 u28 28),(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u57 Z2941 57),(R Z4666 u124 124),(R (R Z5800 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6382 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z1692 65),Z3505,(R (R Z5103 u84 84) u100 100)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z6786,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,(R (R Z2056 u38 38) u56 56),Z3805,(R Z5446 u100 100)⟩,⟨⟨Z758,Z7152,Z758,Z758⟩,(R u127 (R u111 Z2430 111) 127),Z4340,(R (R Z5623 u107 107) u124 124)⟩,⟨(R u88 Z1114 88),(R u57 Z3022 57),(R (R (R Z4919 u78 78) u84 84) u124 124),Z5959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6550 u28 28) u104 104),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1770,Z3591,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R u76 Z470 76),(R Z6858 u104 104),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z2159 u58 58),Z3864,Z5490⟩,⟨⟨Z859,Z7299,Z859,Z859⟩,(R u121 (R u115 Z2544 115) 121),(R Z4400 u114 114),(R (R (R Z5674 u100 100) u107 107) u114 114)⟩,⟨(R u121 Z1277 121),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z4960 u78 78) u114 114),Z6038⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6716,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1894 u38 38),Z3689,(R Z5216 u114 114)⟩,⟨⟨(R u76 Z584 76),Z6918,(R u76 Z584 76),(R u76 Z584 76)⟩,Z2242,(R Z4064 u78 78),(R Z5528 u100 100)⟩,⟨⟨Z928,(R Z7463 u104 104),Z928,Z928⟩,Z2725,Z4562,(R Z5757 u107 107)⟩,⟨(R (R Z1469 u30 30) u31 31),Z3373,(R (R Z4995 u78 78) u100 100),(R Z6130 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6294,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3441,(R (R (R Z5045 u78 78) u114 114) u124 124)⟩,⟨⟨(R u71 Z319 71),Z6756,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1987 7),Z3759,(R Z5277 u107 107)⟩,⟨⟨(R Z650 u78 78),Z7061,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u62 Z2351 62),Z4196,(R Z5591 u100 100)⟩,⟨⟨Z1076,(R (R Z7743 u28 28) u104 104),Z1076,Z1076⟩,(R u57 Z2946 57),(R (R Z4688 u114 114) u124 124),(R Z5817 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6410 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z1700 65),Z3524,(R Z5117 u84 84)⟩,⟨⟨(R u1 Z389 1),Z6810,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z2095 57),Z3824,Z5465⟩,⟨⟨(R Z779 u12 12),(R Z7163 u104 104),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2454,Z4354,Z5634⟩,⟨(R u7 Z1145 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4925 u78 78) u100 100),Z5974⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6610 u104 104),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1820,Z3614,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R Z515 u12 12),(R Z6864 u104 104),(R Z515 u12 12),(R Z515 u12 12)⟩,Z2164,Z3874,(R Z5509 u100 100)⟩,⟨⟨Z877,(R Z7356 u28 28),Z877,Z877⟩,(R u121 Z2551 121),(R Z4434 u107 107),(R (R Z5681 u100 100) u114 114)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3324,(R Z4969 u78 78),(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6723,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u102 Z1903 102),Z3707,Z5228⟩,⟨⟨(R u76 Z588 76),Z6932,(R u76 Z588 76),(R u76 Z588 76)⟩,Z2247,(R (R Z4086 u78 78) u107 107),(R Z5551 u107 107)⟩,⟨⟨(R Z943 u51 51),(R (R Z7526 u28 28) u104 104),(R Z943 u51 51),(R Z943 u51 51)⟩,Z2744,(R Z4592 u107 107),(R Z5766 u124 124)⟩,⟨(R u95 Z1475 95),Z3380,(R Z5013 u78 78),Z6154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6318,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 (R u88 Z1637 88) 95),Z3458,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R u7 Z335 7),Z6764,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u111 (R u71 Z2018 71) 111),Z3764,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨Z659,Z7088,Z659,Z659⟩,(R u62 Z2364 62),Z4224,(R Z5608 u107 107)⟩,⟨⟨Z1095,(R (R Z7759 u28 28) u104 104),Z1095,Z1095⟩,(R u121 Z2952 121),(R (R Z4907 u78 78) u84 84),(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6446 u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1714,Z3564,(R Z5123 u84 84)⟩,⟨⟨(R u65 Z418 65),Z6822,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z2117 121),Z3835,(R Z5473 u107 107)⟩,⟨⟨(R u76 Z803 76),(R Z7210 u104 104),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z2477 u47 47) u64 64),(R Z4376 u100 100),(R (R Z5663 u100 100) u107 107)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R u62 (R u57 Z3131 57) 62),(R (R Z4931 u78 78) u114 114),Z5998⟩⟩,⟨⟨⟨Z141,Z6638,Z141,Z141⟩,Z1827,Z3619,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z6870,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,Z2185,Z3879,Z5514⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7378 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2581 u52 52) u58 58),(R Z4462 u124 124),(R Z5689 u100 100)⟩,⟨(R (R Z1363 u28 28) u31 31),Z3339,(R (R Z4979 u78 78) u100 100),Z6086⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6730 u119 119),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u102 Z1955 102),Z3713,Z5243⟩,⟨⟨(R u76 Z594 76),(R Z6954 u104 104),(R u76 Z594 76),(R u76 Z594 76)⟩,Z2254,(R (R Z4098 u78 78) u114 114),(R Z5560 u114 114)⟩,⟨⟨Z1023,Z7553,Z1023,Z1023⟩,(R (R Z2770 u118 118) u125 125),Z4624,(R Z5775 u114 114)⟩,⟨(R Z1498 u125 125),Z3386,(R (R Z5019 u78 78) u124 124),Z6182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6218,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u95 Z1580 95),Z3415,(R (R (R Z5027 u78 78) u107 107) u124 124)⟩,⟨⟨(R u7 Z304 7),Z6740,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),Z3733,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨Z609,(R Z7017 u104 104),Z609,Z609⟩,Z2295,(R (R Z4142 u84 84) u100 100),(R Z5570 u124 124)⟩,⟨⟨Z1056,(R Z7613 u104 104),Z1056,Z1056⟩,(R u57 Z2938 57),(R Z4652 u114 114),(R Z5792 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6370,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z1663 1),Z3498,(R Z5095 u84 84)⟩,⟨⟨(R u7 Z343 7),Z6775,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z2053 u38 38) u56 56),Z3782,Z5439⟩,⟨⟨(R u7 Z707 7),(R (R Z7132 u28 28) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u126 (R u102 Z2388 102) 126),Z4316,(R Z5618 u107 107)⟩,⟨(R u88 Z1105 88),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4914 u78 78) u84 84),Z5939⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6538 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u102 Z1756 102),Z3572,(R Z5149 u84 84)⟩,⟨⟨Z458,(R Z6844 u28 28),Z458,Z458⟩,Z2141,Z3861,(R Z5482 u114 114)⟩,⟨⟨(R u65 Z849 65),Z7274,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2512 57),(R Z4388 u107 107),(R (R Z5670 u100 100) u124 124)⟩,⟨(R u57 Z1248 57),(R u126 Z3205 126),(R (R Z4957 u78 78) u107 107),(R Z6026 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6713,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1842 u52 52),Z3663,(R Z5213 u107 107)⟩,⟨⟨(R u76 Z580 76),(R Z6891 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,Z2209,(R Z4054 u78 78),(R Z5524 u100 100)⟩,⟨⟨Z917,Z7427,Z917,Z917⟩,(R u116 (R u115 Z2649 115) 116),(R (R Z4508 u100 100) u124 124),(R Z5753 u107 107)⟩,⟨(R Z1391 u123 123),Z3355,(R (R Z4992 u78 78) u100 100),Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6262,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u95 (R (R Z1600 u79 79) u87 87) 95),Z3427,(R (R Z5036 u78 78) u114 114)⟩,⟨⟨(R u7 Z316 7),Z6748,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1977,Z3741,Z5270⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z7048 u104 104),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u111 Z2336 111),(R Z4162 u84 84),(R Z5588 u100 100)⟩,⟨⟨(R Z1072 u87 87),(R (R Z7647 u28 28) u104 104),(R Z1072 u87 87),(R Z1072 u87 87)⟩,(R u57 Z2942 57),(R Z4668 u124 124),(R (R Z5803 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6386,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z1694 65),Z3517,(R Z5108 u84 84)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z6788 u104 104),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,Z2083,Z3818,(R Z5447 u100 100)⟩,⟨⟨Z762,(R Z7153 u104 104),Z762,Z762⟩,(R u127 (R u111 Z2435 111) 127),Z4342,(R Z5626 u114 114)⟩,⟨(R u88 Z1116 88),(R u57 Z3034 57),(R Z4922 u78 78),Z5962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6554 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1788 u51 51),Z3595,(R (R Z5157 u84 84) u107 107)⟩,⟨⟨(R u76 Z481 76),Z6859,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z2160 u58 58),Z3866,(R Z5495 u114 114)⟩,⟨⟨Z864,Z7300,Z864,Z864⟩,(R u121 (R u115 Z2547 115) 121),Z4408,(R (R Z5676 u100 100) u107 107)⟩,⟨(R u121 Z1279 121),Z3317,(R Z4962 u78 78),Z6042⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6718,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u102 Z1899 102),Z3690,Z5218⟩,⟨⟨(R u76 Z585 76),(R Z6922 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,Z2243,(R Z4066 u78 78),(R (R Z5530 u100 100) u124 124)⟩,⟨⟨Z938,(R Z7469 u104 104),Z938,Z938⟩,Z2726,Z4564,(R (R Z5759 u107 107) u124 124)⟩,⟨(R (R Z1470 u30 30) u31 31),Z3375,(R (R (R Z4996 u78 78) u100 100) u114 114),Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6298,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3443,(R (R Z5052 u78 78) u124 124)⟩,⟨⟨(R u71 Z322 71),Z6757,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1993 7),Z3760,(R Z5290 u124 124)⟩,⟨⟨Z653,Z7068,Z653,Z653⟩,(R u62 Z2354 62),Z4200,(R (R Z5592 u100 100) u114 114)⟩,⟨⟨Z1082,(R (R Z7749 u28 28) u104 104),Z1082,Z1082⟩,(R u57 Z2947 57),(R Z4716 u124 124),(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6418,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1701 65),Z3531,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨(R u1 Z392 1),Z6811,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z2097 57),Z3825,Z5466⟩,⟨⟨(R Z780 u12 12),(R (R Z7166 u104 104) u119 119),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2469,Z4356,(R Z5639 u114 114)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4927 u78 78),Z5978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1822,Z3615,(R (R Z5172 u84 84) u114 114)⟩,⟨⟨(R Z517 u12 12),Z6865,(R Z517 u12 12),(R Z517 u12 12)⟩,Z2173,Z3875,Z5511⟩,⟨⟨(R u26 Z879 26),(R (R Z7357 u28 28) u104 104),(R u26 Z879 26),(R u26 Z879 26)⟩,Z2566,Z4442,(R Z5683 u100 100)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3326,(R Z4971 u78 78),Z6070⟩⟩,⟨⟨⟨Z247,Z6724,Z247,Z247⟩,(R u102 Z1905 102),Z3708,(R Z5235 u100 100)⟩,⟨⟨(R u76 Z591 76),Z6938,(R u76 Z591 76),(R u76 Z591 76)⟩,Z2248,(R Z4092 u78 78),(R Z5552 u107 107)⟩,⟨⟨(R u115 Z958 115),(R Z7541 u104 104),(R u115 Z958 115),(R u115 Z958 115)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z4594 u107 107),(R Z5768 u114 114)⟩,⟨(R u95 Z1476 95),Z3382,(R Z5014 u78 78),(R Z6166 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6322,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u95 (R u88 Z1640 88) 95),Z3470,(R Z5063 u84 84)⟩,⟨⟨(R u7 Z336 7),(R Z6769 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u111 (R u71 Z2021 71) 111),Z3775,(R Z5308 u124 124)⟩,⟨⟨Z661,(R Z7090 u104 104),Z661,Z661⟩,(R u62 Z2367 62),Z4228,Z5610⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z7798 u104 104),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,(R u121 Z2953 121),(R (R (R Z4909 u78 78) u84 84) u100 100),(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6454 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1715,Z3566,(R (R Z5130 u84 84) u100 100)⟩,⟨⟨(R u65 Z424 65),(R Z6840 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z2119 121),Z3854,(R Z5474 u107 107)⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z7222 u104 104),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,(R (R Z2479 u47 47) u64 64),Z4381,(R Z5664 u100 100)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u62 Z3181 62),(R Z4933 u78 78),Z6002⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6639,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1829,Z3620,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨(R u76 Z574 76),(R Z6874 u104 104),(R u76 Z574 76),(R u76 Z574 76)⟩,Z2187,Z3881,(R Z5515 u114 114)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z7388 u104 104),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R (R Z2582 u52 52) u58 58),(R (R Z4490 u100 100) u114 114),(R (R Z5691 u100 100) u124 124)⟩,⟨(R Z1365 u28 28),Z3341,(R Z4981 u78 78),(R Z6098 u119 119)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6731,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u102 Z1957 102),Z3715,(R Z5248 u100 100)⟩,⟨⟨(R u76 Z596 76),(R Z6966 u104 104),(R u76 Z596 76),(R u76 Z596 76)⟩,Z2256,(R (R Z4100 u78 78) u114 114),Z5562⟩,⟨⟨Z1032,(R Z7557 u104 104),Z1032,Z1032⟩,(R u62 Z2777 62),Z4636,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u126 Z1530 126),Z3388,(R (R Z5021 u78 78) u107 107),(R Z6194 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16243 ok16243)
