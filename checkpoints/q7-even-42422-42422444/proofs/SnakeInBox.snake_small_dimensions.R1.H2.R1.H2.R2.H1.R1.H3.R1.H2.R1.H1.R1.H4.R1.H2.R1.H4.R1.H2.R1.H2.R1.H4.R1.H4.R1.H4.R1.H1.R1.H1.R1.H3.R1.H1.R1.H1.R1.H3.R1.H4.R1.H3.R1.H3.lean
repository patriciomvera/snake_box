import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s17378 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1117019159478976556) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 108861583835156) (lf 7449600047) (lf 7449600047)) (lf 122610245001371) (lf 85767544340491)) (node (node (lf 81605370723245044590002182) (lf 864791191529979958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819259547) (lf 7305631303900850290696) (lf 12819259547) (lf 12819259547)) (lf 66528037642343) (lf 119859653435456)) (node (node (lf 12416376981) (lf 1117002666804428872) (lf 12416376981) (lf 12416376981)) (node (lf 13423386756) (lf 828752501456273430) (lf 13423386756) (lf 13423386756)) (lf 140204243140798) (lf 123152013983755)) (node (node (lf 10625756950164884652048) (lf 136347495825492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989323) (lf 882809987549134910) (lf 6375989323) (lf 6375989323)) (lf 3162439) (lf 119857237229596))) (node (node (node (lf 1597603) (lf 900818887292551220) (lf 1597603) (lf 1597603)) (node (lf 105564995960976) (lf 107763145932836) (lf 105564995960976) (lf 105564995960976)) (lf 140202833862863) (lf 9060401196)) (node (node (lf 1140957193) (lf 981894682815037504) (lf 1140957193) (lf 1140957193)) (node (lf 140200686117039) (lf 7674728314962298044424) (lf 140200686117039) (lf 140200686117039)) (lf 62129856897071) (lf 119860189790219)) (node (node (lf 972878684649324680) (lf 9150620998433449492552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1646665) (lf 882790196339834906) (lf 1646665) (lf 1646665)) (lf 3162383) (lf 126451354222603)) (node (node (lf 123708011454609) (lf 1117019159478976598) (lf 123708011454609) (lf 123708011454609)) (node (lf 62128917192783) (lf 8191291228506517274698) (lf 62128917192783) (lf 62128917192783)) (lf 3490133) (lf 119858847449132))) (node (node (node (lf 13221798021) (lf 98961818550324) (lf 13221798021) (lf 13221798021)) (node (lf 101167217918100) (lf 14899675230) (lf 101167217918100) (lf 101167217918100)) (lf 123709957996704) (lf 98961147199499)) (node (node (lf 7674638256168252833928) (lf 105559827857472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115691323553) (lf 6494019602851450667020) (lf 106115691323553) (lf 106115691323553)) (lf 1657386792662138928) (lf 123154362794068)) (node (node (lf 18143888187405) (lf 123152013983820) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 909828290939273254) (lf 57729259970569) (lf 57729259970569)) (lf 3490077) (lf 139648446070812)) (node (node (lf 98967120789636) (lf 1117015860944076896) (lf 98967120789636) (lf 98967120789636)) (lf 123159329702032) (lf 3457381) (lf 109958679560236))) (node (node (node (lf 1138699) (lf 1008905279289163828) (lf 1138699) (lf 1138699)) (node (lf 12416639157) (lf 14899019870) (lf 12416639157) (lf 12416639157)) (lf 61029942616103) (lf 1035926877187244043)) (node (node (lf 10182836931262867980292) (lf 119860189823048) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235342531) (lf 675621314945531924) (lf 15235342531) (lf 15235342531)) (lf 2039929) (lf 9060515926)) (node (node (lf 6375596059) (lf 17046356052) (lf 6375596059) (lf 6375596059)) (node (lf 13893198019) (lf 891820490707484740) (lf 13893198019) (lf 13893198019)) (lf 3391797) (lf 8265042150715703230492)) (node (node (lf 101166211170440) (lf 139654620708976) (lf 101166211170440) (lf 101166211170440)) (lf 53332287348821) (lf 3539321) (lf 136347495596076)))) (node (node (node (node (lf 1204357) (lf 8264961099116549947444) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 12349259798) (lf 16040468655) (lf 16040468655)) (lf 122060489179290) (lf 1035913685262712860)) (node (node (lf 1695889) (lf 1008906378532257846) (lf 1695889) (lf 1695889)) (node (lf 12752076954) (lf 7305658325498614562824) (lf 12752076954) (lf 12752076954)) (lf 62129454227529) (lf 105559827677195)) (node (node (lf 14563942551) (lf 1035947774485250120) (lf 14563942551) (lf 14563942551)) (node (lf 56630687883331) (lf 909828289865531414) (lf 56630687883331) (lf 56630687883331)) (lf 3227907) (lf 139653010219104)) (node (node (lf 12953329823) (lf 14630649942) (lf 12953329823) (lf 12953329823)) (node (lf 14027448523) (lf 891820485338775620) (lf 14027448523) (lf 14027448523)) (lf 3490121) (lf 1035913683048103964))) (node (node (node (lf 2483101701) (lf 900818889037381684) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 11140923430) (lf 12148170899) (lf 12148170899)) (lf 1144037465621381278) (lf 126450682658827)) (node (node (lf 5435957257) (lf 900825486107148352) (lf 5435957257) (lf 5435957257)) (node (lf 17114325175) (lf 7969885227341442498568) (lf 17114325175) (lf 17114325175)) (lf 16040911055) (lf 109960223391816)) (node (node (lf 10404098780955983101962) (lf 5772050508) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 40136939708425) (lf 8781559990880253329434) (lf 40136939708425) (lf 40136939708425)) (lf 3326223) (lf 139653412872294)) (node (node (lf 11476967587) (lf 126458467762276) (lf 11476967587) (lf 11476967587)) (node (lf 53331750395921) (lf 1071975465952804952) (lf 53331750395921) (lf 53331750395921)) (lf 3490135) (lf 100061195714604))) (node (node (node (lf 319495) (lf 1035926877187506228) (lf 319495) (lf 319495)) (node (lf 1499191) (lf 114362363281476) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 98965375320116)) (node (node (lf 10403094675) (lf 1117012567241195584) (lf 10403094675) (lf 10403094675)) (node (lf 869299194036617376) (lf 8781415867995595816972) (lf 869299194036617376) (lf 869299194036617376)) (lf 2023603) (lf 9328951380)) (node (node (lf 88521223397525) (lf 7517012044) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745161) (lf 1071957877524906022) (lf 57730333745161) (lf 57730333745161)) (lf 3326241) (lf 810733701544968220)) (node (node (lf 10847144907794593103878) (lf 1117015860944175200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 186922882998292) (lf 3342703) (lf 14630354988))) (node (node (node (lf 614411) (lf 1144037462734798900) (lf 614411) (lf 614411)) (node (lf 136902151184567) (lf 828743704423596040) (lf 136902151184567) (lf 136902151184567)) (lf 127008828350631) (lf 1116991671687872523)) (node (node (lf 12147990677) (lf 139651399123016) (lf 12147990677) (lf 12147990677)) (node (lf 55530505150531) (lf 101165002719252) (lf 55530505150531) (lf 55530505150531)) (lf 206716307046488) (lf 9060614230)) (node (node (lf 10805829783) (lf 17047437396) (lf 10805829783) (lf 10805829783)) (node (lf 44535388921925) (lf 936857586492899398) (lf 44535388921925) (lf 44535388921925)) (lf 3522869) (lf 1144024266984456220)) (node (node (lf 1342097980609806346) (lf 118756383326216) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 66526963769431) (lf 3383707) (lf 7516897324)))) (node (node (node (node (lf 1204359) (lf 864790090139303988) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 93468823470106) (lf 12819226791) (lf 12819226791)) (lf 53332690001999) (lf 98959536521227)) (node (node (lf 1302663) (lf 119858981945398) (lf 1302663) (lf 1302663)) (node (lf 35738356211743) (lf 936849886690279432) (lf 35738356211743) (lf 35738356211743)) (lf 1958059) (lf 105562176880704)) (node (node (lf 14563942549) (lf 1008916275210747976) (lf 14563942549) (lf 14563942549)) (node (lf 113812943986883) (lf 7674737329858134196246) (lf 113812943986883) (lf 113812943986883)) (lf 3449251) (lf 9060614244)) (node (node (lf 12953329821) (lf 123152819290198) (lf 12953329821) (lf 12953329821)) (node (lf 13893198023) (lf 999906876395864132) (lf 13893198023) (lf 13893198023)) (lf 3440973) (lf 1035913683719208988))) (node (node (node (lf 9463472261) (lf 98961818484788) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 114361021104176) (lf 1466531) (lf 1466531)) (lf 1585320401457315920) (lf 136348770959404)) (node (node (lf 9731940489) (lf 119859653017664) (lf 9731940489) (lf 9731940489)) (node (lf 9371810785588483047582) (lf 7969930263337716285448) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203773452495) (lf 139651399639112)) (node (node (lf 120407060603027) (lf 136347495596108) (lf 120407060603027) (lf 120407060603027)) (node (lf 57730333745223) (lf 891813892027105312) (lf 57730333745223) (lf 57730333745223)) (lf 3277079) (lf 17046790256)) (node (node (lf 12013854883) (lf 126458467844198) (lf 12013854883) (lf 12013854883)) (lf 62128917192721) (lf 3408225) (lf 105558753935404))) (node (node (node (lf 1368199) (lf 1008905279020646452) (lf 1368199) (lf 1368199)) (node (lf 170427993604118) (lf 118760544075846) (lf 170427993604118) (lf 170427993604118)) (lf 57731139018789) (lf 119858847449099)) (node (node (lf 12013723795) (lf 105560633278528) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 936849886958714892) (lf 5033730115) (lf 5033730115)) (lf 135255098540210) (lf 7516880907)) (node (node (lf 86321998758028) (lf 1117019159478976588) (lf 86321998758028) (lf 86321998758028)) (node (lf 7969930299079227113608) (lf 891809490222497840) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3391789) (lf 8264961085922410414108)) (node (node (lf 11879637157) (lf 1117019159478976612) (lf 11879637157) (lf 11879637157)) (lf 52232775721031) (lf 3539313) (lf 136347495530540))) (node (node (node (lf 1663115) (lf 139650057142324) (lf 1663115) (lf 1663115)) (node (lf 12953526453) (lf 7969660047360073564168) (lf 12953526453) (lf 12953526453)) (lf 1108016365720846534) (lf 100064618528822)) (node (node (lf 47832447049751) (lf 109957874352200) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042054213) (lf 7969885233938512265236) (lf 55531042054213) (lf 55531042054213)) (lf 136905708208312) (lf 14630838372)) (node (node (lf 12819095707) (lf 139653009899604) (lf 12819095707) (lf 12819095707)) (node (lf 1495239061920104460) (lf 1071965575314260038) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3350935) (lf 1116978477548535836)) (node (node (lf 1351106279510458404) (lf 90169349013516) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 66526426865737) (lf 126452897726475) (lf 136354072559660)))) (node (node (node (node (lf 1335435) (lf 864790092018352180) (lf 1335435) (lf 1335435)) (node (lf 62126769446957) (lf 91270202834976) (lf 62126769446957) (lf 62126769446957)) (lf 12913153249393488019486) (lf 9328754732)) (node (node (lf 1695903) (lf 139650191360054) (lf 1695903) (lf 1695903)) (node (lf 12953575583) (lf 7231979435594699227144) (lf 12953575583) (lf 12953575583)) (lf 15235375275) (lf 139650862153739)) (node (node (lf 14564139169) (lf 109958679789640) (lf 14564139169) (lf 14564139169)) (node (lf 927851487757353094) (lf 972859989864153110) (lf 927851487757353094) (lf 927851487757353094)) (lf 3178761) (lf 136348770959460)) (node (node (lf 123708011454621) (lf 7517012054) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040845519) (lf 936857581124190278) (lf 16040845519) (lf 16040845519)) (lf 3375445) (lf 1144050655263916060))) (node (node (node (lf 11074117765) (lf 1035926877187440692) (lf 11074117765) (lf 11074117765)) (node (lf 20669964308) (lf 13289062470) (lf 20669964308) (lf 20669964308)) (lf 123710025179345) (lf 864790088797028363)) (node (node (lf 14026940553) (lf 1116998268757901376) (lf 14026940553) (lf 14026940553)) (node (lf 175926223028256) (lf 1071931485487693832) (lf 175926223028256) (lf 175926223028256)) (lf 62129856913457) (lf 136348502523980)) (node (node (lf 8043492070650799079562) (lf 136347495612492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729796874309) (lf 828753601907441700) (lf 57729796874309) (lf 57729796874309)) (lf 3244315) (lf 85767544471580)) (node (node (lf 55528894341157) (lf 17047437424) (lf 55528894341157) (lf 55528894341157)) (lf 1008921229322158224) (lf 3514795) (lf 109956263641132))) (node (node (node (lf 1188989884648439812) (lf 119858847842356) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653869361651925142) (lf 13959495760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 195719848296484) (lf 1008905281906409524)) (node (node (lf 29139004465171) (lf 9150620994035402981440) (lf 29139004465171) (lf 29139004465171)) (node (lf 14161584323) (lf 891789699013197836) (lf 14161584323) (lf 14161584323)) (lf 17114783975) (lf 17046757460)) (node (node (lf 4228128799) (lf 123151745466452) (lf 4228128799) (lf 4228128799)) (node (lf 972891882211803272) (lf 891817192172601406) (lf 972891882211803272) (lf 972891882211803272)) (lf 3522861) (lf 864776897878818844)) (node (node (lf 11879620745) (lf 139654620708964) (lf 11879620745) (lf 11879620745)) (lf 1540282755513507910) (lf 3424633) (lf 123151745450028))) (node (node (node (lf 702640716170477700) (lf 139650057240628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581241) (lf 7305586267904576503816) (lf 1581241) (lf 1581241)) (lf 1108016365720617126) (lf 900825487650652224)) (node (node (lf 12282159251) (lf 119860189904968) (lf 12282159251) (lf 12282159251)) (node (lf 109964384813188) (lf 936830093333495828) (lf 109964384813188) (lf 109964384813188)) (lf 140204310257855) (lf 136354072682616)) (node (node (lf 1318945) (lf 17046470740) (lf 1318945) (lf 1318945)) (node (lf 5436465223) (lf 118759604682840) (lf 5436465223) (lf 5436465223)) (lf 3473729) (lf 139648446398492)) (node (node (lf 4228259887) (lf 111060070252556) (lf 4228259887) (lf 4228259887)) (lf 16711950553) (lf 810733703893778460) (lf 139653009899564))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347495825452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702699) (lf 118757188632596) (lf 11879702699) (lf 11879702699)) (lf 120410684874907) (lf 85770967367708)) (node (node (lf 1187975) (lf 900819986804178998) (lf 1187975) (lf 1187975)) (node (lf 12819194011) (lf 720650714149552136) (lf 12819194011) (lf 12819194011)) (lf 62129454243913) (lf 119859652853771)) (node (node (lf 14563860629) (lf 139651399204936) (lf 14563860629) (lf 14563860629)) (node (lf 1630279) (lf 828753600967917590) (lf 1630279) (lf 1630279)) (lf 140203706269886) (lf 1035951068658057312)) (node (node (lf 10805829789) (lf 17046569044) (lf 10805829789) (lf 10805829789)) (node (lf 6375989319) (lf 891817186803892286) (lf 6375989319) (lf 6375989319)) (lf 3211591) (lf 1008892085149630492))) (node (node (node (lf 7158066364012550996100) (lf 981894682009731124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 118758262374436) (lf 12282405043) (lf 12282405043)) (lf 140202833862815) (lf 14630092811)) (node (node (lf 3288473613) (lf 8265042170506912530496) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117023) (lf 7969876220142187741192) (lf 140200686117023) (lf 140200686117023)) (lf 13503521126143398363182) (lf 109960223293512)) (node (node (lf 972878685320429704) (lf 1117002666804641864) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 44535120453701) (lf 7453376403172240179226) (lf 44535120453701) (lf 44535120453701)) (lf 3244303) (lf 126453166243942)) (node (node (lf 8265006124671624773776) (lf 136347495825494) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 53331750395977) (lf 972891875701358672) (lf 53331750395977) (lf 53331750395977)) (lf 3539285) (lf 1008905279020367916))) (node (node (node (lf 1105927) (lf 119858847711284) (lf 1105927) (lf 1105927)) (node (lf 828761849185206420) (lf 1507432) (lf 828761849185206420) (lf 828761849185206420)) (lf 1013431976446263456) (lf 98965375254580)) (node (node (lf 1543675923) (lf 1116998268757917760) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272048) (lf 7305676342096147333132) (lf 106115624272048) (lf 106115624272048)) (lf 1657386792259289136) (lf 123151745449995)) (node (node (lf 1279039888305635348) (lf 123152819290188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333810761) (lf 972878685722574886) (lf 57730333810761) (lf 57730333810761)) (lf 3522845) (lf 810733699934355484)) (node (node (lf 1368103) (lf 139653009932384) (lf 1368103) (lf 1368103)) (lf 14698569923) (lf 3506533) (lf 1117002666804314156))) (node (node (node (lf 106507) (lf 8486511179185817124916) (lf 106507) (lf 106507)) (node (lf 12416639157) (lf 15972810856) (lf 12416639157) (lf 12416639157)) (lf 57731273252903) (lf 98965107114036)) (node (node (lf 10537312403) (lf 1008916274136842312) (lf 10537312403) (lf 10537312403)) (node (lf 14161633475) (lf 7305631310497920057364) (lf 14161633475) (lf 14161633475)) (lf 206716307046488) (lf 6711590923)) (node (node (lf 6375596055) (lf 14630551636) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 909834889216999492) (lf 14698537163) (lf 14698537163)) (lf 3424565) (lf 900805694092541980)) (node (node (lf 101166882275464) (lf 87970057289736) (lf 101166882275464) (lf 101166882275464)) (lf 48934106603593) (lf 3187075) (lf 17046339628)))) (node (node (node (node (lf 1335429) (lf 9150404814656219037748) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 118757322850326) (lf 11745452199) (lf 11745452199)) (lf 120410617757850) (lf 1116978478555529244)) (node (node (lf 1302667) (lf 100062269702198) (lf 1302667) (lf 1302667)) (node (lf 11946770586) (lf 747672311913824264) (lf 11946770586) (lf 11946770586)) (lf 66527500738633) (lf 105562445217856)) (node (node (lf 14564139159) (lf 119860190117960) (lf 14564139159) (lf 14564139159)) (node (lf 98530627489893313900199942) (lf 972878684648833046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260675) (lf 126452897726564)) (node (node (lf 15100813471) (lf 136354072559702) (lf 15100813471) (lf 15100813471)) (node (lf 14027448519) (lf 7969930296323065118788) (lf 14027448519) (lf 14027448519)) (lf 3162443) (lf 85769423978524))) (node (node (node (lf 4630585349) (lf 9150485879449511854132) (lf 4630585349) (lf 4630585349)) (node (lf 1499315) (lf 111062083518506) (lf 1499315) (lf 1499315)) (lf 1144036915530023070) (lf 7516553227)) (node (node (lf 3288604689) (lf 9150485886046581620800) (lf 3288604689) (lf 3288604689)) (node (lf 17114325167) (lf 8191246156226359771144) (lf 17114325167) (lf 17114325167)) (lf 16040911023) (lf 1117002667811340360)) (node (node (lf 1270031589404983306) (lf 123151745450060) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 48933703852103) (lf 7305658338692754096160) (lf 48933703852103) (lf 48933703852103)) (lf 3227925) (lf 139653412601867)) (node (node (lf 12013838499) (lf 14630649956) (lf 12013838499) (lf 12013838499)) (lf 62127843418129) (lf 3244383) (lf 1116992771199516716))) (node (node (node (lf 581639) (lf 98963563380788) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 118760409858116) (lf 34638307581975) (lf 34638307581975)) (lf 15504007331) (lf 98965106901044)) (node (node (lf 12013707411) (lf 1008911876358930496) (lf 12013707411) (lf 12013707411)) (node (lf 106115221553312) (lf 882806691430170636) (lf 106115221553312) (lf 106115221553312)) (lf 1859795) (lf 126452897726548)) (node (node (lf 88521223397517) (lf 136347495727180) (lf 88521223397517) (lf 88521223397517)) (node (lf 99135754527527676485877828) (lf 7969885243834116915238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3162407) (lf 810733702350274588)) (node (node (lf 15503581351) (lf 139653010030688) (lf 15503581351) (lf 15503581351)) (lf 1531272257522401300) (lf 3441009) (lf 123151745384492))) (node (node (node (lf 1155211) (lf 1035926877187637300) (lf 1155211) (lf 1155211)) (node (lf 1515703) (lf 7231790284410349322248) (lf 1515703) (lf 1515703)) (lf 135805726941383) (lf 1116991672963498036)) (node (node (lf 12147925125) (lf 109956934828104) (lf 12147925125) (lf 12147925125)) (node (lf 55531042021443) (lf 7305793440084505690132) (lf 55531042021443) (lf 55531042021443)) (lf 16712122584) (lf 136348502523990)) (node (node (lf 12819112095) (lf 123152013983828) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921869) (lf 972886383511928902) (lf 44535388921869) (lf 44535388921869)) (lf 3359031) (lf 1008892084881031196)) (node (node (lf 1433771) (lf 9127657480) (lf 1433771) (lf 1433771)) (lf 66526426882121) (lf 85770966892555) (lf 136347495612460)))) (node (node (node (node (lf 1335431) (lf 981890283963154484) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 12349292570) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 105557411594251)) (node (node (lf 1433735) (lf 1008906378532274230) (lf 1433735) (lf 1433735)) (node (lf 1432179319744348190) (lf 972878683709308936) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1663147) (lf 1116998269764829248)) (node (node (lf 14563844233) (lf 9150593976835685220424) (lf 14563844233) (lf 14563844233)) (node (lf 127007083520195) (lf 7969885235038023893014) (lf 127007083520195) (lf 127007083520195)) (lf 3482023) (lf 7517011979)) (node (node (lf 15100813469) (lf 1117015860944044118) (lf 15100813469) (lf 15100813469)) (node (lf 14966972619) (lf 7674755370644922777670) (lf 14966972619) (lf 14966972619)) (lf 3457357) (lf 9150620974244193681436))) (node (node (node (lf 10000343173) (lf 119858847645748) (lf 10000343173) (lf 10000343173)) (node (lf 1466515) (lf 118759067680816) (lf 1466515) (lf 1466515)) (lf 1585320401457315872) (lf 17046011915)) (node (node (lf 10805715085) (lf 1008911876090396736) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 936823496263729160) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 9060401228)) (node (node (lf 14698127515) (lf 123151745466444) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964745) (lf 882793494874718240) (lf 48933166964745) (lf 48933166964745)) (lf 3326231) (lf 139654620831864)) (node (node (lf 1351717) (lf 1117019166055792742) (lf 1351717) (lf 1351717)) (lf 123709085573321) (lf 3440993) (lf 105558888153132))) (node (node (node (lf 1630343) (lf 98962758090804) (lf 1630343) (lf 1630343)) (node (lf 105015642841239) (lf 13288407110) (lf 105015642841239) (lf 105015642841239)) (lf 195720049893444) (lf 1008905279020367879)) (node (node (lf 14161207443) (lf 1116998268758032448) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 101164465848332) (lf 5033746499) (lf 5033746499)) (lf 17114800375) (lf 136348502523988)) (node (node (lf 87971467526284) (lf 136347495825484) (lf 87971467526284) (lf 87971467526284)) (node (lf 936859236700815496) (lf 7969930285327948841008) (lf 936859236700815496) (lf 936859236700815496)) (lf 3440941) (lf 819740900799725596)) (node (node (lf 12416508069) (lf 139653412601956) (lf 12416508069) (lf 12416508069)) (lf 52232775720983) (lf 3252619) (lf 17046274092))) (node (node (node (lf 1155085) (lf 1035926877858742324) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 8191020976244990836744) (lf 12953526453) (lf 12953526453)) (lf 1108016365720846502) (lf 119858982346806)) (node (node (lf 10256632915856606773254) (lf 109958679658568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042086981) (lf 8191246162823429537812) (lf 55531042086981) (lf 55531042086981)) (lf 16711876792) (lf 14630551563)) (node (node (lf 14966579355) (lf 126450683117652) (lf 14966579355) (lf 14966579355)) (node (lf 1495237412451287052) (lf 936859785516154954) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3375425) (lf 85768618541084)) (node (node (lf 1351106279510458380) (lf 96766418878476) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 66526963769417) (lf 9060614155) (lf 17047437356)))) (node (node (node (node (lf 1597579) (lf 9150449850652492824628) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795126800) (lf 12349341728) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123710025195727) (lf 5637505031)) (node (node (lf 1695919) (lf 900825483691229248) (lf 1695919) (lf 1695919)) (node (lf 17114341567) (lf 7305766411889671651336) (lf 17114341567) (lf 17114341567)) (lf 130857051963562) (lf 109960223162440)) (node (node (lf 14564139145) (lf 1117002666804543560) (lf 14564139145) (lf 14564139145)) (node (lf 1035937878814244998) (lf 7453232287984164061210) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3211529) (lf 17046470667)) (node (node (lf 12953329809) (lf 136347495727190) (lf 12953329809) (lf 12953329809)) (node (lf 1712209) (lf 972886378143219782) (lf 1712209) (lf 1712209)) (lf 3391829) (lf 98961147199532))) (node (node (node (lf 13221601413) (lf 98963563315252) (lf 13221601413) (lf 13221601413)) (node (lf 169328347742228) (lf 13557497930) (lf 169328347742228) (lf 169328347742228)) (lf 123710025113761) (lf 900818890580885556)) (node (node (lf 11879587985) (lf 139650862317632) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047604256) (lf 7453178237092054122508) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 62129856716849) (lf 9060401236)) (node (node (lf 1286173) (lf 14630551628) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 855785095276511268) (lf 44535120437257) (lf 44535120437257)) (lf 3277083) (lf 85768618213404)) (node (node (lf 55528894275589) (lf 139654621511800) (lf 55528894275589) (lf 55528894275589)) (lf 114912791167120) (lf 3539297) (lf 109956800512044))) (node (node (node (lf 1188989885118226438) (lf 119858847940660) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 9076626847213796245654) (lf 122060286967896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603338648727093284) (lf 98965107015732)) (node (node (lf 46732801122323) (lf 1116998268758130752) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235326147) (lf 936825695286984716) (lf 15235326147) (lf 15235326147)) (lf 17114783927) (lf 17046339595)) (node (node (lf 6375612447) (lf 6711590996) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 909831590682116158) (lf 1663051) (lf 1663051)) (lf 3178801) (lf 9150449837458353291292)) (node (node (lf 12416589961) (lf 1117019159479058534) (lf 12416589961) (lf 12416589961)) (lf 1540282755513507862) (lf 3449251) (lf 6711574572))) (node (node (node (lf 79174300680324) (lf 1144050656874528820) (lf 79174300680324) (lf 79174300680324)) (node (lf 16711688377) (lf 7969669054559328321544) (lf 16711688377) (lf 16711688377)) (lf 62129454243941) (lf 105562176585792)) (node (node (lf 12282224791) (lf 1008916274136924232) (lf 12282224791) (lf 12282224791)) (node (lf 109964384813188) (lf 972858890352525332) (lf 109964384813188) (lf 109964384813188)) (lf 140203773386943) (lf 17047437447)) (node (node (lf 53330676293661) (lf 126451354222676) (lf 53330676293661) (lf 53330676293661)) (node (lf 6376005711) (lf 122058139566174) (lf 6376005711) (lf 6376005711)) (lf 3506497) (lf 85768618557468)) (node (node (lf 7449485359) (lf 114358605185036) (lf 7449485359) (lf 7449485359)) (lf 16711885001) (lf 819740903148535836) (lf 126450683117612))))) (node (node (node (node (node (lf 1106053) (lf 17046569004) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 9932963860) (lf 11879702695) (lf 11879702695)) (lf 122060489244874) (lf 85768618082311)) (node (node (lf 1302673) (lf 100061330178102) (lf 1302673) (lf 1302673)) (node (lf 12752142506) (lf 828753600028393480) (lf 12752142506) (lf 12752142506)) (lf 66527500755017) (lf 1008911878707740736)) (node (node (lf 10805764233) (lf 1008926176720977992) (lf 10805764233) (lf 10805764233)) (node (lf 47834058006599) (lf 7305658333195195957270) (lf 47834058006599) (lf 47834058006599)) (lf 1148553160883421374) (lf 1035951066443415563)) (node (node (lf 106113677910173) (lf 139654620708948) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449731143) (lf 7674737355146901635140) (lf 7449731143) (lf 7449731143)) (lf 3227975) (lf 1008892085954936860))) (node (node (node (lf 872488965) (lf 8265042163909842763828) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 12349390886) (lf 1482931) (lf 1482931)) (lf 140202699612367) (lf 123154362794028)) (node (node (lf 2214731785) (lf 900825485301841984) (lf 2214731785) (lf 2214731785)) (node (lf 12819292335) (lf 882780300735184904) (lf 12819292335) (lf 12819292335)) (lf 1648378493358686254) (lf 109957874253835)) (node (node (lf 972878685320413320) (lf 139651399417928) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 48933166964805) (lf 891797395594592282) (lf 48933166964805) (lf 48933166964805)) (lf 3260687) (lf 1117019160485757030)) (node (node (lf 2617548835) (lf 139654620708950) (lf 2617548835) (lf 2617548835)) (node (lf 62127843418185) (lf 8781623070961850581072) (lf 62127843418185) (lf 62127843418185)) (lf 3359063) (lf 98962757812268))) (node (node (node (lf 73735) (lf 1008905279020630068) (lf 73735) (lf 73735)) (node (lf 99517749035156) (lf 15973417070) (lf 99517749035156) (lf 99517749035156)) (lf 123709555343520) (lf 98965106884660)) (node (node (lf 1812127763) (lf 119859653148736) (lf 1812127763) (lf 1812127763)) (node (lf 106115624272032) (lf 7453250294686092181516) (lf 106115624272032) (lf 106115624272032)) (lf 2023651) (lf 9060515924)) (node (node (lf 1279039888305635340) (lf 1117015860944044108) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852041) (lf 999900283486847014) (lf 48933703852041) (lf 48933703852041)) (lf 3178785) (lf 810733700471226396)) (node (node (lf 56628540137507) (lf 1035951067114553440) (lf 56628540137507) (lf 56628540137507)) (lf 14698569875) (lf 3539301) (lf 139651399090220))) (node (node (node (lf 221195) (lf 1008905280094470196) (lf 221195) (lf 221195)) (node (lf 12953526455) (lf 5534689829625983565832) (lf 12953526455) (lf 12953526455)) (lf 61029808136231) (lf 98963563118603)) (node (node (lf 12147925139) (lf 109957874286664) (lf 12147925139) (lf 12147925139)) (node (lf 8338874188302428700867) (lf 7305658332095684329492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 25233924200) (lf 126452897726550)) (node (node (lf 6375858207) (lf 14630649940) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 936856486981271620) (lf 14698504387) (lf 14698504387)) (lf 3473717) (lf 900805694897848348)) (node (node (lf 101166882259080) (lf 12349145096) (lf 101166882259080) (lf 101166882259080)) (lf 66526426882133) (lf 3219847) (lf 14630436908)))) (node (node (node (node (lf 1597573) (lf 7379562419573154644020) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 10067181590) (lf 12819226795) (lf 12819226795)) (lf 999919527894007962) (lf 139648446816284)) (node (node (lf 1433739) (lf 100063075008566) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 882806691161735176) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 1035933476472012864)) (node (node (lf 10805747849) (lf 1117012567778066504) (lf 10805747849) (lf 10805747849)) (node (lf 98531217785703672605851654) (lf 999900282413105174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3293443) (lf 126450683117579)) (node (node (lf 123708011454623) (lf 17047437398) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966989007) (lf 936856481612562500) (lf 14966989007) (lf 14966989007)) (lf 3244363) (lf 1116978477548732444))) (node (node (node (lf 2483200005) (lf 1144024268595068980) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 12349472816) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 136348502523948)) (node (node (lf 5436088337) (lf 1116998268757835840) (lf 5436088337) (lf 5436088337)) (node (lf 17114325151) (lf 891787499989942280) (lf 17114325151) (lf 17114325151)) (lf 17114718415) (lf 1117002668079775816)) (node (node (lf 10671595675) (lf 6711574604) (lf 10671595675) (lf 10671595675)) (node (lf 57729796874311) (lf 7674638256163890004000) (lf 57729796874311) (lf 57729796874311)) (lf 3162391) (lf 136348502524016)) (node (node (lf 15235063971) (lf 136354072559716) (lf 15235063971) (lf 15235063971)) (lf 62128917192777) (lf 3318163) (lf 900825483422728236))) (node (node (node (lf 1122439) (lf 1116991671688134708) (lf 1122439) (lf 1122439)) (node (lf 170428463505446) (lf 13154189380) (lf 170428463505446) (lf 170428463505446)) (lf 1859779) (lf 98961818288139)) (node (node (lf 14161191059) (lf 9150593972437638709312) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 891813890684928012) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 126450682986507)) (node (node (lf 87971467575444) (lf 17046470732) (lf 87971467575444) (lf 87971467575444)) (node (lf 110514274869385) (lf 936839988938145830) (lf 110514274869385) (lf 110514274869385)) (lf 3309863) (lf 9150395794262824747036)) (node (node (lf 15503646887) (lf 1144050659827318880) (lf 15503646887) (lf 15503646887)) (lf 186922681532436) (lf 3457393) (lf 6711509036))) (node (node (node (lf 1269899) (lf 98963563511860) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 7305577260705321746440) (lf 16711622839) (lf 16711622839)) (lf 135805726941351) (lf 139650057429044)) (node (node (lf 810733704834072708) (lf 119860189888584) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 46734412161093) (lf 882786897804951572) (lf 46734412161093) (lf 46734412161093)) (lf 16712122552) (lf 17046757462)) (node (node (lf 14966595743) (lf 123152819290196) (lf 14966595743) (lf 14966595743)) (node (lf 42336231399437) (lf 999907981276201030) (lf 42336231399437) (lf 42336231399437)) (lf 3522871) (lf 85768618475548)) (node (node (lf 1400995) (lf 81373255860236) (lf 1400995) (lf 1400995)) (lf 53332287332425) (lf 9060401163) (lf 14630551596)))) (node (node (node (node (lf 1597575) (lf 8265006135112823734324) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 111061009776666) (lf 1450033) (lf 1450033)) (lf 1576312652513853470) (lf 109960223064108)) (node (node (lf 1695879) (lf 119858982060086) (lf 1695879) (lf 1695879)) (node (lf 12953575607) (lf 999900281473581064) (lf 12953575607) (lf 12953575607)) (lf 16040878251) (lf 1116998270033264704)) (node (node (lf 14564139157) (lf 1144037464076976200) (lf 14564139157) (lf 14564139157)) (node (lf 127007486189767) (lf 891795196571336726) (lf 127007486189767) (lf 127007486189767)) (lf 3514795) (lf 9329049700)) (node (node (lf 106113677893777) (lf 139653009899606) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966972615) (lf 8191264204709729747014) (lf 14966972615) (lf 14966972615)) (lf 3490125) (lf 1116978477548830748))) (node (node (node (lf 11074084997) (lf 1008905279020564532) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 11812012080) (lf 1482805) (lf 1482805)) (lf 1585320401457250336) (lf 819754097288069172)) (node (node (lf 11879456909) (lf 105559827841088) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 972852293282758664) (lf 35738356162593) (lf 35738356162593)) (lf 1144045712428351662) (lf 6711509003)) (node (node (lf 14698143899) (lf 6711590988) (lf 14698143899) (lf 14698143899)) (node (lf 57729259986953) (lf 891800694129475616) (lf 57729259986953) (lf 57729259986953)) (lf 3162395) (lf 139654620864632)) (node (node (lf 29140078338083) (lf 139653413552230) (lf 29140078338083) (lf 29140078338083)) (lf 123709085524113) (lf 3473761) (lf 1116998268757737516))) (node (node (node (lf 1188959098322862084) (lf 98963563397172) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7010591510958326464662) (lf 13556842570) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 195720049893412) (lf 1008905281637974068)) (node (node (lf 14161240211) (lf 139650862448704) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 882782499758440460) (lf 13356277955) (lf 13356277955)) (lf 16712130791) (lf 136347495596043)) (node (node (lf 2214846491) (lf 139654620708940) (lf 2214846491) (lf 2214846491)) (node (lf 972888033719779464) (lf 972874283515314224) (lf 972888033719779464) (lf 972888033719779464)) (lf 3457325) (lf 7379562406379015110684)) (node (node (lf 11208532105) (lf 136347495825508) (lf 11208532105) (lf 11208532105)) (lf 48934106488855) (lf 3375481) (lf 5772050476))) (node (node (node (lf 42333143965709) (lf 9150620987438333214772) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515701) (lf 666607518621007880) (lf 1515701) (lf 1515701)) (lf 1071983720075411622) (lf 1008906381149601846)) (node (node (lf 10256777031044682629126) (lf 1117002666804412488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505150469) (lf 891794097059708948) (lf 55530505150469) (lf 55530505150469)) (lf 140204310388959) (lf 126458468032614)) (node (node (lf 12819095703) (lf 7517012052) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 114361558171728) (lf 1695823) (lf 1695823)) (lf 3408193) (lf 85769423847452)) (node (node (lf 1351104630041640972) (lf 12349177868) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 136904298930377) (lf 136348502523915) (lf 123152013983788)))) (node (node (node (node (lf 1335443) (lf 900818886621462580) (lf 1335443) (lf 1335443)) (node (lf 12953460911) (lf 108862389141536) (lf 12953460911) (lf 12953460911)) (lf 140202833862875) (lf 5637505035)) (node (node (lf 7600842271574581133446) (lf 900825484228100160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691372703) (lf 855758702970912776) (lf 106115691372703) (lf 106115691372703)) (lf 1957999) (lf 109956800512011)) (node (node (lf 828750302433935496) (lf 139651399319624) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1035941177416278150) (lf 7453250302382673575962) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3227913) (lf 17046790244)) (node (node (lf 15100813457) (lf 17046470742) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434573) (lf 999907975907491910) (lf 62127843434573) (lf 62127843434573)) (lf 3424597) (lf 98961684070444))) (node (node (node (lf 11074183301) (lf 1116991671688069172) (lf 11074183301) (lf 11074183301)) (node (lf 169328347742228) (lf 13960151120) (lf 169328347742228) (lf 169328347742228)) (lf 123709958062288) (lf 900818886352863243)) (node (node (lf 14027071633) (lf 119859653034048) (lf 14027071633) (lf 14027071633)) (node (lf 175926222913568) (lf 7674566187574735667212) (lf 175926222913568) (lf 175926222913568)) (lf 62129454063665) (lf 14630838356)) (node (node (lf 18143888236565) (lf 14630649932) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333745221) (lf 101166076461092) (lf 57730333745221) (lf 57730333745221)) (lf 3391773) (lf 85769423519772)) (node (node (lf 12148056227) (lf 1035951066443448416) (lf 12148056227) (lf 12148056227)) (lf 123159329751184) (lf 3391845) (lf 109956934729772))) (node (node (node (lf 1187977) (lf 1117012566435889204) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 14496366680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 98962757812235)) (node (node (lf 46732801187861) (lf 139650862547008) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624729795) (lf 5903633724897170210836) (lf 13624729795) (lf 13624729795)) (lf 16577781943) (lf 14630838358)) (node (node (lf 2080595991) (lf 7516897364) (lf 2080595991) (lf 2080595991)) (node (lf 12175202411205714526218) (lf 999903583229689918) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3309873) (lf 900805693153017884)) (node (node (lf 828759099600830600) (lf 139653412683878) (lf 828759099600830600) (lf 828759099600830600)) (lf 1540279456911376406) (lf 3473785) (lf 126450682986540))) (node (node (node (lf 85771571798154) (lf 7379562420672666271798) (lf 85771571798154) (lf 85771571798154)) (node (lf 16711688377) (lf 675614717875765256) (lf 16711688377) (lf 16711688377)) (lf 66527500755045) (lf 105562176651328)) (node (node (lf 819742003734659206) (lf 1035937872303800392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 109964384813188) (lf 999880488116797460) (lf 109964384813188) (lf 109964384813188)) (lf 140204243271902) (lf 17047437323)) (node (node (lf 53330676293649) (lf 1117019159478976596) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449747535) (lf 130854232637544) (lf 7449747535) (lf 7449747535)) (lf 3522881) (lf 85769423863836)) (node (node (lf 4228243495) (lf 9396092940) (lf 4228243495) (lf 4228243495)) (lf 136354476007624) (lf 864776899422322716) (lf 136347495727148))))) (node (node (node (node (node (lf 1138821) (lf 139654620708908) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 91269531746326) (lf 12819243183) (lf 12819243183)) (lf 122060489244826) (lf 85770967482396)) (node (node (lf 1433745) (lf 119858981929014) (lf 1433745) (lf 1433745)) (node (lf 12752142490) (lf 7231871349203642138632) (lf 12752142490) (lf 12752142490)) (lf 66528037642341) (lf 105562176782400)) (node (node (lf 12416458903) (lf 119860190019656) (lf 12416458903) (lf 12416458903)) (node (lf 56630687899719) (lf 7969741119849947774998) (lf 56630687899719) (lf 56630687899719)) (lf 3195139) (lf 1117015861950873696)) (node (node (lf 123705863954589) (lf 14630551638) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449862223) (lf 7969885260326791331908) (lf 7449862223) (lf 7449862223)) (lf 3293511) (lf 9150593952646429409308))) (node (node (node (lf 1409359877) (lf 900818888232075316) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 118758396592166) (lf 12148170915) (lf 12148170915)) (lf 140202699612319) (lf 123151745122315)) (node (node (lf 3288473609) (lf 8486403099391829803072) (lf 3288473609) (lf 3288473609)) (node (lf 12819292319) (lf 7674737322161552801800) (lf 12819292319) (lf 12819292319)) (lf 17114718439) (lf 1035937872303685643)) (node (node (lf 1269787) (lf 1144050658216706120) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 7674755346455666966554) (lf 57729259987013) (lf 57729259987013)) (lf 3293455) (lf 1117019159478976523)) (node (node (lf 11208532131) (lf 1117015867520909408) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192781) (lf 999913473465630800) (lf 62128917192781) (lf 62128917192781)) (lf 3424599) (lf 1116991671687872556))) (node (node (node (lf 188423) (lf 98962758074420) (lf 188423) (lf 188423)) (node (lf 101167217803412) (lf 118760007204926) (lf 101167217803412) (lf 101167217803412)) (lf 1892579) (lf 98961684070411)) (node (node (lf 10134659219) (lf 1035947773948379200) (lf 10134659219) (lf 10134659219)) (node (lf 106115624206496) (lf 7674611223571009454092) (lf 106115624206496) (lf 106115624206496)) (lf 2023635) (lf 6711574539)) (node (node (lf 1279039888305586188) (lf 126450683117644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729796874249) (lf 101166210678822) (lf 57729796874249) (lf 57729796874249)) (lf 3244321) (lf 810733700605444124)) (node (node (lf 56628540203047) (lf 9150621011627589025888) (lf 56628540203047) (lf 56628540203047)) (lf 186922882998340) (lf 3285391) (lf 5637767212))) (node (node (node (lf 352267) (lf 9150593965840568942644) (lf 352267) (lf 352267)) (node (lf 12953526455) (lf 5903624711100845686792) (lf 12953526455) (lf 12953526455)) (lf 131407143526599) (lf 1116991672695062580)) (node (node (lf 10537312389) (lf 1117002666804346952) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 891813891221798932) (lf 1613893) (lf 1613893)) (lf 25233924184) (lf 126450683002891)) (node (node (lf 10805829787) (lf 136354072559700) (lf 10805829787) (lf 10805829787)) (node (lf 981897982089117834) (lf 107764488405060) (lf 981897982089117834) (lf 981897982089117834)) (lf 3506485) (lf 9150485866255372320796)) (node (node (lf 1400875) (lf 108860778528776) (lf 1400875) (lf 1400875)) (lf 53332287348809) (lf 3416479) (lf 123151745466412)))) (node (node (node (node (lf 1138823) (lf 864790089602433076) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 130851950936086) (lf 16040452267) (lf 16040452267)) (lf 1826911) (lf 98965106622508)) (node (node (lf 1695883) (lf 1116992771199762486) (lf 1695883) (lf 1695883)) (node (lf 35738356211759) (lf 891813890416492552) (lf 35738356211759) (lf 35738356211759)) (lf 1958091) (lf 1035933474257109003)) (node (node (lf 12416458901) (lf 139652608098376) (lf 12416458901) (lf 12416458901)) (node (lf 98531217821735768159698950) (lf 101165136936982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3318163) (lf 126453166162020)) (node (node (lf 10805813393) (lf 123152013983830) (lf 10805813393) (lf 10805813393)) (node (lf 16040730831) (lf 972885278631592004) (lf 16040730831) (lf 16040730831)) (lf 3391821) (lf 139648446529564))) (node (node (node (lf 4630683653) (lf 98961684267060) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 107763951239216) (lf 12282388627) (lf 12282388627)) (lf 53332689952801) (lf 136347495268363)) (node (node (lf 5436219409) (lf 105558888316992) (lf 5436219409) (lf 5436219409)) (node (lf 140200551833775) (lf 909801898499457032) (lf 140200551833775) (lf 140200551833775)) (lf 17114718383) (lf 139651399606344)) (node (node (lf 10537361555) (lf 7516880972) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453641) (lf 8781442900588476366880) (lf 44535120453641) (lf 44535120453641)) (lf 3227927) (lf 136348770959472)) (node (node (lf 11476983971) (lf 17047437412) (lf 11476983971) (lf 11476983971)) (lf 53331750363153) (lf 3342687) (lf 105558217064492))) (node (node (node (lf 1237127) (lf 139650057011252) (lf 1237127) (lf 1237127)) (node (lf 170428463505430) (lf 130855037943876) (lf 170428463505430) (lf 170428463505430)) (lf 1859747) (lf 119858848129076)) (node (node (lf 10403111059) (lf 1035933474257403968) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 909828289194442764) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 9060614228)) (node (node (lf 87971467575436) (lf 126451354222668) (lf 87971467575436) (lf 87971467575436)) (node (lf 119311039013063) (lf 7674755355251759988778) (lf 119311039013063) (lf 119311039013063)) (lf 3309867) (lf 819740899725983772)) (node (node (lf 8486322024707295297670) (lf 126451354222692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1531272257522401300) (lf 3482023) (lf 7516815404))) (node (node (node (lf 1400971) (lf 1116991671688265780) (lf 1400971) (lf 1400971)) (node (lf 16711622839) (lf 7674512142180183867400) (lf 16711622839) (lf 16711622839)) (lf 135805189808295) (lf 139650056749067)) (node (node (lf 1237015) (lf 1008916274136907848) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 7674737328758622568468) (lf 55530505183301) (lf 55530505183301)) (lf 136905708208312) (lf 14630551559)) (node (node (lf 10671579287) (lf 1117015860944044116) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 108864000032838) (lf 44535388872717) (lf 44535388872717)) (lf 3309887) (lf 85769423781916)) (node (node (lf 26941055082509) (lf 87970325725196) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769429) (lf 14630838283) (lf 14630649900)))) (node (node (node (node (lf 1204363) (lf 864790091213045812) (lf 1204363) (lf 1204363)) (node (lf 62126769446959) (lf 118757591285786) (lf 62126769446959) (lf 62126769446959)) (lf 1576312652513787934) (lf 5100634123)) (node (node (lf 1433759) (lf 1116992771199893558) (lf 1433759) (lf 1433759)) (node (lf 12953575599) (lf 101164197412872) (lf 12953575599) (lf 12953575599)) (lf 16040681643) (lf 139650862735424)) (node (node (lf 14563942537) (lf 1035937872303915080) (lf 14563942537) (lf 14563942537)) (node (lf 127007486173379) (lf 936831192845123606) (lf 127007486173379) (lf 127007486173379)) (lf 3547567) (lf 136348502524004)) (node (node (lf 123705863938193) (lf 126450683117654) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714439) (lf 7969930297422576746566) (lf 16040714439) (lf 16040714439)) (lf 3539277) (lf 139648446627868))) (node (node (node (lf 10000375941) (lf 98962758008884) (lf 10000375941) (lf 10000375941)) (node (lf 20669964324) (lf 13154844740) (lf 20669964324) (lf 20669964324)) (lf 1585320401054597152) (lf 864790093561856052)) (node (node (lf 14026940557) (lf 105560633147456) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028272) (lf 999873891047030792) (lf 175926223028272) (lf 175926223028272)) (lf 62129856913489) (lf 126450682920971)) (node (node (lf 14698111123) (lf 7516897356) (lf 14698111123) (lf 14698111123)) (node (lf 48933703852101) (lf 8781587015776552484896) (lf 48933703852101) (lf 48933703852101)) (lf 3195163) (lf 85767007600668)) (node (node (lf 55528894275619) (lf 136354072559728) (lf 55528894275619) (lf 55528894275619)) (lf 123159329751240) (lf 3490145) (lf 139650862153772))) (node (node (node (lf 9740205138888510980100) (lf 1116991671688151092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 118761215164496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603338648727093284) (lf 1008905279020367883)) (node (node (lf 1220629) (lf 1035933474928508992) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 7674737324360576057356) (lf 13624713411) (lf 13624713411)) (lf 16712130743) (lf 17046339591)) (node (node (lf 2214846487) (lf 14630436948) (lf 2214846487) (lf 2214846487)) (node (lf 972891882211819656) (lf 8781623053369664536624) (lf 972891882211819656) (lf 972891882211819656)) (lf 3506477) (lf 864776897073512476)) (node (node (lf 12416589991) (lf 17046569060) (lf 12416589991) (lf 12416589991)) (lf 52232641372183) (lf 3408249) (lf 14630420524))) (node (node (node (lf 42334217805837) (lf 1116991671688364084) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 5903633718300100444168) (lf 16711622837) (lf 16711622837)) (lf 1108012517094375590) (lf 1116992772206690358)) (node (node (lf 10256777044239291965446) (lf 139651399188552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13423386818) (lf 909808495569223700) (lf 13423386818) (lf 13423386818)) (lf 140204310388927) (lf 126458467762187)) (node (node (lf 14966841503) (lf 136347495727188) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 999917876880851032) (lf 5436465227) (lf 5436465227)) (lf 3440961) (lf 1116978477548601372)) (node (node (lf 1351106279510409228) (lf 107761535320076) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 15101272265) (lf 85764859985931) (lf 1117015860944044076)))) (node (node (node (node (lf 1597587) (lf 900818887158333492) (lf 1597587) (lf 1597587)) (node (lf 12953460881) (lf 10738270240) (lf 12953460881) (lf 12953460881)) (lf 123710025195679) (lf 9328820268)) (node (node (lf 1187857) (lf 900825484362317888) (lf 1187857) (lf 1187857)) (node (lf 140200686117047) (lf 7305793433487435923464) (lf 140200686117047) (lf 140200686117047)) (lf 62129856897103) (lf 119860189790215)) (node (node (lf 972865490509791368) (lf 1035937872975020104) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1035941177349128326) (lf 7453277323980437848090) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3260681) (lf 126452897808486)) (node (node (lf 15101075617) (lf 126451354222678) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412361) (lf 1071965570348154950) (lf 53331750412361) (lf 53331750412361)) (lf 3473749) (lf 98961818288172))) (node (node (node (lf 13221666949) (lf 139650056945716) (lf 13221666949) (lf 13221666949)) (node (lf 101167217918116) (lf 14497022040) (lf 101167217918116) (lf 101167217918116)) (lf 123709958062240) (lf 98965106819124)) (node (node (lf 14027202705) (lf 1008911876090413120) (lf 14027202705) (lf 14027202705)) (node (lf 106115691389089) (lf 6272640659568023879692) (lf 106115691389089) (lf 106115691389089)) (lf 1657386792662138960) (lf 14630420491)) (node (node (lf 18143888236557) (lf 136354072559692) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166948361) (lf 891813892429758502) (lf 48933166948361) (lf 48933166948361)) (lf 3440925) (lf 1116978477548273692)) (node (node (lf 12148056197) (lf 123152819322976) (lf 12148056197) (lf 12148056197)) (lf 1008921229322158224) (lf 3424613) (lf 119860189790252))) (node (node (node (lf 1646729) (lf 139652607934516) (lf 1646729) (lf 1646729)) (node (lf 106115288719541) (lf 130856380121176) (lf 106115288719541) (lf 106115288719541)) (lf 61029942616135) (lf 1035926879402246196)) (node (node (lf 46732801122309) (lf 109956800544840) (lf 46732801122309) (lf 46732801122309)) (node (lf 14161600707) (lf 828744804740546580) (lf 14161600707) (lf 14161600707)) (lf 1144050661371723958) (lf 123154362794070)) (node (node (lf 4228112411) (lf 136347495612500) (lf 4228112411) (lf 4228112411)) (node (lf 1486230763019452426) (lf 104465953521726) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3375413) (lf 981894680399118364)) (node (node (lf 96768164659336) (lf 1144050660229972070) (lf 96768164659336) (lf 96768164659336)) (lf 1777753) (lf 3506553) (lf 7516880940))) (node (node (node (lf 85771370446980) (lf 864791189650931766) (lf 85771370446980) (lf 85771370446980)) (node (lf 2039993) (lf 693629116385280008) (lf 2039993) (lf 2039993)) (lf 57731273498697) (lf 105562176667712)) (node (node (lf 10805764245) (lf 109958679674952) (lf 10805764245) (lf 10805764245)) (node (lf 13222035588) (lf 720658410730946582) (lf 13222035588) (lf 13222035588)) (lf 140204243271870) (lf 123154362826848)) (node (node (lf 10625612834976808796176) (lf 139653412601940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5302214727) (lf 7305793463174249873470) (lf 5302214727) (lf 5302214727)) (lf 3547567) (lf 1116978477548617756)) (node (node (lf 7449468967) (lf 12349243412) (lf 7449468967) (lf 7449468967)) (lf 122610245066955) (lf 85770967351324) (lf 126451354222636))))))
set_option maxRecDepth 524288 in
private def p17378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247a48cc481090a11f448c4bb197621392621c4c10a261772620c367093530fe037820d013930f6283851a8103011c040412982ba04a2020c041004530ee22484dd09a130e60b780cf01f930de05a807a8aef158c2bb4c35887e11041fb83ba97f70b2c5fd844498670f841e44c318b7a1152617c27b09e530b607482409857135c2764c2985ce0f1a613c20d05610c0605b83bc85ef0bdc0068300984b02dc03d4c238ad208da610c2250515307e2de8452983b018c0338628983709cc123472b826605422f8c5f10e55306660983c8982f06641624c15886e0f042734c138b422e4e2ef84e68e4f175c273472187d2139a382c4c708091bde09984068d9b139c35bcbef0571061e0cb818701391a9e1ef84e68c5308640f945f18c521c1437b841d0d4e102420284c70a0213f40b882130c521c142f8806100d2018c03384ad013a124456280b717261102353c7210d6e1b343148705083a1a9c373c48f09f91a9e3148705083a01a403184d30dce1c9c1f284e70bae162c1b8839b074a10f41fb86a69823121c271470d851a0ae2347c115029918a639086290d6e19860348063182118a638685970ab2018c033862903ea07cc0d981b9043219843478271178d14fe5ca853e98230e9c1b84c0f89f20a1a600c06500c62e860bd8144972b17642734b9380d602cc04e45d18ba2015a15ac3f70885015615a815900a9113e2278c0086f30de41bd838317250de65d083791729119e233846b09a13036103822096b70b8416f84d08a970cd423180590a960722584cb0916b5302e12e82f89813088c11f45738ae60ada603cc07056105a602781688bcb02842f24c0784560a2a602c29901392fee103817717f5300e06380fc827f009409f80548a730e6429c4bfd872a0c725f9c44708ed2f265f081808bcf0e5418c453989f614e22f2c0250b59178e1c583188bb708dc2b08575056d174e16a82f88a8b14842a24539842612d2094c0f50a7204a22e7c2d5063d17261c5831e8b8f13ec10982b085b70074068824103810b6628e805a84bb0b6c16c84d084ab0954264825c8a9b153418645c18702171a2dfc05317f916e61a28bc880b3011402c4057808a015a094c065025104ae032812a861b012c186430b80960c2a187c04b061d03d602380f481ef011c07b435d80d20d720f4c06703d10d7e034835e8b4f176c2d3458f8bb616fa2c5c5e70b1d15462f385508a7b179c29e45098ba61422295c5d30a5514862f185208aff178c2c5457d8afe15f22b4c57f0ad115662bf85588a8715fc2a145b78b7216da2d4c5b90b5116862dc85a08b2b16e42ca45898b7216222a0c5b90a81164e2e785928b5f173c2e045718ae21722286c5710b5d141e2f2850680071434001450b8a16000a284c5090005141e283800280ab0294022805486cf01c41b3407f80d601fa03dc06b00f5073e02881ce81fb013c07e407980d601e203ec06b00f904e603681388637014c18d431d80a60c725e1c2dd178506be02881ae8a8f151c0bf405597e60152600c44d00452ffe2b285558b9e15522d6c04500a90c7e029831e8adf16b42b74b41898e1402584cb4104962c2229ac5e30a6905a60b4809c839301240e44bfd817e0e2c04e4bfb817e0e3404e4bf9843a02722e8c5810a31160e2e8857f0afa0af229bc5370b05149613582568103020429280f48a5314a404045218a42020202dc04500b52fde022856c8a7314bc29c454f8b5a153a5facbef05792fce5f0817e83df01ac05a81ee97e3067c2224bef8bb215da28ac5150b412fb61e084328bb3176c2ec45278a4e02022cdc5e70b352fae23e8bb497d30e3c04e45878162161a5f0c5470a3b174c28e45cd846e156e5f084e48437156c10d41ef807201e2051c0a303de086a2c3c06b006201e2019c03100660542291c523010116162e985848a9b15342d685868b8f0b4c1eb830e8abb01c41c4809c81e703cc040452f8ba614ba292c52f0ba6148a079c5250a6203ca287c50f0ab914b62f1852c8adb0154040856d0a3114ee2e3853a8a9717342a545378bca14da2c0c5e30b0115162a28180815702ac0bf80810ada15122e6c5e30a31156e040855b0adb178c29045138a26173228bc5170ad92f9e0e1824c97cb134c5f1c27b09d9145628a85de97c3175c2b0c5e70ac114462ec85110aee0ada5efc30707b12f761118240835b06b401145e98572093c2b9c5730ad717a42b54bdb82f60ae25ecc27b09dd16762ed859c97af134c27f4bd5833211122d2c5e90b492f4e29f85638bb6158a5e8c431078317642ed85b2876f0edc04483c0979f0f8c1e341ab835606a41454bcd85360a1a5dbc2dd176d2526138823e928f251c4a4847b090e25424a4c95308fa253a4a3c94b129212044a34bcb97962ac41968aa897972f245598331154d2f261a1832b15590c6602983188a63171c2984bc7844a08fa5e2c08f012a008a0d6c1ab035a13425e1c05307220c62278c4d509e12f06041809103452efe1fa84f2977b134c2774bbb812e068a5dcc0bb04412ede038839106cd2ed62728bb388aa2ec62eb85bd8bce16f24c8c3b3076a02724aec95d12da0f944c8495d87d20fbc4ae420b8432130a0d7c1af0416073a1a5c3e707460d2a5d7cbaf07d20fac4514baf913e0fcc45f4bad843207c25d5c3a5075a25121a5c3070695) (ReplayFast.packedGroup 6 0xe7c09d81fd068e0504029842f15b116a60ab8a8087b30f642d48b92885f020c002807881e710bc07943b980a601344f383b9153d279e5458aa506462aca1dccaa706722ab21cfc9e71526014c026839f07722a3a1cfc9e7073e014c0268a6b022a29b2535c39f1526279c5354a8b865a32aa535ca8b009a0c9c08a8a6a9517013408a8a74950f2a24543832715152a065e485ac93cf2bac1a08af113ce2a040298af493cf2a4c4f34a6994d22e12575c05315262bc45b0839f022a2baa4f3c05313cd2bc6549805313ce0e7c5498329066a04545764a9386420be2540c115073d14ce13f83fc883314cc28684188a2b14541e34a7186620cf454f439f80a601341cf8a8114da29c41988a7495030e7c540833506662bea540c05315e20d2457a439f873e29cc0298a931502103c190809501062bca549c40f064202540418a9315e7043c21f83be9527014c0268a8f15260cc454b4a6794ce2e1c1a48b8894cf0cfc5334a9586520cd41998b8e94e7014c0268a730b722bcc54a8aa695e70cc41998ab294e729cc57c8a9494e7014c0268bcb15690e7e1cf8a7315e618845b6c33315f30cd41978ba295e70e7c53980530c4211e2577c09501060eea573c72d04321a4a54ac05308f129ce1cf8053009a18845e58aad00a601345e58ab500a601345e5832b156529be0288ae694032ab41928aa48c43020c1908095077517ce5548aa3064e2ad22adc051009a324a21dc55b04710ebe374867f043218821cfc3af087601341cf85f30872045454a45f388760e7c2f98a01009a045454b4a65826608ac1434a01809a0cb450045f3873e299421d439f875e10ec2f9832906820cec1738053073e10e45ce439f80a604541cf45f3875e10ec02985f3087204545378b69066a2dd2537c053065e0d1c5b74a69868e2e222f9c0530be604545b645f386420cd417c8b90875f32a41d743b9952e0c9c54643af87720ebc19783350be50ebe1d78b770e0e0c8404a808300a6013436f83eb156a0efc5e54a6786822e6a532c053009a045454743b9875e0ee41cd8b770e0e014c02686c107e2329453243b9875e2ddc38383210d820fc41fe83b885f3005400282f894cb2aa423cc479068a0d1c5cd4479972e0d245cc443b80a6013421d8a6d08f22bbc1a38af488f310ec026805314da2bcc190809501062bd41a4847915e110ee1908095010610ec197833506662bec57c8afd08f310e41df443b809a29cc0278a6514d20ebc23c8a67023229c419583d514de10ec36f4479809a29cc0278179023e32a421c8478985714542714479985629ba1d7c321009a10b423c8b7719420ebc1fe8a70875f10b41d74ca1885a32821d7cb77075e329a655c3271541329e653847901e60c8404a8083009a04541df8ab0994f0c840268479194e2a4a573c04d03bd2aae305817b0d25280608a8a908be70c8404a80830666280223cc479155603cc57385f3022a0d241dcc321012a020c02983b9172d2ba613a80ec8be72ddc1d785f295cf0ccc1908aab08f2045419a8095010603cc500c3b9174511e60798321012a020c23c8335077e2be223cc053140111d623c84c508e92aae0298aab15ce0cd45744aab955604440298a8099432ddc1d74a8195020d241998b6e9557013c0268ca902452a065b5833516f1279e4f3834106522dba4f3cb61066a2d9a1cfcb6906522d92079c39f06422ddc07983fd068e0d140298b9a8be7014c08a8b9a8947321c27443af87e60f9c375439f81e607f6026805313cd03ce1d6832d06560cbc1cf83af009a2aac54b8ab51942045453a80c3009a0cb4028832f151632841958ab50be60254048805302321ba42148a81060e055c38f80f309b211e40fe84a299530c84653cb7707f9128e27d8a9c81e701340288a8b008603cc294824b0ae22a7425184fb1571329619083fc9947175c2b082369857014c0268a75065a29b2136c26d18553286029804f009a29f41968a789503014c0268a83065a2a02134c4d704d213b2555c053009a32845ce834715553286197832d156d327e13f84f2993b014c02683569933308c22a4b7784fe326464e804f00a601445bb8b6d161a2d141ea84ef09aa1b942318b7a993b025404884ef09a610a264dc09501060efa64cc27f191e31c4048809508520fec64c86af0e520c1c3764c9980a62db264bc133029932560d98c93842a077a648c29b058d323e2698c8d84fe13b22f4c4d309d9057e0ae815f0bd107fe3bd83e90f0507260ff81c89917111c24d4c8989b613fa069c0d301f9321e60f85d689d7134c2754c8589b213f22e4c3550b920d62641c5a3047715a411d4c8184c62f7263fc4db053e140261fc16b187d31f61788c1e98f7053c0a6803700f531e601d807e98ef163c2e54c239846171263ac4d9094e13fa25ac08f011a01c403784c509aa134c25a4c73851a13fa09fc155027d31c626a84ec98df067c1654c6d85e6114a635c2f3078d12d625a849a98d30374633c2390ad231962f084e698c7121c5da4c5d80d601b462e4c6183722ed262fc07100da10742044c5d8332053a62dc2390ad2168a62cc24f09ce145c2f04c5783b20b2a62ac06b00da064c0a74c538a2a0f225d9cbb309c5314621480850779313e05f83bc989b03ac1234c4b82d60272624c0bb188f05b404e4c45872e0c7248fc48b090e)) (q (ReplayFast.packedGroup 6 0x19bc4e046658cca1402368c487091620a2363c48709161d92361c09905611afe1d68a588d6b01e435746a580f21aaa33cc0790cf11a7649289dd08fe275a34cc3e507de263a344cbf509cd1a0e1f4895a8cdf0f844cd466983060272330c2a909b61412328c3cd04b316842e1416f84b2033e0b780cf0271165614d85948c8f121c260463b81ba051e0bd81468c7316841e6463399060f222dcc3e907e623aa2bbc0dd0aed11e623c85b88aef05ec2bb462f81ba15de11c8577057918ae15e862797de1392311cc13079d1886540812287830f04274461387c203740bd86211865184662d8c328c030f9463445f787de31a22f8c17b0d9917663ca80dd1301171e03c863a8b830fbc1f086ea8b2f175c271414382f6050a2cac4970a05164e26985008b2305ec46d455787da0fbc1f089008a870fbc1f088568a8311ec64c42db818e0b6a29fc38d18a110061cd88f087eb0cd454543a5952a299a0b0c16102550dde23e891e82530314094404b80961702168c37705a10dce23d845483eb05dc2e34069844a0a12033c0e91901018603087130b261844031806900ce18ac0dc81f50aae16541b982f30da10c0601c81c083e704cc204414b8266101c267828a828b2f4c11c4065874e10c2030c5930c2201a4031806700c2188c37986bf03720bcc0fa814b06e501862c9806100ca0514034806300ce10040998a2b13f201f405980b505060b1a0a5c5590b2d0516308814503e60c04313806900c60e941b9814b0e360bcc36d414b883a052c31c43a58b2e15643198c1d0c8d0c0633085970a8615646008c1d0bed07ce0a281f3183a0194099862283e7184403480630aae16541b9806502661bcc0a5c2f30d7d0196032806900ce28542498a10828b184418085570b2a19843418627083a1a62030c5930a820184308806500d2018c0f9859106e60dc41cd83a5088210f40bc83df02960fd430086d50a7e05122c8c06900ce16442cb85d90ab20c043198c1d0c5e13f4247849114550c0603180670c26193434441f38c22018c0338627074e19842c885970bb21564319830103e613f2030c061032f04cc2038409099e124c14540618cd2189c03086fc82970bcc328406180ca01a4031806700c20e6c2208197091e1244562814b1639065e030839b0882065c031806709fa140c26484c5055608842f8828b0cde2b2425d8ac08be30194034828309262ca425d8b1e80c30194034806300c213f464285030992131426d85f105561a741418493035e2aec58d8b271652119461280b71646001463d838b187d1a762f8806300ce126c1458bb70cde2b1c5648ac3071211946208abf0042073a337c49b029611041c48c25001a3102030c06100ca01a40318067091e124425784ad169e2b1458e8c25016e04b4002809c8cd3184421683a70cc216442cb85d90ab218cc33484fd06031244034806300ce123c2568b4f06022b12334c06300ce07ce31781f303ea08640dc86888a83164c30885410c4e19842cb85590c660a6c28185010922199626482848c67018c03386330c9a1c6a32ec215058d15062c9854115e119360dc81f48a8318442a0864d0ca301a403183f70d4a0e9417683710b2216745e786e28c9b0f7c308806900c60bcc1b985910b3a0f1a2a0c61100ca01a403180670c3a1b1c0dc81f50aae15042ca8371073611040bc8199028a1802313c61100d2018c03386270e0206e40fa85570b2a0dcc17986c28c8f1074311462f89b2134c2f8862f09021392320c5d909c918f60cc84408c7318e438043f587ea1a94179869c8c23184435a4639883a1bca308c61700ce018c0dc81f50ac7154c2b182368b6b08ac12b45938c82164c31e86650cba0bbc0348063074a0dc42c8858f0912114a2c9c6410c8e19743328aeb00d2018c1b885910b2617642da8611043218e432886570cde0f7c617866907d21932337c66515d6085421b8179059609ec337465180d2018c32383710b22176432e86650ca20f7c1fa866f982219a2328caeb0cca184410c86390ca219bc578c19f087d191e32e866500d2018c32083a70cae2bc42c9864695e317745758665097a0e6c328866f087a0f7c1fa84e30cd119be20e866e95d7018c033861115d607ca577c4d517c52bae320865d00d2018c2ab85950c8f0dcc179864695af0a7c6444055804e0152549c225050d2a06601812494e702dc03e4a6d807a03b2535c489090612344e848f1865e03ca23cc479179516e623c8ab30b722ad23b1c82711e203743b1447996da11e2490c97d05e6254248cc47b0912121c490444b9236246448b435d8896008a168c2d106d20d720d3c1a7039d29a60c882c48d8329a436083e90d7529a61f783e50dbd287623e89e7990e13920e4c465039118862cd85b1086d01e654980790c420ee22d4c093010609e411040798c4201e419a832f06520c8417c8b8c8a6709fc375442f8b6e15ea20cc3d7083207f60b183d701e901e60fe805300f20c845b7834715de2da203cca9300f207f4029811914cd0e7e10c82bc81e729a419d8341173101e603c8053143901e621780f303fa0d1c03c839f014a009c2d4853281e710b4079453380a6013c58a442f80f218840fe839f00a62da402780531622055c0528027064229cc540842d0a6501e6310839f0106014c002813b028210bc03c8ad6885f) (ReplayFast.packedGroup 6 0x5fe2d182f90a9a136c33b86eb09ae1b4c15983d500a60144027859916962c141fe80f1064205fc59f459980a609e43818c330b3216941ee824b05362d62381c04f009a035c06e811d0322182a0bfc053009a0144544811502322b9459580dd01be02940bf8be100ad168e17c86eb0b4615341eb870300a2013c503470389b21c94027846504f21c0c27b8a0e8e071b4c0278011000a29a430580ed01ba2b7a37fc72500a2013c58384631631168e17c86eb09ae0f5436986ff0b6210cc38385a30ad208e40bc804f009a1c0a383c179009e0134619870381ae1b7a37fc04f009a166c61980d701ba182c0c886df84f204722a6c2f90e650d46173839b06a10ee62a6843085f3134c61783fb00a601343578c9b05f20ee4079840107ea1a161948b8c8cab05e4312c3ef15f5152e13c812287ab1b7c384805107aa1c0c02984a708e90f5637f8ceb0e0e1a141ea86550b9a06e431243d58d0a152c675870700a60144026827503c206cc5b786ff07aa2eca342cceb0e0e11f437f454b8a961a14381454b99d6152c1ef870709ce17542d286751606118c1ee46858d0a1364384468580a2014c5f94675809e28322a5cceb0e0e014c027854b0d822c4a2a5cceb0e0e1b0467882750caa09ac33a82790d0a33ac5818707009e013453d8abf18b20694014828f0a962c62678c04f14112c0e028804f160633ac383826b0cea094428b85e10d82139a677cc3d00ad33ae64787088ae3014c02884748a9b0b9c1cd835289af1b0436983e10e0d0de6207837882bf135c1378cea82ab05540af41c988ca15340e4438182ae0e02294c33b0056015a252c5290ae21292259c4d9096613fa320c0b90c41172e32085ca99db134c675c3f909dd1ade1fc84ea8be7120435b84e48577086415d42a384123122150c2a3054202722abc41d088103e61d285f2811b03e412d408b80da01bc045808d180e155a5a7c4dd039a2d3a058c0b100f533a608b815299cf0f944814ce5822a044c0f14ce389ba11da66dc023025e2f8a61dc2231875227e66d83e507e2227a670c06d00de0a2a602c177050d2a3e11282408703030c07a437987020de21b3c2e306cd10ae042842a84530cb41a38a8e844f089c1148022845b08b4117802291f729f41eb8aac8cd31b641f086ec87db0fb433488fa87db249c4c283ed139919a61f883ef1229033626f84d08197032c06684d0831f063c33443a38746301266fc3f1109d23861d68b6111c1301617683ed17150a5e14b8c0499bb001400a804d00a60bfc1aa47bd8372318a3ddc7bb07e20f943de47bb8faa0fac3dd4cdb913a0fac457495792ae0fc41f288f892af255c1f588ec99b330e40a64cd788fa121c4394cd58266102a669c087010a0ac2668c801037221d2667c43d088a10840c342d585aa0c6a415c877091220aa4edc47f13b5333643c880595822012665ccb9047d33161798cc49993107437b4cc7900606e443b4cab995607da215c0890855331617888e699870b9c1aa4cc187d2214a1aec44906b932fe0998286997b103c2814cbb87d20fbc3ea4cb9837a06fc0114cb789ba0734224831308ed32d61588cb38426084423a496187d22582658c4871325314e62984e883e3079c0f848e385e60bc447145c3837215022c4c5890b8532be1f08c6a995b15d41cf4cab8ab217122c1c5830985329610c820b194a0ada080c101020e0532654c2770bd1329e1fd84ea994b144c2bc4ca3989e02fc04d8220994309d45e34c9981320ef25cacb950b9612fa644c27518591f061d387c0990f0e9c1d188a8807700ec0a84c278516309c1434c8384321302347c1190d1d3206101828498b702242144bcf85da2f3a628c0d71821310610f82c6984b11dc0ea8354983f103c280493387ca24ca60ec279024924a61f4892897a32f442734c11829a0544059807a9327086428848fb92e20fcc47b45b9904a0fc4422455780da003c5f143e791f6155c2dc83e692b32f2c14248fb92b223ec4c9495992b225bc1f588ee9327244c1f1899287cf257c1f388f497eb0fa44104bef809a014c5f6c083012a0ef41a94be3850e0a240378bca97a701b40378288979708c411980229793063c0a980b1023d1c063808b6c976f0a6c1624b9384320ada5b6c29b0a012d861d383a312151f061d187c0832b06541634a9589ba2a525a7c47708e60e5c18c4b1183ce2c425a0c28d0a052ca611582a9050d2c9e11582a905092c8e06e823893f70e9c4fd4b1f890210ea575c3a700ee0dc24f8c07713e127ee03b89fa8b2b16545754b1d843206e42ed4b1b829204e258ac17b08652c4614682888c5705ec315433186860cf41988b8495f72fb427345118a22139257cc3ed05e20f1a579c2f3183d16d60e685b4932b0f944ca4af187be0d5a575c29b0cc92b261fd84f2923f247c2e14ac7826a0ab45a084068e1b05e438646838d0625aa562c3e910812b0e26e825a91f70f941f888fa958306e455fcca309cd2aee1f28850952b07342924a8b89a613f2540c03900fd299e0dc82368c7306e41798639047928ae2fb89c2942b127423a45b589ba16d211dc23b0b8928461f78c1893f30e2421e491f8b420f3a478c1b3046d20a61e28137080d1c6e28a84e68e270bcc379470189922f3237ec05f03bd1bce06e86e3847218e631c85668dab0aa426d85008cdf))) (q (q (ReplayFast.packedGroup 6 0x11f42438722821f003c39884870e39005e0358017000e01b4076810f029d003e0b0800e80df01c40378c8a801f12d429b86950e5e003c32482190c61003e007801b000e01b41468be28c9319ac20985da8a6f12d45e9829b0e6903ce19a80f282c301bc0368c208097012c29b81608b33136422385988c7f135464644b584fe12d4276463781b208e2306c60d109918d60cf83fc8c3f335c435848110d91836179883c8c13308c22d4607816e0e241dd45ff833210fa294c8ef01ba1d82054c0a90a5117f606e87668bf725dc4c0847b12f917e6240848712e517d64ba847d12f517be1f787748bdb1e4c23d87948bd7067422245cb98fe0a8c56b45bb968e2c3c1258b5e82db05b40b387008b6707342d8c4a7088e136423945a785360b0a2d1c2b7093a31ca2ccc4a708e10e660d98bb485470e64151417382e63012058c4870f1100c601880b08b2b0984604438b87160c722b8c2ef08a5148621e80bd087d147e2e584c288271c6431881b90cd50f76324861f03721b221dccae115fa0f5c57a4391817e0eea1bfc08501320eea1bdcb3f04962d62128c39105ba0c7a024c38706fa10c2023c047009209421a8c41d080d0c2e20d89f9080909be13787d10f9e121c3e642d383662afa137c27f0bd21f4a0eec3e50e350726113802301ca09020e2c487176506960e684dd088e11ca07ac3650809037e232846116dd02be1bf82d3061502462538570810305e41608c1f0865015e336805701021bb404883df022a046436c83d509ce175c2cd8c3301ba183464b86fa81230f7c27385d70b360f7427385d70ac20144027804d0d2e08dc63381b301ae04740bc81dd0d110206399805707f61ad202bc04f009a015c0908057009e013408f8179010209fc399408180f21abc37683d500a601341f484e70bae177c2cd85b701ea1b6202bc6ed01ae010c1ea804f009a004400286690db203b461985a10b36177c2d88057024605e40e4843280af025404884290126139c3998bd904de1bec15886f70266133c143404380ae134c1ea86690085015e02186c10086135c375404381020244041805700862ddc06f81a5015e0d440d140af96ee0f5405784db0cee01440e2835115550c2626484c706110d4626484c70df20c260998c0f0ded07e6099868e838b10cc2d985bb0b4e15f41ed82b9049628620d2c05700862ddc39940df80ae010c5bb86ea8087015c02186eb09a61bb2021c1a500ae1ccc26d86670102136439286f9081e131c0fc835107ae0c2437f83d500a2013c08c81150da6281c35283210cee17d4027804d008607141bd8a7715ba036c06f8c3d00b10dee37b8aaa86a3020402b8667098e0f5400880050da61bdc5e080ed00a62aac30580dd15c507e61ea86f9081e014c0fc86f715562f0459841f9809e0f5c50441c980a6013c5b583d716150696029805109a6135439480790d5e0fec13f8b7916d6118c5a140af8d26134c34b40578102015c31b81c9081e131c3408c670cfa037437b85fc80af015c0e483d5077201e437d84d9015e139c2f0857d0bae1584029804f009a010c36e86730dea17bc2098411046e06cc0fc817d034a0a3c290851900b623ec23e86f083f301440268c93057903d61e38351086d02be26d86fa80af0f540e4840f098e02bc0bd81f907aa072420883b9098e103c057815b02fa05ec07a8c6709ce175c2b08237005a14f428f85e10afa01e4029804f009a010c1bd860d09b218240d2828f0a42146402b88fb08fa181a0d2c1b300a201340d2437b898e103c37b40f5898e103c07a84c709b61bdc30640af839202bc1dc41f98dee180a057c3d509ce17842be82b9057a07e40b284c7081e175c29e851f0bbe16dc03c804d008610dc1bd80af0a42146455f8c67005a015c4f189e5023227a228fcc010a3d0ee60e4840f07aa131c27385df0b6e193c37b85f902f610dc31f83a70cc507261ea84e70bbe16dc270804f009a07242e38c6701ae10cc1fe8179023d0e1605782bc858f030c1ed41c987aa139c2ef85b70bae166c0e482c70c8907261ea84e70bbe16dc2eb859b00a601340e483d5070a139c2ef85b7162a175c2b08237036617842be84c900a201342ff81a5051a0a1c09986bc83bb08540ee438587aa020433e867909ce177c2db85d70b360b1e029804d03930ee41e341a599260ada0bfc385034a0722040c0810df602041ea817f058e0fa437642f980a2014c50a42c7812a0244040842905f2168c0bf40818b2a13e41ea817f0d82139c2ef85b7010210cc0bc82c70b520b122cac08102fe0f5429886bd07de139c2ef85b7086605e42a6c279176d02060bf854d0c6a16640404531898e1654202451f8dee17aa07ac6f70bf5020626d84d907aa014402685ed0dca19c403c86c109ce175c2ef859b0b6e1aec13c86e90cbe020421b8179176d02060b180f50a62147c1bd83b10102071c02d8a848cbf030c1e446358dda05fc1ea83e90df6103c17c85a3898e1bdc3068c6701ba1b622a6c27919e10f761ea804f009a1b6461980d701ba04740c8860c85f3192c1ea854d0cda05fc1f484e70baa15ac2cc82f909b6094431a42f98b4a0fa417c83dc8b33014c1eb8279147115360bf83d50c960fa427385df0b6e175c2cd804f009a1914619843301ae05e436f42f989b2197c231867482ff05fc33384d30cd9) (ReplayFast.packedGroup 6 0x13c026819f02450d2e112873081271b3c32386c48123024c03c8091069609fc355434b80f20244354867d0b8e1a8c2438c610c29047e1f48afa8123047c0d98091012609d413f86c50da6191436784870b990be6240870a823f024c2d48a6e8123047c2ad8090823f024c13a81b3023e1924048860f0cc5047e08f8091157e0f941d7411f812208542bb809300a6013433e811f02f204640c983d500ae13ac3338a6f036608dc1ab856707360be208fc67d0126013c02683cb023e035c13f834a879702441fd862c85f316dc2e084368123024c13a82f90aee024c13f83cb07aa015c1e6872d01221c9435c82590e2d0f3604982f90aee0f2c1ea827f09ae014c02687210bae166c1e382e717d90f2e049827f009e01341fb8193023e035c1e5834b8696199a1e5c053009a0f9427385d70b36330c1e5434b8472159c2d08053009a0f3217cc2f90a66024a17cc34b07be0fdc27383d50dd2177428982f90dca120428f83a70d650be637082f90c8d0d2e374834b0dca0244376434b890213942ee8513069632722bbc5770c16196c301864901261a1433f82750c5e192a33fc3df0126013c0268011000a05e433f46858c92024c027804d00220014344817902f60f541fb867f95d2047a32dc5770cb60f9427385d70b360f1c1738bee8cb715dc1f284e70bae166c029804d07ee30a41aa460b812609d410a857700a2013430583df03be06cc55f8663038a196a307c2190c1d182e026805306aa0b9c0ee83ae8aef024c13f80930c92182c316857702f209d431786668aef18b4324860b012615dc13a86668aef013c0268011000a08d42bb80ed07aa0fdc08f462d95ce18b233ec27501250f3666183cc8cf72b242f486b48c9319ec049c0930106014402686488cf71a4433d827f0d2519ee33d868d0cfa014c028804d08ea12743438bb5192a160233ec4870d0d19ee24084e50bae166c33f86850cf619f463586868d0b0f9433e445388f6114a327c4cf0f7200fe0f6828a807700fc01d44bd85362f4c37f444b84f21baa200c40115661a145cc44018802112c55640d581aa304225bccbb0fce0f943ec43ff896e12f45ab4393864e193a1b3cb8f17360c8c5d142e387fe0e4c1b3426380e20b8c13147c189a21ee61e283c300450b8e1718c3a859309cc16447938a0210fc2a3843c8ecb25744e489a307c22602296c8a90eca05ec48841fd8a5a07f23b0c05b0a3214d629a812a8eb723ec55b473588720eda398c29b0509058e0ad816315fd1cbe2268365093512e65d284b916a51ca6400880308f61ff236fc4ff05461402052c027014a16b21dfc0bf077d097e63f829f04be1b7a391c2f3123e31b238ec39b0aad1c6e23f85708967136c20e8500855f0abc2594719874e130a37dc48b18562be2368c37716f11b26368882a8d8f1b1c59684b9166d1b1e25e84b7165d19ce430874902f6205a2c8c9c90b221e5207bc30b01ed19c63c5886d12ea31a44ea465f92f228ac3c745898d8e1e2a068c0d10ce915b624689aa8a8f02f42b6452b85362f4a225c32d0cbd018e05f8062856b0ed415a408b817e112a00dc01b011505260a486c885b7002416d408b800e022a218c427158d0cce33881e2835b00f40d641c7838e19cc199832b064a2a820e3c1c708620cfc19b8aa688632e141a28a9e838f071c5c343db85e60fbc2514217842e1284260434b8736130a163c58906950966657847b02af096463640e184ca1bea017c3ef09ce18942eb85d50bbe166c2d285b7021e0f1c1ed82c7086200bc0ab80e1015a14ac2a345cf86b2173c1ab471587f6327a387cbfb182d05be26d8b2904560aa40b746af85560a222c0cc4309c915b61c786808a430bcc635830f84b2114a0e3c6af172d03de29083bb0879028638181af0509018e1c783be8003028401285ad0a3214b42c08063008a058c1c181fd07ae15b400080f7038e0c3a131c263039203ac5ee4709813a109425687078812101426384cb0a0a0a0c24d423b84760dca381c211039d13be11f84c909dd1bfe14d86fb8dbe2db2375c19b0dd51be60dc8c3084af095c23946f596722cec1258b00885704cc21546f18912121c49346eb843e0b2a258c4d9084212c427e46df858a0b0c15184fe86332d6c18c46dd904e2074179881e816702cc03e414f89b21402057c329015d00de0a780370299174601e803902a102be2e880ae8db3032409c46c98192059c09c448591c22d8449e437786ee29ac364848b090a273a364ca6b13aa29ac4ed46c19956115225fc3a7097d090e111826301d6090a01ac03d006a048215ac19d05691af640187f7074e1f4235dc0710726311a357c67306762aa2352c7c10f711a5e1f28c6a8d2b336408e44cd82ce2a3c0648b1a84af133426282568d03084c625444b841208821bbc44b06ee24644914245844a091233bc3e907de22ba237c0bf0ced11a6234846f09a119e61be82010a4519de1048be8869f0d3c1c5467582ea03f20b4c0bb02d1010612e80408ce719cc551832f171519ce1918329156119c60d381e48cdb22e43ad80dd103519ae09a8a928317062c2214669831610fa32fc32f06462a92327c339172d192611081e280db07340f1406b80d601b40a84537874e305225ac3a7086d043e1f283c8801f003c03784a7021d003e00784b50e2a120438744b5801e)) (q (ReplayFast.packedGroup 6 0x40409d82ad05560f9c50b8a0b02ba031409480d3084a03bc00b806a81df001404e809f00ba1d844f440d383e6296c5e183d714a102a6002841d18be1e4c048405781de024c15682a9051a004406983df01523194273857d0ad2175c15c859b02f2042402b8a4107fa155c41480fd141204f41eb8a391786178c0a5c3c3080904f6410875d164623aa02bc0ef051a31942be82b9056e004402b84fb083a291429684bb076e28f2084cc9701ae08e41e4881e8153034c07780110d5a248c0d380a90212052c0f983fd092e0242084ca4112020ab415480110ece042450483d714722f0c38384a7188904266018c39021227fc509813d1435034e15682a9002228fc0d08901034e034c52041a79246004420e891311ce0edc1d38a3c834328fc00881a1083a0f9a0d0ca3f055a0aa40088a410342034e1e983d1141228e461c80d3178610320d0ca3f01de0a3447f83e7002a10fc47e81790be5054641083e5103d04de2fe88f481df024c02b88a9101a04dc0d0815101ae03ba0d0c13700ae33b4451889b076e321c51e415180ae0aa443e828d0472157c2b3856b0b4209340e1815111562ef41ef83c9113904de0498057101a22a4154887d051a04dc06b82390abe15ac12681c302a209fc455415180ae10ec24085b1114d04de0498057101a09fc077c0ef099e015c4558011113e31946338559113a03743aa813302a20a2c03988a503ce19343d640ef800a015c4558011113e319c14682a9055a21f407782ab113a03743aa8cc9192e1bdc66a83fd17921aea077c0ef1872034c62c8351175d024e02b8093026e32a4455413782c20894008813709ee13e4383827506ca05fe12080e50105024e04984e105560aa4008817f09b213dc27c8707178632840d981a706ee28a45da8a5314c6119448b417f812604de650800509c205841128011036606f40df80810f821ee400f8137088e0a2c1a8837705f612641db8a59176a293452a836911c9024e008817f09a609dc049417f924605fc10c87c282ff058449180a9051a0adc2bc851302fe12742538377098105fe00880911226248c47383b7074e0ff41f38a568153001415682ab051a004418484f709f21d9c38388e70f860d6c1b1821900ee027415b85750b162bac1b88913073606742ab4093800a0894120823f007a2ef40b08ced01ca044c1db8c0b13ca28f451b80a90a3215fc1688a3b06ca06b4201864e8123107427e4083800a332a040c005037a32e422687c080f3068c31040119216015c4508083010200444828057114201e45eb828d056e02442bc8513090a130a040c90d0122290c049890901020044482805711421a8434f87bf148613942f0857d0bba144c10c820b073e05fc51a83b102b2076c33c82d913d5024e0488057114216c43df821903ae28d2048cc8f0126243203cc079191e243203cc90b094e242424e84810101004604884d909a62434008849d09ea13dc03c80811215004604887bf00ae2284269890d09b6136448484c904f60c740d0890b0902086404084e50a3e17841cd857d057a05e42228285120e0f7c0d78a1d038a294c0088a28834302443df80571142134c48684d90342242213dc0910f7e015c45084d3121a136448484210a060686146890b02ff12044c94095855612bc27f409181221adc486409192160244049c487120d024602b88a109ca17842be8081093a13fc14682b7010708643df408189ca177428980571142320c3df4057800a0a6c5e9805701021074211842117ca243404184ff093a129c257890b12120274240858103421972041c00500ae0204210842305362f4c264873103d602740d08c40810302045f2890d120a015c20788f907d212145e8408180ae109413c800505362f4c25e85a7176e132462481eb0e61015e14d814f00ae014c03cc593121a2424240890a80af0a6c2c98057073601e4029863d11da23e4486875f07ca314c06e8043104501e614d86d50b26140c0a78c450e0230e433281af07ce0ff452d8a47144e294450583d70496220a02bc29b0a0612742c98053121a255c5ca890a80a714c45b64051883a10fa026c2f3149100562538c84802709f45de8bf112290016048800504f619ec0024011859e05fa002c011012209e4028804d03c2001400981c1002a02440278732802b02440088279009a15dc04a8053075e337435583bf08f100460488053009a0054002801100f209cc1d783d519ba135c17e80f900ad01e60488051009a0014009827903820782008c577002201e41e583d5012209cc1ef821500a6014402681e10106035c0408475093a1a9c2eb85dd0b36144c1698c3301250b4e37486470dc102060d980810b2e16f42cd853318661ba437083730dc90206040871101020be2041c09104e62a3a040c47d090e1c7a03cc091002209cc1ef807900af014402681e10d5206cc0e286a2808709cc0cf82c4802300442ad83df00a201342e382d303c1004604183df0aee02441fb8057079a177c2db8279012200440c88bb68023024402183d501020042041c09501060eec2bb809507ee313a2bbc09100a2013413c81e28ab709e404845338d8a1b3c1b986ca89af0fcc1f7869a8797024413983ca879b014c0268af109cd013e1398a8f02222eda008c04f009a004400280ed02390f2e1fb83ae83ef01dc0fb43af8122) (q (ReplayFast.packedGroup 6 0x8bc1f280f480cf055c054813b00ce024c24584e102de09ac0e684dd011a003c0bb86c90446090c12f835c82af055c0338093091605be0cb801082af02a409d80670126121c245815702ee23fa0abc093090e122c03380a9027605dc30088f28153080c05440fb8e1a325a07ac4e70bae166c0b740a98152019c049848702ee1622054c0670152024c24580108153003c07d82af01e9019e049847d090e02a44e2899f00ce1e440078157045f335c121822304d626c45e38a8f01ca020426d89dc82af17dc4bd406780ce335c1f4848708fa139c2eb859b045e25ea054c0930916004426e800f039a32dc135805f011a07840ab84e10126121c3b280a8845f0fa40b7c3c708a22afa054c5b31999024e0b78093045e136c270825706ee0fdc05489aa84af16cc117c9d702df024c240816f04ce274a104c3f7055a042414b41ad852a0b120d4c445087e107c084416f840605ba0cbc4dd039a0994046819f001e32dc0cb83f700be132c0f081ad024905be246801102de024c0bbccb7039a1374007826b07ee017c03681e1011a055c53681251772081c1048256811b08bc046416f812613840b7837702ee0a740d489aa853b05bc152426789c20ddc4d481a989b60fdc054417782de0d2c4eb416f8b66275c2d9816e81eb0fdc07a82ad021105be101848d0126004407dc26b0326073426e800f196e0fdc02f8125024601b40f080e701c603ec0bb825f0046149467184730352084c18a85bf180e02742158442812705bc04982671652275a133c1331355065e133805f053905be049816f052a1204101819682df09ac049816f054b12040cb82a913a5065e53289a882df123400885b505520a9c152809300be01b411080890852065c4d74093812605bc4df4203852a09942da416f890226f413585b50552270a049c203001e0bec1308bc7037e06f40b7809313ad05be3c588d102f608ac4ba8625081e275c33084db164e05bc24a800485f7080c17e42db87d2266212dc4db010205ba101c20309021e242d9878e8407120400782db04c2096c101809313a5080e3fd88cf02f6086450d8a2d04062ee216dc48105f609ac2da82a906b625e212dcbc7037e08ac00784dd039a096c16d808304be2d6c671435d99c62d6c5a7429d801e13740e6806d08e6087410f84a906ba0a7404e436381ba18ca1aec00f03c6095410f80fb0139090e0df824286b717dc438434b8902274a17dc2fb12e50bf63c589750bee21b217dc86b0bee1e2213dc27904f50be613c8c6e85b315ac12642d381ba10ea13dc19918ba09ec2ff42d185ee0b92167c4a90956027215cc07713dd0ab62118668853f0a345f342978bd60272144c29f09f9080e0438bba82930b0414b406b80d6126a027c04f02920dac1b48aca82932d8c1b78ace809f2b445b9836d16c900d6027829b17a60894049834b152609cc4a48c390b4e2edc54780350352080c0c4819b01ca052401183650511089e10f822680a7107402940b5816a01f2002c0050f810a8e00287b88543001425e429f800a1e4a131c00504c506b600281ac852f001436f4289800a1c2213ec0050a8d09ee002870e84ef001435d425f800a0d72122c0050ab901060028040847f0014237422d800a1a02113c00517f107f600285ca83eb00144ac41db800a0a820e4c0050391075e00282a2834f001466d418f800a063a0d0c005052d061e002822682ef00141164157800a32e209ec005179504de0028c3e82530014624410b800a061a04ec00501390426002899080470014011410182f60e7a07bc39f041605e438e40f5800a333a070c705012102ce26d8005053e0382049c00509b6097a02bcaf30b2d005e22384a709350046008801680270374629401180222474487890311ee004c49288e905ee0bcc02b8093026632fc1448493099e3352049c01111d21da43e2807713ee02cc53983f90889015e00889270de2055c34b404d976231b2009c013002f004448e88f7122a249447483b705ee005a009c011121e015c20d8177009a249447b809307be057c4748013123a0bdc17980f4802700140af8011085a1ac40cf827d0026190414b40f582ee07d41588cd3149e081c1dd8a2f09762922049c3f90022247447b88e905ee0bcc5254057802223dc48781970ed223a448e82f70f8a0bcc03b89f7016629cc220404d802223dc008804d19ce249a026c011124e015c48a804d105a024c20788f70022243c60c80d701ba1da432a8c968127004447b8011009a20b4493890f183203740cb876880af00444938057009b004447b8011124e2494026891c80af20b447b8011121e306406b80dd0ed2064c64b404d8de2071462981b301ae0912008cc8f0021005e1d3804c802300441f383fd002e035c02b84d9094e0bdc52580ef05ee292c27f809318ce1b72077c8f5198a246a02bc01107ce03ba00bc01107ce00441fe8a0300220ff407a84d9094e0bdc1db8a4b14ae13fc04980570dba005c29481370ec62b0435240f586ee2972077c37701a70ff452e40a5800a1ee407a80228023004420e801506ee034c1ef80a5022a290a069c41d0152131c07b40a58022107400a80a506ee290a052c41d002a0ddc52e810b083a28145068a6114ba030c08d811913d6155c50f80a5071614640fe8a5280d70014227401780220c24099868f0152) (ReplayFast.packedGroup 6 0x1cbc0f58135013902be2248365079901ae0b083e707fa0edc17b801d02fe11245e3801f0042089405e8035008603fc0ea80af00d611ac06a40ff845e05ac1ae40eb81d603fc4bb41398bea260205ec1bf1899022604480bd0b9d048e0f2820503c103fe17682f1129503ae17782f11261025e2d784588087025c0428220806b04e4613401d806a03ac021829501d600741fb836c81d709c45e38a8f01d60a540d680ff04a9033e26680cf024503ae0b0817f089a007c01080eb003a017c0af8c2f02de001426f81a1052d05be0cd815f185e05bc4dd424193060fbc4e5419b803a057c617816102fe113400f802101d6017c0cd800509be0c4c1ab81a18a7e02920cdc01d02be30bc1388a8f01ae2f1c0d9816102fe017c117835d0336068418889bb0482330c09f422f844a0a1c61c84cd0245057e1388a8f02220b2c00e83fb04e22a3c1ef80d7178e06cc0b0817f089a0084075821f03a208bc14c81a106220b3c26f80051376057c12e42cf859e11d212ac2c303a20952164c09d02120c541ab42a78e5e14e4052425d89c6175c2cd85bd054e11544bc42478626097461240d581aa26e2120c9b9090e26ba0f7c2f31301076624089a882bf26e44da847b135d04fe27185d70b7a166c22b83cf12f1033618982e10199043617782f10f8d03e617b846e80032d345598adb162e2e640008ba681d30e341dd402788f2174c013806d06920cf41a18aa0811f03e41d28a71065d009e0368027067e0cdc5594027954a0d145c6401d811e09c4013801d048e07640c882ca811f03a400e406d868e01b419c833b156901b655883411745009e00e819101d2009a017c40f005d01ae1e6848f08e9018e1bf806a803b09c45e3810d0039012e025846108c62dc2025cb3f08be2d2200ec271178e06f40758271009631bc0f1806307fa0f9c03682c902c2066c0c4801d058611341088703013a0b3c18b836108e2131c168406d84e206f4031806d027d018e1348aef0801012e075815f0096023c0cf818907ce058400e83b70022087c23c806305aa0ddc18c413f86ee10a2047c27100960b140d6835c80d70eec1c78245011e01aa025c15f043a074410f81bd01d60ff431a8043004e0bdc072810302c2007400882b304820ddc02580f317fa1102025c1ef07760e2c39a837f071e0d841e580a50db2113c09f8a87155a29f45578ab914fe1194025413f86522cd4592813f15b1090612080f3062e0682120c3bb06fe16fc1c7847482bf087c075827115de323c27684f302c2131c26484c5003a0904117815f08ee0bdc1728bfd188a126c1418407121d057e0af83b704e22bbc11482d502e911de1b081a087472eac4a9898107462722237c0f300210d1e5c78b8b068e2a8a139c4f709bd0436139810d151d113e5998b2115aa04fc552402784e6009c162424b96ba2c341258b4488870d74162442984e22de218ccb8f156a03e419d838b17450b261398c6f05920ff41ae400582c208940024063843a074404e831708ea018c23c40af88ee2d6c5e28318804f0904057811c804b009c01289ec8803078c38182c281e703cc200437b86f629e2197c3a5140108a62148229068e0ce45464229952e0cec5b34175845205d20e3c3b7038d035606a8ba916aa12ec5d14175952e2dd41978b6e82bf09cc637815f07f213bc0ec8174887f2dc45a4846316f904360868c56885708a4191442996ea2a441a08b64883f11ec3914403880622d2206c8bd07ca22c2201c3e511810ffe15484b282b7136c04840ab874e082a024c3a7097e12d403284c3009207ec0ad80aa87d713e4206415182a20fc41f5884087eb24a4495424f815a1512078c29101e2093a1eac0d7087507c65e38069036607c21e9c84500ae20d2133c2ed078d081610281ce84bf127420e8b4082ff08940bf425397a6099a068c4c904bd02be12980d0808b0114677402b805602ba0facbd303e90c8e5b38b6f06462dd21e8cbcf130d0f3617284c708ed0f2e5c88b9d06522ada1dfcb83153a0ca45c0425f899e097c1a8410b821605320c3c5e10afa177428982190b46320a00ec275030e007206ac3ff0971032e26880cb01a90ebe25a883686e305e4648410f9182043c45a41c984f2064434a401d83920074041436d833e010c139805f06b90dae0998c2686d3234423e88d686bb048c092867482ff09d40bf417584ea067c021862102ea152a075c1bf01d6306a058c35d090202c21adc29b029d0a761ad829d11110d6e1f7835a86bb1e4423e878a86970d741a5884486bb0fbc562435b87d222121acc0dd021d0d2e1f78aba85ff067c60e42fb8ee6043c3bd42db85f611f416d89be85fb25d41f2899885f7267c1f489c4824b04940638122855f019c446848711150a9e087898c854b3304430429d87ca224a0b7c16f07de2652025c0c500950a5e1ab835906260bfa09ac13508150a2634c868284cf04f465f40fb94e603ea12fc41d05021402079c0f307ea2a7c19c8aa6845308a4548833516d1095e1f583f112b5090e245848d13ad08be08881150589080e10484210511065e043809b077905de1f7893282df25844b841578cee22fc1f288b28113022404c81a281f731e4018835881eb09745ad8352815303ec532409380ee1f6a046c08518b5019e049848700ce11f44bd80670126121c23e899f001e))))) (q (q (q (ReplayFast.packedGroup 6 0x44c00f408984f2290a043c5b907e62fd2042c0851931005e22384d1002a0b8c00b4083871e0e342814081895e12b404e4039807230da03fc7e10fd60f843fb40798cde25da020c7eb00ee24e2013c179057e32f42194005883a155c08c843c800300040b08225004e098426e81cd15862f742ca80c7037a0104041826316b60012013c027011501a64b782f31289009e000822502c202f40bf4001844a3224000401d82ea0042000c275003a0004136801d004e02844d289d912aa26144ef89e104b22732013c275178e06fc0b081bd01320a8c1128a8f02fe03941b28081014a102c20d80c500d212440f580d5033a009c1fb81a8804f0bdc5fe8026803b09d42f4809904ea2f1c0df81bd02c203041518225151e0284036817f01ca11341b280af0102021c0f3801d05060faa00ec01d014209d45478bc703662a0403f805f013219ac310808900f101fe07980d707be044403f80ef0199021e1458087050903be5d685530b1e167407f8373020501fe3ca895300fe200a04cc275013203bc13a85e9013309d40508a8f01ae0262077c26d000103ae07580ee820726844be8951195e271a07fc99b12ee30cc4e040f983de254a07ac3f7040503ce46d88d311b222b446188cd04b222e2036c2f700220f9c1fe83b700d9033e08b80f8813326dc04c89b308f626b2043c28304e6126a03fc591057101f654080b50b0e01f403f81df010e002c0e740cd8fa220043f0841f0ff9026649f89ad0132259a062c283054d02be5e381610446096a050c0a100ce09d452140a1844a3224045816104ea2f1c05781bd014206fc0608a81003a0f7c54789f5081a03344ab805f13ca03fc06785e51806284c28c8a0902aa031429a40af811609d45e381bd014205840df80c1151e035c0d9822502fe02f42708a3f015e0fdc4b1837718a5033644383e51121028627080a081930da42438481119d030620e8829014902be0e280ae8143089464480a0817b113426c84a716b611c2057cbeb13610286045822502c209d4057828d050e2a3c0648083003a089454780d7178e06cc146828503ce0a1c09380bd0eca028406b84e70bae166c51f83c9022225b43ba817b143502863b280a0817b02f463182890e4e14f42a8859b175a0bec0a187f4817b055c0e280bc815f09d40578bc703662a3c06b80c118c6257427385d70baa17842cd856b0afa0adc10a8a3f079233945f3888c81830a2406089bf0be21e2a060c2890d9a31942be82b704321fd40bd873a815f09d454780d7178e06cc00e8161011605fc0ab80bd038a2ecc24580af06d102f646888b518a6120424688cf015f004418985988143139c2eb859b0792043c0e288b68137074c2d8409985e61944636408f850a0ac414281710515023605f8c0d19020882045c275000101b61d180eb1715017602e83be80d7002c091405d80ba2a6419a8b7e80bb0d041938a9a80030894616800080b704cc1e18365081500d604d86c2804f131c26282e4803f00c4674400588920f32000c16102fe08940008005177e01ac05e8bc7000200145df802709be0fdc02f816102fe007c112801d010203fc01a4027978e000400283f700be05840bf8225003a1124123835506ae0b5c1da83b3004e072c23682c902c2035407f402788ea022c0f140058002001403684f3044a05840bf8b5b05be0b7400f80bd003a004426f846708d20c5c013805d0776016c06a8034804f009c1c881e280db0004002822502c205fc5ad82df05ba2a3c00e811300da11a40f182f7003e00440218035080a1cd4114406d87f2137a02dc1730315001617b8001151e02f4008816102fe007c0108225003a01b4047805d000a0dfc1dd803507120e340a54005800a0cc402d8b8d06562e22036c11301e60dfc21c808c80d70b7c066400580d60d9a000c0bd02c205fc00f8021151e089400e8001000a2b24036831d17fa0264046c0a5006901b656483b701f2044c1db82f700220c8c198806b87262e2c1968b8680b70cdc1928b98800b05840bf8021044a0004050801d000a065c1db805f03c602fc110400582c205fc1128001000a017c26f80f4800b0ff41f686d080032a3c0b0817f044a000456484d509e20bdc1db8b5b022611ba000c16102fe007c01080bd00da06840b0817f004202f4224806d000a01ac189805f0642007454780d7178e06cc1668225052e0d4c1ef811102060b9c16b8001015e016c672846d011a0f3c2cf85af0c4611644ec408d92e2260c3bc88bb02f61b1a02dc45d0086074465a8475050a083c110809f011a016a057c0af079e167c2d78459113102be157888e80b7092c584837906be16342c2851d061a016c1bd400182c205fc035831300be0d4c16b82e7151e02f414b811107be0084224806d000a007403f80d7178e06cc09f800119ca030423680d5013232d44c283cf0b3e16bc2aa845b0ffa2754469821903e1000600e8a8f01ae05840bf806b0626017c1a982e7178e06cc05e829707be04fc081807f044a085402181d1196a11d4142820f0442023400086bd015e0f3c2cf855503e102be4b78981074e24c2036c06b02c205fc189805f003a2a3c06b801f044a00d4042809901fe0ef41ef835305ce25a431189ba80d705840bf8bc7044a0bdc1db83fd07ce01ac1e1801100da075402e80af1786119c18b80d58786) (ReplayFast.packedGroup 6 0x1d4389898280eb004c24388190026000c03a805919ad01d600984870295019600984870eb2000c3cb80b100b3136404d82a080270e64001c0010026000c41b801300061db449a86011259004e000807d0006004c032806700ea028c05784e50bba144c0558601051225ac02c80bc81571e0c39d80ab0f15028e033885310c219cc1f4813510d901d603387571182205c46583e909c6175c2cd83591169019605180af000601d400980650c020a244b584e702f6177c2db84b501990196001801300ea02bc05181ff0ea61e3c63285170f061c842ef85b70bba144c0ff80c1019a02c403284d90b62129c207829f0a0903063c180cd0e32086439d40a380fa000c00980a2815f000c009898f0ef6214c2fb895a80eb01f400180130eae205c46585f71169004e00180c1018e0364300801312f2258c00784e1083a00541bb83f7056a0ab421e80810212140c10882070df9004e06080c70006036430089630026000c06080750c4e000c27285dd0a26175c2b080bd01ee02ba06cc003133a266406c8481132e005420e898681b3000c21d80d581ba256a063c003002621c443680c70c3e005420e8858818f000c27286270bba216428980f70f49030600980030f1e03040588015083a1e02060c00309ca189c2ee87810a261e2c07b873a802701f400188d50d16004c46880c9091a31d425888a505560822009c07d00061d5c40b88b50806004a05ec4e105fa19c2051c8610ce60a9429b886c80eb25e4169887080b305ec09a40038002030402c800300ce01d202cc0010146000c0338bb5036e06ec63089e705e60bbc17480bd00ce10ec39c861b0c3a0162051c0030146019c03e89e705e620443a2806710960354063884507fe210a06ac2190f39028e00180670146019c5da843b13ce06ec0db82f305de0ba405e86db0dae1de402cc0d90a0e09ac02f851b00b22792063c17b074e160a051c0c713cd000e07680010006028c243894310761dbc2fb892e8147000c076800100eb01d4630843b01461cdc2fb87c681471dac06e892a80eb01f4407883510761d0c0bd84e50bc215f41cf879a800703b4000800300fa122c0088487008e028c03a873d0e261f7a03acac100ea17ba051c4870f0a1c4c4b6407595820f7c07d8154808f121c66b88650e9620640bd887910aa0fa408f86cd081e0a340a7400380fa03b400089e7176a0bd417982e9027e13942ea856b008e035463081b70f62050c39c84e50bc215f42ef85b70bba144c2eb85610a7a18dc315817b18022f6c001850b0a120a44147850f0a7604ac5d0807501460dbc29184bf070e10d20a1cc610fb1035603e84e50bc215f440888450e8a05ec062839f01a904fe03e80ed13ce0bcc43f874f111205ec446829d026903b600080c1818203b4243883b0207121c3b7892f0c0224da076c00102060306060800101da04862438121027e260c25384d90122259209fc7130f2e129c6428599081e1df418183e507b1048642582f303ba2152076c9e700020bcc05e80ed09c9030627080c1128e0004081c4e513ce040c008812118c210ec07680dd0e6d0486000882f10620fdc1f28a5c82070004178882f18c21f1a060c00109c20304243861f01621c4c09c40c18002040c0608c6113ce0bcc3ee40c18182279a081c00109ca287417982ef002203b65da807d01da318408183dd0fae107421883f7056a10f404081090556140a076c5dd0a2603b44084119830e1e82076c84f10961e744218cb104be320a049c3f3028501f608c80ff023209e40b082790232138403e837700be048c0f081b1010706bc398407d810603b408c807d07be09e4049813f07e6004402f81208127020c076807d00020a9203ec4e1010609e400080890c3e251c058807d18ce27d406e8092827f1e0c4a087f500ee169c05a89f48107046407f8082810f09e415040838002020c033848708fa01f43ff8873129e05543c84083823209e40b080830232057c04383f30022017c1ef812184f20a842648bcd18720f540904083800204640af808707d220c400083e904f20a6c2d38bd3176e112c10e80b5031202743cf88550e8e020c4fd408781da057c08c808704f20584076813f01da0a6c2d382a1016a13245e68731187206bc25b81b90dea05543a8408784f2021c0b0c4db0541021e000865904f20f7c14d85a705422edc22584c903122f3404380f3010230e402f85030242109436c415f8232000404480ff02af11f4243861f15821ffa0aac1b913e1052e000887882870bbc251413f98c21f2a09ac3c10969046607681190cbe04960008870823303b408c8125090e0904093c48710090496081811980020464243887882330004076811190d2213c1ed883e81db03b4132810f80ce290a076c08909c203b407f810d04860042086c19f04f2017c1fb844281db09e407683768207318421d87e301ba1d0207fc29b18e903b6000819f00be0fdc17f812500d603b2079c21f043a14ac04e401789b2005a077c5c508b103a61f786fa81cb043450e40c5818a20ea06ac7a30f360f6c3ce40cd8f1617dc4ba40c785e6213a062c86507b6212a05fcc61017d030641c82f3109102fe3fc87d307b61f8a05ec2ef002102be3ed87a516461cea052c3f105da145427440a184d6290a045cbd5011617fa04cc19918f5022e05f80e8803f)) (q (ReplayFast.packedGroup 6 0x304a022c0bf0fbd00b600980bf000200b44f3862705e6042427285d50bbe15ac2db879d0876035c3d4861b0c3a32ec3ea87d701e2325c0bc86cd096a047c21b82bd051e1044079402d800201d427485e10afa177c2db85d70b3615841908013017e1f2c30b87c70f3628440878237078e00b406d81b705d6017c02287c913ca07e44f440bf89c202fc00084e10186121c01540c3818a000406188330002015c42140c38002031405980c3101e015c40840c38186031427485dd0a26032400085e10afa0434658820b073e0a341d381790c86325c02d80e700c5032600980b981720322062c0010695030e000801d09c202fe63084870eca2b0205cc1b3000502de3b888ad02f62512057c0771599028e23f8010813f17b43c6409d827217e42fd4091890e025a046c47b0a41017603384e480ab0fc4251405388fe028a028c4db019900ae0868876805300a45fb402587e2099a00ec025104a007443383fb09d621a2012c869004a218c4288307003a219c19084d3018a21942418a52804b007431f8866803b21a401588610026136c3d1802510c611f42708865003a13940c388148057219409d802510c61e8c3298657090213942ee85e10a2615f443080b3102a085c6418cb104160e7c24f8159049d00964308025003e205441a88090f461174329865710ca038c2438cb10a3e16041478291073a0eac25240258b6621a200ec0b310cd0016002841d0029001600e800507f2014200ec0050aae01441fb837f18be02440028557047e01441fb80bf003a023420e802b098e136c27b840506a2181c61c801106ee038408d842d186a0bdc04f805d079605940128af516a22cd456c8aad02820152012c383082e16ac28e802514ea030c53e402b819e317c0028557011a1074081809d013e02e405b83ff105203f40298001003a001420e8501051a155c02883f7017e02441cd83df085a00441bb82f7079602bc247802b143e05044fe402b94ea2bb41dc8af500562bda057c16301ea02bc001801303662afc3a440f58b56143428e8549004a060454140e1823a02e404040cf803a001464b4091883a0074002805107ee140c0ad8091098e0d440b88c39080a09442ab842d05560914303809f0172033a068c48300210106020877e815f02bc0b183b90829033e545801106ee0bdc1e58163019e16ac28e852f004a1d6c5418a7d070229d2067c417082a0c141c38b9e811b10741c4838f01c1007604680050aae317c218823f095e0ffc02881130039023620e805301a2001402885570226056c28182ab011a007608a8332800b317c20e80050a02140c263835102ce06740404005833a317c20e80cf045a084c13e84f7072e10f407a8005022e0072067c16b0556033a057c66d01ee329405740cf883a0244263840504a2317c04e824506160fdc06740c7818e1eaa059c0b3003d031e0638896821f05f41c28436821b21b442a884b07ca139c2eb859b18d620ea010c021001a070204dc61f013504263ec810912de0004422896d0f7a25aa084cc8f12e1040e20e80910426140206fca2501be10fa061c0c30831022e1a5808a81f70f8c5ef40f78bb221da079c3a90435025e4e88801000221d4668892114ce025c2b240ed873e1e92071c81510ca08643d1409b813621ba059c265052a0b140c88265052a0b0c132810f0456099467080b304d202d407140af815e1e9a071c9f50f32201c03b895481b3158c5d640cd855213fa012c0250b5903260338bb4818f06e4000880a818b2ff462284fc81830fbc09a40bf97fa094418d82df080902f63c7887101ba25e2057c7e101ba1cfa055c2f1105d028e17782c70e35026e43b847b10e902660088af909120c3a045c8670a86213203ec95505e6261203ac17707e900f601e81c080cb002409880e3182100be2458c60803f0004009801f091600bc13d83f7002100be00f848712ba007c2438013001e055c032827914d2112c01781da80cb049c43c402f888e0d6c27c84fb005d012609780e3029900be1ca8470804f0e541cb8502803f0124009801f004e31841ef802f096d0126013801f00260f7c1a5802f833217fc210842301e63242013c01f09d2175c01786f90bbe16dc00980490f9e019437c87cb0c320a6c01382150b02127427f83090f9101960cc854c8093007c01784e90bae2bcc37c85df0b6e177428982b3002604ec3ef861b0c3a019402487d880cb2bcc37c80530fad00be00f84e90bbe16dc2ee85130566004c09d8065018a0f4c03a882f0c860a6c01382150b021274281802f1061009e14d81951922169c0c28081004d01d638c84b5042a0dc2032c0130332153400f406380ca069a00fc075021a0be410f801318ba087404c812d013a04bc045801105ee09e460b8283003e072407380630c7a0e542154075817e0442032c1ed03e901660dc8362808f0a3463a4013800201640238103002501660238013090e20ea023c04700b2000c0d98bb5090e13843b28abe80b3000c02381b300b204845da4059976a121c5f587910e2617d2023c0590566004c02380130242335a02cc013090e000c0d9807500b2019444080c9046e16c404d8c7480cb121c46e405980ea004c243806500fa016204dc55f03860a3416c4059800606cc55f805905b501f6009806508fa121c07f805313610196009848700ca) (q (ReplayFast.packedGroup 6 0x26f406e8b1e806302c42fb809c804f003401085b300260a2427385df0b6e00040448013000606cc0138abf003a19cc1d7402f8ba20702014c231007d0036018800d03560004180803d0e5600ba006c0310142008401680010512139c2eb859b001a304406b8c670792211a006c021014200b4017828900620064005800d007600cc01c8029024607e42e440298112111c25380288073138400880ad1786179c0f94029806600dc003847303962ee40f281f9020e063c50b8a3314be27a45118a0b06ea07ec053815d005100c6099802f81420084017801f005a15b2017c0a1004200b400f8963014a24ea013cabf0219008600280890032007c018803909ca175c0108027005e31f43f6402f8112001427287bd030e2312013c0050002009a010c089000a00bc01880390042139201cc031000200140234031800a007c246848b135500be154822b0daa103c002805d0bae166c017803100ce00040234031803201742ea85a500ce00140448187019e007c45e80fb152a231a017c01f0fae1f945e787c8804f04644094021803203640c387d68033009c00c80050042000426c84d3005e00ac27285d71066031442c85bd0ae100be000861e8043009c0108019000a00bc1f8801e805f009c0108019000a2afc27385d70b3600bc49d83d1003d00be27385d70b3600bc22883c6805f06e402b87c8804f134c26c802706ee03ac17b8a4c8043006400284d312ce006400289630042139c2eb84d90002009c008848b005e1be404389e6805f03943ee40218002008401387bb002200bc0a84027803200140704021803200144b140198032008401384e70bae158426d8031005a08dc0d980030612258a018c021004e136c0168001108d009e26d8021005a022400c84d9000200c427385dd0a26009c30f801d102e20dc38c82190f49009e01084db005a136400c803109ce175c2b08039137a120402a8309004d00e601084db005a17dc01c898706121dea01cc02109b600b4018801909ce175c01c859b18662f3c06b801f0bbe16dc25a81790bae158464b80548073139c2eb856100aa0c2449d4031804200c4000810c8063006401084e70bae1584026830900a9009e00c84d3003e0c84069402189a6136404b8019004204244a289c9011a2702010c039004e00c400c804109a6136404b80010612012c010894b0fa201643b8404b93aa1e54663836280430964010878c8083134c01384d9012e25dc4c085c30fc1003e0078bb68073134c00c895f0072134c4d183c709a6136404b859f0b5e114c4cd403189a600c44c5403992720bcc4cd403189a6136404b80310072007c029893e8073134c4d6403189a6269a013c4d309b2025c000801d10ae2134015886f04b220f2010c0dd0c210066269801900fe134c3b2801900f2000404584d90b86025a00cc4db005a0a22007c0ff04f2169c00785e9011200041608019167a104c0fe8149018e132404181e1020a16ea00cc00f000200840e8803915a6009c00c80070381009e160821d043e02242f48097019a17a40448b6f01be12b40eb808102d22dec0c28b0f07ae0102007c0890bd2025c2d382c1006207440c4821f001e02041138027009500c600785a703fa087c04485e90e52013c03d803100d5013e00781fd0582087410f85e90112025c07181af144a0784231804f01be140c0138128809f17a41bb8947001e02240408497030a0634042804f013e0d3405740e3801e052426282c101c6062404040e38a0609dc24d40db83221532044c0db01120386190801e811303fc04484e106ed036e14d8bd301c20a6c5e984ad04f2036c0b68bb681c3140c212842701b709e411385a6819f22d40008811116e033c45c87bd0f61036645d80cf117222d401680051161033e64788ba819b009c18f40a180ce0282056c3fd038d0116149856f015900a60228028815b011429340ab8432176c58880d8810f0bbc055407384fe17a4061401f8186007c02689b7194e0042028c0770c750136000885b0fde26ac560898907ca2592023c85b0fde31844d5401f8186007c0238c8f0fe2232406289ad163a170c1468c75012d011e061801f018a01343de8047093a231410c805100ce1602028c7bd118a225425381d900e5011e02887bd118a225410c8073090226a42d881c3008e15cc1264073808a08643de86ef0b9a144421d84e50b02147c0da82010522035c2eb85e106fa15442be839f02f202b4293854f03d218a4039814102a61e02026c7ed090e1f2402687d6803f030c0628c8f0186007c4d680c3010e030c26c89a90902022200fc0cd003e1fc40dc854101fe025a066c26502c10316647800110ba03140598858818b0004647885d019a204c06282190f410336000848710b103160008c8f10ba208c28f88590f4213942f0857d073602fc0008813057a05e41fb8444818726bc4b48001018626ec4dc848710be31843f940c38e2a030c000885e818726e448782f1091218240dc87f28127276400289c080eb20f43a680770f4d018666f882c80ab23c4001404580020182016c045021200b4471801109160152022c02d002203a4022802d11be122c49783b70d7d0116022848b01250116008802d803e00b402280bf0f5e01d43d84045803e00b405f87b2805b00b402280bf04dd011624380bf008a1fa403ac69707ca) (ReplayFast.packedGroup 5 0x5ec05a802119462af200ac4a709b2005427f840f051a10d421782ba812700c404b801d01261c6463b845280ff020403f809d04721584656807a813f00040094005884a007a001c003000901d60018074813b000c05b409b800603da04bc003012d01f6001807c80db000c036409380061832034c00300d1024600180f8811b000c336408b8006215a044c0031199021e00188da810b000c498408380061f42040c003107901fe00188ac80f7000c4a9407980061dc2039c0030f0d01ae001879480cf000c39f40658006206a030c0031099017e00187e080bb000c401405b80061fda02cc0030f69015e001880680ab000c318405380062722028c00313c1013e0018954809b000c4d2404b80062612024c0030f31011e00187ea808b000c3d3403380061d32016c0030eed009600189808027000c43d400d86ca007a001c00d005a25e4009800318aa00340168193009200944d74013802600340168a111385004e050800301ae004c0228033001a00b402381790306189420789af0dee133c1b5404781ae00fa022c05f039100ce016800d1385000e0198003183100ce0068001005a02f2001c047005a0f940228047005a003400181b3047a15a42f0805d00662262023c00d005a0492022c0d50ef500b605980c9005a064c024800d0036007c012c13300b600a4012402d801a006c01680bf00ba17842be801f0266019402d80290046039c05487b6800b276402280050f1901164bb800110de037401388d3007227044a586f3028a051c1b78613133501060a28050804f09e40074005800a2762012c03700450016000886f0ffa036c469801f000a016c049894b13aa00942ba857b0ac216dc11c80d7192e05e401384b4804b0864099839f056e05e4146803704a5004e00080250026035c012800d0022122c27285d70ac208e441f884f00c2015a009c02d0026064c01fcc97003d00e6002801e804b004412b84e70bae166c0068979004a253200fc0730072000442e89ad0fe206e449f89b7003e0bbc2448608807b0bc40084039801a030a019c249002600343c7800110e226743008978806311ec0484027851201e2010c0bb034500360108031001a02e2010c03100ba17842be85dd0a26019c12484e1011200340138021000200f401987890f061d5c302878b0e7600e46418b93073e0ec41d084a102b2011201ec03d005500ce01985f7019e25d408087da80670b4c0844031801a009c0108001006200ca01ec67301da205a01cc75704161cea018c001011200340138021002613840188847013600ac41b8673018100c600181b309c200c42e640338026007408489bf0f06)))) (q (q (ReplayFast.packedGroup 4 0xfc00180a1005e00ec00981b900fa2882004c00d19c2005c031800900860134050828b0922069400d4017801a01340048043005201b465b8313002e006c0508286803700d46698283026e31ea00bc2851966023a004c00d19c20134223801709b207b4004802316b61662006c04d0992006c253806f09fe04f4140800c8037010c00d813d01420032026c0430002000c01f804d010e0244015404d8086025c0148003007e013403280810432024a026c1b90142314411d4043800600fc02181b9046e036c2b385a100aa000c026804f195e012a02ac003007e010c0dc82370052000c01f81b90ad201a40774033806600aa021c029000600040458061010200740158259012e03fc009402981420034014805519c20a1c145820d0926007c05380a50086042c073802280ab0284014800d099e08cc05380710046064c01b403f80ae020c0018001008a015402f801905e6025437180d7007e12b400284fc807f063c01f4091837208dc2b280a10b5e02ac0488458813b07ac357400d813a0034053401f8142007a057cbff03ed00860108a3114e627ca008c3ad002102b6183801081531224008401f8812007a053c40b003d029620d801e814304cc00f409d8786007a021c3c5003d002600480ca80670e9c040402180860004019807500ca) (ReplayFast.packedGroup 3 0x114015806500ea00740038219004100260058039000a0024006808900e6016c10c8013015e08da006c005001a019c00181b9046e15a400780ee802706e4001400d801600241d3800d00b2011c309805e801b00240058005000606e4009800c801300e4004401382f601dc1d382190d820054018400d801a000a005c039000a00040418081004e002c03f400f805a0bcc03c400d846a01640468639019d002e04280dd00f10026004800500d50026004808700a601ec02e813b046a009404d8040801309e40078050800f00cc00e400580020024003800b014200dc04e8019001a00140c7400d8dce007a005c0090016)) (q (ReplayFast.packedGroup 2 0xc0048005001e274c000897f000e2772007c00f0019000e1fd8002801f0fe4001400d89e6000a005c27f000500060008109003a272c4e1803d015218240dc87f8801317a40014007807a0262002cc710007001c04f80070012000c03e80048013001c02540058de600140244007804e00e400280010012) (q (ReplayFast.packedGroup 1 0x1c0008013133900060078003000e02b40008005001a005400b8011147a0d3c5b740178026275a00ac0d10d39004e0518a428007000c0064007801a) (ReplayFast.packedGroup 0 0x580090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17378 : (runProg 6 (evenMask 217) (s17378,get4 s17378 0) p17378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s17378 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5305 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),(R u61 Z6143 61),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2336,(R Z4083 u106 106)⟩,⟨⟨(R u7 Z317 7),(R Z5440 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1485 93),Z6786,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2671,(R Z4438 u45 45)⟩,⟨⟨(R u76 Z575 76),(R Z5678 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),(R Z7205 u28 28),(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,(R (R Z3260 u125 125) u128 128),(R Z4651 u114 114)⟩,⟨⟨(R Z780 u12 12),(R (R Z5786 u106 106) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1992 7),(R Z7774 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3642,(R (R Z5030 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5354 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1232 u86 86) u120 120),(R u61 Z6371 61),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,Z2435,(R (R Z4218 u86 86) u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5590 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1588,Z6858,Z1588,Z1588⟩,Z2832,(R Z4483 u45 45)⟩,⟨⟨(R u76 Z596 76),Z5700,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1818,(R Z7375 u116 116),Z1818,Z1818⟩,Z3382,(R Z4699 u120 120)⟩,⟨⟨Z804,(R Z5809 u107 107),Z804,Z804⟩,⟨Z2038,Z7834,Z2038,Z2038⟩,Z3713,(R (R Z5200 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5373 u106 106) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u61 (R Z6559 u28 28) 61),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R Z2504 u110 110) u128 128),(R Z4271 u102 102)⟩,⟨⟨Z386,(R (R Z5619 u107 107) u114 114),Z386,Z386⟩,⟨Z1640,Z6971,Z1640,Z1640⟩,(R (R Z2900 u54 54) u64 64),(R Z4562 u106 106)⟩,⟨⟨Z663,(R (R Z5732 u102 102) u114 114),Z663,Z663⟩,⟨Z1834,(R Z7591 u28 28),Z1834,Z1834⟩,Z3456,(R (R Z4936 u63 63) u86 86)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z5841 u114 114),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R (R Z2082 u102 102) u120 120),Z3780,(R (R Z5255 u86 86) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5397 u114 114),Z194,Z194⟩,⟨(R u84 Z1422 84),(R (R u61 Z6703 61) u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2620,Z4295⟩,⟨⟨(R Z461 u12 12),(R (R Z5655 u45 45) u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1701 65),(R Z7051 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3071,(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1909 117),(R Z7741 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3564,Z4995⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5872 u63 63) u120 120),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2243,Z3864,(R (R Z5275 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R u61 (R Z6195 u28 28) 61),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2345 u110 110) u125 125),Z4102⟩,⟨⟨(R u71 Z322 71),(R Z5466 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6811,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2678,(R Z4447 u114 114)⟩,⟨⟨(R u76 Z579 76),(R Z5682 u45 45),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1779,(R Z7251 u28 28),Z1779,Z1779⟩,Z3321,(R Z4670 u63 63)⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5793 u45 45) u107 107) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z2007 71),(R Z7801 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3658,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5360 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),(R (R u61 Z6443 61) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2452 u107 107),(R Z4235 u86 86)⟩,⟨⟨(R u7 Z341 7),(R Z5595 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1592 93),Z6865,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u117 Z2863 117),(R Z4502 u120 120)⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5708 u102 102) u106 106) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1822,Z7387,Z1822,Z1822⟩,Z3390,(R Z4706 u63 63)⟩,⟨⟨(R u65 Z843 65),(R (R Z5823 u45 45) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2045,(R Z7851 u116 116),Z2045,Z2045⟩,Z3722,(R (R Z5212 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5377 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1341,(R u61 Z6611 61),Z1341,Z1341⟩,(R u121 Z2547 121),(R Z4276 u106 106)⟩,⟨⟨(R u65 Z418 65),(R Z5630 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1657 u128 128),Z6981,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2957 121),(R (R Z4568 u106 106) u114 114)⟩,⟨⟨Z679,(R (R (R Z5740 u102 102) u114 114) u120 120),Z679,Z679⟩,⟨Z1838,(R Z7596 u28 28),Z1838,Z1838⟩,Z3475,(R Z4946 u114 114)⟩,⟨⟨(R Z940 u20 20),(R Z5850 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3825,(R (R (R Z5260 u45 45) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5402 u63 63),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1427,(R Z6738 u28 28),Z1427,Z1427⟩,Z2655,Z4307⟩,⟨⟨(R u76 Z478 76),(R (R Z5662 u63 63) u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1718,(R (R Z7135 u28 28) u116 116),Z1718,Z1718⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1925,(R Z7749 u28 28),Z1925,Z1925⟩,Z3570,(R Z5001 u63 63)⟩,⟨⟨(R (R Z1049 u29 29) u53 53),(R u61 Z6015 61),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,Z2248,Z3881,(R (R (R Z5282 u86 86) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5342 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),(R u61 Z6247 61),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2406,(R Z4191 u86 86)⟩,⟨⟨(R u71 Z327 71),(R (R Z5473 u45 45) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1559,(R Z6843 u28 28),Z1559,Z1559⟩,(R u118 (R u117 Z2749 117) 118),(R Z4458 u120 120)⟩,⟨⟨(R u76 Z585 76),(R Z5690 u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1792,Z7273,Z1792,Z1792⟩,Z3333,(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u76 Z796 76),(R (R Z5799 u107 107) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u71 Z2016 71),(R Z7815 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3674,(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5364 u102 102) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u61 Z6515 61),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2475 u46 46) u64 64),(R Z4248 u86 86)⟩,⟨⟨(R u71 Z361 71),(R (R Z5609 u45 45) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1604,Z6874,Z1604,Z1604⟩,Z2868,(R Z4512 u63 63)⟩,⟨⟨Z632,(R (R Z5715 u102 102) u106 106),Z632,Z632⟩,⟨Z1826,(R Z7446 u28 28),Z1826,Z1826⟩,Z3427,(R (R Z4728 u63 63) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5829 u45 45) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2050,Z3759,(R (R Z5237 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5383 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u61 Z6639 61),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,Z2576,(R Z4283 u45 45)⟩,⟨⟨(R u65 Z427 65),(R (R Z5640 u114 114) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),(R Z6996 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4579 u106 106) u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5745 u102 102),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1866,(R Z7716 u116 116),Z1866,Z1866⟩,Z3528,Z4959⟩,⟨⟨(R u84 Z997 84),(R Z5855 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2194,Z3832,(R (R Z5266 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5407 u63 63) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1431 84),Z6744,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2660 u116 116),(R Z4334 u107 107)⟩,⟨⟨Z512,(R (R Z5666 u106 106) u114 114),Z512,Z512⟩,⟨Z1726,Z7154,Z1726,Z1726⟩,(R (R Z3121 u116 116) u122 122),(R (R Z4626 u45 45) u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z5773 u63 63) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7753 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3613,(R Z5010 u102 102)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R u61 Z6047 61),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2256,Z3955,(R (R Z5290 u45 45) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5349 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1197,(R u61 Z6299 61),Z1197,Z1197⟩,(R Z2426 u63 63),(R (R Z4212 u86 86) u102 102)⟩,⟨⟨(R u71 Z331 71),(R (R Z5498 u63 63) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1582 93),Z6848,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u117 Z2764 117),(R Z4467 u63 63)⟩,⟨⟨(R u76 Z591 76),(R (R Z5695 u114 114) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1813 u107 107),(R Z7288 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3351,(R Z4688 u114 114)⟩,⟨⟨Z800,(R (R (R Z5804 u107 107) u114 114) u120 120),Z800,Z800⟩,⟨(R u71 Z2023 71),(R Z7825 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3707,(R Z5056 u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5368 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u61 (R Z6543 u28 28) 61),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2485,Z4263⟩,⟨⟨(R u71 Z367 71),(R Z5615 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6883 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2885,(R Z4546 u102 102)⟩,⟨⟨Z647,(R (R Z5723 u102 102) u107 107),Z647,Z647⟩,⟨Z1830,(R Z7491 u28 28),Z1830,Z1830⟩,Z3445,(R (R Z4927 u86 86) u106 106)⟩,⟨⟨Z882,(R (R (R Z5836 u45 45) u63 63) u120 120),Z882,Z882⟩,(R Z2078 u102 102),Z3763,(R (R Z5247 u86 86) u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5391 u45 45) u114 114),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1390,(R (R u61 Z6683 61) u116 116),Z1390,Z1390⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4288⟩,⟨⟨Z446,Z5645,Z446,Z446⟩,⟨(R u65 Z1694 65),(R Z7020 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z3055 121),(R (R Z4586 u63 63) u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z5754 u106 106) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1870 u116 116),(R Z7734 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3534,(R Z4988 u120 120)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5862 u63 63) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2210 u41 41) u59 59),Z3860,(R (R Z5270 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R Z5416 u63 63) u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6757,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2664 u116 116),Z4422⟩,⟨⟨(R u76 Z522 76),(R (R Z5672 u45 45) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7165 u116 116),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z3256,(R Z4642 u45 45)⟩,⟨⟨Z758,(R (R (R Z5778 u63 63) u106 106) u114 114),Z758,Z758⟩,⟨(R u7 Z1984 7),(R (R Z7764 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3617,(R (R Z5020 u63 63) u106 106)⟩,⟨⟨(R u7 Z1137 7),(R u61 Z6079 61),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u76 Z2287 76),Z4058,(R (R Z5297 u63 63) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5310 u86 86) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1158 71),(R u61 Z6155 61),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2339,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z5445 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1487 93),(R Z6791 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2672,(R Z4439 u45 45)⟩,⟨⟨(R u76 Z576 76),(R (R Z5679 u63 63) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1765,(R Z7217 u28 28),Z1765,Z1765⟩,(R (R Z3261 u125 125) u128 128),Z4654⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5787 u63 63) u106 106) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1995 7),(R Z7780 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3644,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5355 u45 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1265 121),(R u61 Z6387 61),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2437,(R (R Z4223 u45 45) u86 86)⟩,⟨⟨(R u7 Z337 7),Z5591,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1589,Z6859,Z1589,Z1589⟩,(R Z2850 u63 63),(R Z4490 u114 114)⟩,⟨⟨(R u76 Z597 76),(R Z5705 u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1819,Z7377,Z1819,Z1819⟩,Z3385,(R Z4700 u120 120)⟩,⟨⟨Z808,(R (R Z5814 u107 107) u120 120),Z808,Z808⟩,⟨Z2041,(R Z7844 u116 116),Z2041,Z2041⟩,Z3715,(R Z5201 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5374 u45 45) u106 106),Z88,Z88⟩,⟨(R Z1338 u122 122),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2505 u128 128),(R Z4272 u102 102)⟩,⟨⟨(R u1 Z389 1),(R Z5623 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6975,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2904 u54 54) u64 64),(R Z4563 u106 106)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5735 u102 102) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1835,(R Z7593 u28 28),Z1835,Z1835⟩,Z3458,(R Z4941 u102 102)⟩,⟨⟨Z917,(R (R Z5842 u63 63) u114 114),Z917,Z917⟩,(R u121 Z2126 121),Z3782,(R Z5256 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5398,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1423 76),(R (R u61 Z6711 61) u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2623,(R Z4302 u120 120)⟩,⟨⟨(R u76 Z467 76),(R Z5656 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1703 65),Z7075,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z4599 u107 107) u114 114)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5762 u45 45) u106 106) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1911 117),(R Z7742 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3566,(R Z4996 u114 114)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R u61 Z5971 61),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2244,Z3866,(R (R (R Z5276 u63 63) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R u61 Z6219 61),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2346 u110 110) u125 125),Z4114⟩,⟨⟨(R u71 Z324 71),(R (R Z5467 u106 106) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6816 u116 116),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2680,(R Z4448 u114 114)⟩,⟨⟨(R u76 Z582 76),(R (R Z5684 u45 45) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1787,(R Z7253 u28 28),Z1787,Z1787⟩,Z3323,(R Z4674 u114 114)⟩,⟨⟨(R u76 Z791 76),(R (R Z5794 u45 45) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2010 71),Z7808,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3661,(R (R Z5044 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5361,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u61 Z6471 61),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2453 u107 107),(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R u7 Z342 7),Z5596,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1594 93),Z6866,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u117 Z2864 117),Z4506⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5710 u102 102) u106 106),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1823,Z7416,Z1823,Z1823⟩,Z3415,(R Z4707 u63 63)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5825 u45 45) u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2046,Z3753,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5379 u106 106) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,(R u61 Z6615 61),Z1358,Z1358⟩,(R u121 Z2548 121),(R Z4278 u107 107)⟩,⟨⟨(R u65 Z421 65),(R Z5632 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6993 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2961 121),(R Z4570 u106 106)⟩,⟨⟨Z680,(R (R Z5741 u102 102) u114 114),Z680,Z680⟩,⟨Z1839,Z7614,Z1839,Z1839⟩,Z3498,(R Z4949 u120 120)⟩,⟨⟨(R u84 Z950 84),(R (R Z5851 u63 63) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z2160 u41 41) u58 58),Z3828,(R (R Z5261 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5403 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6740,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2656,Z4308⟩,⟨⟨(R u76 Z480 76),(R (R Z5663 u106 106) u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1720,Z7145,Z1720,Z1720⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4614 u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R Z5768 u106 106) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1928,(R Z7750 u28 28),Z1928,Z1928⟩,Z3572,(R Z5005 u102 102)⟩,⟨⟨(R u117 (R u93 Z1064 93) 117),(R (R u61 Z6023 61) u116 116),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,Z2250,Z3899,(R (R Z5283 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5344 u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),(R u61 (R Z6255 u28 28) 61),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2408,(R Z4203 u86 86)⟩,⟨⟨(R u71 Z328 71),(R Z5474 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z6844 u28 28),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R u118 (R u117 Z2755 117) 118),Z4462⟩,⟨⟨(R u76 Z587 76),Z5691,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1794,Z7274,Z1794,Z1794⟩,Z3335,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u76 Z797 76),(R Z5800 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2018 71),Z7818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3675,Z5049⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5365 u45 45) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u61 Z6519 61),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4251 u63 63) u86 86)⟩,⟨⟨(R u71 Z362 71),(R Z5610 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,(R Z6876 u116 116),Z1606,Z1606⟩,Z2869,(R (R Z4518 u102 102) u107 107)⟩,⟨⟨(R u93 Z635 93),(R (R Z5718 u102 102) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1827,(R Z7466 u116 116),Z1827,Z1827⟩,Z3430,(R Z4730 u63 63)⟩,⟨⟨Z864,(R Z5830 u45 45),Z864,Z864⟩,Z2061,Z3760,(R (R Z5238 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5384 u107 107) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1379,(R (R u61 Z6647 61) u116 116),Z1379,Z1379⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),Z4285⟩,⟨⟨(R u65 Z428 65),(R Z5641 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R (R Z6999 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3045 121),(R Z4582 u106 106)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5750 u102 102) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1867 u116 116),Z7723,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3530,(R Z4960 u114 114)⟩,⟨⟨(R u84 Z998 84),(R (R Z5856 u63 63) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2196,Z3854,(R (R (R Z5267 u63 63) u86 86) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5409 u120 120),Z247,Z247⟩,⟨(R u76 Z1432 76),Z6745,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2661 u116 116),(R Z4338 u45 45)⟩,⟨⟨(R Z514 u12 12),(R (R Z5669 u106 106) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1729,Z7155,Z1729,Z1729⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4627 u45 45) u114 114)⟩,⟨⟨(R u71 Z746 71),(R (R Z5774 u106 106) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7754 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3614,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R u61 Z6059 61),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2259,(R Z3963 u120 120),(R (R (R Z5291 u45 45) u63 63) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1205 u20 20),(R u61 (R Z6311 u28 28) 61),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2429,(R (R Z4213 u86 86) u106 106)⟩,⟨⟨(R u71 Z332 71),(R Z5587 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1583 93),Z6849,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R u117 Z2771 117) u125 125),(R Z4474 u106 106)⟩,⟨⟨(R u76 Z592 76),(R Z5696 u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1815 u107 107),Z7326,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3352,(R (R Z4691 u63 63) u114 114)⟩,⟨⟨(R u76 Z801 76),(R (R Z5805 u107 107) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z2030,(R Z7828 u116 116),Z2030,Z2030⟩,Z3708,(R (R Z5197 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5370 u102 102) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 (R Z6547 u28 28) 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2489,Z4266⟩,⟨⟨(R u71 Z368 71),(R (R Z5616 u63 63) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6926,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2888,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z652,(R (R (R Z5726 u45 45) u102 102) u114 114),Z652,Z652⟩,⟨Z1831,(R Z7522 u28 28),Z1831,Z1831⟩,Z3446,(R (R Z4931 u86 86) u114 114)⟩,⟨⟨Z884,(R (R Z5837 u45 45) u63 63),Z884,Z884⟩,(R (R Z2079 u102 102) u120 120),Z3764,(R (R Z5248 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5394 u45 45) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1391,(R u61 Z6691 61),Z1391,Z1391⟩,(R (R Z2586 u54 54) u58 58),(R Z4290 u114 114)⟩,⟨⟨Z450,(R Z5650 u120 120),Z450,Z450⟩,⟨(R u65 Z1695 65),(R Z7029 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z3057 121),(R (R Z4587 u63 63) u106 106)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z7735 u28 28),Z1871,Z1871⟩,Z3545,Z4989⟩,⟨⟨(R u84 Z1013 84),(R Z5866 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2212 u41 41) u59 59),Z3861,(R (R (R Z5271 u86 86) u106 106) u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5417 u63 63),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u84 Z1438 84),Z6760,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2667,(R Z4426 u102 102)⟩,⟨⟨(R u76 Z525 76),(R Z5673 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z7168 u116 116),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z3257,(R (R Z4646 u45 45) u63 63)⟩,⟨⟨Z774,(R (R Z5780 u106 106) u120 120),Z774,Z774⟩,⟨(R u7 Z1986 7),(R (R Z7766 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3618,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R u7 Z1139 7),(R u61 Z6083 61),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u76 Z2288 76),Z4062,(R (R Z5298 u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5311 u63 63) u86 86) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),(R (R u61 Z6163 61) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2342 u110 110) u125 125),(R Z4097 u114 114)⟩,⟨⟨(R u71 Z320 71),(R (R Z5464 u106 106) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6808 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2674,Z4442⟩,⟨⟨(R u76 Z577 76),(R Z5680 u45 45),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1770,Z7220,Z1770,Z1770⟩,(R Z3263 u125 125),Z4655⟩,⟨⟨Z787,(R (R Z5788 u63 63) u106 106),Z787,Z787⟩,⟨(R u7 Z1996 7),Z7798,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3645,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5356,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u61 (R Z6411 u28 28) 61),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2441,(R Z4226 u86 86)⟩,⟨⟨(R u7 Z339 7),(R Z5592 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1590 93),(R Z6861 u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2851 u53 53) u63 63),(R Z4491 u114 114)⟩,⟨⟨(R u76 Z598 76),(R (R Z5706 u63 63) u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1820,(R Z7381 u116 116),Z1820,Z1820⟩,Z3386,Z4702⟩,⟨⟨(R u1 Z814 1),(R (R Z5816 u63 63) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2042,Z7845,Z2042,Z2042⟩,Z3716,(R (R Z5202 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5375 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u61 (R Z6567 u28 28) 61),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2506 u110 110) u128 128),(R Z4274 u106 106)⟩,⟨⟨(R u1 Z398 1),(R (R Z5626 u45 45) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6976,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2955 121),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5736 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1836,(R Z7594 u28 28),Z1836,Z1836⟩,Z3469,(R Z4942 u106 106)⟩,⟨⟨Z932,(R Z5844 u120 120),Z932,Z932⟩,(R u121 Z2128 121),Z3783,(R (R Z5257 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5400 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1425 84),Z6731,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2632,(R Z4303 u120 120)⟩,⟨⟨(R u76 Z469 76),(R (R Z5657 u102 102) u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1706,Z7100,Z1706,Z1706⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z4602 u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5765 u45 45) u106 106) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u117 Z1914 117),(R Z7743 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3568,(R Z4999 u120 120)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R u61 (R Z5991 u28 28) 61),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2245,Z3868,(R (R (R Z5277 u45 45) u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5340,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R (R u61 Z6227 61) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2347 u125 125),(R Z4118 u63 63)⟩,⟨⟨(R u71 Z325 71),(R (R Z5470 u106 106) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,(R Z6840 u28 28),Z1553,Z1553⟩,Z2683,Z4450⟩,⟨⟨(R u76 Z583 76),(R Z5685 u45 45),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1788,(R Z7254 u28 28),Z1788,Z1788⟩,Z3325,(R Z4675 u114 114)⟩,⟨⟨Z794,(R (R (R Z5795 u45 45) u63 63) u107 107),Z794,Z794⟩,⟨(R u71 Z2012 71),(R Z7810 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3665,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5362 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),(R u61 (R Z6495 u28 28) 61),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,(R Z4246 u86 86)⟩,⟨⟨(R u7 Z343 7),(R Z5606 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1595 93),(R Z6867 u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u117 Z2865 117),Z4508⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5711 u102 102) u106 106) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1824,Z7439,Z1824,Z1824⟩,Z3422,(R Z4722 u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5826 u45 45) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2047,Z3756,(R Z5235 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5380 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R u61 Z6623 61) u116 116),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4279 u107 107)⟩,⟨⟨(R u65 Z422 65),Z5636,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z6994 u28 28),Z1659,Z1659⟩,(R u121 Z2962 121),(R Z4571 u106 106)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5742 u63 63) u102 102) u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1848,(R Z7625 u116 116),Z1848,Z1848⟩,Z3505,Z4950⟩,⟨⟨(R u84 Z952 84),(R Z5852 u63 63),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3829,(R (R (R Z5262 u86 86) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5405 u114 114) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1429 84),Z6741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2657,(R Z4310 u63 63)⟩,⟨⟨(R Z491 u106 106),(R (R Z5664 u45 45) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1723,(R Z7150 u116 116),Z1723,Z1723⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4618 u63 63) u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5771 u106 106) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1931,(R Z7751 u28 28),Z1931,Z1931⟩,Z3579,(R (R Z5006 u102 102) u114 114)⟩,⟨⟨(R u117 (R u93 Z1067 93) 117),(R u61 Z6031 61),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,Z2253,(R Z3939 u107 107),(R (R (R Z5286 u45 45) u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5345,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R u61 Z6271 61),Z1182,Z1182⟩,(R (R Z2424 u45 45) u63 63),(R Z4206 u86 86)⟩,⟨⟨(R u71 Z329 71),(R (R Z5482 u45 45) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1580 93),(R Z6845 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u117 Z2758 117),Z4464⟩,⟨⟨(R u76 Z588 76),(R Z5692 u63 63),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1797,(R Z7276 u116 116),Z1797,Z1797⟩,Z3337,(R (R Z4684 u114 114) u120 120)⟩,⟨⟨Z798,(R (R Z5801 u63 63) u107 107),Z798,Z798⟩,⟨(R u71 Z2021 71),Z7820,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3677,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5366 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,(R (R u61 Z6527 61) u116 116),Z1288,Z1288⟩,(R (R Z2478 u46 46) u64 64),Z4254⟩,⟨⟨(R u71 Z363 71),(R (R Z5611 u106 106) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,(R Z6879 u116 116),Z1614,Z1614⟩,(R Z2876 u120 120),(R (R Z4531 u102 102) u114 114)⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1828,(R Z7472 u116 116),Z1828,Z1828⟩,Z3441,(R Z4732 u63 63)⟩,⟨⟨Z869,(R (R Z5831 u45 45) u63 63),Z869,Z869⟩,Z2074,Z3761,(R Z5245 u86 86)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5387 u107 107) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1388,(R (R u61 Z6667 61) u116 116),Z1388,Z1388⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4286⟩,⟨⟨(R u65 Z431 65),(R (R Z5642 u63 63) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z7014 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3046 121),(R Z4583 u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z5752 u63 63) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1868 u116 116),(R Z7728 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3531,Z4979⟩,⟨⟨(R u84 Z999 84),(R (R Z5860 u114 114) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2198,Z3858,(R (R (R Z5268 u86 86) u106 106) u107 107)⟩⟩,⟨⟨⟨Z262,Z5410,Z262,Z262⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6746 u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2662 u116 116),Z4342⟩,⟨⟨(R Z515 u12 12),(R Z5670 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1731,(R Z7156 u116 116),Z1731,Z1731⟩,Z3254,(R Z4630 u45 45)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,(R (R Z7761 u28 28) u116 116),Z1977,Z1977⟩,Z3615,(R (R Z5018 u106 106) u120 120)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R u61 (R Z6063 u28 28) 61),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2285,Z3967,(R (R Z5292 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5352 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1213 84),(R u61 Z6323 61),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2430,(R (R Z4215 u86 86) u106 106)⟩,⟨⟨(R u71 Z333 71),(R Z5588 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1585,(R Z6854 u116 116),Z1585,Z1585⟩,Z2825,(R Z4475 u106 106)⟩,⟨⟨(R u76 Z593 76),(R (R Z5697 u63 63) u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1816 u107 107),Z7337,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3353,(R (R Z4692 u63 63) u114 114)⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5806 u63 63) u107 107) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z2033,(R Z7830 u116 116),Z2033,Z2033⟩,Z3710,(R (R Z5198 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5371 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u61 (R Z6551 u28 28) 61),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2501 u110 110) u128 128),Z4267⟩,⟨⟨(R u71 Z369 71),(R (R Z5617 u45 45) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6941,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2897,(R (R Z4558 u45 45) u106 106)⟩,⟨⟨Z653,(R (R (R Z5729 u45 45) u102 102) u120 120),Z653,Z653⟩,⟨Z1832,(R (R Z7529 u28 28) u116 116),Z1832,Z1832⟩,Z3452,(R (R Z4934 u86 86) u120 120)⟩,⟨⟨(R u84 Z892 84),(R Z5838 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z2080 u102 102) u120 120),Z3776,(R (R Z5249 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5395 u45 45),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1392,(R (R u61 Z6695 61) u116 116),Z1392,Z1392⟩,Z2613,(R Z4291 u114 114)⟩,⟨⟨Z459,(R (R Z5651 u63 63) u120 120),Z459,Z459⟩,⟨(R u65 Z1698 65),Z7038,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3059 121),(R (R Z4590 u45 45) u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5758 u106 106) u107 107) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1893 u45 45),(R Z7738 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3550,(R Z4993 u107 107)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5867 u63 63) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2213 u41 41) u59 59),Z3862,(R (R Z5272 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),Z5431,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u76 Z1439 76),(R Z6762 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2668,(R Z4430 u106 106)⟩,⟨⟨(R Z545 u107 107),(R Z5675 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z7170 u116 116),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4647 u45 45) u63 63)⟩,⟨⟨Z778,(R Z5781 u106 106),Z778,Z778⟩,⟨(R u7 Z1987 7),(R (R Z7768 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3619,(R (R Z5026 u107 107) u120 120)⟩,⟨⟨(R u7 Z1146 7),(R (R u61 Z6095 61) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2289 u106 106) u107 107),Z4070,(R (R Z5301 u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5312 u63 63) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),(R u61 Z6183 61),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2344 u110 110) u125 125),(R Z4098 u114 114)⟩,⟨⟨(R u71 Z321 71),(R (R Z5465 u45 45) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6810,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2677,(R Z4446 u114 114)⟩,⟨⟨(R u76 Z578 76),(R (R Z5681 u45 45) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1773,Z7223,Z1773,Z1773⟩,Z3319,Z4666⟩,⟨⟨Z788,(R (R (R Z5790 u45 45) u107 107) u114 114),Z788,Z788⟩,⟨(R u7 Z1997 7),Z7799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3649,Z5040⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5357 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R u61 Z6435 61),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2443,(R Z4227 u86 86)⟩,⟨⟨(R u7 Z340 7),Z5593,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1591 93),Z6864,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u117 Z2862 117),Z4495⟩,⟨⟨Z599,(R Z5707 u63 63),Z599,Z599⟩,⟨Z1821,Z7383,Z1821,Z1821⟩,Z3388,Z4703⟩,⟨⟨(R u65 Z840 65),(R Z5821 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2044,(R Z7846 u116 116),Z2044,Z2044⟩,Z3719,(R Z5206 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5376 u106 106) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R u61 Z6587 61),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4275 u106 106)⟩,⟨⟨(R u65 Z415 65),(R Z5627 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6977,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2956 121),(R (R Z4567 u106 106) u114 114)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5738 u102 102) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1837,(R (R Z7595 u28 28) u116 116),Z1837,Z1837⟩,Z3471,(R Z4943 u107 107)⟩,⟨⟨Z935,Z5845,Z935,Z935⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3823,(R (R (R Z5258 u86 86) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5401,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u76 Z1426 76),Z6733,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2651,Z4306⟩,⟨⟨(R u76 Z477 76),(R Z5661 u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1712,(R Z7130 u28 28),Z1712,Z1712⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z4603 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5766 u45 45) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1919 u102 102),(R (R Z7746 u28 28) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3569,Z5000⟩,⟨⟨Z1023,(R u61 Z6003 61),Z1023,Z1023⟩,Z2247,Z3875,(R (R Z5278 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5341 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1171 71),(R u61 Z6231 61),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2401,(R Z4190 u86 86)⟩,⟨⟨(R u71 Z326 71),(R Z5471 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1558,(R Z6841 u28 28),Z1558,Z1558⟩,(R u118 (R u117 Z2748 117) 118),Z4451⟩,⟨⟨(R u76 Z584 76),(R (R Z5686 u45 45) u63 63),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1791,(R (R Z7255 u28 28) u116 116),Z1791,Z1791⟩,Z3326,(R Z4676 u114 114)⟩,⟨⟨(R u76 Z795 76),(R (R Z5796 u107 107) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2013 71),(R Z7813 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3672,(R (R Z5046 u63 63) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5363 u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R u61 Z6503 61),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2463,(R Z4247 u86 86)⟩,⟨⟨(R u7 Z344 7),(R (R Z5608 u106 106) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1597,(R Z6872 u116 116),Z1597,Z1597⟩,(R u117 Z2866 117),(R Z4510 u63 63)⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5714 u102 102) u106 106) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1825,Z7443,Z1825,Z1825⟩,Z3425,(R Z4724 u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5827 u45 45) u63 63) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2048,Z3757,(R (R Z5236 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5381 u63 63) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u61 Z6627 61),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4282 u45 45)⟩,⟨⟨(R u65 Z424 65),(R Z5638 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z6995 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),(R (R Z4578 u106 106) u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5744 u102 102) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1849,Z7673,Z1849,Z1849⟩,Z3524,(R Z4956 u106 106)⟩,⟨⟨Z969,(R (R Z5854 u114 114) u120 120),Z969,Z969⟩,(R (R Z2162 u46 46) u58 58),Z3830,(R (R (R Z5265 u86 86) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5406 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u76 Z1430 76),Z6743,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2659,(R Z4311 u63 63)⟩,⟨⟨Z493,(R Z5665 u106 106),Z493,Z493⟩,⟨Z1724,Z7153,Z1724,Z1724⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4625 u45 45) u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z5772 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,(R (R Z7752 u28 28) u116 116),Z1937,Z1937⟩,Z3611,(R (R Z5009 u102 102) u120 120)⟩,⟨⟨Z1088,(R u61 Z6043 61),Z1088,Z1088⟩,Z2254,(R Z3943 u45 45),(R (R (R Z5289 u45 45) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5346 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,(R u61 Z6279 61),Z1191,Z1191⟩,(R (R Z2425 u45 45) u63 63),(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u71 Z330 71),(R Z5497 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1581 93),(R (R Z6846 u28 28) u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u117 Z2761 117),(R Z4466 u63 63)⟩,⟨⟨(R u76 Z590 76),(R Z5693 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1803,(R Z7285 u116 116),Z1803,Z1803⟩,Z3339,(R Z4686 u114 114)⟩,⟨⟨Z799,(R (R Z5802 u107 107) u114 114),Z799,Z799⟩,⟨(R u71 Z2022 71),Z7823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3679,(R (R Z5055 u63 63) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5367 u102 102) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u61 (R Z6539 u28 28) 61),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,(R (R Z2480 u46 46) u64 64),Z4262⟩,⟨⟨(R u71 Z364 71),(R (R Z5614 u106 106) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6881 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2884,(R Z4535 u102 102)⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5722 u102 102) u107 107) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1829,Z7482,Z1829,Z1829⟩,Z3443,(R (R Z4926 u86 86) u102 102)⟩,⟨⟨Z873,(R (R Z5835 u45 45) u120 120),Z873,Z873⟩,(R (R Z2077 u102 102) u120 120),Z3762,(R (R Z5246 u63 63) u86 86)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5388 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1389,(R u61 Z6675 61),Z1389,Z1389⟩,(R (R Z2584 u49 49) u58 58),Z4287⟩,⟨⟨Z440,(R Z5644 u120 120),Z440,Z440⟩,⟨(R u65 Z1692 65),Z7017,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3048 121),(R (R Z4585 u63 63) u106 106)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1869 u116 116),Z7729,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3533,(R Z4985 u114 114)⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z5861 u63 63) u114 114) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2207,Z3859,(R (R (R Z5269 u45 45) u86 86) u106 106)⟩⟩,⟨⟨⟨Z267,(R Z5415 u120 120),Z267,Z267⟩,⟨(R u84 Z1435 84),Z6749,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2663 u116 116),Z4362⟩,⟨⟨(R Z518 u12 12),(R (R Z5671 u63 63) u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R Z7161 u116 116),(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,Z3255,(R Z4631 u45 45)⟩,⟨⟨(R u71 Z751 71),(R (R Z5777 u106 106) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),(R Z7763 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3616,(R Z5019 u106 106)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R u61 Z6071 61),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u76 Z2286 76),(R Z4055 u86 86),(R Z5296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5353 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1225 84),(R (R u61 Z6343 61) u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2431,(R (R Z4216 u86 86) u106 106)⟩,⟨⟨Z334,(R Z5589 u107 107),Z334,Z334⟩,⟨Z1586,Z6856,Z1586,Z1586⟩,Z2831,(R Z4481 u45 45)⟩,⟨⟨(R u76 Z594 76),(R Z5699 u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1817 u107 107),Z7347,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3355,(R Z4698 u120 120)⟩,⟨⟨(R u76 Z803 76),(R (R Z5808 u107 107) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2035,(R Z7832 u116 116),Z2035,Z2035⟩,Z3712,(R (R Z5199 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5372 u63 63) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u61 (R Z6555 u28 28) 61),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R Z2503 u110 110) u128 128),(R Z4270 u102 102)⟩,⟨⟨(R u71 Z370 71),(R Z5618 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1638,Z6959,Z1638,Z1638⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4559 u45 45) u106 106)⟩,⟨⟨Z654,(R (R Z5730 u45 45) u102 102),Z654,Z654⟩,⟨Z1833,(R Z7590 u28 28),Z1833,Z1833⟩,Z3454,(R Z4935 u86 86)⟩,⟨⟨(R u84 Z904 84),(R (R Z5840 u114 114) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2081 u120 120),Z3778,(R (R Z5250 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5396 u45 45) u63 63),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1421,(R u61 Z6699 61),Z1421,Z1421⟩,Z2619,Z4294⟩,⟨⟨Z460,(R (R Z5653 u102 102) u106 106),Z460,Z460⟩,⟨(R u65 Z1700 65),(R Z7043 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z3069 u107 107),(R Z4594 u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5759 u106 106) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R Z7739 u28 28) u116 116),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,Z3563,(R Z4994 u45 45)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5868 u63 63),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2242,Z3863,(R (R (R Z5274 u86 86) u106 106) u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z5433 u106 106),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6777 u116 116),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2669,(R Z4434 u107 107)⟩,⟨⟨(R u76 Z573 76),(R (R Z5677 u107 107) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z7200 u116 116),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,(R (R Z3259 u125 125) u128 128),(R Z4650 u114 114)⟩,⟨⟨(R Z779 u12 12),(R (R Z5782 u63 63) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1990 7),Z7769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3620,(R Z5027 u107 107)⟩,⟨⟨(R u7 Z1148 7),(R u61 (R Z6131 u28 28) 61),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2332,(R Z4082 u106 106),(R (R Z5304 u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17378 ok17378)
