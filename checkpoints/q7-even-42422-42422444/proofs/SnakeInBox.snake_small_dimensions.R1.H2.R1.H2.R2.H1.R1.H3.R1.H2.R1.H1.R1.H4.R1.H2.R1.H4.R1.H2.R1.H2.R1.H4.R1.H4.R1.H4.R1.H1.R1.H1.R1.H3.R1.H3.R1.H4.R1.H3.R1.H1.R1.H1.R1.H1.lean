import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s34145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 9150566928849641881624) (lf 35736342732817) (lf 35736342732817)) (node (lf 1564735) (lf 1144024264971223112) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 999900282413105174) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 10847144912192639614982) (lf 126454307012636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 125358956118106) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929871) (lf 108862657576996) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 900818890849321012) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 7379517383576880857140) (lf 4228259887) (lf 4228259887)) (node (lf 5167996941) (lf 6125039683181291503624) (lf 5167996941) (lf 5167996941)) (node (lf 1859795) (lf 122058944790596) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 15704342535) (lf 10805780629) (lf 10805780629)) (node (lf 169328347856932) (lf 125356540198966) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672326) (lf 882806691430170636) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 9150638986443679940632) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200686117047) (lf 8855464086054305038408) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219110) (lf 7305631313796454940698) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589989) (lf 9372062967922403770396) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735787) (lf 12349423658) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876947) (lf 1080963973643681803) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 12080218164) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 936849886690279432) (lf 7449862223) (lf 7449862223)) (lf 16712130791)) (node (node (lf 10671579283) (lf 1144039658134208523) (lf 10671579283) (lf 10671579283)) (node (lf 34638307581975) (lf 900825483691229248) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 114358605185036) (lf 122610245001371) (lf 122610245001371)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 175926222913568) (lf 1035947767908483148) (lf 175926222913568) (lf 175926222913568)) (node (lf 1925227) (lf 7305658338692754096160) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 864774700399067160) (lf 1433735) (lf 1433735)) (node (lf 11611234467) (lf 9150449846254446313516) (lf 11611234467) (lf 11611234467)) (node (lf 12101424440460528091144) (lf 9371999957110039068772) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9372026984762366017710) (lf 882809992917844030) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447000599) (lf 119856096297036) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 8191291192222633558024) (lf 62127843418129) (lf 62127843418129)) (lf 2097388)) (node (node (lf 88521223348365) (lf 9150359763266782461976) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651925142) (lf 1144019866924712000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382577569822) (lf 828755799856988180) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326231))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 8633977032190565351452) (lf 12148121765) (lf 12148121765)) (node (lf 5570601027) (lf 1080992560946430028) (lf 5570601027) (lf 5570601027)) (node (lf 129207851638955) (lf 8191246169420499304480) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 10469212171) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 8412697176895033917484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303419117745) (lf 999913478834339920) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13745439023113) (lf 14630871130) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 1053942375476985910) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 7453178237092054122508) (lf 1794259) (lf 1794259)) (lf 140203773386943)) (node (node (lf 6375858207) (lf 8855337958876459368472) (lf 6375858207) (lf 6375858207)) (node (lf 12416622745) (lf 136352327729216) (lf 12416622745) (lf 12416622745)) (node (lf 7181459523) (lf 828750302432985110) (lf 7181459523) (lf 7181459523)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 128653061865496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 69823350956079) (lf 8486484168583169130568) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909316706469) (lf 7453367393773962166294) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 139648446742556) (lf 12282355879) (lf 12282355879)) (node (lf 15369543875) (lf 136354072559706) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574799) (lf 93469628776486) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 7379562419573154644020) (lf 7449468971) (lf 7449468971)) (node (lf 5167947789) (lf 87970057289736) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 8781587036667273412678) (lf 2023543) (lf 2023543))) (node (node (lf 10805780617) (lf 16107233392) (lf 10805780617) (lf 10805780617)) (node (lf 101716973740197) (lf 136351656640566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1646745) (lf 12349177868) (lf 1646745) (lf 1646745)) (lf 3449251))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 6644080675) (lf 774704902915325980) (lf 6644080675) (lf 6644080675)) (node (lf 12819292319) (lf 9371981927318366765128) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526567) (lf 91269800181786) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907278172292) (lf 3187075) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 828759099600830600) (lf 98967589650476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007486173379) (lf 136354877866086) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192058063) (lf 111062083518506) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86321931657349) (lf 12885426187) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622125) (lf 981883680853770292) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 7305766411889671651336) (lf 16040730831) (lf 16040730831)) (lf 16577781943)) (node (node (lf 1286173) (lf 1144050653250650119) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 8486403099391829803072) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489179290) (lf 7674521155976508391444) (lf 122060489179290) (lf 122060489179290)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 9150404801462079504412) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744817) (lf 15435874380) (lf 141300197744817) (lf 141300197744817)) (node (lf 1630363545429098538) (lf 91270202834976) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (node (lf 15772016811) (lf 9150485875051465343020) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 8855491124144743727206) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 891820490707484740) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517438318590189256710) (lf 1138764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 8043645207327418089526) (lf 12953460909) (lf 12953460909)) (node (lf 132505178546321) (lf 130851011411976) (lf 132505178546321) (lf 132505178546321)) (lf 1720444884563640382)) (node (node (lf 86321998758028) (lf 100065759117336) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115288719541) (lf 1116998268757917760) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610177917086) (lf 936849887495585812) (lf 122610177917086) (lf 122610177917086)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 10469605404) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1035947767908483158) (lf 13624713411) (lf 13624713411)) (node (lf 1062978719843958954) (lf 8191291205416773091360) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 828743704423596040) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445818464107209818288) (lf 1071978769453793374) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1261021641035644936) (lf 1053962166686400519) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282405043) (lf 981884780365398070) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 7305631306099873546252) (lf 14698569875) (lf 14698569875)) (lf 1153061708313116862)) (node (node (lf 14966595743) (lf 1026904284635693080) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 9371972915721065496640) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 87970996813846) (lf 15369789603) (lf 15369789603)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 8486529178191163850776) (lf 88521223381137) (lf 88521223381137)) (node (lf 11732417495893667069982) (lf 125357748158536) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 125909249589412) (lf 8191246163922941165590) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 9150611967044938924060) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 8855464095949909688410) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833839) (lf 104464745218086) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 900819985864507399) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 9371810779537410097204) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 93467615510536) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 122059347443786) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 101167217918116) (lf 9150611981338590085174) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 9372026963314640552008) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143297191) (lf 909828290133966874) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 101166882275464) (lf 8633895976193365557292) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177416278150) (lf 139653681234026) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773485287) (lf 8191210149419573297200) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10268876933) (lf 13422362631) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446957) (lf 8412697181293080428596) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 7674728314962298044424) (lf 14966972615) (lf 14966972615)) (lf 25233924214)) (node (node (lf 18143888187405) (lf 8412417942723020161048) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 9371846814931498893376) (lf 135802102669479) (lf 135802102669479)) (node (lf 630813) (lf 7674539170375017906196) (lf 630813) (lf 630813)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 8412580074508629049372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194036617376) (lf 17046683724) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407546245347) (lf 891813892027105312) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731789) (lf 1035911486239457304) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 1116987273641558060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 9150666053121420951658) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713584) (lf 13154844740) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 100615985488019) (lf 139646433067015) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 109963377180726) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422773392) (lf 5903633720499123699724) (lf 131955422773392) (lf 131955422773392)) (lf 141304358953183)) (node (node (lf 2214846487) (lf 9371765728147973521432) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719513) (lf 8486484164185122619456) (lf 106115288719513) (lf 106115288719513)) (node (lf 1144036915530023070) (lf 7674737328758622568468) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3277089))) (node (node (node (lf 9731907717) (lf 3424615) (lf 9731907717) (lf 9731907717)) (node (lf 125905692565637) (lf 1144000075715411996) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 15704342614) (lf 14161600707) (lf 14161600707)) (node (lf 15906726061) (lf 93469494558756) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398212746) (lf 828744803935240200) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 974899) (lf 108864402407486) (lf 974899) (lf 974899))) (node (node (lf 84122774184073) (lf 1080983766665396314) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499315) (lf 1116992771199778870) (lf 1499315) (lf 1499315)) (node (lf 1613973) (lf 90169349013516) (lf 1613973) (lf 1613973)) (lf 17249067201)) (node (node (lf 12819095703) (lf 1026904284635775000) (lf 12819095703) (lf 12819095703)) (node (lf 12819259547) (lf 8855491103254022799424) (lf 12819259547) (lf 12819259547)) (node (lf 15772442819) (lf 91269531746326) (lf 15772442819) (lf 15772442819)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 7084274890716363292816) (lf 8634112137980363456536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 136352864600136) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365607) (lf 122055857782806) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 9371981903129110954012) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 9150666044325327929434) (lf 56630687899719) (lf 56630687899719)) (node (lf 110620845065368920025317422) (lf 114360350015526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 12214255623) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8855337974269622157364) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 855785093397463048) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 130856782774366) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194837147) (lf 1035953267949748324) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167217803412) (lf 8855491097756464660534) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909840411) (lf 108861046964236) (lf 52232909840411) (lf 52232909840411)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 98966515908636) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 126450683002956) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 108861986488346) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 3506559) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 8634112179761805312100) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 8191291214212866113584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990677) (lf 1080973869248479239) (lf 12147990677) (lf 12147990677)) (node (lf 11216124826914795126800) (lf 126455917625396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 8191246156226359771144) (lf 1712209) (lf 1712209)) (lf 16712130745)) (node (node (lf 10477894764999764770828) (lf 94568200896536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135802505322647) (lf 1026926274868248640) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451359) (lf 7305631310497920057364) (lf 69825364451359) (lf 69825364451359)) (lf 3211543))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 900805692481929244) (lf 15369281699) (lf 15369281699)) (node (lf 1153027619828400288) (lf 1144039658134208588) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 130307900137643) (lf 104464342564896) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 85771235721244) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 1035922479141011500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 936859236700815496) (lf 5682227753418909384712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192107185) (lf 999907981276201030) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819742003801809030) (lf 139646433148939) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16174686353) (lf 9371846809433940754486) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 7674521151578461880332) (lf 6107619411) (lf 6107619411)) (lf 141304358756543)) (node (node (lf 4228112411) (lf 9371810764144247308312) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297241) (lf 125357211287616) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806339) (lf 8781650059574266019860) (lf 6778806339) (lf 6778806339)) (lf 3211559))) (node (node (node (lf 13490069641) (lf 3391851) (lf 13490069641) (lf 13490069641)) (node (lf 56628540137507) (lf 119857237147676) (lf 56628540137507) (lf 56628540137507)) (node (lf 8338874188302428700867) (lf 1035953265466703958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080994218402152620) (lf 12349374500) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1204243) (lf 1026915279751708683) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 9371972904725949218860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448843) (lf 5903651732698609958920) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 8781650082664010203198) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715631349911) (lf 15301640203) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466515) (lf 8486484158687564480566) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 7453250294686092181516) (lf 47834326425623) (lf 47834326425623)) (lf 1157564758855909568)) (node (node (lf 18144022470681) (lf 119856968712216) (lf 18144022470681) (lf 18144022470681)) (node (lf 12752142490) (lf 981894675969966152) (lf 12752142490) (lf 12752142490)) (node (lf 55531981545509) (lf 96767089967126) (lf 55531981545509) (lf 55531981545509)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 9371927857734559154200) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211759) (lf 13422477384) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848296484) (lf 12349259798) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 11745419427) (lf 128653330300956) (lf 11745419427) (lf 11745419427)) (node (lf 11953832472922519257092) (lf 126458467762266) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929839) (lf 111061680865316) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570224147) (lf 98965375254580) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 8043600170231632674868) (lf 7449485359) (lf 7449485359)) (node (lf 5436448837) (lf 828750301493461000) (lf 5436448837) (lf 5436448837)) (node (lf 1859763) (lf 130855037943876) (lf 1859763) (lf 1859763))) (node (node (lf 10268876937) (lf 15704580202) (lf 10268876937) (lf 10268876937)) (node (lf 169328347856916) (lf 126456051843126) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672278) (lf 909828289194442764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 864779649611399312) (lf 9150666008041444212760) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 140200686117039) (lf 9371972920119112007752) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400238163494748198) (lf 7674566195271317061658) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 702640716170477700) (lf 3473785) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879620745) (lf 7379508371979579588652) (lf 11879620745) (lf 11879620745)) (node (lf 113812943986883) (lf 139653278580836) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090831) (lf 8781505956480817807402) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516339626131) (lf 900825487650652224) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 1035926877187440692) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 999900281473581064) (lf 14027448523) (lf 14027448523)) (lf 16712130743)) (node (node (lf 14698143899) (lf 1053968765970890854) (lf 14698143899) (lf 14698143899)) (node (lf 11437512784544503578662) (lf 8043681241621995257920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 122055186694156) (lf 120410684874907) (lf 120410684874907)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 8486322014807327686684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 1053962166686400588) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801099) (lf 7453232291282698944544) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 900803497418096664) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 8043681230626878980140) (lf 129204227498147) (lf 129204227498147)) (node (lf 1477220814650114056) (lf 9150666049822886068324) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855513644349823500462) (lf 891817192172601406) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832446984211) (lf 622599) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460911) (lf 8486529193584326639668) (lf 12953460911) (lf 12953460911)) (node (lf 62127843385361) (lf 114358336749576) (lf 62127843385361) (lf 62127843385361)) (lf 2089087)) (node (node (lf 720662262378037388) (lf 8043591147639215128600) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076626847213796245654) (lf 981890277923536960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612367) (lf 96766955749396) (lf 140202699612367) (lf 140202699612367)) (lf 3490073))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 8855337961075482624028) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 1117024657037197388) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690250) (lf 108862389141536) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 10470121500) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 7674476113383164837896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837136) (lf 13960151120) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 18143619768329) (lf 1026940568519524359) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 1080963973643862070) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 7674539165976971395084) (lf 1728707) (lf 1728707)) (lf 1153061708850118878)) (node (node (lf 10805829787) (lf 9371846792941266337816) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 139650862661696) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 7305631311597431685142) (lf 15504023779) (lf 15504023779)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3473719) (lf 548899) (lf 548899)) (node (lf 10625612834976674545680) (lf 131951596797976) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 69823350956063) (lf 8634058121173113978952) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307497435301) (lf 7674728322658879438870) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 15369576645) (lf 139652607492186) (lf 15369576645) (lf 15369576645)) (node (lf 69826572574767) (lf 7453277330577507614758) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 12080021515) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 864790089602433076) (lf 4228243495) (lf 4228243495)) (node (lf 12248998395249496195084) (lf 90169080578056) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523817079) (lf 122059079008326) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458905) (lf 16107044875) (lf 12416458905) (lf 12416458905)) (node (lf 101716973740181) (lf 139650191573046) (lf 101716973740181) (lf 101716973740181)) (node (lf 2039961) (lf 7453340366678639755276) (lf 2039961) (lf 2039961)) (lf 3482023))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 8043555121041219354652) (lf 2886000675) (lf 2886000675)) (node (lf 17114325175) (lf 8855491107652069310536) (lf 17114325175) (lf 17114325175)) (node (lf 127008828350631) (lf 7453250302382673575962) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 7379517379178834346028) (lf 101166882275492) (lf 101166882275492)) (node (lf 927851487757353094) (lf 139653412798566) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507192058031) (lf 8191291210914331230250) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339658901) (lf 1116998268757737479) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688749) (lf 12080300084) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893198023) (lf 8191210127429340741640) (lf 13893198023) (lf 13893198023)) (lf 1144050661371723958)) (node (node (lf 18143888236565) (lf 1144050653250650123) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 8633977051981774651456) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 82473304375316) (lf 120410617757850) (lf 120410617757850)) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 7379562406379015110684) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744801) (lf 15704342604) (lf 141300197744801) (lf 141300197744801)) (node (lf 1630363545428901930) (lf 93469226123296) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7600842271574581133446) (lf 10200743947) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15771984035) (lf 9371846803936382615596) (lf 15771984035) (lf 15771984035)) (node (lf 14027399367) (lf 9150639029324633423974) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 909834889216999492) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 125351037075467) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 105565330604086) (lf 11879686289) (lf 11879686289)) (node (lf 131955422773448) (lf 7305577262904345001996) (lf 131955422773448) (lf 131955422773448)) (lf 1720444884563509310)) (node (node (lf 87971467526284) (lf 8633895965198249279512) (lf 87971467526284) (lf 87971467526284)) (node (lf 12416639157) (lf 1144019866924793920) (lf 12416639157) (lf 12416639157)) (node (lf 139652943790238) (lf 999900282278887444) (lf 139652943790238) (lf 139652943790238)) (lf 3178785))) (node (node (node (lf 9739988966106397196292) (lf 3539301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1035913683047907356) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 1053962166686400598) (lf 14161584323) (lf 14161584323)) (node (lf 1071985919098699946) (lf 114359947362336) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715081) (lf 94563100622859) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314768067) (lf 7674512142180183867400) (lf 129207314768067) (lf 129207314768067)) (node (lf 1153054011731607728) (lf 15973417070) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1261025489527685128) (lf 1053962168901124186) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1482931) (lf 12214517814) (lf 1482931) (lf 1482931)) (node (lf 1728709) (lf 7453205258689818394636) (lf 1728709) (lf 1728709)) (lf 1148553160883421374)) (node (node (lf 10671579287) (lf 1053925882802569240) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 8634112159970596012096) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 8781370837496880168982) (lf 15772475619) (lf 15772475619)) (lf 3375405)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 8634103130781108699160) (lf 106113677893785) (lf 106113677893785)) (node (lf 11732696719070564040734) (lf 126457259802696) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1062975421309026468) (lf 108861718052886) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 15944059559941) (lf 3391859) (lf 15944059559941) (lf 15944059559941)) (node (lf 8486322024707295297670) (lf 9371972895929856196636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 8634112174264247173210) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 108862791794726) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 900819990092513334) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 900818886621462580) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 7305703361494888349704) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 130855440597066) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404098780955983101962) (lf 17046757502) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101167217918100) (lf 9371972910223507357750) (lf 101167217918100) (lf 101167217918100)) (node (lf 6376087635) (lf 8781532961585907662860) (lf 6376087635) (lf 6376087635)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 7084360458003596869660) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 9372062992111659581512) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805189808295) (lf 936849887898239002) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 8855256905078282829868) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035941177349128326) (lf 136355548954736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 104465416306736) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12147957909) (lf 13422878792) (lf 12147957909) (lf 12147957909)) (node (lf 62125695672337) (lf 8486484157588052852788) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 107761266884616) (lf 16040714439) (lf 16040714439)) (lf 25233924214)) (node (node (lf 2214830101) (lf 8633778871607937433624) (lf 2214830101) (lf 2214830101)) (node (lf 105015642841239) (lf 105558888251456) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 84672327663636) (lf 1826911) (lf 1826911)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 8486367050803601473564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231119024) (lf 1035953265466703948) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407546245323) (lf 936849888300892192) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 1143997877296545816) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 981879282807259180) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9372063010803357253738) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657386792661942320) (lf 1071964475802632260) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6715326495144419672198) (lf 1106006) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833297) (lf 8486403093894271664182) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360086160) (lf 828744804203675660) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304358953151)) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184567) (lf 8634058116775067467840) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 108861583835156) (lf 1859683) (lf 1859683)) (lf 3178789))) (node (node (node (lf 10268778629) (lf 3457383) (lf 10268778629) (lf 10268778629)) (node (lf 125906229436549) (lf 10469687324) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 16107044950) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 8191147092427720228900) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 11543085067) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 136350985551916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053962173196812426) (lf 7305586267904576503816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 811091) (lf 8191291221909447508030) (lf 811091) (lf 811091))) (node (node (lf 101715094462613) (lf 1117012563684425818) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388643) (lf 1144014369366655030) (lf 12282388643) (lf 12282388643)) (node (lf 14094467220) (lf 8781388846397831544844) (lf 14094467220) (lf 14094467220)) (lf 17249018097)) (node (node (lf 14966579351) (lf 1035911484024733720) (lf 14966579351) (lf 14966579351)) (node (lf 12819194011) (lf 9150639008433912496192) (lf 12819194011) (lf 12819194011)) (node (lf 15772442787) (lf 828755799991205910) (lf 15772442787) (lf 15772442787)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 725166411895472272) (lf 9150620972045170425880) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 17114341567) (lf 139651399532616) (lf 17114341567) (lf 17114341567)) (node (lf 56631493189671) (lf 8781650060673777647638) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 9150638988642703196188) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 126459138850916) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361578709332299202606) (lf 122056931524646) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 29138736029715) (lf 12214919222) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 9150485879449511854132) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 882806691161735176) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 10537361555) (lf 1053967664244621323) (lf 10537361555) (lf 10537361555)) (node (lf 1499191) (lf 9150639002936354357302) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 8191264172823892541452) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8486313007608072929308) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028272) (lf 136347495612492) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 114359544709146) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 3539327) (lf 1433739) (lf 1433739)) (node (lf 10994736874783047434250) (lf 105564659515436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452495) (lf 114361021104176) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12147925125) (lf 1080973869248479243) (lf 12147925125) (lf 12147925125)) (node (lf 91882494649641645491191824) (lf 128654940913716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843434573) (lf 108860778528776) (lf 62127843434573) (lf 62127843434573)) (lf 17249018041)) (node (node (lf 88521223397525) (lf 8412490000317058220056) (lf 88521223397525) (lf 88521223397525)) (node (lf 135801968320663) (lf 1035933474257207360) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 7674566191972782178324) (lf 69825364418639) (lf 69825364418639)) (lf 3227927))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 8043681221830785957916) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1053968763756265548) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 7674728328156437577760) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 981870490002604060) (lf 5435957257) (lf 5435957257)) (node (lf 11068262641749675245580) (lf 1053936877918928940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663051) (lf 5903588682303826657288) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 13289062470) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 819742003734659206) (lf 14630469639) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607889) (lf 12214435894) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151171) (lf 6272586616372495335436) (lf 5839151171) (lf 5839151171)) (lf 140204310388959)) (node (node (lf 6375596059) (lf 109961363914776) (lf 6375596059) (lf 6375596059)) (node (lf 12953526453) (lf 126456722931776) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 130851816718356) (lf 6778806307) (lf 6778806307)) (lf 3227943))) (node (node (node (lf 13490135177) (lf 3441003) (lf 13490135177) (lf 13490135177)) (node (lf 56628540203047) (lf 8412697168098940895260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1080989262411497558) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 104464611000356) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1053936877918584843) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 8634112148975479734316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921869) (lf 828747002958528520) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 108864805060676) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 15301959780) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 8634058111277509328950) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 93467883945996) (lf 52232641372183) (lf 52232641372183)) (lf 3162371)) (node (node (lf 35736342749209) (lf 8412697165899917639704) (lf 35736342749209) (lf 35736342749209)) (node (lf 12752076954) (lf 13422395464) (lf 12752076954) (lf 12752076954)) (node (lf 195719848542276) (lf 855785094336987158) (lf 195719848542276) (lf 195719848542276)) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 125354526933016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356211743) (lf 119860189937736) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497681093) (lf 1071957876451164182) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 352267) (lf 3375473) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 131951865233436) (lf 12282290339) (lf 12282290339)) (node (lf 13490495683) (lf 128657491050586) (lf 13490495683) (lf 13490495683)) (node (lf 69826572574823) (lf 8191291207615796346916) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 981883684142137396) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 100067638165556) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 7305631303900850290696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 111063962566726) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 15704342539) (lf 12416393365) (lf 12416393365)) (node (lf 1387137825643986964) (lf 128655075131446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419007622332438) (lf 936849886958714892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293443))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 9372062965723380514840) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117023) (lf 8634112164368642523208) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563297027211302) (lf 8191075029336124031002) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491657) (lf 810742496027377708) (lf 12416491657) (lf 12416491657)) (node (lf 127007083520195) (lf 128658296356966) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090799) (lf 107763548586026) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 981890281211904064) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 1080962874132234292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 12349145096) (lf 14027448519) (lf 14027448519)) (lf 17114783975)) (node (node (lf 14698111123) (lf 1080992560946429959) (lf 14698111123) (lf 14698111123)) (node (lf 11437512784544503578646) (lf 109964048269376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 130851279847436) (lf 122060489244874) (lf 122060489244874)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 8633895967397272535068) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 1080983764853276748) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 7674593220167616217120) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 83571944112152) (lf 1433759) (lf 1433759)) (node (lf 15772000427) (lf 109962706092076) (lf 15772000427) (lf 15772000427)) (node (lf 1477224663142154248) (lf 9372026978707803340900) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9372026984762365821102) (lf 999903583229689918) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447049751) (lf 1105996) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686383) (lf 9371981916323250487348) (lf 16174686383) (lf 16174686383)) (node (lf 12396576851988690042896) (lf 122054918258696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 69826438225983)) (node (node (lf 87971467575444) (lf 98966247473176) (lf 87971467575444) (lf 87971467575444)) (node (lf 9076653869361651826838) (lf 12885606464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612319) (lf 855785094202769428) (lf 140202699612319) (lf 140202699612319)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 9150485866255372320796) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 1144050653250650188) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690218) (lf 7674755349754201849888) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715085) (lf 1026906483658555403) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 8634058105779951190060) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439491) (lf 5682263782215928414216) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153054011731837104) (lf 1071971072872398928) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619751945) (lf 1026940568519524363) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 1116992771199696950) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 84671790792716) (lf 1728659) (lf 1728659)) (lf 1153061708850118846)) (node (node (lf 10805829783) (lf 83568655695896) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 8855464081656258527296) (lf 136901614280857) (lf 136901614280857)) (node (lf 15772459235) (lf 7674566193072293806102) (lf 15772459235) (lf 15772459235)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 136349643374616) (lf 88521357631641) (lf 88521357631641)) (node (lf 69823216672815) (lf 8855419050058031251528) (lf 69823216672815) (lf 69823216672815)) (node (lf 129757741859012) (lf 107762206408726) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 8634103132980131954716) (lf 15503646887) (lf 15503646887)) (node (lf 13490495621) (lf 8486529214475047567450) (lf 13490495621) (lf 13490495621)) (node (lf 69826438324327) (lf 999900283486847014) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 12080734260) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 8043645206227906461748) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7305658325498614562824) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 130855172161606) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393353) (lf 16107266160) (lf 12416393353) (lf 12416393353)) (node (lf 99517816152213) (lf 8634103147273783115830) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711753881) (lf 8191210129628363997196) (lf 16711753881) (lf 16711753881)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 94568469331996) (lf 3422871587) (lf 3422871587)) (node (lf 17114325167) (lf 9150639012831959007304) (lf 17114325167) (lf 17114325167)) (node (lf 135805726941383) (lf 882806692369694746) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 8043600165833586163756) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486430125394151096454) (lf 131957099724906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735759) (lf 122057199960106) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10537345173) (lf 1116998268757737483) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446959) (lf 1035926877187522612) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 104462731952136) (lf 14966972619) (lf 14966972619)) (lf 2039929)) (node (node (lf 18143888236557) (lf 6715317487938654404632) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091751) (lf 8855337980866691924032) (lf 105015777091751) (lf 105015777091751)) (node (lf 745549) (lf 7231817312605183361044) (lf 745549) (lf 745549)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 864776895462899740) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 16107044940) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630361895557480490) (lf 96767761055776) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 10201686040) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 981879282807177260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9150666050922397696102) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856716849) (lf 936856486981271620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 128652189450316) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686381) (lf 9150449851752004452406) (lf 16174686381) (lf 16174686381)) (node (lf 114912791167120) (lf 81373255860236) (lf 114912791167120) (lf 114912791167120)) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 8855256894083166552088) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 119859653066816) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144036915530023070) (lf 12349243412) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211553))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 1053928081825824796) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 15301640278) (lf 15235326147) (lf 15235326147)) (node (lf 16175177963) (lf 122056528871456) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 94563771711499) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 126455380754476) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982089117834) (lf 81372987424776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011597390000) (lf 8191237178713918963774) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1261025489527668744) (lf 1080983764853276679) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12148170915) (lf 1035927976699150390) (lf 12148170915) (lf 12148170915)) (node (lf 1728661) (lf 7674566187574735667212) (lf 1728661) (lf 1728661)) (lf 17249067257)) (node (node (lf 12819095707) (lf 1116976278525280280) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594008) (lf 9150620994035402981440) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007363) (lf 7674584207470803320854) (lf 15504007363) (lf 15504007363)) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 8855464059666025971736) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575607) (lf 128656283091016) (lf 12953575607) (lf 12953575607)) (node (lf 129757741613220) (lf 7674755344256643710998) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 8634112140179386712092) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 8855491117547673960538) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 111061815083046) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 900819985864507403) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 8191147077034557440008) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 122059750096976) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421711769747) (lf 17046683659) (lf 87421711769747) (lf 87421711769747)) (node (lf 828761849185206420) (lf 9150620988537844842550) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087627) (lf 7453376395475658784780) (lf 6376087627) (lf 6376087627)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 7379508363183486566428) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588483047582) (lf 119852807929932) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1108016365720846534) (lf 12349292570) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 107763951239216) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626117) (lf 13422362635) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446929) (lf 8855419039062914973748) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 7453376393276635529224) (lf 16040845519) (lf 16040845519)) (lf 3080313)) (node (node (lf 2214830093) (lf 774702704563159064) (lf 2214830093) (lf 2214830093)) (node (lf 100617327796375) (lf 981890277923455040) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 828750302298767380) (lf 69825364451415) (lf 69825364451415)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 9150449837458353291292) (lf 11611185315) (lf 11611185315)) (node (lf 1153027620231119008) (lf 1053967664244621388) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407546245291) (lf 999900283084193824) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 864776894657298439) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 11543429164) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 9372063014101892137072) (lf 13490495625) (lf 13490495625)) (node (lf 202317723467824) (lf 909835988728627270) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 711652314142883974) (lf 704523) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953460881) (lf 8633977046484216512566) (lf 12953460881) (lf 12953460881)) (node (lf 131955422724240) (lf 7231799293808627335180) (lf 131955422724240) (lf 131955422724240)) (lf 141304358887647)) (node (node (lf 6375612447) (lf 8633941001194523066392) (lf 6375612447) (lf 6375612447)) (node (lf 12416639129) (lf 8855419045659984740416) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 114359142055956) (lf 6913040483) (lf 6913040483)) (lf 3309861))) (node (node (node (lf 13490004101) (lf 3539303) (lf 13490004101) (lf 13490004101)) (node (lf 8412526040113556504708) (lf 1026906483659030556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 16643981398) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 96768029491236) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 11543863340) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907620) (lf 139649520484396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634058124478159274122) (lf 7674521149379438624776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 114361960628286) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 15301640199) (lf 10268893333) (lf 10268893333)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 7453232280287582666764) (lf 52232641470535) (lf 52232641470535)) (lf 17249018049)) (node (node (lf 14966841503) (lf 1053925882802651160) (lf 14966841503) (lf 14966841503)) (node (lf 12013887643) (lf 9150666030031676768320) (lf 12013887643) (lf 12013887643)) (node (lf 8634112179769926238370) (lf 828759098526138390) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 864779649745649816) (lf 9371981900930087698456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691372719) (lf 8486529204579442917448) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 130851950936086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637129) (lf 9371999917527620468764) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 128658162139236) (lf 56630687948871) (lf 56630687948871)) (node (lf 110621361574202983892762670) (lf 130853024677926) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 29139004497941) (lf 12214255627) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 9371846808334429126708) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 891813890416492552) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 120407060603027) (lf 1080989262411497479) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 9150666024534118629430) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 111060070252556) (lf 122610245066955) (lf 122610245066955)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 7379517370382741323804) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028256) (lf 139646433149004) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 122056126218266) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 1105931) (lf 1695883) (lf 1695883)) (node (lf 11745468587) (lf 8412580083304722071596) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 9371981942711529554020) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 122057602613296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 1144024265575612488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 131953475846196) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 7674755336560062316552) (lf 62127843434569) (lf 62127843434569)) (lf 140754200477880)) (node (node (lf 88521223397517) (lf 8633850929201975492632) (lf 88521223397517) (lf 88521223397517)) (node (lf 7010591510958326464662) (lf 1080969471202000960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418591) (lf 87970862596116) (lf 69825364418591) (lf 69825364418591)) (lf 3277079))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 109961632350236) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 1117019159478976588) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 107762877497376) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 10469212167) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458380) (lf 1080958476085805100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979623499) (lf 7231754255613330292744) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507191877809) (lf 1071965575314260038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 1026920777310109750) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 7231817308207136849932) (lf 5839151123) (lf 5839151123)) (lf 140204310388927)) (node (node (lf 4228112407) (lf 8412616101106624823320) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 128655746220096) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181492323) (lf 6272586621870053474326) (lf 7181492323) (lf 7181492323)) (lf 3260711))) (node (node (node (lf 7379382255801213173892) (lf 3457387) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846928735012479320070) (lf 8855419025868775440412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530236715075) (lf 1053968763756265558) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856929895) (lf 7674728330355460833316) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1080958476085460999) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 9150666019036560490540) (lf 3288719403) (lf 3288719403)) (node (lf 5167996997) (lf 7305604282303086018568) (lf 5167996997) (lf 5167996997)) (node (lf 2023635) (lf 111063828348996) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 15436144742) (lf 12416393367) (lf 12416393367)) (node (lf 29140480991253) (lf 8855419040162426601526) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907479) (lf 96766418878476) (lf 65427317907479) (lf 65427317907479)) (lf 3187075)) (node (node (lf 18143888220177) (lf 8486484142194890063896) (lf 18143888220177) (lf 18143888220177)) (node (lf 11946770586) (lf 1026930672914759752) (lf 11946770586) (lf 11946770586)) (node (lf 195719848542244) (lf 891813891356016662) (lf 195719848542244) (lf 195719848542244)) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 126454038577176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823350956087) (lf 8412697192288196706376) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497681061) (lf 104463671476246) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 614411) (lf 3408241) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 131956025983066) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856897103) (lf 114360215797796) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 8855256909476329340980) (lf 4228243499) (lf 4228243499)) (node (lf 5436448781) (lf 7674566185375712411656) (lf 5436448781) (lf 5436448781)) (node (lf 135255098540210) (lf 114362497499206) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715631349897) (lf 15704612970) (lf 101715631349897) (lf 101715631349897)) (node (lf 169328347742228) (lf 131953610063926) (lf 169328347742228) (lf 169328347742228)) (node (lf 2040009) (lf 999900281742016524) (lf 2040009) (lf 2040009)) (lf 3318163))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 8855473093253559795784) (lf 12819292335) (lf 12819292335)) (node (lf 131407143526599) (lf 87971265249306) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774704907479523466) (lf 3539321) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416589961) (lf 8043591158634331406380) (lf 12416589961) (lf 12416589961)) (node (lf 127007486189767) (lf 131956831289446) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735783) (lf 108863060230186) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925139) (lf 12886007872) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 1144013269854945332) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 1071957875511640072) (lf 14966989007) (lf 14966989007)) (lf 17114783927)) (node (node (lf 8043492070650799079562) (lf 1080992560946429963) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512780695877238806) (lf 8412616123096857378880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 828744804740546580) (lf 122060489244826) (lf 122060489244826)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 8855256896282189807644) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691323553) (lf 15301640268) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545429098570) (lf 8191102054232423186464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 10200743943) (lf 1695903) (lf 1695903)) (node (lf 11745452195) (lf 8412616112101741101100) (lf 11745452195) (lf 11745452195)) (node (lf 1477224663142137864) (lf 9372063007504822370404) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372026984762097385646) (lf 12752191550) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84022336846697872777953286) (lf 622603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 7379562420672666271798) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 8781650052977196253192) (lf 132505178595529) (lf 132505178595529)) (lf 1720444884563640414)) (node (node (lf 87971467575436) (lf 8412526029114077249560) (lf 87971467575436) (lf 87971467575436)) (node (lf 9076653868811560468630) (lf 1035933474257289280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652943790286) (lf 891813891221798932) (lf 139652943790286) (lf 139652943790286)) (lf 3293467))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 9371846795140289593372) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 14630469718) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458493610) (lf 111061412429856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456909) (lf 810742494416699403) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577771) (lf 8855419034664868462636) (lf 130304007577771) (lf 130304007577771)) (node (lf 129206509461699) (lf 5903624711100845686792) (lf 129206509461699) (lf 129206509461699)) (node (lf 1085498367919390896) (lf 14899675230) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261025489527685140) (lf 1026940571136852058) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3691405331) (lf 1144014369366573110) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 7231844329804901122060) (lf 14698569923) (lf 14698569923)) (lf 1153061708849987774)) (node (node (lf 12819112095) (lf 10201169944) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 9150611986836148224064) (lf 12953526425) (lf 12953526425)) (node (lf 15369789635) (lf 8191075027137100775446) (lf 15369789635) (lf 15369789635)) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 139648178307096) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216672799) (lf 9150566955237920948296) (lf 69823216672799) (lf 69823216672799)) (node (lf 129757741858980) (lf 7674737329858134196246) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1663115) (lf 3539313) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 8855464061865049227292) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 8634103167064992415834) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076833871) (lf 12349390886) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013723795) (lf 1080962874132037643) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 7305676339897124077576) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 114362765934666) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 16644104312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 8855464076158700388406) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644636824) (lf 104463000387596) (lf 16644636824) (lf 16644636824)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 8486276978811053899804) (lf 6644097059) (lf 6644097059)) (node (lf 17114325151) (lf 9371999941716876279880) (lf 17114325151) (lf 17114325151)) (node (lf 135805726941351) (lf 891813891624452122) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3359103) (lf 1187979) (lf 1187979)) (node (lf 101166211170440) (lf 100067101294636) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035937878814244998) (lf 136355146301546) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203907735727) (lf 12349472816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 109960223178824) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605713) (lf 119858847760436) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 7453367386077380771848) (lf 16040714443) (lf 16040714443)) (lf 25233924214)) (node (node (lf 15944730714125) (lf 85772107743256) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091735) (lf 9150485886046581620800) (lf 105015777091735) (lf 105015777091735)) (node (lf 745501) (lf 7305604288900155785236) (lf 745501) (lf 745501)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 105563585773596) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197630113) (lf 16643981388) (lf 141300197630113) (lf 141300197630113)) (node (lf 13355938164155175485482) (lf 855785095008075808) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1140957193) (lf 1026904287253135384) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 11543347244) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9372063008604333998182) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713616) (lf 999906881764573252) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 100615985504407) (lf 131948912148491) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766673) (lf 900819986133090358) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360086160) (lf 5682272791614206427148) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304358953199)) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 12953526455) (lf 8412697187890150195264) (lf 12953526455) (lf 12953526455)) (node (lf 139652943691934) (lf 104463537258516) (lf 139652943691934) (lf 139652943691934)) (lf 3244321))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 1080949679992700956) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 15435874390) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 130852622024736) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 130304007577741) (lf 128654404042796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053955576127045770) (lf 5903633718300100444168) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 974947) (lf 8191246185913173721150) (lf 974947) (lf 974947))) (node (node (lf 88520954929301) (lf 1080983764853276683) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 1080963973643943990) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 87970325725196) (lf 14161584277) (lf 14161584277)) (lf 17249067249)) (node (node (lf 14966579355) (lf 10201251864) (lf 14966579355) (lf 14966579355)) (node (lf 12819259563) (lf 9371981922920320254016) (lf 12819259563) (lf 12819259563)) (node (lf 15504007331) (lf 90170020102166) (lf 15504007331) (lf 15504007331)) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 9150611964845915668504) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575599) (lf 131954818023496) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 114359276273686) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 9150620974244193681436) (lf 12416508069) (lf 12416508069)) (node (lf 47833655337027) (lf 9150639022727563657306) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438291503) (lf 8191291208715307974694) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 100061329932299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 8486403092794760036404) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 96766150443016) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 130855843250256) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671595675) (lf 17046790270) (lf 10671595675) (lf 10671595675)) (node (lf 99517749035156) (lf 9371981917422762115126) (lf 99517749035156) (lf 99517749035156)) (node (lf 6107586635) (lf 7674737324360576057356) (lf 6107586635) (lf 6107586635)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 810733699934355484) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 704588) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 107762474844186) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 7379562415175108132908) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453701) (lf 139654620758136) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485263) (lf 108863462883376) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537312389) (lf 13422911560) (lf 10537312389) (lf 10537312389)) (node (lf 11215908654132681342992) (lf 125356405981236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8781650092566125297862) (lf 7674737322161552801800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018103)) (node (node (lf 1946329101) (lf 8043555118842196099096) (lf 1946329101) (lf 1946329101)) (node (lf 105015642742935) (lf 12885524544) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 7231844334202947633172) (lf 69825364451407) (lf 69825364451407)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 9371810766343270563868) (lf 12148056227) (lf 12148056227)) (node (lf 1153027620231053472) (lf 1117018059967332428) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 130307900334283) (lf 12349341728) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 2214731785) (lf 900805692213133323) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 1026915279752052780) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 5460866824533992112136) (lf 14027399305) (lf 14027399305)) (node (lf 132507192107217) (lf 936857586492899398) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819738705199775878) (lf 125353654517846) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174817457) (lf 8855337975369133785142) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 7453160222693544607756) (lf 1728595) (lf 1728595)) (lf 141304358887615)) (node (node (lf 2080595991) (lf 8855301930079440338968) (lf 2080595991) (lf 2080595991)) (node (lf 16711622839) (lf 9150566950839874437184) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 122055723565076) (lf 7181475939) (lf 7181475939)) (lf 3162407))) (node (node (node (lf 10268844169) (lf 3359083) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 1035913683047989276) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 17046683734) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 999900283352629284) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252833928) (lf 1026915279751708679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693907596) (lf 9150611975841031946284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921925) (lf 82472499068936) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 122058542137406) (lf 679987) (lf 679987))) (node (node (lf 88520954929289) (lf 15301927012) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 8412697182392592056374) (lf 1466531) (lf 1466531)) (node (lf 52232641470487) (lf 91268860657676) (lf 52232641470487) (lf 52232641470487)) (lf 17248952513)) (node (node (lf 1318945) (lf 1116976278525362200) (lf 1318945) (lf 1318945)) (node (lf 12752142506) (lf 9372062987713613070400) (lf 12752142506) (lf 12752142506)) (node (lf 1876069) (lf 7453277321781414592534) (lf 1876069) (lf 1876069)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 8855491081263790243864) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691372703) (lf 8634103157169387765832) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219142) (lf 7231844337501482516506) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508041) (lf 9150666010240467468316) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 131956697071716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192090855) (lf 96768432144426) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182728842672787832836) (lf 12214951990) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226791) (lf 981883680853688372) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 909828288926007304) (lf 7449731143) (lf 7449731143)) (lf 17114800375)) (node (node (lf 14698127515) (lf 1080989262411497483) (lf 14698127515) (lf 14698127515)) (node (lf 34638307680279) (lf 9372062982216054931510) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 8781559983183671934988) (lf 122610245066907) (lf 122610245066907)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 1441187619047604256) (lf 14630469708) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 90170691190816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 819738704125280280) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 8855301941074556616748) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477224663142154308) (lf 9150639028225121796196) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9372026984762366017742) (lf 130853695766576) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 119852807847943) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 111059801817096) (lf 62127843418185) (lf 62127843418185)) (lf 2105581)) (node (node (lf 86322065875085) (lf 8855211858086892765208) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925158) (lf 1116998268757835840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913148743045081579550) (lf 90169885884436) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293463))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 8486403079600620503068) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 1144040757645852748) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 7674737335355692335136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 10470088732) (lf 5436088337) (lf 5436088337)) (node (lf 1351104630041640972) (lf 119858310889516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99739700883462732043010058) (lf 7305541231908302716936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057660081) (lf 936859785516154954) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768341) (lf 14630469643) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 1035927976699068470) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 7305604284502109274124) (lf 6107586627) (lf 6107586627)) (lf 140204310257855)) (node (node (lf 6375596055) (lf 8486403077401597247512) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184565) (lf 131954281152576) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913024067) (lf 6125039690877872898070) (lf 6913024067) (lf 6913024067)) (lf 3309863))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 125354795368476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505150531) (lf 1080992560946430038) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826572574827) (lf 107763145932836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570207763) (lf 864790093830291508) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 9372062976718496792620) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 84671522357256) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 114362363281476) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 15435874315) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387137825643986964) (lf 9150566945342316298294) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 8781442889593360089100) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 35736342732825) (lf 8855419023669752184856) (lf 35736342732825) (lf 35736342732825)) (node (lf 104465551409306) (lf 1117002666804346952) (lf 104465551409306) (lf 104465551409306)) (node (lf 1603336999258325028) (lf 936849887629803542) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p34145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c6450883090132284404485f9142219241fc8ad107d1fb645687ec8f9322b43e4478191321e023dac8990f69207e4548fe68ef722a43bd481d903e2072401c81f1005214e42f8852906b217c41a487d911a21f2439c88d10e520ce446883290cf2234433478591621e1243bc8b110ed21b6458886c9027204c441485d90262172422c8131089216e42d88808fab216c3ea485990fe21623e8c87f0fa11dfe455877e8df3225c37c478591221be2006c78500191e0e3c1800c8f031e04006477f8efe00323bdc77b0019081606b805904093dae02e8fa08327073c0c94f5b811a3daa18cc08d06313d2e0288f5a89db023c27640a9811202a2277c08f09dd13ce04784f28527019414942cd811a0b32256c0670959054e031815282b3018c0ac415b80c6056a03ec06100f9028604480a0814f0224053415780c6055a0aac06302a93cae0458f2a834f022c0d344af80ce12ba258c06709613c862378f4a90ab012442a41c180ca3c82051c1c10145403e3ca87b391561ecc08f500d8bce11e2102c20500d5064e04180fd0356064a805c5f1005940263bc8740a00f1ffc3f8c88d0fe11fd60258fb48fc71fd43f150058086038c7da40a38112039405144b380ce12ca801c6a120031dbc3b4481190b6204241ec81310793ffe04080d305ae00ec04b414781f6057c0a34ffd829a045a79ec0491e791eae18e86c884ff017413f40ad8f5602b27fdc04301c63eda7fcc0f51fef149c0654ff58686032a7f9c34501953fc641287929fdf0f541df4fa1860a3e8241bc8ab106d3fb61a980ca9f7703c410d44f5815a3eec0a441d9811e13d2080c1d901060402003c3a1000d040608083a102953fae018809a8f5f1ebc05647a5815a1e94454879300dd3fa602c816302913f9e3d280ac9f473e8c13f4fe5827215ca449c8ad11261be27e0c0d91f3d3eb6028838f030a04f23efc059006a01aa3cdc0591f39001e02c879b10b61f7c13e800700063eb23cdc0590f361efc7e0480f90fe203a7d8c00d015a3ec43bf47e990b61fa27f1c0c90aa53f8603181f302a91f1e0ec80830f8d208e44c8822905f204c41747c78822064c408885b0f8d1e9e3d380ac9fbf3f6422042059f9208127eec7970f410ade04282b69fb715c426c47a38fd2216c3d14fd9913e2062426c8ad1099227e450889e8f5b1eb40564fd782be0e0a7eacf9507013f4e401881f1fa3229c7944fcf9f860e02457c8b1115e3e627e6c52901951e1e07187869f97018c0f883af02a51f6e44c87da9f931f3c3cbc8990f2d052e02d80ad1f76052a7e1cf950e6105fe022817e8f3f22ac3cf47f38fe60ce2052c08901493ee679788609f531be47d48860905b021402e822b1f860ae43ec87d791561f8a052c0e9014913c604784f08f0f022402180a08efb1f5c3ef877d0f0e1e4c4168fb88f531ea40564fb99f7201ba7e3c0ad09421ea4414c89910513f163ef885b10593f0e115827e9f8301ac000814686770cec0564fbf8f3e1fd645587f49f7b023c29180ca8f7722643dd4fbb8f7622643d4433b8f5a0cec3fbc7870fed3ee600284a09f6f022405247b791521eda7cec06b015a3e743c94fb58112028a7d9c8a90fad209645488249f6322ac3d34faf8f96081a7d6c14700d61edc45487928f9b1f347d5c8ab0f653ea645888909f4f1e1c3ef4fa5916621e645688789f471f7c05687870f593e86115827c9f3f0cdc3f9c0ad0fe63e7645487a491170f5c39e478b8f16222a7cdc2691ead3cc63858f30901b1dbc35387648f1f1e3c406423d847608f4383437f823209141bf47918f2222ba7ccc70b0e953e5e39983831f2b22743fdc8ad0ff51e2644f8789103210ea3c8c79111361cca7c9c32708753e46079821e9f1f0da41c94f8d8192173a7c5c11907053e263b9873c9f0f1c2c3994f858e2e1d2a1f2c12b07c93e0e40a8805916220121f2c36b07ca0e4a7c0c2111eff04b40e247fd8ffa10f43c488189efb22bc45887f89ef70f847bb4f7986c20e0a7bbc36b02660e4a784c68509323c227bac1410749225644a86f89ee71c7c3b247c382261c1a3c6c78d0f853dc63c488090749211e45888469edf0fe41fd837705990d6e45087fc868f0d6c1a380ca9edb009c01485f49ed7090418e82cc9ed305042c14f67866a080c220431986320b32410c483001a2084454877a9ecb1d1c3678555915e22c4442454b8a9602dc2aa4f638eda1cf27b0c717080e0e8a7afc3f907fa0234119831b05993d7620d83f89eb70e34084813c9e7711bc79d4f59811e14ac23784f49eaf0f6c1c84f55820a04f27a9c7710e813d4605b80c7043512ae03384aa82ff0184075817f00f91ef643f87bc9e9f0dac1c84f4d817a030c0164235846a08dc3834f4b80ce14ac2554f498dc61bb418b8f478a6a032a7a2c1e90b91215607580610312135403e42239152215210ec223016608727a1c0c5043d3d06078835c9e7f0c5c3634f3b811e14ac27645cb811e11a479d45c78b96031c2e34f3d80c203bc269807c9e77148c2764f3984e6097c0164f378e6217f479ac89d10c722b44314f338e0a1bf40f581ed07813cc6398874911363cbe45888ae9e5b1c3c3994f2b822a069a794c7110e653c9e2b1856500593c9639986f107013c8e19886d49e4308e418c82929e3f0cc416c4f1d8a7e313a78dc499097d) (ReplayFast.packedGroup 6 0x1baa8cac11102b5426684c87348cb714bc32d847709dd464e43b87f8a323018c0aa80210195463e44e88630bf5463635387250ec5462e386872ea3131bd41c251878bae17ea8c2c3cd1f1d44ee39384212275460e24085faa1eb079c87a518187d245aa823c1c7208e07128bfc5e30c1943162eb90c50c8d45f61b78127072d45ee33e85dd0c8d45e6243848f005945de203843ca2eb013c054502d811e0234816517388a645c619386d0a2df217c444516d8e4245ae3ba873ca2d3175c8b3c5fd217b42f443551658112023433b826f05f1458e13082f2a2c302f405d808f011a1bec390871f22a12036392880ca2bf10043b2515d8a7e1b3a6acc08f011616a26aad15d1ab213dc6aa515d89f613fc7054205839e08128add13d0b914566390873ca2af118c7d85155a2aa44f44a05155a27a236646d85ad11b1454e7978748a07b19b481e51518cd219ac33686c6a29f19ec3a4514d8d3e1b924a0c5b10b5e25028a5c7111e6d45262fe914790ce1ffa8a2c361023a0e0a8a1c089011607227e9cfd307051a6e28d869b10b61eb28a0c5d70bf944fe38e8f74a27b023c045905aa2771dc43b351398f161b3a89bc6711ea544d633a82f6a07b023c046903ca2631c4489851339ee222d2896d12d074944c61d2912f8e6644b63c788a6a2570e0c44883a4a253022404581c6a24f06c40d58d62a24b21c445a4241864e1b4a11fc23f04821c1a891c70704820ff2890c08505fa1eb288fc0f50aa1447602e82250ef5446e18581e10f514466389874881e303c488bc1e701954456078911383d2032a888c5330961443e6c480391b99443644f8f24a217011c03e48af915e226a884c5d71e6d441e3018f359e6a1cc2300c5d70c01441636891038f16228a880d0991e5143fe2ea85dd1719419e833849ea1fb13b433550fb8c620a4a7dfc03b1f7d3f767ee8096a1f3036c28784f4a1ef036c3ef50f5811a0c6c06550f38efe1e5227ac05b09e943c611582b6a1df015401650ed8bda1f8e3948706866f0bf419b87e3056d0ae617e822705a20ae27dfc4fb05ae026c7df8338a1d707ac086815aa1d314c425850e78c9222e62008853856a0fda428c8531172214443e867f0c8e1bbc3a350e587e240da871c2ef01ce3eda870c41521bf0dc41fb45b78b6e1a4c3a350dd8a6a3cfa86dc5d50bf9436631090d790da218286ac34908b1434e1f18392a1a304ac1c950cf84c20e42866c7750e81432e33f8748a1930c6c21a50c78cda1d02862c5fb10be21ea861c7730e81430633986eca17f0f8c1cc50bd90060e0285dc36b07f942e62da859aa16f15842b950b5833e0722859c77706ae1b92858c361080e0e92857c25900591fae43b87eaa15b0b141fe464b8cfe192a855c5e50cc542a63bb835708b1429e44e8732a14b1ddc3a050a3826e15ca850c5e90bce00b284fc5610b49427620d84529fdb021c042864a86830d047f6509b8d5e032a84ccfd90879425e09c8396a12b0cc416e50938ab2166a848c561211f067c2d3508d858a1992845c5e50c1d422616283f6a10f08cc1665085810e021483d5083913e21ea840c34908a541fe3af83f8a0fb227c399507b8bae193283cc08901ca032a83bc467099212aa83ac0e920e7013c7da48278f3e209a7f8c4a11fe201ba838c1e901e63fda837c03900b6034483781470f6f1edc3ce506f8362025a836c5eb0cc541ae3d68811082141a601b84b90942419e7f8806c9b2b367c30e8d94a0cb167c79550638bd61b12830c15507aa056a82fc467204100f606a803d0a0a026a812c66f204941763c9806ea017013c7db462d8be6402a313c6270c5a1c1a82dc5610b5541660628220a0af0c541ae505588e611c43835053889e1d02828c4490e81413e3568762a09b0da41c8504b899e01f2824c5310965411e0258fb6a08b07cc0a946f98df21e3c1d25043801e3ed2820c5e50c1940fe336903d8d42199a370c6e10dbe1d0281dc0c90a9940e60f4821ea06f10d481ac37107f940ce33a82f8a0631064065502f862a07d47fc4f4783ea3d1a816c5eb0cd140ae22e849ea0531a8c0655027820a056a102c031035a081280bc535202d0ee61dc83b30e0d3d1e1918f46a04b179433450238cda19a27e4cfc9040d408629884aaa02f1d8480b48a985aa22a23d1c031019e1e8a80fc525095540761c087fb102e10ea3c1c1490f7a1e0a80dc5250a990bc61788740a03300ac2494faf903e3eba80bc3230d8d405601382748ba31d842e84235846a09d2809c79700dd40460d4811ea01f03941104feb8066403a7f4c7850ff13f9e0c582209f8b19c417a4fa383e204140a94fa18ec20c8c21a48b183ce0882456c0e51f6d22ae33882f6915300ec11387a3812e1e8c15c48a181e6086a44cc81d087911ae236846b0e0d225e02682f11f6d1d5e1918757086922561d18891900a1fe21e2c0f30a99028e02580a2877b0ef437f83c4911b3f14250488380ba3e8a3bec05f0ef904061858100828f07440a3488183a23fa243fc0811fd520b6182882c80df0164037406b80b201aa036c05900d909f602e827c8137020404d42b9810a0ae2250c05f0941025e040809689c3021c270449f80be127a140c05d0501052602d814889bf021c26f40998102026215dc0850575138e04384e290e3228444a4865914221c2425c8a11095)) (q (ReplayFast.packedGroup 6 0x350a2bec5a1034d113615b87e92241003e82180070aa600cc226818b02ba1ee406b857d00d600cc07d800e8afb12ec6d080d7006601ac0d8857c8f7312ec73547b38ede1d02226c8c1000e12d406180b109761132129c7d504a511362a68ee2888b112c3a043398af62312003c067000e3b6a080c7b30f71003e3ca8fab0162003c8088fb4800f12d42a981010672472422687bf02c2001c2228fe6800f1efc03380651d263c1c75b8ef105fe036c00347d7866211023e2cefb097a3c1a287c2a10c1d11362268fe68673019c73181010a1e154c06b803306721efe03380631c2515f607d81651fd5143e2a981a90362019c7108d98867307447e4410180c2019c0318cf30aa634742be81011a0a074407d815f02921eec3e784b5239234dc06f8207035206c466f80df00c2019c0318cf303a203ec0af81490f7e1fdc3de80651a1a02c402b800f01420b3c2878d0f06720b9429e8d13117a0bfc056450f80c2019c0318cf303a203ec0af81490f721f5c0328d0d060a43c219cc0b1001e0284167806500ce018468682e51a260bfc06e8338829706c406880988203019c030806319e603ec25a91e91fce0184033806319e6111469481dd00ca34342268d1305fe0e843e280e10a1e052c080808119fa06f466f450f80c2019c287853d1a6a262466c91de8f8b062c05f80b104351ed608f87b50f89471623d90b6a3771c042b9457da086018403385531a3a46ec1f5806100ce018c67991e50afa263c8e2847b23c5479603380610aa6046406180bf1a72002c2e4898f0ac21c3c2b9847b238b1cbc8f284c2a3770184033806319e612d405f80b10b1e46ec8e28d04a377057c4644553896a030c058854d0aa646ec8f1c06700c234ec69984b71a85478688186ce9f93058c7e4806aa377478425e91bb23c5026e16b809aa3c346ec2a980671df5217645187348f8316fc42e87c0a37712ec25c8553096a47822a9c4b5018602c48ff8571237615c42a951ff8ae2019c6e951fd844a09f28fdc1bd1f6947e6342861ea3ef1a142039118a3eb479425f51f399d2371c25d8dc8a3e308ac441400783ba001a457c8af1f0d47be3888fc39f863de269ec6b10ec9338e69e84ff19c547b60cf9012a3531c9c8d447df9f921f7a8ddc4bb237508be117822d0f0947ae3978785113547a68e48d36a3cf178c30751e5906a22928f1c4b5018602c4033854d1e0d47868e48efea3bf42947f351bb8a9a375231ec7fb070d18e631e86fb0c713f9e05f80b11fcd46e60188f9ca36f12e47665043896a4722710c0b1208535a68db8e21035e35a28dbc1b10356357a8d6c1611c253fc62eb8f63a31e1cd26a0c70b0e8d33e611291a099cf1c948d64ce588361d9266cc0c3003e244a66bc7fb070124f62ea85fa925f24bc6738cd7035a3392497c92f19b606bc67c492f836206ac66c4923849a180a489c66d09dd234e8eb8d1c91830184692455380c233b2005c553117d000e00580031fe122fe2c389328aa702fc49780b1117e05741108553018647446a085cf1ec623044a988c302820f5c48d48c380c6018467b48c180ce018c25d8e1302c6398a45fc8bf07d6232245fc553117e474406180bf234e173a45fc92f0186030405f88c3234e46dc21a88bf127a244c8dc8922917f02fc49780c1086a030c2c688c10b9e234c45f84071d89230e1f58587118524be1f4892f0eea162c2c391bb1185244e45f858d12254776339860ca3b70d4422c51d9892615ca8ebc4bb097a3b22497d1d30b0e24ba8eac6771ea5474e39183d322d524be3ba892f07d246ea8e8c06700c2473c78551bb8aa6018439e8d412376473e25d8d44a38f12ec76c492f922624bc8e351cd8cee1d028e3c06323020fa46a08e00925f0504497501d86c24072834c45d20d146f67f48380a0c742f486d4d41818602fc6a04f658c76418c31e4de18e2636d63428f649a831c7c2e74553818602fc2a985cf1a8133c60af8cf099eb33d40b181651b4d33d66da81611bc133ae67a815f19d535068de815d017e02c48e691c5237a161c03091c7239235028e3d1c702c639b28e6c58723923b828e5c1631ca9472606180b10a99471e0318e18a38b0fa411051c39a4638040b08dcaa3833a6c8dfcf0b0c3a3c628dec58b119146ee0338ed8a373101c2e78ec4a36f01940318723236b0dc41e151b3880e3e148d8c43b11a3207445d45538b16232446891a707ae246c38f80c30162019c03180610b0e254c499814119ea33cc2a98499235a25f28d7c7fb070536a60b181651b5123462c580b10e3e469c8c083d70186161c2a688d0a35b019c03286a70c79234605f80b10442019c03280631e2a3a647838e171cd6058c45f88d1074218f43b08ef4a357106c22b51a980ca018c2158371078d469e38f8f6291a32344461849911894696032806306d20f0a8d1c6770c2920ae03380650f33178c31d406d80ca018c21083bc800b1e6441584bb093e001403646618cbe198431a51a185fe220a3bec77d04fd467e38087050485404e1b883f890870c3413f48238a8a404c42140438086038c03e44df8a1e13dc241c4df0906208c41c519d9e9a12b28cdc5eb0cd5413e3b7904ea333031c05b817b0441465e35985eb0c69216e23484ec90771c9c3b2469989c21a6442d883a8dd711dc383416f82de0552373c6e70e7e) (q (ReplayFast.packedGroup 6 0xfa41ab82aaa64f1a349648fa522314b3633992cca64b0dc43918706a48349041665323900e0e8c13b863899bf19d466f47898f121cc298cc67326314c8621a83f6a63f0dc41ff531d880e407298dcf35230d48be91792c8a53f4b247d2931483b31dbc20d876923a214bc357929f03b149062f49240a63349ac279531785461b9a98ac68d0e261d1a8f5c36123d54b0e14692c2a6270d7c1fb52a181924a7e01582cca41b0dc41fe929f034d481e0d392a107f547fe901920d0a5e481a66cccd90cea1cfc047876923a214bc35791ff01954c4638f9223249a1d8c277865b08ea169c1f88706a61f106c8e8530d86ae1b9a985c37121c2105439183d306320efa982c49926094c260d1842f0b4e1bf43b35305a60a1cca983c86d11354c1645188730c3d4c0e2ea870d1e6d4c061b0871b0f094bfe1ac86eca5fb0a6c39e52fb8ff621e494a8382a5f3177434692449f2710047c952f790d6219c40188a31e494bd61ab8452a5e7227443c92c8a5e346c493a52ef86e24bb639483c2a15f09ac85752b98e524ae2975c0c504314ba61268fd59faa3ca27e7c3611f9d4b9e1ac86e6a5cb1dcc96e52e3863243c2970c31d07ed3fce1ac8ff2a5bf07fc4e252dd8e46222a96dc28d1fdd4b6638f8762a57f49ac95f84eea5af013405452d5864e1b9a969c24d25a30d841c052cf88ea1baa966c7730dc54b2e8f38639052a1b9a964c5dd0d1a191a963c73d05361b92962c371082a0fe2961c72921e14b063b992bf8a4614bc37152bd809a3ed295dc36125654ae6146863aa56f0d34951525d880e497295ac0e91f692f2e3878bcaa327464c32652b3848a0e02958c2b3200a0bea374c5230a5e1ba2957c569034a169a956c6ff1eb94aae29184eea55310ac3938766a54f0dc487652a588de14ac2774899913222ea951c26505e948ce2349232a543069c81b51d1a3a21d9a94fc37108520fda94ec3fd25370fdc0f681a6a533001c4994fd586c23f5294bc1ff1409493e9278732a52b1bd43265293833607227cacf950e694a460a09130a51f04847fe528d869a1b9a945c0c708694a2633f85b50f214a0e00b846925054a1e1e783bca50b21ec42f9186a50715cc2c59281820e04f293fc76d244549f62039100a4f710041d1527986c20e127efcfdf0e6549de1a682faa4eb1c5c2038748841b08340655273832e071a937c42b24dd49c62ee870d23d549be393876aa4db1c942f1863ea4d711dc234860ca4d31c34808917aa473495491c88b4a4cf101c7bc8f7d0e9149963428f30a4c70f04930c1eb021a069a92fcfd50e6949763fe8f78a44b106c912525b8a5e1b1292cc89f0e69495e2f19250a4ab1c4c3428746a4a7062410d52518e4218d2613c67f0d1a309a702c1411c09329e33f868d194d493e31e889ca49b1c7c827524b8b6a31ba924c5b5115d491e1a782faa44b1dc491252458932187a921c67f0f214906119861298570d2417d4c25984a30aa91fc67f1e6148f643e88b70e9148ee1388612a473227c7c352378d0a446291ac1e30195337e1a88cdea467099430952318c9648be841918aa45b099430a522b8e163cda914c31d0dcd489e841864aa44b1da43b387250ef9132e2658638a4471c7c3b352218dee0e0a90fc31d0d89208e06d88228d33146c34c51f983e6056a88dc71323f1001606d800489bf117c26f484380ba446a3e2c5390f89026e3388842807700ec04d40f1862a03c290ec1e90b9d42e62ac90b8918b07bc462457d83de15f20a5c0390295476e3bb91da82df07940b750fb864243ea90dc4071f093e860fa8fa0828f016c0a3487f819e21fa821c771208548661b583f6a15719bc8555185825646128c6c76f2319485e0f790649eb719747ad4f738eda3dca907c8e10b62251a3f5d20f0102021447989790fd6261290ac65905da48268ff92091f6d484e0268274a42313c4277856108d215ca907c8f3049a25e2906c4f109de11d4847520b854e1b9a904c015002e0b3406484eea40f1cfc3b187690dfa0fcc2d340038c3a000a902c19f0b51480e0cf92018b4e1c141fe51ff816a02dc166802b09dd47a629880caa3cb14d48f1c31d0195477e2989076a3a31bfc1fb51c9864e115a8c7c24d05bd448639e86370c6a14c483b82970c211fae16f87eb210943c61b883bea1b31c848c05043884220ea808d0830e653fae39483c31fbb1c0c31d4fc98bca19bc3074fab8daa440c39a4ef186d60fe2749c0e9014d1df6297831d0cbe1b0a001c0030ef9174629a81f50ba1388638c870f0e2a333a62dd0db0bfa175c62d47c589761f1269bcc25185219f46174c258d0a19fc6124d358e5234a62f186349a270ff41718f5e80d7316c2408c24806300c40354d0f844a0c2c13e4d0d8ac2169a682c70708d633f62f7802c8f231c2c3c84cdf8eee1ba218cc239063101ae0678fdd00d5231629685a10b9923060f884348d8308c414946bf8d7e03243604843858a0bd23dcc5d521b61a1486c4553809e028219cc70d0baa463c398400f8c3a210a003c00f000e0ce400788c28673018c25d90431c2d003e00785530f72058419c47b98f72001a19cc00711820ce400548c1801e1fde25a858e8f231e443a3400f800e003c3dcc7b9018602fc4a984990af625f44a2853f1312474467385ce8f7312d48e487b88fab16442e447b980c2) (ReplayFast.packedGroup 6 0x251438592a10912122c24891a11892479c9bc85b6a34346847c352a18e1613749a08c490e66468644d8f2f0b2a4c5280ec67321864294950935f0ce61c2c917938123ce16de12285ad26fa4d5c4a38361080e4b4480e87f9065e3cbc40285b724363d842dc8593045e4682950c67321864d7c95084890916124494c9379270348bc9a6537986e219cc8f385e30e523d7c383808b1e4e0a3c9b3c63b0c6e14cc25552a1a6824a849a6c5ad18914a8694f91e18b6a3f3e2d68c36902b023c40a852d118a17347c5c0c503ea3dba40ac37b10293d668f08f869e1349d420391b099af0ad49a648519f1615ca40ad36703b2424440a92a11eb2136c9bb885109e24d64291852f21b2161c9be83610e2e335c6338c3f1906301429f8f0899af16b49bc8c4890a342449ac8851048a4244279847708d21842428c1d921224d9c40a92a110a232245ba870b1f9d21469b381d9212220549bb867f2542023c26d85ad19ae10042788c37019215642da8f6f10a206442cd5379a2f6177494f887b0b2621c266bc5ad26be2d6c38583610e92335c45952a1a1c213c495084f2902b424440a92fb95be35fe2d68ace902b424426d93791afe4d5c198938126b22054203937c902b10ec40b881510f23cbc97d9358a7030cc48488f5927020f66391837107ee0fe418c819703360f629c0c4db0802109c21d925b102e205492b88791e5e45ec6558c6f0cfe1c543a4537f8fde206421d8441080207dc1fb81cb056a024416e537d96ea4dee2d68b5aa5f719fc32386ef0e9135fe26d935f09e213cc9ac93570e16032405b852f002e11d4234867f06623edc1ae857325f635fc08c82d5249d4de68489377990e4dd62d68c4ca6e70dc421583f8a6e30ad49b7c37108560fda9b6c7251a094dae01683771a094da6126870b26c14d9e98890910cb54c3e23484f2a5b31db496c5225a44a1dc498753658662093480e4f959f2a0e1a9b1c3191fdd4d867c38f37113a1bd466b5345849a441c49186f121794b060dd81a683b307649609311990a4bf62d68c4aa59b32142d78a82a58342440ec865aa50719d43a0465b989616c454141d9a506076427884f3002e11d42c3802b0a4614bc96692c10cea09d406484771eb249449928293249a4ca426d936126b24d5c32d9363080e16b49938c82a50707643b99311212207642b085a725064a9427785230a5e4d143b987210c724bf437353458ac2169c0ec9091250613bc291852f259a161c26d9091266e424499a93630b6229cc540934514b94d8e61b8c49268a2fea1ecc3c721e20f640aa525d823a07fc92e536199462f6464d8b81080e4c9a32dcb8316d64d145a841d98cb607649afcc890b5a313a9aec1bf07f54d6e096858ea6a31ca42f78706a69f16d463a533b991216bc54341d98cb6076498ccb210b5a2cba95fc31907ed48361b8920d1f87041c1fe431b87fa0fe418d82cc8fd728e42d78b2e83b3196c3f584f10a4614bc66f81d909e600ac27880c90a4614bc66f82cd21c211a423a93190ae6046466f8fc326b21c2c9278733049a22743fd838306c22aba7e1cca30e163f0c5c047eb8cb613c4279847508d21fac3b792a9209e14bc80084010e12136c3d9867526ae15cc08c8733249e4bec44e88a70ff620741c1843b06c20b4455747eb8cb613cc234847509e2031c06484db257e4d449ab857302321fac33a934f0e164d623f5c5d70bee1fac9ac870b245e493c99d824d155e4a9c576535998a216b4645535180524d4415a9206a57f196c95f5357976e16b45e652bf89e611a423a857302324afa9a7c57302324bec92782b5048a4d3c17c52bf88d24afc9aacc4726a716b46405351a66a1c2c97dc57302321ccc97d889ca69f15cc08c81bf0e660ff444e835f235d4d3620083faa69316d463653478e060fda32dc65b2122499a9a2c7150bae1a34964849910f6219430f4cd98b62319232dccd90cb54cce23d931a99b3424466c9330a14f120498d501180a6124a66cd0a70ac2169c0d190a519b219cc33a9091266e4cd43858a2d049a4042853c5610b4e068c8528cd90ce619d484885b1214e314266cc41b19b1429e99b85b1159e09343859011a68a429a32dd09124ce404432d52bfa6824afc44e873325971c2c99952bf8ce61fec1c382450c29404684892a50ce6136c93592bf09de1dbc291852f266a4b2c385934720224d229a5c5e904b2183a9a4d33525922a029a3c70b0b62312480892c8a68319cc8bf53338e1a32aa62bc70b0e1a317a32dd0910cb6499a548ca910b62315a32dc65b21224d0499953458ac24d129a1c3d525854d069a193370bae4d04516534590c61fec300933f070d4d0e99b85d70b622b3c9a0c24d1e6e1bc492f533f88f64cf608c8572a29345241c3465ba122196c933ca870b62313a32dd3332122196c99c92a50cea1d043b7909109b64cd499b85d7245e483c9338a3f2677101c1b08f2924fa44c444e889b114e07443fd8879100a207496886471ec210ec349932381ba33e2933c70b0b622d6c6248361080e49f40d99267070619ec3fd9322a6732edc2d88a4e8cb70dc495286750e821dbc2b0909109b64cd491793390b62196c54053399892196e394828d0e0e196c31c5337988e16c453f533598a216c45445333a1224cc659085b114714cbe2b0932d80aa4cae0288572a653)))) (q (q (ReplayFast.packedGroup 6 0x4ddc326884d0cfa1bcc2cd8c8299df190c1b08f29113a4ddc449867d0b2e320a0bcc42b0e4e49041fb817925c517068a181cb038a402c0cd80b10059088e12087b30a1a124424584890b821f2c11147df8a3233ba111c12d22864a6468083f9033600b41fb815d035215ac3ef937d047e088c1b0900e9a030ddc1bc802c84474c449be851925320574279854b0e860fe41fb808b032e066c87582b5063200b49b682c7046612bc1118211019614dc33d8cef8c9217749a6451990f6227c794935e8447100c202854b0352072c80580e701c602dc06686c3044614646808e468a330e8428c8de51bc633bc25d8c129a0339146808e411bbe390c2bd80fb010e43e228cc3a11bc618746f54223887214641118df707423a2a3efd35f26f21ccc9be9313113a229c89891011f2e1fec40e80fb03a24b4421d803f27091f2e286848b253204b4248848926be4de49be836108021ccc880889d113607dc3fd88050396071496883a30112066c1f883f3048a09dc01685e904851706120837108561c9c9b183f68a3310e40e98e730fbe3452111c51903aa081c3e582230b2a1702904cf6f07f602d49048221038d4dfe1fd83f9011a1bfc9c752ada55a4e0288fc41b08a9403e3848f9726bd3dc60e2900f039137d620087668ba304b40e4831b1f0200547db450d848214342e88561227a42440cf85c30b8a15cc2d59373204e046409684db254a13bc015847706360d7c37f938f26e61ecc1bd83830ffe1fe440087fb10fa1e2c402878d102e37d43b685871ee24e342008fa12716448488f917b17b64184576511f95de2f74830c33108753dc65c28b8716b62abc5a58b5122f60cc429f8b830da619ec92b4df599662bcc5c48a0d07da2f8463a858f066205046fa8169223e01a426c45d18a1a09047b885d10ae60464092812d1fc24904830531586220b32830c2410f664c549af8f730a6a3d142e491291c1707bc7c545d19ee209042e8841b0802158c27990610e0a382a7b8c50d04823dc49bf538b98e644fc505537f8ae604649c587b326fd4e0e1358610a6ff4c5493f935ea62b100420d937d06c20e0c3fd881726ae10ec9bb833125f53dc612086fd0e0a3dc498a876a9ee3158c27982410dfa4e049c187050802382e2b682410f6614349af937d06c2162c70593570b5a313456789e7186e0cc40a0871d1ee24dfa286c2410a1a1584848819f0ae6170c2d59373023213bc015831b06be4de47cb538f8ee2106c9c6cf6f07f64e1e18e8764a6f31c3c3888b6a9fa711e4016450d84824e1c2868573024a04b47f08fd324830dc42158727257e0f1a286d3870482155c83085d10a1a4c422e8c7050dfa0fdc1fc81ef0b92032429a92410e7e1d92286c40103ea174420d85c926fa1434298931322621c449bc81d10e664d5c44e889b114e1fec4498805103a0e042ee83a3087609dc06e926d12fe33e2830c5650e0a1bf4215937307ee07bc18c83c720c243c29c3c241270e4e2c7e9c57302324c4c7e9937ca7170dc4937842b0e4e4e261fb8f5b0e0d4e1e12093830e0248bc9be534da69a320a917c7110e6622743fd8361245d4e1606e87cd823e1f3410353838e0a49bc215931587ee0c7498a53818ee2106c3b35379a2024d5a98ac7050dfa1d9c1fb873f24814c4e1b0937ca5fb16b464247b38ce61eca120c24125e7158496dd13d2122067c2d5852d1f16173a950c46909dd48c633f8d40a2730ddc2f48706a1cf177434690e72231441610a84569b6b1c2c6da4f098e520a342f1863690a3155c37b8850848309049ac481586be0e022dbc6732185140639492da848316dc9889105190e19fc120848b187e152c602853f1eb232247848bcd23020fa439086bf1dc909062db8c870cfe205461f850119123c245e6930b16ea382c1b08c67025a27e40a081190eea319c38a867f07061ffc3fc88010f163cbc3c687490802161c0b38c0503ee14fc12084569c172dd46338c3f190e15cc2c3858b0aca152c60289f902ae14fc0a08e1509fa382a784cadf0662437c7848b74a1bf2b7c1988c670e2a0f6420091b10e91364e451853f227114062db8adf190e19fc86f93570e1630fc633850116ea0d846c981190706200c8d0c8a71e59364e1b085730e021ccc44e87fb245d1406643867f258a43840cb819b056a0c648d086fd0e5215cc35f8c83037e48c428084fd1b25468620a8371078e43c41e88154a20b4c4488285b726ea19fc2d6935f186e46842da87150ab24d5c3a3930b11664df41b088930bba436462451a1986e16d48d0522fa56618428d0cc370e2a1d1c45d881d159e0cc421d91b308020f645ad51058b6e4dd42d6867f159e3e1c798901d113a441420082d10ff60ad49898380a20b19fc44e889b10f23cbc32585951a81437e198901da20a3e1a4a2c6850d9d16de33990a5218616dc6428adf179a322461f895d128a4074244848b0922437c64191e726f209145ba92d10a021ffc3fc87f11e5e0b7c3229274a1bf17743468f871e622274200840710f22dd4324885386e2214a80ec6732186322438590a5179a4d043998c83113a226c2ee868d10f23cbc324911924ea0ad420090df16e9251633990c3191232144ae89450912122c248922f1906479c9bc82451faa2dd24a2c70b26821ccc9798c828b6f4bf46bf86732186429480e84dd189e) (ReplayFast.packedGroup 6 0x46f286fcb2f15be2dd4126836107021ffc43386010b0e4f327f4c3d90eea05e49d945d199163fa457a43d9814a17449f6940107b210049ab93592632437c2d68acf186e093438a85590b6a1d2c45988b511761fec425881d0b16501c4f350df814a1744a00935926ae437c9728c86a1bf19fc86f5401814a4bec05293ed2801501e21e838702be160a8d8c331236150162c38b148f97009c3e54fe9971631dc7f48b40a80730dc2da8c50a73716d461b50d396ea101c64545d18ba202940cb86f908024e74869939b2803161c2eb931926fa09341b092d10ffe1fe44338601279a16b4a008c36a79b30fc2408c04a737175c5548adf15762abc56a83610ab21c749fd8785112620643fc8807087a162c1c183a502be26e27f4c24d06c2156438e8fe925a1434e2e880a5032e1be41f890d28df31db491193e50b9117469ce876d014a175c0bc874107ca17441af8377279a162c1fd8cef27ee1004217842d023204dc13a86f907061fec40b867926ae10ec21e832703ee071c82380e3016e17248c6939aa803156438e87848df32cbc5828b2b138a156438e81410df117462e8871f224615b46ef43e586d60f9409c8ddea7370a4c15640a5833e0294973d37f25e502960cf81790ac2424489e92db0b1616cc2e185c527ee1db438f939d001604dc3a09123279a0fec33c842d1f42032c05292e6994f329c9cd8cb4a7f70d8438e8870a7ab09349ea53b386d60f7c9d9839303764fec3a053ff86f20c6a9fecfb922814fee9d68678a7f304640b34f7da4363df496853f7838a3dc406281e71edd48f691e93f58bae1922891d12306354fce4288892a7e34b448a39140a7df0d848b4c24d22d14fb61b590d38272434a9f5c3311e464fa69e4843aa7cf45bc36a53cd86ee0fbc9e653e58eda3dcc29a9222a7c714b42e453e1849a436a8b3c361049a459a9efc19f20b54f761f591a6a7b721a441a84c6a7b3067c6ef53d788d6124a9eac36120c54f4e1f191a6a7a3415425953cf8cf21d029e6cf73063a0b329d9c36b07be4eca052c0a520e2071a9e5c0b70b9d47fe0cf91ff0b514f263c5881aa78f031c2a651218bc644829e2c5350b914f0e3b885c90ed14f060888156a77f1c943b253bd81e608840638550a7770dac868c3e121a14ee61ee90d0a76f09a430853b58cfe40729d9cf5f07214ec679790e6a75f04d41398396a75b0fa485453ab915a4ea602781c8a74f0fac39e53a58cfe49d29d1c2970c7543261fe90c907f14e8619886d0a73f123c308539d88560f62436c86d11090ca6197832901594e6e33e8caaa7330c441fb537f88364dfa9cbd1790c214e5629684eea7270ad43245391928a440c8c5538f8d5a151c371538d844e1e043f282b6a71708cc98a53858bc618429bbc67323cd4d8e3398614915b071445681c8a62719fc36752e380920ab23f1c5e30fc54a461358614a4af0cc43c4524186c21c441d14b458e1a2d127c5c0b91f1543e604580191bed409e68083f69f0312ac31c4e0f8116008c18d4b978e161c443868b968fbf05541de45c18bd20964309417982f2124424584890b820dac09c9143072e097c94c87de8b8305e42e085612122067c2d5850d8a5a4a82120c12d1f02402c0e44179a1f2143412090f90f66161c2c585190e3e05e49208561227a42440cf85c50ae616ac9c79027254a48243b092570a962cac5908b3d160a271458a8b39028214fc24c8e0e9c171c7c20d93811ee614d42e480b91c1549060bc824121f21ecc2c585870a324a242a58b2f16562c8459d8b3d160a271458a84dd028214fc70a924102ae04942b9528989e249b6296852f25b149062b1856509e6055c70a50f9a1f244a61b5813904d20e5a87cc2410b82158489e9091033e170c2e285730b564dcc096858f09de4a94015801f0bce0c6c37f938f07da482421687610196184431a86c100f20ac481784d8a01f2cac59f8b05252227127f3c5dd0cfa1922745d35b0ae5090697982409ce714b42e74e478c7618d414586c4848309042e0850d86d604e41c9857322860e5c1ef85630aca09cc79c80b11fce1432722cb3d162a19fc6c98f86848305e412081392631390e22a82a108ad17060bc9318848309042c785730aca158c38091430b8205e4308931904be09cc79c8f4d00c2019c058855109b139062d68b209bbf3dc41fc860583ce0712120c5c10ae61c042c485650ac6450c0bc861104822cbc5958b3b16822cfc9448b3c8b8305e4339860d0c2a1c0438185e90bce15cc7af8125026e04e40458909005914367db81ca84834a6479c4179848214340bc85612122067c2e192a10b5505e62868491091209043d981790eda1c7c3a086050ad61c1c2b8913906f2450c2e08f4d0fbe3d146ef92d89bef0fe41fd808d1a0105e60bc850d0916163a6f5c08b011a0fea6efc0c110561b0a0bcc1790482143409693570ee2106c10981cb08ae039c80541798a1a12442448241086e05e438f91a70ad615c489c91430b823f9c3ef41798a1a122c0bc858e9a2b15c40e54cef815e02e411091288fbf340401687cb83360c6a28cd37303364dcc920819702a9088e05b85c882f3088c2d9812d228609043d9850d0922122c2449299262234042e88191032e172405b85350a62402c0e581790f960fdc15a831924da4d7c9bc937d0a321f7c7948cef113a)) (q (ReplayFast.packedGroup 6 0x1794027809d28d2514c00d944ca91f1ca41469366a91b179c244860ca91719cc2489290a91317a412c828506e6090aa43c3bd052a183ca42c7030df60f02a41c285048551a63bb94688c5f18bc38354818e5218ea94cc673014a1794306860f04d6096424490a528fe4a64a26cd01289951fe8a1812d19dd5136793944d005951f62f4825d0c1d51de05a9058a69f4d3c64450ed83ce070a681c02d033637da67ac1e72191048e0e581c7024651da678c36921d933a667a8d0319e233a2a3dc4890ac615caa3cc69f0cc951de045802c9da7022c04683fc9d833b0476787451da551d6a2086e6a8c3023ca3054738b9a2314a38c1f507f151be29385cea4030674900546d82323e52a35c311062e19929e3c0b3278d51a6a1f94410dc9519e2008f3083d707ac0aa546580aa1832a31c36b0725054e0f5810d02a54ee61b593b8a8c311a4016414981f60522a2fc35105f5517623a84eca8b70f0c1df81f102a91ff63fe8380a8171c14381940a8f8f0c1c3e354599ce616aaa2bc3230d9106560ca81c503ca045aa2ac7172161514e7a6802d0a9a0304a1c544f8ad20674a279451a72a16aaa27c5a50b4e13bc0ce8f4c91234b4444890b0833306642d3544d824a066c08b81c502f6377aa1fc6ed287e1b92896c70b225a3e1aa25c729287a1c1aa24c3c3288f044438351cf9e16473c78a54458c1e1c0c2f385e9072e048c016544386da0dbc016543d86e650f2a20c0b5016e1b22a1fc5290a9950f61ba802ca877149c2a654398d921b9aa1bccf70af634eaa1acdf90af63adaa0ed41d1ee150ce8be839706da00b240ac7fb102904ae0958398a8631c141df542f8a7e3c6aa16c9f9285716d44f754298e561c1aa13c1990b55509640488b482171c8ca0f41098212042c3834b718e162dc2a11c0b7018e0882a10c18b0395507e1ba83be841b0844106541d83d20712919c09d038d48062b485a6968b1cc47c38b44803f179433882c50cca007c919819f24020fec191876103ea40da00fc5e50ce20b1433286690a5e023ca0c801f0dfe48cc0cf920107f642947a3882b202d48ce16285e50ce219a4332852f246613b2818c4172061506e0cb83fa803f023c1fe83f7032e067c20b80cb003e13b2a0cc09d069e0bda973d2e707214b6e96d90caa82f10048655149849a4522a0ac4071e61504e2eb9182a82316d4918540f833e16aa4f6ca010b5a27b2a06c0b5016610d2a05c4791a01501e27b8822a7ef119c25753878bae191a7b4c5b51ed14dee5cb872ea6f30f6c85451c9a47e4ed420091c8a6170c5421a52db91724fd2922c24d2413497c37a93cca2d34bcc1c8500f880e10ea3e5c7cb07ed3da62ac8f689f3311ec19c4f8b8836115c36c876499af19f49224b718e2a1c5c5b84aef880e226493a47cb856a4fd23afc42f032e0fe228cc24d2179090621686af0ec905e6216938707ed029628c8179188e16b4640875f0e0a05e428c80a519420dc45c0871106be0dac59b8f97023215cc4bd819f26f609049fb475f8a3205e43af93548a33029428c836b06e21f2c59d8aef195d1f2e66b8f990bae14641b8930b0f96146438292da99af14641b593190a320dac7cc87cb06e22c143888b410e0a067c84785ab0b66136c66b47cba01e3e2c7cc851906e21f2a807c51906d64c647c5cf990a320dc41af8705033e423c2d585c326f2484408c8f970a320dc41b5819f26fe0294382908f0b8616ac908812d1f1644f41af900f080248227ccc0a50a320dac59f916915e51f1e07e87c699af1ccc44e889b10f23cbc83d8cd71f3150062009130a6f7067c9bf92daa2d314641af91688f971f2c97d530b8f962b5456f8aaf0ab2437a3e5d2e926f914663af92fb26161f2c9b48518a6c309349b045198ebe4bec985875f28024d643e5930b0a324ba49bd54018f96322c28c92e916e933f62f68cfca61702943af935e9c834d440164e0f833e0fe23e5c7cb1c1e02947208b3b13064c2a720d407280239042eb8139072e502612293cca80f1f2c70780a50ebe2cbc4ae930b82720e4c9858396a803029459f80a502720e5c1c9898f0f96383c98553cd90ba17f29d9c30101c23e7a9cec3cf25eb1ddc97a5353a66615ca85ed0bd0c011d7e0cf83f90ac2424496d875f22454c2e1f0826704ae4bcc793857325fb12142c752f384ae099c01652f18e520a342f684a50c754b9e7af81bb07254afe79b9285848a3d5a8ffc323063e18e28f5c3e7215146f63b786a7231a1b9481786e290bb219c42e514b849a175c8a5444da50a4fd217ec2fd0899454e07086cd22570c0c3f950df8e2247aa7f4c2b50cf61922577caef25d22e1228cc42b0e4e14641ea83d89c170d642a486e687cb1abc1a39105019502960bc80a507ca311c705935287cb02940bc8c4707ca4e74979935287cb02940bc8c4726a602940bc8b8112f6067c979856121220f9463685ab0b16170c2e28b370e3a48249088a0506c2100408c814122553dd68a98884930f101c33f92f0814b02944c38c4b25fa382e0cf92e6930f029498880a515de4fb459d824d130e067c63892f30eda4e743a08b8523fe0d84968871d0b8a1fe440285610b56162c9048a0908023dd22e8c0ad10b216fa1ecc371257e43c2052c0a50bae0f649858e0b1fd2174486f8fcf0bae1c542ac85ad16422b3c5ad824d06c2) (q (ReplayFast.packedGroup 6 0x1d342bb83a493073e1c8668a8692fb48dc7dc90da92ef43641f491d303820aaa4aec3d1042611424a9c3c91f1d24ce1e4904c924f03842898f9e9237175c433887d28fa17f2484c35111e31ddc22b48df80aa5182464c6752149018e0318df7021a00b2448c7171121230e38b91331f0922fe16482bd01491ede0df81a68f4b01643d2406181de01840fa8ff68297052c3db8146917b197c90f482b8bca19923dfc6a10dc91d7635086648c3703640374597891619dc8bf439d8bd6423219dc19f0e0a0fe2061c6ff0dfa067c83f908e818309ec31040bf9c02472c69140058a3e0894002406d8eee431a033c65f09dd015e94180a4806b0d84a4e403389723bfa003c953117e263c033806500c21c3c019800712fa00d448486390cf601b448d814111920f84158832700ae2624058c6d10127440c398405780ca0184003897d006a2424019806d1236050446483e10562339c1ab899300ae101c493406d8e520f2c8d24035800e25f4049891b0e5200cc45f898f0e1e019c0328639290251e401a867b0676100446483cf124e1ccc7cc88a71f2e20740af843c80af0194003897d00ce18e433d88bf1bc6263a003c033000e015c48d4007818201b445f898f07aa232479688a7103a22743fd83cf124e0f2c4848007126602c405f822100661c3c032806300c20e7421f84011f2a0e0c122835f055a0f1c1a686fb11e21f2c1268976818301b445f898f07aa23241e789270796242405880bf0442185c019870f018603040328061131210fc7ca8245055a46a419389930d8e3f7c34281631a9110fe0b0815f1a110e7603280610f1210f4193815f055a09147ca406d917e263c387806500c6018415883bd064e10040368789124d0cee0328063045f1c0c37d83c280db019403183bd0802018415888bf131e01b41ab899324ca2622049c03300af050446480070b1224ca01ac06700ca018c1ea8fea8067001c4998589117e263c387872f114e2074452878d1136211ca57806300c22324049822f12fa09e43df861d09360cec01a86f7073a0d841b385831e6224242d989932702249c67b8007117a018c02b843f21e600cc0b381ff11be04e46d5443f81b2035c21f4035845e25f43df849b295e186c0498279117e23244c7870f0e5e22943c6889d0ff6218c003893300c6224c2ab855d1186165c01a80d702ce04642b984d11c2d00d600388bd00c6015c01a90f3006600dc1c285ff121225dc1348dee8b2f001c49988bd00ce018402b85390b2e00d487980370bfe25dc24584d8806b00d488e905c8b2f036c06f816a867708bc4be87bf295e187430d8093073622fc4c7870f0e5e2274031872b1c3a1d743ad8e071c320e742ba8892845f024c45f88c9131e1c3c397889b108e228c3c5889d10f2218c06180c1017e019c032806300c20cec31c8e1319ee19ec11786fd0dfe1c944c985cf0d8a3da4798895d0802169432f83f6845f22fc4c7833b1312019400380670c7219ec415863b12ee174c2f58983279a17ec3679387006a1444a034093917e263c387872f11461e2c44e88790ff6001c033806500c6246c049897d067618e439494811c06262433d882b0ba617ac1e58977130624247cc8f3726364e1c3678893070600fc2cb84de8127246c45f898f0e1e1cbc44e94af01261efc30d861d045e224c7ccc8bf131e0194031835f078e10048d48de39e62264a117c0631c0622fc4c7870f0e5e22743fd800712660f2c484885109163e644bb40939236232445f898f0e1e1cbc44d8847113a1feca5780bf0162019c03180610e4e264ca5883cb079e2424110809319e6378c2c281652441024e48d88bf131e52bc393899329620f2c48483cf124e030c05f85cf0dfa2324387872f113a1f2444d88bd00ae186c30e849b093a3cc43c8830b03c215d42da8785045e25741b2827d2122169c3ec87db11be06443bf87a903fe047404981b8a963019c03280631bfa0ef430e9466a95f018c0328df0a1e743cc03748bf800e22fa000c57b000152b63b7883aa8fb4fd412282b505e950d633a877706a21b923e5c48b23b90cee36588bd0182019c032806300c2015c00e863919ce19ec34f899313063e1c3c88f31113a10040f0887928f2246c203840d124e1f2c37f83f712a60b342dd9437059e0d44a1a80d906751f2e03280670c7219ec31d882b0e061f2c4bb547980ce0194031872929021c0c1e35223864e114a8ddc6772376184a890d08d058a4d1a846c6712119447e245917e8f731c4c3dc50678ee2447a446c66d28f109063b78240910319dc916403b81a600ea3dec76d24451a6e33b947c82df04140b7434f810e1a6a004c7212241001630e888d001d00060b1800509761ef444080090002419a19fc34f067e032aa55c5ed0955488e38f87630646488a409c04500f91a763d788130d3952a639286bd0ec9529e8c686a7101a40bc37254a5a37a2032a51c60d269645e27e6c0f31f9952861308f4ea93f19cc307549d823a3e5a84dc6ad2135526e2299499862e44529c1c37506e61ca441585e325e245e49c1943ca48f02749235497816a02dc3625495818a031c3625493a846072aa48c3c1052e0f1aa34c0b90b9e3562a29c14d07854a6637e86ff022d43e6045808d017202ec81b90f8803719cc9a5929904ca0d3495b91e70c2a183c17d808d0bce) (ReplayFast.packedGroup 6 0x375c2bd8dd2a57716440d3454f8166031c2a752b38a464a828f5c01323d5494e0f98158a4470154016848920d5488604280831ab547d6304906a866f089c16883368a330d8428c51eb8052124a8e5cf7103ca07120f5c10d03d53d560228f54a39303ac11051a982b2055c059801300f94696295846f096545ce5f18a8903fe283a8b7c8e10b56169c2868610905719bc415514b80b601741d351338cea0bd23ddc7bb0f02156c0a4417382e644960828156a20707c40ac50f38e8219b4052508b842647aa835c05504e93e7e1f1826907221bfc381873d0e7e183a266c4cd05613d5e1b58f569f3709a41c849938ce6122c30a436d9f3609a41b7836d272d263e09c8f8e91c31c042d385ab08ee4e523a6d1250e951b4e29684ec8c4b1a1486d897d10c6100444391728a1314fc240841d8d9e45bc2fd42db949e0b6c20e898f0a122a1c369862515091b4e1f48357275a4bd415981e701d6494a312ca690e7e2a0431283270d0a1b4c541866f14fe1754368888710c617ec240858714b91b4e39f8a810c4a0d2419386850d960fa4320867923a645ac37f86fb0c221b4c88c840108aa21541fb81c1055d1b4e45988b710f21e2c8bd84f90da518961f4845308b2100491b88b70c4a29fc8b582b30df621543084509931e2a0416d841d149e1d3454285090cde2a0c5348f87113a228c43c878b22f613e44a24509931e2a0452782db083a1d34542868511c2237453f8509079e3cc4845918b147e103c2068f9e8a1329fc3a68a850e5a14223a6c6750ce619b45168a7f15061d344c9889d1f0d263e16d841d149e4364543898f0cea0d5c339866d145a29fc541874d05560a3451f8f4f229628e24c7ca4f05b610744c7499390c6264c8a0498f950a4364543870b131e0f6c51c906b14fe3e1c9b0889d114628b443c878b0ce22a0c53490b38cfe4c6c9c3907f89ee1b3a835c98f07ce2a143a190d9150e1cfc3378a8314d2181c33f8a5d0a9614fc78b91c9292e525410d498f950a43642848a7f14d2181c52e854b0a7e3b8a303c5e309161842284ca870e161cfc7c3889b1e5e142451683490ce2114ca0b8a828a132a1c3859361131d10765278245083a29fc3038a8121b22a1c38591071e6e175c5418671145a29a49b08a3907b6099c05485091b111d361e783db147e4ba451c46078e7e1d0c38985d50c0e2a1433a83570cda28b4541868d211641ac2298a87080241fc9728a39147e0d84539874d0701422e38983db07d228e49b08a868c0f1754389868521b625f443184011e6e221c54386d107d2488a20ec73f0cee19bc12c82690ce6181c5418a39150a1074540908b06c228fc1e7841521c24c54229508b8bba1c4c1348a3925661ffc3fc887d1e5e1e148bd92550aae164c26d85b30b4a29e220ec269147209143a190d9150e10747ea8a3e883b0f3c1468729290218dc29986c5062e1074229507fa1b20d5c9bc92f50cda079c8b586ff072606047a8821b28ae03cc373506ba1b6219c4518f86a0bb0a343948ff78bd618da7dcc1e10a2641aa374c6e90d46198a70ec51303c24eca6f1c41f08a135062008277077d262643988b6930747d439746258d0a175438988730c4209dc15542db949e260c44e88a311361fec439878b1e5e0b6c86c83e90eea2a043898d4114fe17546f18625150a1a1491b86d10802488a312d0d915021dd41ab93290dda1b9413b89890cf6189452e849914e5378e4c1889d0ff6350453f90d91502218c12290da9a830fa48e9916b147e1bfc37d8f9b0c1e4aec51c42db949e260c44d8f2f113a1fec3a18a870e160b6c53f8de30e9210046a08a850eee0d5c269845304d20f3c51c92bb147d3506527898311363cbc3858de30e9210046a088a30f16227443c87fb1c3a3ee43074feb8a7e29a27dcc1e111c223741328269145a28e495986cf203a0d84289832b066641aa70ec5d30e0617941fb93931505378e4c1889d0ff6001c33d90b3150a378c33f8685048a0964134826b15062a0451c85e521560e04306835f06c2518451f92c5022a1f8a6f1c67f21162a0a16dca4f150e1c2c4c1889b1e5e228c3c5889d10f2378c5428e1d145a4d8451c83db05b635043a486d10b661004193845111c6001c90c94631e9e3bc415a805104ae041c0f193f5005a069c5418567110713ac2d242db950e1c2c6f18a85145a4d8451c8fb907b6260c44d88051e5e228c3c5889d109a1fb443188e10cf619fc344868b0d0a2a0c54085eb20da199415a94631e9e0b2c02882450bfa1bcc2ed8feb0e963fdc20a8a3f07460e940ef888306661b5406a82da9fef0f6c7634feb89b6238c00384010e8a3bc40c881070b3600b42758a789f731bd41af92be9c3b293c6f18a85150e260c44d8f2f11461e2c44e8863069238747cc809b15053e7e44d8f2f11461e2c3678d41124f249c3684f998cfe246a70ec2cf0e16293c47088dd048a17f48a085d315060b1484690e10cf628fc3678d410e921b440f0840d124d378e1ab8777150e1c2c4c1889b1e5e227443c86ed0dca19ec3a484011bc628b49b08a3907b6114a6f1c3570eee242422980f307ce086c0f183fb056a0b149fa8a82932709344c7cf4f147126261f484d70565134e1ab877726ee1bb4372860f0c2a14a42f286c928820c8415582ad07ce0124269807c8e9b1fe479788050f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x281428c8a0b1e6a41345068ff1073a26e27f8c8c7119649144e283cb07b627244e9871106621cc445188a70f1620743eb8f230da210ec0e980df0a2a100c34e40318012281428c8a0b209a283479a8ff10ee2274c85f83cb13921c44398931b11461e2c01889b91e46140c4f340319fe2002450285d7209a283479a90bf079627243888f37048a00c43b889d30e622274453881d263621e4a5b82b525ed52de17a8f93243142fe79a904d141a3fc43b883ed217e1cd2a52c09d05f542fe9b782b5001228142eb889d10c621e497b85faa09b1db47f8c0310e81246e193891a9e6b3cd48d38a0c9e6b00c439288cd000e3cd450485eb0d6219948368ff1138a42fc4e483690e0e11d48268f8f00a208cc084802ca17f3fc44e280311e6a282435885eb0cca146450590bf0e220ad4398889d0fda0b147a789b9048a3c7a7f8cf3514121ac42f580310cca00245029245058a26e279acff11e6a27127f8cff1294226e279ac009140a3cd42eb89c929721c441b0889d11364c6c3c287fb281311ec428536d877e0f0c0f8944902a94d163b8842121014bde326915f89fa279a85fcf5313a53fc60048a051fe24424122824d1e9e27127f8c70f13dd3cd621592c29beb10ec33d915e8063279c6fa80309cfb0b041fe40318012281439288cd000e39f40188a0d1fe212142468f35138a510c383936d0ba650248be4f35891a121423d88cd000e42fca1e87070ba627bc2fd870f1e6942fe4e48711268a4c6c4dc867114113fc60188a0d1cfa11ec85f89c50012281497b824d137219c47f88a08a5ef002450292f70c0542fe0048a050062283473e847b217e091402a86030926219c67888a3297142fe4f385191416276c29f8031141a39f40048a0508f61c942b883970e060da44e4871113064c6c24a8a09215f1ac431a40319cfa279c28c8a0b0b0e276c2a5853f215e013c029804900aa00c485f89c4806300245028e87049a36846a185b100614e8e33d9042a15f002473e858713ce14642a587250926119c236846b0a32282c2c389db0a7e15c485793a3048a42fa9d1d1a707123a1a857c5191416276c29f8009140a1c944e290af1d0e4e8c8d350af849a26e43388a090c6a175c33d8508a033005480c4e7d8e4a23340038e7d002a00ac2f78d010e0d39f62b989e70a32002450294a51cfa049485754a593ce282c2c394b69cfb15cc4f388cd000e39f40168137215d39f60048a050a32282c50687251cfa19c450489e7294a52de4ed854b090214fc77f54a58bda00245028725094a11e44f784db0e1e1cbc44e8879270e19ec31a4e7d8ae6046450289b90cf217ac383835f23d204e409b89c504ea09341c28803114e39f42c38a0d1e5a27ba73ec9e71416276c2a584810a7e39f28f4c9e7215f16c44d74519801228144668007215e1c042f585ed0bde146450694b708f647a44e494a50cea26e42b994bb005a04ec97489c4a9771c0c083831aa3d3203421894b7231a07d43538009140a233400389e70902276c1468e0b23d218e2a5bc80d0856146450690af0bd628240048a0513921c4498d522f863e132a28cd0af0bd628240048a05119a001c8d394a50cea279c2c389db090226e497283e3139214644e250af901a46340fa86a70e4a233400390af141a4944a5285310cda1724952922f0b0e12aa917c47120aa0fc42d550af80122814917866d13ce2824857880d231a07d43538725119a001c31a8637094e0c7c70580caa45f001c46694a4a15f276c2408ff09f371ac48214df58b5a15844fc40098012178c4668007296e37d44e293b729763e6a6fad0af0bc637d45068009245e2722a5bc5e31bea283400490af139252dc1ed89c5245f122c91754b7a96e0fb2857c5e3000e2334004938325e21f8c2458565215e1842a5bc48b276d37d62c380098bc652d44dc89e7000e2334a538a0b13b614fc2a580090e4a3aec1b68a0d0eda469c86c829b0542274c31d938527d6477c6fa436d8e5a163a004c5e3000e2334a538a0b296e274c392800913b64604506836d138a52fc4e494b906c222743fd8381048a181aa5fc725079e10841469383077d52ee2478487288500262f18007119a529c50594b713a61dc43928009110e22243fd889f13ce178c8c08a0d2976091413489c50b5a27e42b087070e820d7c30594bda67a0e12a5dc3271e2652e679489c8a96f0cc44dc94b584ca1fde33b860e8013001c46694a713ce282c29f86cf0cf600243fb54b381d6086a004c76d00124b62a53c76f0d4e19cca5386e2a93314d4a4c54718d624b629f3d3e70c05379e33986e283b707bca3841d78e4a1ac431b41cf83ae073c0ed8de699e7016402d805f19e500760158023003a0054813528f8ac20dc40d2928ea9634b648178f728f9b03ec0e887cca95f19fc32441138ce20b141fd83f70e06044c2be8668a93b01447a5813d034a0fe2446c5eb111900ee2d8803aa8fb0f2c82654798d3e41b2a18c6fd2861000e28f8002a82f1afc36185350ecd501e29284b09e270f3c37bc28d05551616404884b074a1bdc2c24e1f91a245da6d7ce951e0a18747894d679b5e06bc0d58d669b5f35740d88e1e9a97352c6dc81ad1b5d36ce6de8d4d035a36ca454c1b1035e389a049c0930da90c1e18388a8a7670c8c3625397804e04f2994c5ad14554c56296885aa57f) (ReplayFast.packedGroup 6 0x1bf438283c089c3386c6a381611bb112861a88452883b175420e44658ac21c2c9a94463a00e0e02114c3711ce5050e33b8612823f54ec7c3889d10c6185c37e86ff0e123e64aa4811f02860b3c3928e7304525514640439f8cf620aa114d2e924924c620a1c2cf014a19042ac85b51f0e22bc3c8889d1146226c200840f081a21343c588470b5a0fe42c0819100be147c85c808708c61a642708839107a20a43d784a10a860ccc36a411f8dfa1bfc3928e73073e4bec7cc83612a921bfca9d81a90e123e1c44e889b0ff6213440288472296190c2ac85b51ed2437c2c188af0b02050c200846507020e0c1fc8229007e047c0c887b12172021c3bd4643aa761bf437f87251ce655247c388a7103a226c4028f2f113a21e43fd92f71f320d84384861712be32143218c8711922f3493a92d121623d8493e900f01ba1a4c0a28cf88c871bf437f87251ce63b4c00387090df6432c33f840107ee0ad416093f5190219dc91d948d1a050e7e1cf86fd0dfe1c947399318873f552437e86ff0e4a39cc7cc953b212e0e7c1308ade873f1bf409c8f871136211c797889d109a15cc37f9097000e1c2437d85590b6a3e143c8858308020e7c2d68ef107ee224c0c8819b046642e446f8643159e54dc62555498dfa1bfc3928e731f9e319a8b7cfc922dd551644e87fb014a3f24122826925a22cbaa9fc66f059645e4820546781ba1fca96acf87080e229c798881d0cf64b5421d4f99aa761ca47c3889d10c655245c08f99155e491458292498dfe1bf4a9f4f998e5255245c0953b1f0e227443c891f16d6001c37d86ff0dfa3e64a33847b0ae604dc09292f7170a492415a82c120f600b426d9544a4930ff41fb819f080249245ba54678e5255245c0953b0e121bfc98d8b8525ef0e74162867b28ce0fda8b8c67125ee0bd433d91709f331ca4aa48b810e421c2437e8f991d1611ec98d8b85214f0b144464f998e121ca4aa48b8116a2429c7cc8b86a14f19c45c290a716b53e663949549170254ec7c388a31f32552c5c24f99a76a0c9c7cc554b8e522d44a9d8f8711461e2caa5867b0d9e14fc5ad554b8df64232aa4d52b0e521c943909549003654ec7c388a30f162abc5c38b510b1e2d6c2a5853f1dc63c8c1f38b4aaa931ca438486fb0dfa122c2b98611023204e4122924f160913462688572aa8f1ddc8795545894a11e2aa1c66f2a8319dc052553b8e4a1bf437f8e732a7554fe09c8397048a54f62b9847b0c0539ce84793df03b639caa9dc72526b154e60fa85ceaa6f19c41628668aa6b04ec997952e814303a405052c183c6518c08392c0aa671c0c37d83beaa5719dc13291e6a22f144c0f0881ea0970c8c88b47b7820e1eda74fc0dd2a5539c6022904a85ab39c474f82d51ce939c616b82d31ce143b60f690ecaa631afc363852f0cd1000606b8000aa5f0dac1cb4fb39f6609f2a96c467095554ae18187a8aa531794309417b82f60552319c67105f518be29385c88c5718ac31987068c5318a431755278ec61bec3314823806e208aa92c01700f9548e11982e30599548625b902aaa3f14cc259551d83e2056aa8dc29d08a1511e0879446a1df05ec7f0477d88d643ba364c31d0a5e197c364877d09de1dbc0159283059954663b79282905b0b44416417d82fa054aa8bc3590dda03bc15943d98e4e1dbc21587650d420f62a8ac6c105652e4e7948b92aa2711c42b9551193f616b44f454f7a9ee0be2a87c1a31de154363908ff78d3e3fdaa85c3fd2a1307b41fb5507960a2abc1268b80aa0b0d34122809aaa0703bc409550183fe2bbaa7fc66d28d61a943724b4f8cda430a51ecb4f0b6228f285fc4bb096e34ca005d03d0d4242fc96c85b30015379e33d85391bcd250614682b091b30044011827529ee44d21ffc08f011a408a091c08f011a022c1ff87050b55006600c8089004a0044011913d1282240c09188d8a9fb44f44a485ad12c1240e48285ad120540ce044808d206553de008802329ed0cde0708336a9f704e48a14e1f9c3e486aa7cc089011a22aaa7bc34d04e951a605e9468a9eb0224046873f05f153ce1a686e4a05b19c4816519b811e02348cd54f18dfe1c0c31a51358112023489a4e4f9c9e058c6fd54ef82c237128adc5592601455e05e80b922b540d628b91569ad3023404590349a9735a46a554ed8ce64292a75c5870a9953a62b58706a9cf135430a4fdd8dfe3f72a72c011015e161c03e531f811a022c215931ea2a302f405d808f011a4542a71c0250022124aa70c729051a18ec38183bea177023404590baa15f1c942f590ae8257098409554df8cea430aa6eca4f0b5e2f32a6dc02d034a37daa6cc5e500520b141bc908d204a0ff429781a509d9535e046808f204948ee33b849124755356162809b05f2534e0738fb4a9a31c540a084070876161440c54cf81d6442a116c225045a0e02a66c6f50701532e0cf92c4a993337c05254c78012281aa62c2c521c13ea67d485fa85b70b6c54454c385fe09faa60c5110a8952fe2ea9300a9771abc37254b981ce072aa5bd42d141d526e39483c6a7fb4ff486552f78ce217ac33250bf8cda1a843b686e329621b9283fc1e31f7541360f481e325593cd620d93e524fe3dcc3b88f349fe30fa48404f35a936419a28cc67d20fe45ea018c5eb0d621992004c03114121ac43a186170012)) (q (ReplayFast.packedGroup 6 0x1d9aaa2d5492a8946ae3b891aa8f7f1dbc3df51798cee55c434d9178ab070b1441555818e0a158c2b292f3212d226644c9236aaff1bfc3818636aafb17548c1557b858617cca414ffd86ea3ff27c1cf83087955e62d795789acb1ac483648a9915235bc0d58d64aaf316b453455778a5e13b2abac265069a4d8c860907505f555ce04482f29fb310f47ec8f86aae3183485082710c29336612a826300592a8666c8aa0aadf16c45424dbd9b7a10fc6f44b678e222d9aa90cbdd150607fc504551384ca3f22a3cc26526c550862ac85b50b012dce388870b16e54d165b8871d173d04c66408481187d0486090813100593dbe6f58f6ea09703cc82544d38ce6134a374c66d0dd147d6013942099cf339c4064f558a2254826e4c76f1b9139c60c18e7082f707940bd412b87c204aa0b8c1711ea944ce1e7934483af17ac0eb4237846e47d21a8c351226522f629788bc8ebb19b43ae50f9804a43e2a2fc67528bd414e26b9052a22706ec88950418cde4102a39c66d28f14886040922087cb1ddc1f2544f8a5a51caa24c37528913e2e39f8f8aa2a714548a953058e1e4c127dfc0d31f7d5086009944ea5cf04b4a1051bd86d64b9a7b4c7151ed1339e67391bca1f3004487c538f8ede4e3a984c5c526114ade33b92b6a6a30dcc9a847c188ce544a0a4c7c10291478e33186690a66478aa8ad515056147ee07290728ef703948fd45a18b421dea76bc04f08d2124a469c8d31dad55b637d8703217155ae09b812519f955a633d8f089ebb1c1437e93810b3e3d72ab3c3cf1a6155960a089c2aac70d5410a8458aac31c7c8c0555f8b86413a9edd18309024f6aaaec72123ce0a5c3cc464383d2190aaadc28f0485556643185d30bf5555e21683faaaab14d436255538232270aaa8c28d250d553e34287132999412e294904aa54719dc1a492a289431ddc250554da7d207041fb554b849a418aaa4d549199a1a3466855498cfe1a146655545999e335433e8cd29c9f393c68c51b98102016406791b880771f643cf803b1ffd54ee0ea81d3115d54a60cf88ac9313175492a89892235546e3348663063a1b1aa66cf750d9d52ee342923713121882a51c141074d521e1658242a8af067c18d53e9863e0a4a21ac1ed08692b0e2d78ac2a29f3fec0c74f839f060e8a84ec41b1a6334c49c050238cde54a2741c771213937ce1268df29bdf093443187fb299a17f2377c5d30dde453c332416b80b601640b54dbf89b6427a478c34711e135c63169022829736fc71f8d711bde3a0c74384fb02953f4e09b85711fa54f8e36d86d90e814e7e3b994f29a631dc422a845329321d92697cd3109f634ba704cd551c114dd682a84aaa5d702d497553538cfe4fd29a7c7250ecd4c3629184eca5ef071c02581c4a56b014402681c8a06b021c81a529d815e02e410f5291858a536400f929c8f571eaca2b83f6a4ef19c48664e4186d233c47205249820e069a8f0c04b2569462673284ff1ad9444e08381e3034d42e682a84aea1634b945c5509987b6518a79cc5690ace3ce2849c6690a5e216a83ed34f196d414e0c19502a05319d4823500783ea20327ccd0a10c21386e33882c505f137ce43187fb231217f22bec1350af9376633a826324ed372635087649b8b19b4a3c888d1e7619826e0c76f068a52ea6dad4a3269642848bc92909afb1ddc33a83510dd91a9635290289a8f18443818396879b178c9cf4395926601444a9412f86d20f340978394940704d41cb4a018e1e319a4ffc1ff213127f61a582ac93f7451c2ff49c38e6a059c3c688a4907b4fa4368482984c251f23d8c53f187d1a6653c85b1187d15f6136952e89c300a400b813c860f023c296911285ab0b546be8d7105a235ea06ac73f08a501962be87b100ca20f467488290d3101962be877b2276474c2c787b1011e0ef40328583290a06a42b984d109aa11a4245848d261e33a442d8641037a14bca2592f509c21cfc32c8453052a213c73c89c301aa058469240d59a9a03546e083071b89270e67b80db1be6354c1838dfa909f37fc6e481611a41138667490530566091442784e1138627ec78a49c3a6ea270a4fdc6cd1d79270e6408c8326063222427c84f19164d3c64093031905213e8f093588afb15f40dd89c308aa0ef4228877723a6163c2b8828d06aa469426c85230aa115f64e181070f62474c21b81a70afa078c89d8371017e0f0422a87290eee46942c7857109b214e416d85af190e322c9a7939119051ec63d88107086e0ef413b89fb034e15f40f1913b06e2114422a83c10e7e1ddc39482950692521c499884f0b5e0b6a4fdc7b1026e1ec40dd84550ee21ddc1de89c3020e474c0478065051a0a14016946108de163ca5b84d90a72283c5068a0b1b6a281a4e1c3bd107a06eca8d483d877a546c41cc1e329651ec61b883c10e4e20e43d8852f0a4652dc98684db23a60dc41e087290e1220f40c889ef212627fc8e98a01138620a404783bd00ca27f4144918b11363cbc92a8a03227614b4065835508a5270e8e9819109b61dc441c8375078252dc38489ef107a424c4fc483d907a2832427c9fb13fe280c4e189fd136e09343dc483da0fa213a41cd1d3077a01942c190e10472163c2b9848d28c120a6063858310b615ca3d8c02909d91dee0f793e28d33069c0148f5109d9190e7a885ce8b07) (q (ReplayFast.packedGroup 6 0x1db43a086710e3e16b4602819f0ac24f7c3e2937311c2136c08c870706be24d44ed8c03182a2d441c181410e3a1ffc3fc88010ff621f4402878d102e41ec8bd9387227e0e9c0b38f6706121a040e991f0a7770dac09c93d72a5d48469088c112776578c60c53bba776163a908cc170b1e04b43e28c19182205749dd944716291f160cf909127be1f14ac69210a88f4824af093112bba2d44215936f056a420ca2355e18e6a22743fd95bb058a57849b7847b0bf257a45a855dd8e6a22743fd93112bba175caf5c47b2bd3214486f55a986d656a2af3d43d078557963e08fdcabc72c549228ac4abc34d7c19c8c12abbf0a1c8cf55dd8e6a227443191871829532615782ab009203b6076807ca39707ac8e54b1b82a6472a2cacb1b26062c5a26fc59509bd18160f68604a7af53ec09c826d04b64f5c6f453c587d23cd29e1c41b1bd61dc422b91052786083c061909b0ec94f0e20d8deb0ee2115c882820f21364f149e187690df6149c37494c8a78b106c3b89381278a1d927aecf5d244a1692960c41b07b64b0474190672a1e0d5410d55db9bd657661aa8ff4a42f485c0d3837927114b0620d8ef107b64b04833559981ce029a003c0072b3137a60038de8819f001c0674f33800e3cca6fcc0071bf1565600395949c13001c704509d800e4272ac0c0072b015266003949899b3001c66c4121800e04828bcc00722f155260039548aae3001cab851e3800e478a79ac0071e6955ae003956aa097001c8254d31800e34c27f9c0071fe535c60038d709fa7001c7e9553f800e54fa7ccc0071f313ce60038f38860f001c1834cfd800e33f2720c0071c8123c600388f08d4b001c3524fbd800e3ef23bec0070ef9237e00388dea897001ca2554db800e536a850c00721413fd60038ff4a94f001ca5354b1800e52c2911c0072445409e0039026867f001c19f4fcd800e3f3284dc007213536d60038db49a07001c681420d800e0832a05c007281551160039444a89b001ca265461800e5182818c0072061510e0039442a867001ca19543d800e50f21f2c00707c94bce00392f29a03001c680536b800e4daa682c0071a0943d600390f4a22b001c88a40f1800e03c21a0c007068141e60039078a0e3001c8384f47800e3d1a817c007205d3fe60038ff8868f001c1a34f49800e3d22065c007019500b6003802c9e4f001c79346d38d420b1436955d5abaa2e82aebc87910dd1b4e3698762abab16b45d155d388564dbc32a8f72878307ac1e055d186d60f8486755cf8c5a4232ae6c76f218d572e1229140a57f4afc6d55567875e440aa93c727000e1084ab3491b8f16246c368539f851a075a81fc675273d1b4e81f86d30eb940f6003866d0d421dbc37187bf207a549c331902f0df63722ae4c34d0f7d2fe62d885af17f13bf67808efd0b3238da9a3c2c5268e54da6fbc007033e4f7c2758df6a81f02a48ba804b0ae50cee19d940eab8f1c14a0755c1823254ba09ac007033e570484781352b31571644393a0ab8730445a893651589220e0038e09110600b2ae0d52f06d6067c95a90ad11594d0e2159342ab7f18b438355bd86f20dac09e462d800e18b2addc6b1073956e62be95aaa2d3001c8b455b7800e095c97985f12b2916862d08662ab6b10b435c8764a7931f5c9e493a08da717c436955b3813a22aa1cfc2b5073d1efe33687beab5b19c43a055ab800e480c84782c11c11511e4ed8c1326862d4201ec57b0079364e6c9872ea18304140aa4d2fa88e055266ecd2f19b90e463ba83910dfe1cf266bc5dd19ad000e1868002800b117400250a58eee43021eec3dd28c606048334f8bab560e5a105c1392b5908267c590a48157082c0558208ab6319f49d0449f8a22127aad7c2612a5d56b684b95ab8e0a15caad4c261212d569e0ff9564ab4b04e4a3155a386d6383aad0c1392b3f15cc3828392ab3b19f4367559b89164102919c215246556663828e092b2f0b2c1fe53a980a64ea2ac6c671058a42b41fd870306e207d43a087572119562e2b08f2aa29f0fd4383509d883637ac84e50bf87ce3dda3e2c5c31a1900ce3e28d4300663c1a3e2c7c5217e34ea875d0eb229d5176929910324fd3c5e78b91111e0d045608a88aca46b0504448506f8cfa35b6ac586ce80033b9c76d851d1db6395c7718e03000234920d7cd6d035e06b46dd4d6d9a9a06ac6b64fc794f229cc2da8a889e67022c91a4b2fab1a2cba703ce6b1b4241bc6ea4d618102021c6b0459d8b3a14b4a2e4df981163cccaca92488a3f0c0c28f4b738e1e2dca6f4cf270ae510e66f48e07087237e228fc05f0a3e3f1aacac7071c1315a42b3802c99e311d46784d559aaa38246ab85051c29389609f81d1039e077c712559390c621e48c384fd22f55646a9b852f2119563e2d882daaadf345c3668d42a86f50dc6a254ef8ce217cc16186649a3353bc68c48ab858a22aa8f2cca7195946e60b091b89f3b55bc62640678a5e019a7aac1a5104f15a408b403d9eaa209c01e40cf811a479202cc0d900b20c0c28f8f9c8007033c001558d968216d45955349a692328aac5c4f70c8d562620d83f6a107462c8418fe6ab0f076484f4ea59e063a943228efc9be3016c02e8df0ab0b17c4275866a8caf1c0432b85aaaae334048645549817a13a42d485ab1e8e1c0433550698a3e41a2a4cc7652932) (ReplayFast.packedGroup 6 0x29daa3ac5630aca5022a29ce090b4950d61b890e6a81309ac12c802ca7db53f4914c6111a8e179c2f48b169b7f36fc308428f8bc61ca4a7e9385092212241474b13820e0fe251acb130b6228d2073d07501cd0c46166831124514f5e351885a81cf41cc0739474829f053c21483bc883f0f4420f814f07790a4639486ab052218da9e5ca8103fe281a9e2d39503b13e469e38f90a3b74af417b4d7da9fa18543078491214112868ed94fd286a35f482584a0a14b0d5c852539d8ce64d049bb80550bc61ca4a7e939ca77302dc063821ea73b5234147d367051e3ee29b4c5b116454d865298bbb8b622eea629ca8b0b62314a9a4cc5321ce315299fc5270dc54b8e1a6809aa4f32a042d88c48a4c753f433a83410dd9490e20a939ca40b4d2464051ed82de0ef2895c77701aa1b92851cf270e0d426605993caa05f013c0e54fd98ac21c1a7dccf272895390608e8fc69b7f0a6426c4d818a8e15240654c238c521b9a610c2c105e9307e2138429019530760f58ef0981b0da41d78155020a0e4a605d02f0dc52c5e09d8b169813173c0f785aa87830dc41e083f8980f18e431b853129552ff602a92e288670a3439494fd0d4e46344068433086218dc31c85ed0a6212ac70580ca975b16cc6df4bab89aa37a249cc56112712ea625380ca974f12140164b5786e2105493192c496a70f244c74b19891a428a58bc12700592b1e1e7835508a12b0e20a8454956f1ca414683d514c604bc7204a6386ea514a530c1eb078d209e21591ec833b067441346bd8d7a1aec0654a5fab7e0292513c41f02a927f626a8572927704940164939a65e08d248ac1251bd124460f5949a8f9b01e44fe46b3882a0f3c9614595820a0f0a26fd48120aa523a097c267025d080610084df2bc63042100c20117f64ee42c744df97f6305c0b387cd27ae228c3c5889d10f2218c6088595182a1c2c33f92432636450436793870082137a2cac2010f9a30440b393d7086e228c3c589110d664f5c44e87fb0e160d2446b94f90136091413182550b2a441c93c8f27267d1ace81686b292232d5c488891516a61b4479887910d9e0c040708fb891af0dac1ed90ce8d6719c4162839d28321acc35a90312836032a3e6c20102ce308c5ac87110f9a2c741b0924527ae2b2c44e889b0ff648241228349013630bc2eb931b28121e123e6c16727da08042dcc139213108065a885b90f9a57743888f871136229c7978805103a289c46b893b12722eb458c8a63080e49d490d936128aa45dc21d852103be080489548d79b023e1c453881d11362014797889d0ff61c442039275243647dc8658fd9087619ec2908b1703aa3f547bc92410366235c9914a2798422adc5d347cd8b7236045a885b90f9a305c7c388a7103a101c45785b31e6219ec342867f201e0cc451392af158a54d485d95cf1829289e52f8ac3144d297e52f85af18120e746054a5f94be0e745304ab7880e3e1c79888a70cf61a1433f881d183a307c807839d06622b1a3e6d5dd0b73301c5fe95a303522d440b38ab72baa3e1c44d8f2f0e22101c93a921b0a421f3449d8939181a2c642dc93610f123f6418194668f9b3e1c44d8f2f24ea19ec20388a7103a1c448fb90cb0f9a2c5e58b93c515452ade0cf87111f0e227443c8007175a2c249b48ab71752100419d83fb09b60ad4162907b17552ea67c3889b1e5e3cc491b90cb0cf62ea41ce8baa800f226c797889d10f21fec0cf90f9243616cc8479203240a1c1415a84db1c1e432483d81e70c0a4bdc08c80071ef22cea3e6cf871136101c402889d0ff61c4490487891ef251547ec824f066a057c3e64b17962e0e7459d4c0786d6425c122813917fa059c87c8b510e2256022bec36b0afa42b40cd95ce97fb568c5a88ba7080e2ff460390910b6622ba5fec5ad17f9568e0b38c1aab03441c23d95810ae52d560cf836b2b4656e40fa90c896a719ec342867f16a60e745aa55dd82ce4fb2ae9c4eb0cc5570e60285b51805511ea7d9580a82f05042da88c2a7db299c2d88c00a7af1cc47c3871116b14f16198900ea0db1acc35a80caa0071acc8cb852b20d937261b881ef07f12fe68f58de88b431a843368dc920061bfc37d85a107f1059e0b3876f2a3243cc5fd4a5997f22962369c76f0da54eee35086e2a6b71dbc908d28321e5059e0b38bfa9a7b1c9469e51f187ce4202805d4170ec93fd6430887727e93db6392909c94b707fc3eb4a5994b616b452c4bfb94ba16c45fd4f678ae63e2c2b2856304da096c0164f45867a0d2c0654f43a3d61df2766c0b51e8536165ff8a658b6229926c0ca4b174316c45d04ce383ca056201ecedb1b123b9c7718e03007a3b4266ec0b7018e086227dc1cb009e438a0b3c167083637ac9e284fa867f065c19f44ff842a083c7a280cf033e0fea27dc1670ee21d0427f867919ba13ec9ad81ca99bb106c6f587710e8213ec8d580e721c6411c8058137032e15cc7fa86fd0d6e1d9227fc16709fe14161a491aa89ff059c27dc2130b1d0bbe20d82ef05da46ac0de83fa89ef13fc28284fb09ee3602282cecb0a0a360a400ccdd19c613dc2828ce089ff361476f84ff1d991f0e7b687c282cf2e9460b92110eda1d040b386792ba630444008b15158a2d44ae1824d06c210048318f730d62304a400d3ed2421059e908871f277630442c58b1517f6)))) (q (q (ReplayFast.packedGroup 6 0x31f450c854917d50d3e0ff89ff088249f40b5840508060cbc168907b069e4fd251dca3b21462a2a5ddca8127962eea2fccfd508f617e4af44a7f94fe4a5c5ec52c1824658526e4c4291b91080639682008afb42ec2be43dd87ba4b0296acd592b5504d66ac8134a42f1c3c9a247158e2a50828fad4fb2b413fc63ba8ff0a3c300a48fa4d61810635827e9c56d1fa51eee08187baa127424c332503580be40d22c2c71d0b0946f6046953e806b1c4401a51778246536a813c67129a9018e6f5806299af37ac81349c78e32335a1bed177237a00648bb89c7160a478439683ed170251fc39a889d10c6175c8c3914108f61cd444e87fb113621445b5870f0f0a0d7c1be8dcd0ada55ac08f8706a3c32e144e3d177138e46f6a9580a4938f271c00c8617237a428cb1751bd9faa09148f7811906da006439683ed22ee51fc98890b7090a123426a91f5005a0a1c1575185a24a2c6a4e3c019230a006430b9401138d461659d8735113a218c39683ed230e11ec98c90b7224a380c5958141138909fe01f880506c2452c13f45d988fa17642fd517780320db439683ed043a395c39a889d0ff645dc2459385048a4cc496889e8a2ef54848bb8b4ba66e428c5a59611147d45de5878a39a5be28e28b1c53f1e45428e39a889d0ff6218c7f4c5d72bd6461a7e3ced11db612dc7714c23a24a055c1b78392936716c45464019803257444d94ab783fe45da531c4790dfa18ea4d9c01904c254bc46b836b217620a48be813b027233f4aef87070e121c9439888a7103a26cc19393352672403c4f449b3803209841b5952f027642ec8be8cfd2bbe1c1c384872511ae0db4398889d10f204e44148a63056a0b0458b8485094a11e426d89b30cea0bec80291e109b126ce55b9335267227a43258407150627fc4d949ebaa164c824d9c9eb0b6226ca531c8d706d620a41fb9163281a3ed2513d311230e4d521dfc04305f504be3928a628033006413485e32bfe4eda00cc019025e0efa00ccf7b144e00641ed835726f24bd40f38f4f06d646f47af958b13cb086c07580f318460ac22a4d52f028207fcaa944cb8b62279200cc72d0b1e289c0528fc706d60dec00c8b730e5e226c79780a5266a27a499c927525aa19ec2a484cb0a8e0a1c14583190196542418d4fc78e4a4cdc4f48fe91e5130360ff8fc6803302bc05c822100312ade90b8a85156e2f7cafc8cb4956f282c63995a717bd298e67e90a2841753ec1059617212d04be1e58f4f21760f2c7c7825706d21ca41468a63025e461455b8cfd1bf20c6a1dfc3690e520f2c14683bf078607c46064a279ef6289aa9ec245071e54f2513ca2706d92a2664585af151137d6453881d11461e2c1988df5274158d658b92f3073151f63bc93cea50b174c38192850bf94d3e21781db269d289e052947d217e58d41ed872906d20a344a983bf0786049c5135635a8fa42fc1ed84371e9e4b041228b732b1e4cdc8848c4aa2d30f6c38285650ac645a2a3ed63521764bc41e58f8f28fa049c97956358e5a19e44f493370e821c443bc87310e4a3fa644e886310f2196c1b590bb2282175c122952f22fa04ec67e87071e4e0a1c1218fe90c6d4fe623d89e9266e1c4498d865a93634fe44d8563384ca0d2415956318836402a08ac70702120452b12c2872c4958be50294018e221ccc44d8b3712ea25e464e8c6d06c23f548f7803f04ff046c13f53f9828229fc2d78bd919024a5c9fc90b68bc30504a00427f900a050489f83a7044a0c2c13f87d90efe17842ad8784ac5b19fca0a562b84ae5132b14c9a7210a267ab13ccfd1fb10f360ac910303ca1152139c273079958961608242abbf577c793562384d60f32b10c77108364d3ab0fc48b1101577e16095deac3b04e47b3848d090a0984a19475783da1d5ab0dc589027a00b42428de89bb3027c6ec524b834616aa814c1db219110963b780b3084a083c814845703de1b648004b6d8e1a2db2641d24b190558661228b5d96ba27a2705d4411c154ffe0d293fe9eab0de47aa512b86ae0acc15886c106420c7c89555a1827256841c99617891a1214a2156159a02383a4f4c9e9147d584e67e863aac2307fc4e4443586d63d3cb0784351ebd583e1b58f4f210e0fdab06c0c5059a582e20c9218977336043734a51977216c4528522d8d1a50528ccc19f27552db6387871116d943d60cd8d0303920ff40e28117013a112c8cc90f481cf19d41a6922d04ca55d417d876f01cd55d633a9574a3b7476c17a56098f66006ab03cdc105255816244802c98b30f9c62c4bada4622eb4325560380362feab00c0a517f529f6b008a6f0b5a29f2b00c5b10b5e3112affc5712a5d44be8979240a42f2d8c2d88a46a1d707bc90b4c59825a084c0e590eb03892a4e62c85b1152506160c2857296bb3f5499849e98b622d6a4d8c9b10b6227a2520ca410b622d723a4c70b0e9157f63fc88051ec157ee203923cabf306cc93e54679e52229c40e94150a4249f480781d528cd57de979952e830306040c28454abeb0dc438355f383e61d9aaf8c42b292157be30494e8abdb07aca48551f816e0d72824d51f20921d8aaf1c04d00a2072aaf0c20d039557762f1879908ce4d9aaeac6ad0dc556e639383c70512402aad1c5ad15bd10c621886af29595606134947ca7db09a49f654ab8b622a0261ccc390b62) (ReplayFast.packedGroup 6 0x27a49be812d1421097e003816913d204b45b5870f26fa42dc23d931b1701007612f8de8800f007400380a50cb5001e003801d0cb504ae08c91c4800f00740b48007025a312c396947f0d1e16b48e687790f8a3212003c169025600746258711122a1cc444e87fb003a2cec7bc8fd5007e0d840038169025a226c40288a3106605746569311216e1624638898508f608040a28d930a7e260c1d28faa800f0074a8c800728fe2d549884007aa32245400e87110e624c4464e80071961245600e8bdc91c7023404482f88ea719d4046808929ee0bda302c76f0ecd15268198341294a032a184d085270e41ec184938c86fb340c302802c803b00747bd816883f316c42d68a7881cf54ac073401d803a15240b49331025a51ec4d89318803b24642a48169003a07e47ce858917f627cc3888731113a1fec7bc81192c5a4cd4a3d88a310e6271c93c87250ea616c42d7894906fa30fa3a9c7110e6222743fd8f79023251ec4718a690b5a29e41bec561216e268c24881a526d507e600e871112321cc42a48fd5048a264c9bb8bfb06fa49e43b785dd25be11ec4f987110e62228c43985dd106607e200ec7110e6222743fd8f79023215247ea824506c2226c402872d28f629dc0528677237651fc2488741122a51343bc913905821d4c00e4a7782d215242c4960894730ad48414693825a3b4c51c81208a931a4c99b854901491a4e2a490a30bf30294998454982d217e459b891902d215242fc8693266d0e9602c84c6828b10140a283a48d271c44398889d0ff63de408c9355193e58b43e28ca28bf31c44398889d0ff64c6c2fc9331025a29da2a4c6930e221cc444e93f9266e4cc42eb85488d2724640b480a5025a2a2c30b95190e221cc4453881d14ee328c59b8407282a49f480786931faa44bc4bc953b26452a2ea8c812d14ee328c9168c9a94ef1c44851931b238a4c62528c0af01760d72527c67f22b928ee12d94329233246499c4a3986ee0b041fe950b2491284e015834d19b219d4610491982d224640969357142351ec4d8c19f13471584a288d0c92331c44397889d10c605a42c48ba517b2504c5db49159e4e1c145a182c104ee49ec1fb482383fe2a123f5c67b277d1e960ab8ce88d2304dc09290a08d1f58244c9917909161a6c13889148c0b066c30295708a931fec1b093f289f319fc9da923f24623874367449d9fae51521bed335245a49e20fdd1650cee183c38181fa869f4bac83c431386260a4a15bc09d019509fe33981fba75e51120fcc4991e36379c30f416982d227a40fc81fb06d907e60b48b8503f205a44f441f983f205a41be8b6d0e5e227443181fd08f6461c5c041f983f205a4582821d0e5a0fb45a58e56840719f48bd84f90d9d07e60b48b81014a0b3c0b4837d17060df45b6872f113a218c8c3847b228201040b488790ff607e4124885124e20d94842891916b611fc27e800d270e41ec3f48691056d07e6582816986da05a40fc81fb8916220405241f982d20df45b6872f113a218c0fd81f9040609fc0fe420383f607e41018bd884ff11ec8c38bd88407428c58741fb82d202940fc816906da0df45b6872d230a51fcb0e83ed040607ec397889d10c611ec8c3889b04fe177459b93010992380c2bc8eda83f7080c25a872f114a1e344518873113a21e4431834f0bba030424e92df166e45048c3908500824c6485b811903f627121a7c72f113609fc8518b3884071cbc44e8863040611ec8c38c6c84071cbc9a285dd25be2caa0fcc16903f202920fed4471fc907e60b4836d06fa2db4397889d0ff61cb48c2947f18e258741f68b3b1c06050450c8a130bf20ce20b4c36d06fa07e40fe933916da1cbc451887313e6122c101849d23d2177410e848b114a1e34451878b113a21e439692df02d20fb451c8e5682d305042ee848b096a09a46a38993023244947ce81691c1a19f4367906f1045080e10e872d2796395c1f682691972351a0fec36d03f21cb410e848b18e2548472b83ed04d2268c6a341f986da0df45b6834f03fa080c5e28a510e5e12d444e887910c645048c39085008211ec52789d30e5e228c439849d018222943c681f9023242dca6e420383fa0d3c1b6837d16da1cbc452878d13e6080c9fc89b084072db439788a310e6127406084b5114a1e3444e88790ff6218c8a09187210a0914020847b0bf247a40fd8203023242dc3f541fd993a31c41a795210a92046419c847b216e4b320fcc1412aca05a40fc81fd0f49080eae081fb828255940b481fb04061e9224ec5dd0d1e127430f49f394e616c461b40c18bba1a4406049a382321526ab28a08869f0df45b6872f113a1fec43189a3142215249b0872f113a218c43c88a50f1a229c40e834f18a61cbc44e886322820914ae08c7c869f2b645e38a7713e631e40ff91410fae0d3a508cb6d0e5e226c508827f1476428c9b44a1194ee2cb401a89f28a930df45ed837d16da1cbc44e88630ff6268c61c8261228a2a2c2a48a10a28b461c23d8f8b1973046463ed3cb2aca281a5a1cf270582467a4d1ca9517d632e44d18c7d143245140ff8b3b2aca4a5c08c825704ce518c793953c8b8319dc1328143237617042f38137127509fe4bf8a1104fe2d0a9a2cb2d214631e20cac15702b2043c0ca532183661f5a96fc89d0ff6226c428930084ff3f5413f91eea52f)) (q (ReplayFast.packedGroup 6 0xe4e7bb839286270acc18982ae8c53001caa28ccf17da49d45ca44359e3a30621edc1ff17c10e6638091511e4d0e4e1cc83931e9e099c1308257040a161c85d836b28c63c9c09383db09ae0a8c3738629086a0c4419183f68c5318b434f942887b7518c2b88f4f04ce095c85d8f27162e0dac1ed82050732161c1c9826125ae36f426c86e1056255345b5828b0c5211e46c0843509d6513c0e687370802278ca5b9267115e27648b9910113a1278e10e80bf20fa53744f48c0d22011cde10e87371c9e52dc7768d2b1b1a3ac47778ef9006e020402c4737a9ba2a242a8c40713d10e4e7a7826704d2098412b8399040a161c3bc836b0726049c2b685710aa2133c14c90bb0e822c5c33c862d0e0e0e44395455186d60e4c2b8856d024e08141cc85870ef23d3c134826104ae42ec3a08b170cf236f42f884d90a4711e429184eb0aa202cc1ee4399a17652844f18737040a0dac21a8f4f016a0e641a2825713e65534158473793c608141b58f4f28c610d412b8269024e2c5c06280c907ba27dc96786790e821cdc3bc49f78b9e427a4f9c9f713e52b66003926693ef1c842c749e58192547a4f1d4a113c619b4861858e93c73d3c12b8267169617c40148f27040a0daca31870713c60e64059909911060f724f1c0290be23c9c4f184eb2496220c2e785310ae211e24f1c02907ba0314375858f0e425452375c0c501660d721eec1a721910f6e0a98fa307f1081618683db23ea0f74102466b998e19fc65f4653aa8a3ba2102d0bf07b6518c09c82048b73561480b88828a3f47b4228438d8be2346c7a686c6840b081420a90bb024e3d5c133826104ae0f6c4ef829515b108167ab8261040a1ddc87983db040a4bd485481e706ae3d5c85d838d04ce095c1868f27043630e44f280792a2911de2f8866a840b16e41024445a8b2169a102c30d0b0e499c102830d0b0e1cac09390bb1eae095c1ed963522d21bac1c6826104ce11147ec84770b4a2b642d984011b591116adf89e2840b049c85d8f5704ae0f6cb1a830d094a45a4242826719fa11e48b6861718461bac1c6826904c212d41028ad90802106428f81a709d6194c33c8299088a13646d58539144227dc511451f88b60ff47af8659117a139c27584452a7240c483e80cd1d7a38647858e3d1e323894041851e95b3114490c8ad90c8630e444182cc840b049c85d8f5704ae0f6cb1a830d094a45a4242826719fa11e430b8c230dd60e3413084370032139c27585c725ae2b6420c903124920ff406680790cb222f42228dab296e081478c8d4520d23c2a56ccad908a1317662e85b1152d36b6134937b113a218c9428dac9433442486d8a188dd73d5c85d825704ce0f6c3758b4a9b57349472b81631c05320e6418caa8dd70c347ab82670052121485d9169052a0d541a182a3071a161c6de84d91b721cac6d586eb2a4618b423c4dab9eae0c342c390bb06aa0a548b48485071a0a8c6de84d91b721cac134826124321c1c6d590509b7b129423994289b7318e429485509b6f196c7ce9267276a4cd26d6cca1115e328a6d5c5f10cf1346668c8dfa9acf15c40194d3f8b3234fa688ce6b0976398a63ecdbd02ca058c6d549e18bca19bc8f143df93c233da0d6cd4b125e12e46b38d4d07be06b46d64bdd8cda1bb21efcdb7097236e2186c30d17ba0f7cad2430d87b60c3221fc43f19ed278e4f1823f2246582c9244ad9a2263bc24f1c36b0636583492449e19c2e12f4706465398fa0c8c31c439194c6194c31c430da17e0c341cc835501d634442c7430d861a01b41c88bdc93bf4b1420a89dd83d60ef21c8c30d217e1dd41c8916b22da3e7c8e991a715b21d04122826704ae1bf437d91611846567c70e8b4b024e0d0c1aa89dd0cb2139cb0580ca93bb11e425890e91ea2220c4ef8c79017e27724efc54b184927764f089df13ba18944f14ea7941614fc4f34de79e42379a56cd16b0dfe15c41c948d782c237f2186d0bf0b1e235c8b6830c91af42fc46b858e93632b644d84b4ba8862d2a751c5c7296e3b9a71bca8b27361ec270ec77523a643642294de7a22219aa6a3d5310cc93076ab38c1c9a43346c79f95310be23d3268dc6650cce023c3164d1187be32e63ba845887230f7c1c8430da3a644aa102ce5d1c6e36441028d3286173b1470083a11d190c16182830d06163a8a61cc0b5018a086a613cc391d4a12e46134c7d8bda18e492d847885c70b8c9c54c79ab86306a56ccd3715b1114e15893e908a530e669f8d110c8a3522618d56f1a9130be78c8ead0c8a3c42613cf0d1e0a19147534c259dc6349425e8ed08733442c03e813b073127de4fb8a25242e29de33f94cc91a7234c53b91b71a413086112803b29852f7685f858e978f349477184bb1db527ce85d836b28c62dac4f948d791ae3e7c33c90cc96d71c0c2f685ef16972c5c1c94b43a1d2444496c4b2d8a7e4f6a56ccc2718612a2e6398cb50b6a321a53bd1d7096e346a139d1c71dc100762458273270a0e3c00e4a1185d61d024f9c56d0e0d26c66128c2e92934c1c398491983f2245653485af8b5e30fa3e2c9c7186d1a3e34785b126511a3e51485af1599146e2b08483934611a42d5445fa0f64fd422f851b090518163938604874b1c9c146825fa31a1a9c603412da98e283a003c007025a2e120b4c3210ec904b6003816904be) (q (ReplayFast.packedGroup 6 0x56a4029401d86d642ec00e8053026a09a413f413580a60294029820507260dac85d801d07c619b409a9097027207f4122825704ce0df423d846d08d611a438486630cf64d7c399889d10c6180c399889b1e5e328c9ab92751701014e029839307c6499a029c20500a62e5c399889b1e5e094433d9339266a49d44f4425187260f8c1028ad91b720e4c85d801d04a20e3c12b826705421b9c79384d084a336e4a978053040a0e4c1f1852307b9090e18d80c1249106863168fd880a708141c990bb07c6014c00381a104862d549af424383420074102805306d6090c35589eb210e425a121c20506d6014c121863903420e4c6c6838f0f821ad20d0c20507260f8c0298ad881830314166950a80a700741c983e3111a51cc34f82c91b7203040d0805324cd06861c9801d28e61a7c44682c91b723634060c36b21760a8414b86e70c723604252930d03b64abc9794053803a0e4c1029473111a0b2c85d83e12a5e2c5c275933516e61ccc453881d29ba1544457843d181a52da00ec0c1003a014a060c0c104d254bc1b5839307c608140d0800704a22fd466a8b9d07c2288c66886bf2a8a333493a85dd116621e4145939306790a2e93a88bb103a22cc43c840719a22bf43248aef056a10ec0ff83fd05a20b4c54f81bf1ae5014e145805284a303048948250851744a4060425184a20684102800707260f8c5504251a17603041348251091648a200ec0c1217600741c9425184a2030413482050342001c1c983e107c6014caa28367091245f46d6839107160a2c20389c114910e2e003862911a20e2a1c8c2c106790e2e50d8b95156e2a5a1b3d3ed01810a2e3899237299a22dc3c593a1159214fc5684053818209a4a97836b03420e4c1f08205270a54ac0298243091245f4145856f1f0218e405b807d1b7909460609129040a06841c983e3000e2efc2d88a5483430814060865d04d254bc2f2836b0cd6014ca6b81272c0903060d0820509aa001c1c983e32a8a0f841c8833d056a03046688ccd19862fd45ce8cd50e2657ea060c20507260f8c1f08db9034213541c8833d056a0b3c0039545096a0dec1c58cd3199e26ac66389a917ee2e7c2ee93f5089a1c6c43d887910be2024432888721b6030430f86212b3a1b44020845d0a22089419a82510fa6209488e881f093e0d9c0a2438b840a0e4c1f183e1034213541c8833d056a0b3c1b580072a8a15543fa89272b520e2c2038b8887171c4c91e8a1707162262493cb9519961c5cafd47f5997e32ec5c885dd274a3e94a57433d84c254bc1b5820513d60ff405a833d05e606fc3fa4555800e2fcc5f68be7169a24ac4968555116622dc43188790f16436c7f3959d066f0cdc3684555a1ce48dc92a8879081e103444389272b390e460038cb30722001c2aa8cd3199e2bfc5fb95b1110e564c6324555800e55144f980a5146215544e0c9c1139e288455a49c1880e47dc44c88b703fe1e2c9d089c09463286c5ca9501152d155654d8a4914624e942aa95b0944307fc9e449f3800e27cc0528a5493e716c45df44d59b72081485d836b09aa07f484b8485091a58aa09ac36b033e40a409a46b5aa5e099c12b836b217608149798d03033650348648fb721d913561c981a11b720f8c29184d52675148e102839307c20dac29190bb0d6a54bc85b8f55090a4bca35ac5612a6a0dac85d839307c6049c31694288cd7521c165828313d513561c983e3040a06841f0836b0a460f74a9782a5048a087421f951126064d321eec36b2176049c09d83dd0c5a542c16584d48a47054c86481f107f113567939428871707fc54d41a1871609841b590970341129e2f79624834308141c983e303422b621c8c0070cd6373c6618af71722331c5f391b124e90e2e10281a107260f8ca3e428b9512525492d9555213e0f72121c28b063227aa0d0c1a1048636e410290bb2a5e095c13381fd090a51320d0c2431b720684130902d072e585c7c541a19b72090c102839307c60f841b5952f054a0a8414b92d7183a1de410e81a10d6a27cc4f541a18bd60daca9782572176099c79387070c72129425392f325323d540d090fd0592032c26880f6848704e41c9838b071e17ac6dc83e3040a148c03c829f024e135473887790c721d041c88655048636b2291c39307160e3c6dc90bb0a462884512c485162d28862f58a248a47288485d839307160e3c2f58db9040a38946fd82ad050e393c093856d0a462c5a727d0bb094a2c5a712d0bb0bd61364252856d162e18aca434de7aada379a70ec0c9052537ee07a905727320d726e7cbe71722101c6634dbd88ce081485d8dad0c5633f42558243058e547c1564a25850e521a510c36b217617ac130809b211a0b141a5950b20d919ae3358cc2942f2884512923d142d28965108a230cfe289263ec0490ae510fe63e843f19d934b66968e5902ca373a6dcc39307c60f842c74dada1762c5cafb4d8d827254ba2a8d3390aa24cd2695d111280e1b8a631d09f296d308e024807c97c3012479e92ff00f90e362f9862d071a023468d4b6b953e16c46314393ab4a0e4a544c0c927664b82531c19f0ace13ac2d549f781924a2a4f9c6550e81278e2ea861f21ae17f24ecd4232439197613490228ca302d405b86c6871b1afc316865d0ca202ec1c649d19ff606240e545ed8bda298a39bc31706b9) (ReplayFast.packedGroup 6 0x2fec3e28c488aab3f240fc803b16da1cbc44e88a30f1615520bcc77102f1155643c865b0407080ca55403ba27a178c392938500763f620bcc48b0c221c0c37d85e902f20b34ac44551983614fc62845498ee2148e33787408a1f106c3b8866f0bca419c287845689ab0b148494479a04e013c70d446d83de032a211c5e52476409a01dc48909223402007c2250076003a1f1c09d013e41b41ed43e18f560d0437343d99a8a058c70c414983be05221e5c03309b2059a1e1d0a12b290eee0ff8008844702cc11143998a52149c3b4439381ee426a130cff52281095e16285550da505d695a88ac82771ae435b80ca824f53ec09c8f67091a121451d802c812b19d42a4401d8ee2108ca54401982760dac00c83cb0e520a349768f8f020a05d200cc01d27a6025409c813b003a1c9404a801906d642ec09d9535024e589a0ebc7cd175218e200cc0192675025609d801d0e4a0dac85d94632a5e095c13081d7052e3d7c04a819b25e61df482a92cf0bd90256a97801d28c604ec0eb952f04c2518c96b809482eb05d4a2d4367a5e200b20adc15b2a3a57ca102cbe1055904ee09d95a5040909a63de86c284cf02bc03e42438a7e311a102c13b0486099c1cc839308da518c00c8f77218208149729266840b081409d8f77043a090c7a790bb06d6433c7af81a525e60e641c9826928c619e43a087790e460f0c82a85870532152c6b38dab13b5099e1cc813b1e9e099c85d825704863824a31812716961354121813b1e9e099c85d82571c122d2c27585ab1eee518c093836b07320e4c1b384cf04ee04ec7a7825704ce518c1dd8399003209a41228b6b15222a843dc8c5c87334f4c1cc42438276518c7a7825704ce0dac867824307320eee1b590bb024e3c9c3168707264a1c7c00e43978932278a1c4d1891cb50dbe38085f123b104ee1dd813907760f641f0820507962c6c1b78389033a04ea1b7c3bb072e0dbc09dc3e107c604ec2c742519b5233aa0b4c29327d205a204ac36b2a5e3d7c12b80c1054a0f8460e83e30032094404a89ec84a30f8460e90bb07c642dc97e8522812b0f841f183cb003208140d3802909e611e410e825115e6313c2a88095150d155637d875c8aa3353466d81611aa1148ea978f5525e511e65608a55169a2fcc5df8bc917ae02540a084dd1aad0f661f1801926bd0e2e822838a87770f8c1ccc01924cd0e4624690b6871f199433385f109d90e2e7e5876686fb494c3b341fd83de1d9a00cc205003220a4003826103fa0daca9790ad037e386a0ccc5c5033107f600c82051052001c13081fd067b409c0258e1a83fb56bc00c41339d4e276a00cc0192b020064134820500d73f24003401983fa04cc03580190d3e19b48cd8ce7072604be394828d1fed01ae0fe812f02660f64965833d06d23d3c12b80c128c63d7c08390bb04ce00b4122898f1eee090c1c7837d0e5e227444d88791e5e01ac1c58a9280d71cbc44e88630c06442486d806a86fb109c12b90bb1c1628946c08c1f09ca128c84f84d91e8e4c5a19ec37d0722099c12b833d026604bc0fe872d0776263c1cc90bb28c62c5c09384d5241a11e42c744cf93ba0fe223cc257162e17c45128523056217c426784d708f2197c3734523854619b437093e309b2469433143bb86fa0e441338257067a04cc097836903fa081414c898f073242eca318b4b024e08742f88707077636ac75184d58cda0f6c44184eb24961a8c2e7449f8d4a1992236c4292a1d0f7601684eb1ae10f6e68d808d0c5a574c016439183fa3d3a1bec1fd1eed0d9e1f985b885bb25f46a087b8826704bc1b481fd05ba1ca414680190bd64db40998f8e85bb04bc0fe898f040a0cf47a79463048a0b7490682b525961cbc44e87ed14fa537478f868e85bb07f4a318f4f024e09147bb833d025e263c1b4820505ba0e3c20083670e1a1c2c5f78a9913fe28721b3c72f113a228c44d88790f163cbc1b3838b06fa2fa21c7c3691e9e095c060960f05121f7a1c5cc532692439c4d9437d997a331457c95b119810d9e39788a7103a227443191091432436c6648afb152a296c5f542dd83fa518c85d8f4f04ae2c5c1338f27024e091419e812f131e18b416e888309d61c242d9872f11363cbc1b38a9318a6495464f43678e5e226c423889d10c616cc9e6860321b61bcc23d8479092a1604637433d825e0da40fe8f4f1eee0cf20d0d13d03410cf63939373085657b216ec369217656da145c5352a3509fe34293a083fb0f2c097c205000e1cb4097413ba9f607f409c84852c2e4bcc1cb412f803a5734097813b2a5e099c12b836b21a242ec10281fd25fa513209dc139025f0dac09d828b08020fe4a318f4f04ce09141fb82cb056a09fc99b8f771f3a041c08c836b21760074097930305ba27a49e594ab2aca30da09dcf9d06d60a2c20083f907ee0b2c13f83e102a6081410e82b5027654bc152843f05b904ee13f83e106d642ec00e8107266e0b7409d812f16da1cc445188a70f16207419e8a2d150229a4791850306710cf60ff85b10fae2b3a16ec9c913721c441988731113a229c3f6881d05ba1f5c0da89ae85170cf413f8f7705150cf61f0827f05170a2c7ce89e90e22440492b82d383fe28b2145c9c90e2226e492b8a0a84ff081499c41d7852e075a128c1ff150d04d68698bcc80a70f6c543401d803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b44d9872708560fdc15a95191f3a420c6249343051a1b4a06cc3710e163e1c44e889b114a229c99c94fd0cb6218c3e487fb10f204ac797878d103a175c98d847b21ce21446248893094e0d9453485af0ac21194953812101b2279a0b5c1f92662491419e8ace81b34824124824f248a07fc08e89ff02d611040b6840101b20fe40c881b9010221fc3d087970f02176403749b3936628da4f6c1671801278e8448f930135237620083270f1107e600c89dd03f210ac39383710b622374998865b248a28b41fb9519056a3e748418a81051a140436948dd867a4cc49228a2c83f327741b885b10b5a4cc492281f9067223744f689e326361c2c99a49eda59a280498d49e3953a2a547c38729113a55647ec48dd86e20cf45158a2f0e5217ac7ec41f9a412093c92285b108f611fc27e8a2d067a4cd40fc865b11ba1c2c7c390b7113a046443c8f9706130d9418449e18cda339a4eec9dd006a0064003933113d21c44398889d067a04aa4eec0350032001c99885b1248a0cf451647df9e8a026a1a8c5d522b50aae1b08fa8840719b48a6403580764cdc4ee8349124644cc3a182030c2e26ac1558a6916b600d409683e71d050aae49189dd135644cc2d889e903f21c448f7913702322a0c99990b68407277449191330ee226ac1a882ab0406279c534803516b50aae1f382aa84071cd444e88a310f21e2c10195ad0cb50d4649189dd06a21f7ca2f49dd93561cd444e8def02f1248e01d8923266d0aae1a492b105660aac06a900505e610540e049d1913a228c43c878b1ad927069228af492474cd44d584371f0e22744e0958f02560d241678f9d1f0e226c79788a30f1610dc4a1894709f2026c32d412baaf2218c5678c3f1be604ac49149cfa48a2b3a4e0c9ab086e563c4648f87113a218c4e089e912fa2b3c9f08c4893834ba456749b3a48a28a24d5c019266126a61e7828d2aa2507c7f0498f8d0a4c124bec3571e2524b617f8fbe894f0954253492b8be6521a2f7d4d713c10f460118a1284df17bc1e841fb84de07ea493c7051bf1110e22195da89ff14d427f4915824a3f4a3ddc05b0f7524268a195e0846b006411a43e58d5a0f92468c3791625220e2c58e8a90bf35644414829816e5522114c827045120960f18d0c8feb0b1408991d08fbf1dc420d82bd1212413483c86ad0732337a23cc6710136386c9238089013e0cfc81895910e0618b40cd90ac867b0b148138479067a004c00b90b70fa61c0c94d90ac8fa754dcac884ec8f9b0fcc0e347c583b6173a19fc2c5268e0fec890852f067d1ef633882c5211a542c8368d468f73100433d91208e13026c19382c51f0e228c3c5870b167a02c48b8868516711b86342915c8d871ddc9084607a28e248a147c033031a3f1a01dc03b0ade181c14746b9a27a1584a254691a8c2514a2b7c56f09161a4435c456f807605dc35c856f0d8651fc8e682d1092212249b782c10b71088e11180ce8d871b0c05286b88d8715bc81185e50076535c361456f8d7205dc01d856f0dc202922b7c6b902ee1cb400d856e8dc319dc1b890f90e820b4424884890b7217a416094828da70dc453083f88d871c9c36946b98dc21ae436187350f7a00ec38487b912291c26215931f06e21c9c2b08fd9227223840f581a52b720f0c39f84910c291b86361873511461e2c439889d10f21ef4384865b1f3a1b842c48bfa8d871cb44c9858f00761ae439689930ede1c9c1b8931f08564aa4a568dc90a6a17242b0928f1fb244e41e185e709221b0a3dec03b0d721c9ca6b90230bca1b4e2488489287a53a235cc1770e5a1ae47e486d309161ef47ce93391b6e0cc44408ace8f7b3f2435c87350f73227443c88a30f161c2632d820384063e72369cfc90d721cd445188730da62fec7ce865b0dc31f1493c46d39f921ae439a88a30f162fec99a8f9d149e196a35ccfc922aa527c35c93628d8742dc090858e8d73124485089190d6b069428d43178bca19bc33493d7105505de18b817709161a4630894fd0bdb1c043488572862f00ec20a817709164e144c98fc900760c5c3b887272086402c18e90e0862f05dc4c98fc900761cb418b83271b6d0c5e1e782b301aa539a0bbc17706920c5c7e480a4862f0c5c147803a862f05dc7e4803b0bda1ad43b884210e4e410c18b900a8d6b3f242f68177064e1cb46db44cf86e210548708319099d17b61ab817687a30dccaad417787a217b40bb43d1807605dc33b82fb082a0f3c22891fb014646ea0bbc03b1f920f440bb466b830627420bbc371082a438418c84cf02ee0aa21e8c3cf007505de1e8845102ee4a1a32fc1f31a1919761078de28c5310843938d3080773f2401d80070bda3f24052803a891f123c2438d028bdb19dc3a094f505a2122424885b905824a8a2dccd011e4e00b42b890f48b030b2ca26456f8ef2148a2aac19b2755134e593916316390b460a1869123750816350882a82f328b42d88ace80d714fc58a403b80d600ec33b952b069230ac80292a303820ab201dc06b00764d8c339937709a61ddc1ab8dc113264d2c149820507ce0aaa01dcf9d00763f240358437003205e41688f8716ce1cba168c2db11363cbc44e88790ff61cb499885af266a27a46db865b25a22eb41688ace82f301ac21b958e80773e742aa873514d2228c439806b1f9216bc01d81790cb6) (ReplayFast.packedGroup 6 0x293c1e792c5082a0f040f586fb00ca065c2514065879e0d242678415258a0d5c83f8ac30e7e12cc06381a300ca546a259c3572bb249242748372894704dc2b88125005a0d0c1aa83cf2bb243042519485122a3ef426c448d850a293c1e792c5082a0f0437e848d033615cc58c8ba6891b10542b9848d090a45dc48c419d8dfa270208bc415022d05be35f85c720fa194a08bc3cf05620f3c22881170cba209448c4117949e0f3c2288117088a3d4427088a109663f6a08bc7c7079e11440b785830566098c2b9848509923364a1e81170ef6190c0ce85c714c1190e3218a619d8e3abc6928edb1dce36247018dcd060214740f091b88f8f0f3c0b78583050a2884159444583764b120b7c3cf03d611440f2815502221114009816f050a10dc1598275123206a40e482e907363b1c7508dcd0f8e38d201eceaf1cf2362416b803c94b7009c009827494ab4fdc6124a4fa3a6163a524c5c70d7e26c463c8ee884df0b041374a3b951614fc71b45ed891617b4306426984d24b620d7c1af1c4606bc8938db0946f29747f58a849463381c70b4a2f8e0248ec7934a2d8e2652ea085c9b3021511c687491a5095e11c42d24a2b90622222514c7872b324b5c1594a1b9b02286a4d4d5d70c911bde393909c883f1bdc89d84210e4e107c4d446f78e52178c784828d290214cc37b83430d8a577482046f7851a178c3948f092892520429986f72812119c820860d27660352513c7230e7a1cfc8bf91e70bc60a343cc944908ce5022512c1ff14e5288e39184791386288613a906b26552876a358d208efb1ca43be4a1b8cda1a943714a1982ce2ec250bc4e10f81127e1b8834d0cea22ac84490ad058a027421485f1093d1ef61b89089114a42b421385f10f7a0d2cad94a13a182472a085c723051a0ef408595330c6e52540aa45f18be2066c3168cd9013e386a4ffc137205d27ce96784f2904b190c41243738516427a12ac37304a9277609b93a90ae5273e0f58444872304dc1c84397849a0e5a4e1c72313831c04382936c8cbf07ac32f884693671c8c14685eb06e24db24c6c28d0e52004c03a848d28b60abc382932a8f2f3dd49d0441f851a107c82184210f2e1af24c0c3712111250e565824d1639146639385189257194439b4435886a32ca452c3710856422243fc3d10059095612a957a908f158422247eb8b86032a3e4c05104e91e5e10b8ac68f1b1c9c21583c08efb4bb4082945a8e131c2c5e546ef855e0acc144835d1e8252e22d7c5350dcd0e9e16183a68a373364af2877c8a3310ac87844a7811a55ca23cc02706e60a14a2d4465869a22aa207d0f91a0216044f5440d8ede4eea145c28b0cc506e600c81b8874f480442f433f9e4e56fa177c33f11550806a0c903083730e9c10084a70e6a22743fd88630ee205ac0dc8349081a3d4c338841b05de103c7f48c4a881f21e44318b6316c2450412282f3056a4fd4841867b277e2d7a206c1b906920e9c10084a70e6a228c3c5889d10f21fec431816b0bee3d4c338841b05de10349048f79048a046417990b5056a4c4451384fd20f510363b88b87170a175c8c385191ada1fac5c141b9894e17dc1008735113a0e9c6f7889b0ee205ac7a98679083616bc69e81b8874f129c1008735113a21e4431877102d63d4c1d383490ce22cec2eb9141048a1034592841b05de0bcc15a8649210619ec9df8b22881b080439a889d10c605ac7a983a70ce22cec8c39141048a175c1a4887905de0bcc15a84fd0c990e9e0b582011ea6129c2fb867908361e5a100c2010f1a2d040b58735113a1fec431899717160e9c38888a519610e9e3388479058a1c241229419206211942fe433b833e158428d8e8a8403129c7c3889b1e5e228c3c5889d10c61e34167843702d61bbc4958201128e250c27c87c918950806253878d0dde24ac7c3889b1e5e2274431816b10fe1f245c28361040222bc2d99091190a16d463842018bee21fc0b58f87113a218c44d8f2f0f9226044c28b85108e201438582cf086e1004207840d131a08042c48a0918e23da40a08c85074e067c848833b1c1e09dc1fd88e10b664a9445e86ff0c7e48e4652498d9f0e228c3c588330e16120429f915d0126131c3448fc08f930d24a7c87c892573e1c44d8f2f113a1fec431870b02d626343e4892b19591f263388479058a1f24384492b970e22962eb95eb26351c261a48479058a22ac844934704c609541fd837911be06fc6f446ef894e05ac7c3889b1e5e228c3c5889d10c61c2c3c68349059e10dc4868b3d120e242c27c8b3b0ce21c2416288ab048a098c12a91070bfa11ec3778de908024d7243fcf8711461e2c44e88790e1642ca3e4c24508021bbc2fe478d90fe1f24200816b115e16cc848878c90ff27045a047c982d602942d7878c8f2f16bc98c41f983f2340a3c6d319248a568c4e745af833e37dc09b93a9216d129e3bb92832a8e05aa232c5d32b2111066bb861d1b310eee12289e286a30b144f541f98596335a0dccaed155e2b541a88ade832319ec1ce416b803205aa0b6c029034d05aeb0c8034827f15cc095c051202a04f2090d01920d500d601a803b266d03661bb892a806b00640fc89dd006a0dc4998924502d6036409093352672196c2158acf07ee546415a8f9d210631249a1828d00120eeca4d811d027e270a090c37114e2)) (q (ReplayFast.packedGroup 6 0xf687083711da6549c16492c524c2168c274803d042e3cca0a7c3cf06e23b4c9628415052a277c1de814f24c213a4aec4659a1c219643a04047808e527a450c1371e4d216ea3a87068847007c211484f8e2e0e8ca128f8490730f4c31448258eda473237bc3cf0ded208e1e28fd48feb001c9b890828f8f099401d479587d212823c6d3ad031244aa3becdef2b89195620089808c6b0f5c96143c5848a00ea190c5eb28e63c8492842998e8a2bd2019c58b006505ee580824d155500ce37e94230f1a1df42b185650ac21c14380856b0b0e4d9c9ba8635064219540bd83c50066430c3624033877e059c8e4803282f7508c9ba863502f60874358869f0e821cec25182988cab0c8437e94230e0a4dd410e873f0e7a07240f18f3324223f348e4803302ce525c32a83f7075a27aa3c6c58b0ad608748bf90412a811df605c80af0b160882133c01104cd0ea61d483ec8ef71cc47c3870d18511bbe138825d00591a8e6888d088cd70e1c998465d8e8e4cd2329c5e50f95189e17f91fc87ff2f74a1c43d190462f7a1e3c3ff08de1ca41ff846f0ca60f1c31383d10ae604dc953944a87a3194c1ff846f0ac60f447dc8dd901490f461ff856507a20292313c3c707fe11bc14686530c6e15ac1ff846f051a194ca40853307fe11bc329828d29024a94313942708f63d8c2eb93108c4f0a34a4084671fe62ff4a2543c787fe11bc14686530c6e1a9ca408533052200642fb808b011a02bc05c88d912fa40dc1e386270992538a1e3c7051fde46441e34627a27a189c2b9835f02321cd444e91af1205194e00c83ff0bee194c46c90330149194e380956b0ae611ec2e98f628c8755ac2b9446f8372001a1ffc12f08de19b42f583ff19ce51cc34f888d0bee1cb4162858f1e4218d4a7886fd1d1639cc3358ed70b964c5497383b7978e0eda237c5eb07fe1a7ca39888d037217ac237811f0c6911be2378f3b072216022cacd1f1a46166467d40478b2a12cc028804d216a011c02a830b011a029445f86430ae616240e586fd0e0a4ad4a118dc527a2078c6c084d88c8719b404687770c86070c1f9819711e2360435186e28c871ddc107821514351656185808d0b0719cc2f6430bac1208cc052801924261f2485a84b3002e146445f808d2bc64ad40f183f30b42165418586a31212163a185c23307e6078c2598047014a00643e4906b0cda1b9c14a82a10b06198c79d88c5006615cc63c9431232a0c2c9be4595803219b49868fcd0cc6160e3808a208a3719cc3a045198ee64842259c233003209d2177c77108360bbc3fa4471a15a1c0ca9b44458cfa246a1e0d59510b50efe0f381e924fd0ed6a11865120b21b1a154ca0f1392101c4e94289a0aa4122139c6dd296108be96792aa83cb508c1e241af99ea0fe20b8d2cf09d9042e05a903a81b736ec68381611bc902fe49781af0976352a051c4b1095e02dca924097942e12ba01ec1e5139d00163b692dc800300140008518800b00042c7872325ca00144d9810b007a1df43818fdd2afe4d9c25493b2807b1c8c23c89c30ae6532451191eb0a350016000858f0e46045c002803d012e010c251403d800a163c3918001007a05c402284e12bcd00f62c789c30e4615cc1b891eb28b5001608b80010b1e1c8c002803d012f04941b8945a807b270c8e580a2800b045c000858f1386025c9728723043a036c01e857109c208bc0028cd91e961652002c5c70552152c22288d318f2001405f8f3f018e4302117c72308f24b943e482a90dd643048da40db8cbe028e1179324807b045c000858f138600f404bd56d264900f6972803c80030004972858e80df43a48888762800300043c6858f0e461cf439f8289051a163c391854b059e045c13981a9077e15c42b68137024a3094114854b0b8e11145248c792b7e348c7678ee1076a00dc06d806f017e1e54051879f012e361a139c54b022e09cc2b883c084e7152c13984710c8509ce2a5827314aa00f21dfd1cb05320a762b082288533152c2e38445109e470c63c8a8b1476154201ec21d0a96171c222803d18f2348c6e581651ca90a2614e8299077d09ce10e85c71cae31e46918dcb02ca276a01ec5c723e600f45978e41296d00f61398d2280030a342c7811709660004021803d094604dc092856d0e460dc452f403d80860a6414e854b051213840b88571008a12bc03e909900790a262c787230a960a2485b85730b8e1c1485c8fc7076f31e477342898b1e1c8c024849306e211aa000c28d0b1e152c1448285076e160c3e482b30dd63d041ae8a13016e426425880008b071c8c39e873f051a0a2414286ef239628840ba8583014a1c041f98d46876f152c1db84e120220f066128bfa876f0874146858f0e46194c85b844519d20edc1e046538a964fdc321cbc717f512ce8d3858e8947072c0e481e3239112362b08918888b171c2a58133296e3b820b7c5290d8d045e03a83cf13bd01d60328285051a045c14c8a4f00ea15bc7e491d3079e122c4c98f271bd23e64314816f020e45ba08bc065149e0f3cb19848b2082133a032c065079e045c14e89de800b3a3473b8ee91db200147674117879e293c0328117082a0f3c2288445079e114441c92c4822f01d45d58285033a27f2032d527149e0f3c0328729051a250423c8349055e263413a4065879e277c2468117050a) (q (ReplayFast.packedGroup 6 0x2c84345867f1682001433e8b390bae1904590890d167e4cc4397931923c215841c8935106cd1cbe58a885d23051a2e3458b3f0d661c3c59546b38bae190439889d112451a2e2eb84518a12501221ac42b06e24e24832937285c319d4aea9262836b10d4126833105c206d40db8386836b1fec40b81b50fad10d612687ef0fe20d6c40d9321070d03561a4809b23a64b143599243082a44cc1e780d508a230ac07281bd03c6086c35f8589006a152c21a95451dc909c613884228d0f51b485b43af887e0ebc696465387aa163a145c15d02820a2c76d80a327ee501c61246478d0a4072220c4411b490d3ea04803a857306f41a7420b9cc6397425c8d08827304ecae7412d8b0e4d7a004c5890b0e28342c489ef0012282c0968653140a28ec796889d1bde26e4a829208825b16240048a0b025a281446686730bda47a2096c58913de1c3c397889d10c628240048a0b228209140968a07078e00d2096c589141227bc387872f113a218c8c3846f10f2457c964907b26e2283a004c5890012282409c812d24d2136c2c489e709ba16c44fc93df135d04e62c48009141227bc796889b1e5e227443c9411120648c433f89f90a7216cc84f84db24d24e1c3238a07140a174c24592a5144636fca4040098b1227bc79688a7103a226c79788a30f1612d4acd8a050d0e281c096820b02721a2c00485eb13de1c3c4668f310e8e16cca168561213e13ac997944b03720aa209cc9ef1e5a227443185fd0dea180c23d889b1e5e1fec38787af0e8e50b485b8035023204e41c289c484171624acd8a050d0e04b4503864113de3cb444d8f2f11461e2c44e87ed0e1e232c46384b5048a1ebc79887470d9e1b442d9942d0b7a16ec193830101c2445c3d680350f3a1fa40d4820b074e3ffc15c89c5231e26e23d7c9ef1e5a229c40e88a30f161a2e34586890cf6232c46389ff073a274c4dc87d71e4654ec3d7468793de3cb444d880511461e2c44e870f1196231c98182451486283c00c89c51bde26e404d88a513fe0cf419389c913ce274c0d486d10f123f7c36a83610a82051420186871f5d290e981824513de3cb444e8863127a11ec91c92650b6650b4200909f216e13ac01a8137258128ee00c89c4944716244e48a050076091400c8fd5138921b643686ce86431a7c1904a1b856a43824ffc0030371268e0d289a293fb40c460f800687570eac0ab49eb89320a52307d4650c1d26a62ee89a90c3d277e2f38612939f009c9ff49c3803207624e0c19f0cfe4d4c9c382b509b6571c1fe49b383c2104219bc67f066d0df6881837c832b44949e08194931b079c61c94b32a2925f600c8b06929341b41ce40d381a2034c72642718bca54dc12e827129b213ac016492f857a105c1fd4923a6362cea48dc003167524261b88fd8920719fc7ac404b8096041c0df813c91e3178c30690772ab9214e200885291b31c0430485728bbf1c344a486208937126c2ef861e917b00ac00b82749107291c3428a428f6b079ca59415382a6494c9e085a68f5f037c3d78faf108a16c42a2465d8b12220a0d5c77119c9064e60485c681fb03f40d587b5032519663b991588b9716442e546358a6a032a0c1c183102517be1b095fd1ef1168e20086348afb09147e4441f879e107a295c6bf1dd510960cf82c508490f0e0cf8371003e0ff48f088e105820f0c13893a90285139e1df8220874f19c417d8fc5013e0e9a259c33126390f461e88a0a889f062c10e4425ab1a480a1f2c1391ecd0c5e18b904087bf19c41629121268e044c912852f0ca23cfc8ed4337a19622dc3c5923d27fa0cdc53b43dd834a0f721dbc55927f50d4621283e485470d4484483230af90a6600c8b3a852b0e6c0a0828b82ba12d414580a327ee12bca03802902ae0f7a145c15d1c26338c0b991a91cc6374c0b28d3a84770a0c11d89ea82df029410e414f961e2cf41988aa8819f006498c4075802a4e5a039c5910b8d00f60528003a58a000c0cb819b29960dc47699527248600f41e786b30032438416494c5082a01cc22a8ac708a21cfc1938075019e4b2c2e38ec71dce2a2c59792050162491414c40cf8bca17bc2b790ab1b6a0a2c151816f076d01d68e983711da6549c1e78003299641f42e38ee680e70dc400c8ed30006084c08b400386e23b4ca939243007a0f3c359801921c20b2416594c5258a105400180d508a201d449180cf2156198c13a948500e6004c87740cf879e11440f1867b02de1944067821b25961cc444d8f2f0cba3b8c99a909f0b1228ec63c4075a3a6499a001d1d324ce01d41e783711da6549c359924321c20b24a62814f03b643747fc95d90a625664491829505463a3c5e38d251dd63b6c0018d88829f0f3c7734075807a0f3c96284150b6601d414a83bd28621694930407586e23b4ca9391d31246499a039c7010df616945ab403d879e0dc4769952724864384962841523a622f4462803d00e63b9c01a8aa11dd61d14763407386e23b4c00c841500ea4b140cd90e105960dc476981972bb2139c016852b05920d547de95270cb2113ca6589ff118a006408b83cf00e613641db403d8cb2438416594c5258a00f40cd88df029e113caf18217a08212ca0a7c03d06e23b4c00c841500eb257408b403da58a0dc476983cf003243841648415029e114401e928700ea085c79984e91231) (ReplayFast.packedGroup 6 0xc20c8c14f167600c493b806a829f2434035814f052a2cfc1e98629168219fc0c88b370bae1144590429583222cdc0a7835100d50646018952b1672053c03580312546474c15a9083167d053e0358031029e2cdc0c88b3f2a564a8c51c8b38832300c40a78b3700d60d24951826512ed053e03581b9167e053c5a0871f03210a2e2a58e1683234604035414f9642175c33f845080d7064459d812f167a01ac5a0867f05162cdc3458b2080d7053c59c80312a560a540a78b390e4a1db459b93a7138a1cf40c88b3b0bae0ce40978b3d1642161c58a806b0a9612045968eff0ae247ac6ea838b06cf058470b4339800a0a560a78b3903222cec0978b3d00622cfc0038367052906469988031029e2ce414a8031025e2cf45908339162a01ac2408191071e4f9c1228e1a871f00c419388aa83232c8419c8b15090204bc59e806b006219c43a0814f167202440c88b3f0ef2359439a84db113a20fc285419180620ce43388741029e2ce448687210eda064498c809f0bd619c42b08fd90d724d441ba84eb284e0f8a0c8cb41025e2cf4590806b0062053c59c8b0f160a1c5c203819129990ce62c380310ce21d04097814f167256ec3bc4295aa562cda097c14f167224340978b37294e047c998412f852a2cfc0a7812f16710a56a6f80308517053c59c952b0061053e30b8b0f029e2d041458b3f168a226c7978295160a49d490d867b0b6600c40038671058a448484689f70e0205ac847838e852b185c145814f167e2d14453881d113a21e45a08b0f06722cec14a8f310cf600c41b89583166e0eec98143398bba1a3432488531e610a2e0a78b4105162cf45878339160a47dc284940486730a2c59e814f1682161c58a83390a1322dc3c586e116410ce62c38b1505162cf40a78b410e2648dc14a83711676439c43d886525f22caa145d2e505150a5632a80308517161c58a8b2b09322c1430b828a829f053c59e95190061053e0a78b37052a2cfc3b691cd0061053e0a78b1500621754590957d0a12219c33e88a3167656b43b6918b167d0a563e38030829f161c59f8031029e0ce48c59303113a228c122878b164211ec01a85032b264c643678b3b216e0e4433d867129de04941ed414f966e122c59b88810061045e38d86850a5500c60188b3f280a163408b806f896a2c3c2fc8b2b00de168c820847b0b0901be0188b3f0e3e1db44458031167e1db425a814f0e3e01bc59c8b2b09322714582945d02820a546fe4585892a2cf40a78b39096a2aa4590806b285e28ac7914117921a198c2c2858d022d168e58a814f16722cdc2ea8495167a2d04342850916411636018858b167d1616582814f16722c540188b3f16561264145c28b0b16271224ac031167e2d3c2fc414f8bf224342c689e10b1a00c459f85f90d623dcc200876d0bd61c8486c800524a24e9c587814f160a12544e28b2b028210ec2c288188b1b17e42f58031167e1c845a085fb161e168c34f814f0d3a2c5431b925116560a3424a8b050b1a53444e2469f8e421dcca86866d258d1a762fd8b0f1682168c2fc905d160a101c59e8aa927d614fc59045a38bf62c3c5a085f900622cfc554867b0d3e2cf40a793a1110a223c797881d24ea2c142d1843a8cc700c42c38b3e8bf700c486c8b3e8bdb1c84337900311e1150639095dd0c2114ae20387968a37469c295420587ae289a055d2d72b320ab2018d3310062081459b853b161e02ac554935b16722cdc8c588a30f160ce459e8f230a062c82102c0ab00622ce43868aa9121a0294337803b1ea609145878205167a0e7e398889d11461fb43c5830b9e3e0e7c9d042058b060c2c10240ab80622ce45a080ab167a4cc491c8647029e14ec59b85b3121a00ec13582591e4e423c98c40aba66202ac3bb853b0a362cda29dc351037102ae055829d2631047e33985ed003502ae5878b41160a101c45785b321224c62018caa900622cdc0558b0502d606e43888b0f023e2d042039257078e2cf208fc031166e02ac237890d0e8627840188b37015606e45878b2108de190458287111552185c483890b167a053c92b80930162100c202853b0a821a72055c0ab023e00c459b812f878e4cc2055c031166e1cb40978b3d0156053c9cf8b41203a176e33d905c823f2cf40188b3706ce2cea018c5f90062047c82041ab8d621c940d540318bf219bc01882b50bb62cf4554803b1ea609145878f1f24b21fba2edc90d294e4d0408fc11f16762d0459093310916006c722411fa6622c845a0870b023e20ac33d848b162a006c6c98b3c823f176c2f2847b1682011c59e848b16421c2c58a806b2722260c59c8495023e19822edcb210bca19bc5a0870b204a198c023867b167a122c6c98b1486a31cb41a885da88431dc4882845703d21af21a8cb3f121a01b459d85fb0842410c33d8351006a091450d826086a30d447a945fb80da2cec2eb85f7167e24345a0922b048a00d484580648bb72cfc595870f164217ec2ed8b3a8bf72cf4359867b0cfe410c5a045db93fe2cfa055cb3f167a17dc21b839b121a4c643978b390e523e6c5a08f87113a218c49c8b21006a16c41e7828d1d1e1d1c2fd85db05021f743e8806502ba162410980ab0a9601ac72947478ac217dc486847b0cba0192397cb37167e2cf4486872f1642140ca93939116811cbe19c8b3e86cf)))) (q (q (ReplayFast.packedGroup 6 0x3584a6f8087010216740428d7907e6066c0cb82c1058a01fc05b93e508e604dc68144738102021c0428d7900fe005c2e38cfd08e625fc35f8d951aea07041eb8d828b8f021c0408d61222635ac03f81550b8e355c6cd94b702c6338473889148be3167416186b90dd249b42f881c729be1aca2f8c07f058a56442f892208dd301fc27888ab058a4884364c1971e891ae60418081010a444ca118d5b058a13c22cec2c300fe020c040808529be067c85a84251ac2071c6ad82c1057a47849528d5f0d72508c9de92a11ac635742ce84b70b0e20940b346b9841a04a42728f4c8b3b071c68681e9108d0b0e03f82c30b3a1db435c809d013e4c243a092d505da170c1fd842d01951ae603f809f013a192c3b68083010e02149448e2b05da1d02325d0ad058a0de41fd842f02711676a6f84cf0586027c04380851252262c4ca905b084a4b5447089850b3a19fc325932510fa247445b92748587067c267422d813a027c212819703360b1404d8949058608b450e46b3810e0214494898513162654325887d116e4e9448e819f0e460dc44f9469f8ae642dc2b184f28cbf16b447745e1ab22080633882c50401054e0a984cf92be16b44a3415382a62644267858b1195133e0ae91d30eea247432f874112aa05049078083010202140cf93df1bba48546a7444192fe133c04080851af61b2422044cf810e02046ce41539322483c38f801902ee1dc403f88390e8224742c5858712aa054c46589350282133c47980a50cde01b44bc89391316152c4a3824d0a7e37b2267c587126a021c33891cd29be152c4a38979131614fc2408e151c1a11a4267446f8b8e320c77342b98bee049c39681b908de0ae42f0816a85731a7c20b81b902d62abc3888731113a1fec00c81910b5a3de456f811905711a7e20b8acf02d6049c23781b90bee1cb42f0d5ad07223a2c8f59019074e3b5c46f8e1a874f0b14338934708e21d5c33343918e0215842b187d2824f11bc0b581b907224df40dc816b08de0e4420b92fb074e05ac0cd8127032205ac0cb81b928fe11bc2f88fd52b2209143ef43a7837205ac23783910bc21a7c1d385ad18cd1a7e20b95a2874f0b141d3878f234117862378417159e30dc2c482c5215a279c1fd835f0bc10e9e1fd83fd08020d7c89f8008872351fc1c642bf874e0afc04e85c50fd50a8e1b582a2871b0e44531819f071a34041fe469187da0aca27bc56114c6067c73984a193ba340215cc2b9216d115e1e783e2883357340034417803249140c84287882e30e422b421b86ae1ddc0ae92431d0642a497a84190d3e42942508bdd0dce029410d94b31452510415882b321b20a1c318906b117a234c26c93c509ee1a4234fd2f5083242a407986c304351a76a818f3d0ae51a460b58bfe84a30bb41fd40e382fe01f407181c681b7094406d405387da087472b816b00a505b666b816d07f50b0e01586710be60b0c331468b805a340473e40d781ae037468b4669a8fe4a72332d115038d198e33295770cd119560168cef0279014e0298a0c8c6b3e5498c462983d218d230dd03107f1181e05a8fe28c03181c96945fb8f9a0bca2fcc14113b517a625784b1005638722d1ca17095503c607894988b1b05fc2b9458598fa01f2111c72726e610ac9b792a903de088c3b24581877e4722169c9b905a62aea26bc05504690cde4f4805780ae161c2c58b51066e21ac4018381070e0d7c08c93d926f90cde301848116b5015e0dc8b8921b22e0c02b8b8707d2247c19b8f3517150cde0dc8b890eea189202bc1b9171243641f4956123020d5c5c586fb225606e45c4877500ae1ba45ee84d701de153202bc33700ae4df219bc43708de2e245c2837b0bee541c86c87951fe22e0c5c384010e260cda02bc46f17121dd45c28b5b0b022d44240860113d2218402b887713822e1a2c0c1b90b0e2e222a0d59b000d14ee20d963123561d9405a84ff043514268a08b3a87cb53ec1f244df994e329226ac361112a3de20f1c1e3037a3372267d26d09dd0fb600c83ec89370f5c00c85870001120e2f1854088a3091406a42b98ac24f7c847819f08d24e54ac693aa84e3535c13841e383c60ae2206c71909350f8e00184ce8757043c1d543d381e650ea1e1c5e30fed0eee336840c871b02342c0436f8bca0dba1a8cd590d210a8633884d4845b17ac1c641458e3a051201bcb5118220d441dd803706e208b476982a117fe02942d68c0f033e120c37e83c285430dc41168ed306f600ec3e382591ebe066c911422d9b0a00ec135825914b21ad4244913d005900de6088b5107760d441b880370c22091413582591da6300c1168e211bd204641c3924f0ffe1fe46198c2d195221f49d8422d8e520a3426f403787760d441b885e92c0600dc01d91a317fe16b4607945714c900de2f183bb0d7e26c41a88265006e3bac1508ebe806f1afc4d88c171dd60f3c152829707a61dec7818d491d3a227401b861b05fe1fec3c9822d1f650f4e5d7833115910eee00183510cde580c804435186e21c8c1a8838f9f9257bc820435187ae0dc496e8ed3144e1cfc97283510c2a35f435a8a4886a30994b004339970632ac2038bda852b1ddc8e6419182ee00c659f806b00621f1c29d8b3682ef01ac0a78b3d0f2a00c20a7c06b0062064459f814f03722cdc1328176829f053c59d806b298a) (ReplayFast.packedGroup 6 0x19040e18bcf16ee024e02a8711066249144b18fd50f1247bc39880b10126091c18784050232227445385150fda20743eb81f701be1eb43f482bb212a02440d881cb14f5070e003803b2156091479d90af02db3f545a4816d073d06ae1988a01016105b6387870d18d10216500839e803b322c0de81a1003a059c3b887410cde029452c401d99160214096841b1bd6549c3b8803b048a09641358e43209a070c0b682b50a920b347ea801d0356420c5bc41c39bd6123c0dfd041014906ae5bd896b2a4d02166458c810dee06e45bf836115d209344b9877125a6418c3ff8ca910fa1c940d58c9708363db49c0937f0eca14d40f7867b08864fd421082b5010906f600c81908343161c60241718a9637fa0a9c217210d035e00c806481a71dd486a80d301ae0d240a9897705e5054e0c480eb0b0e442a06bd16b0dfe1dd4069818921021ed43a081bd05da0ff2069d1d322da1dd41a4951508a60a0c15840878a4e11b2042c1a7002605b2041c2c507ba42b2040c41b0ee20bbc16291d1224202741fd81ef027501fe16285eb12921784a0d406da0fa4704654406781ae034c6b7405582a6015444e873480ab0154033808302a601b44528f870e621c3c4ac406d80ce054c39981530e221c3c48b40558032021c02a80670fda054c03f806d0e621c3c476406d80da02040429095121e09344cf407f8fda01fa043c7ed02a600ec122801900ff0da403387fb02a63c94473405580ce054c0df80191216054c479841712f24ddc02a934080cf006448587fb0fda0204042817100ce01fc1228387023242dc16f808680ff019c0b881530fda0204042803b006a01fc1e4918f010f197c475407f810601fc85b819f14c604dc0928d012b2e00b2033c17102a61fb4040808500aa00ec4bc918f11e5015623d837b0ff61fb4041807f048a08dc02a838707024b4408c835f03860684337848904b6019c96b9529275607e41f9866280cf122c24480870102019c6ce8d891e4234d422083b12bdd096e1b488e883871fec1c086f510c617fa0d0c36911f105c604187fb00da054c0b8867111363cbc21b807f038610943a08035048a4cbc1c086f506be1bc48569089034a10040d095cf0e9e19ec3a48f371341070e03688a7103a1fec04181c3048a278c382835f0e060e0c150933c8387020c3fd8171079248240a94171884609141c0835f04e24a42041c9850106054c0b89084810726140a9808302e3496443d40838106054c0368437000e05c44bf825b03863fb4ab489a084b7054c0368437000e05c44bf8729010e021412d8291129619342e985ad12122592148c15300da10dc0038729010e020404285e326ee0a441b882c313e63aa46ce82e9210d0b0e33985e30c1e4d049bb815300da10dc003872900fe021c04283710fc611acaca8f39278a08cc754425b82a601b421b800702e225fc03f8087010a267c4a7803b048a193437a85ad12de0dc43f18f3924be243a0b8c087010a0b0a041c15300da10dc003842b010625fc0b8889d10f2054c042825b2106261212dc25b010e02144d382c38bba193212dc15300da10dc00394ad0cf6261404380850585020e0b8889d10f221340a9806d086e001c3938083010e0214228899b06e210ac7f6867b0c9a0e543b586f304b62592228c15300da10dc003937302a601b421b800706e21f8c9b7855700fe529c42687ed0106021c040808508a216cc2cf859b12de425447782c1145d11460a9806d086e001c43c926f0cf63fb44c2439582e2227443c815300da10dc0038727010e02142b08fd90fc6174c326899a84b716cc2cd41bfa31625fa036c15300da1cd2033c087010202146ce80671af501b6494889d10f206fc12d839500322324228806d129616c405288e488a321e43f68153010202140dc908508e6463c48d43c992ca16b44a5439582a6267c4ff962884b7006444e88790ff6096ca768153121e0e54490425b8006490c48789a704b609140438085252a0e02161c5dd0c9d06fe49481bf02a606e41618978872b0f1496842c382a61f1c16143698102021416f42c391e622743f6808501020b7c1228153037200ec4bc425b8076054a0dfc153113a21e449482c3210a06fc9228019123506fe494889d10c60b0c43c908508e606fc0a980031676114490441bf80fe020c0438081072a0f241b4893312a6096c12290db0bfa25fc2e987290e0e133c7188d83037e249a267c729021233c4016447382a627fc47d42c3913a0b0c23980031309128613280d488e721e40a9808521063fb4ab4897e858721e4001899b03863fb49d189a08387054c0438085244e3e1a0b8c73502a7483c4c88153099e067c0b880a514c601fc0e1871f0eda1d0432b856109423f620e1c171014a01fc27b41718b16167416185c703861c7c936928902e20b142e683f12441070e2e384730b3a0b0c2f890ed038648841f8869f09e205c4455872326151a7e161949283870fcc16281c3284613c22f8c2c30b3a171c23985cd261e1a7a2e6c07f11560b1489092210a5e1b222e3c2c3010211cc2ce8087010a35e46b083f3032e1be4a4982c30102021c6b080851af20fcc6c58197058a1674a6f85c688e716741618087010202142f88d791ac20fcc16281971b16537c23986f90b8f020404380851af2487c2e68d9f1b361d144ca44738586)) (q (ReplayFast.packedGroup 6 0x1eac33b94f2810f021c0f78f4882eb1dbc372876518161d8a097c37104ba163c51781750d2604ba195c3d700010bbe93a921b0a42101c1b0881d10061e3c21d843d25a23d8406e81d505dd086e1f4821a848f03842898246860348e40f08647128a0c0419985130132104218ac7130d0a1754433887321b6189c31042a18d0a17541cd87350bbe48e432393031e62228c31388730f161f6c88d89450a22038415042df853e120a15dc1ff0ede032c84d86e5062a1d92119c48913bd07fe3b786ad267e413a0dbc41b19ad05d62b1900c829f0a342808910825f3ff437741158e0a0d7ca5e410d8e6a22743fd803b048a04341c0835f0fc6158c2b294fd2811043600c812f0b2e2aa42f1812f0f962cf4acd803b03fe447c39f848b021a09143948735029e0f3c2f1859700761ca447f8b0b0b6228cc9c1962325e20454a04414f9676228c3c5889d0fda37d49d08f231e3e0b6433d82b5164e140c752412f803204bc59e814f02ea00ec122873511461e2c11982bb05b22c240db8b0a85b31c2c198839f276a2cea15dc4d3162108cea958019025e2cf439a88a30f162a9455181b7aad24572097c175003204ba0bac01902ea4e7459e41758d96178c20f8025291d053e00c83a5029e2cf2088c039007502664088246812323d420b897a807300e41ba82330e4e1794a6b826b01225024a1e8707022257c2048c72729ae00a41b8833e8073091422087ef11120c2c167825904d6000c01c82b505b20b7c04886cd0a0e02645e08791176616cc2da885f1769026600182450e121cc444e87fb070e04640db80988123000c13582590cde091422088890d9e19ec784809107b64d5a048c091088222243848731113a1fec1c38119036e05d44a2929314ad05d69498a528133000c2838a4d033605d201cc24508821fbc444830b00060e6c415867b0da21b3c19583330e121cc444e87fb07020e1c1b182bb05be141c0db803901321e843ed827d1d420a5c74442bb848a11043f7888906164094415867b07821b4419582ba878319bc93542bb800609ac12c85e529ae19041228441116a0e6c3848731113a228c3fd887307021bd41b182bb0fca1f9c3ed880f1ed618841e0874913661e421e0cfb917dd0dd641590250e4e14bc2f2866f29ae0964135860d11be0dd41e0444186b6443202ac0550f0510e602a88208847015427c440580aa519a1efc0551f5d016602a805887bb015474f43c980aa445a1d8c0550f350e5e02a85d0872b01543dd436980aa3ec219bc05522a50ca602a832885df015467c42c380aa4472150c05510850a4602a84f4851701543bf40ad80aa02b2141c0550f4d097e02a881e84b701543d4424780aa1eb2006c055001908de02a8780843301543f941ff8bc64a9495c410d8bc61ca4a7e810d051a51243cc84a52811063e674818f141904369c284c90bc64ae205fc9f72a7101be8ac873f23cd002e38f8743021a006412d806f003a12d412380b11f12002c153835927ba2d0c0ff927f25b210bc36e909b014a022c0088021011204f410c80bf11b507fe3a1801d096a0434123806f01622d0c3b6871f1f120a9c1ac93dd22ae139c13986a303fe484453c40b18cb20a6c12f406f84b6006405882470e8600749ee806e81631d0c00e82370162096c08691a727ba4b94145824d05050a2e12d8743021a002c972828b15ca4fc4556428b8e8608dc08692e50baa459c19b4237816200645998743021a08dc05892e516f102c605887430516043211bc0b10e8604341b0823705174634353862f0dcd08de3a1810d0016096c00e8c9315c6093411b90bc81631d0c086827100164b9412d801901622ccc6498ae327de2de2058c743021a09c49ee871f25ca3e242178f730cf6096c00e8019050602c45818b690e320e5a058c743003a096c08682710e3e3e249ee92e50506175400c80b122ce2712058c743003a096c08682710e3e3e249ee92e5085e0a0c2ea927f03e60efc1238019016210e48b3814116510a0e4db8aad13d62b4a138d007231907fe4fc81ff179907b60f681ef24fd097e38f825e84b71d0c086876d2505095e2a6943b2499091e3a19561191508de2408c40821b162c4fc8c8b021a469a111c0190001043663383d7190e04340a0937c821b0074645815d0eda1c7c1be84b50f620a2a058cbc3169227ac5e8401d99160074058810d1932161c60b410d99160074058810d025a059a10bd04d23550436602810d0b062462086c58712e502c608680b112320d5c9e1410d8162085c0dc810d1921085e4b89526816302c460281c3042e321c21586730c0a4e3c6e485c8842f001cae681c3021b00ec12280190219070e64081a18032068420b8aa68343491456f416d966a2b9c9228c90816305b405882b9000e095c648416d816200ec1228019000e095c086cb351faa2df2058c2230ede321a00ec01d01621f1c645801d016232040b38127037a280439888a526de22749048c85056a21e412785d72636193427e845e8103106c04095bb07bd007600e80b081bf118c78f40b18342322200ecc8b003a06f456f9245180a02c433d80df03562f3a06fc03b048a037c00386b102d9037e3938371085652449b78f5b063a1c1c8438111237902c60588727263e0dc4215883b0e7e4dcc06f803b1b6a0434a4840dfa48a3202058d245000e) (q (ReplayFast.packedGroup 6 0x5ee06f90c30035045e3a18685006e045c02e817b081610240da906321b60d8c430886304fa3cbc4438fa724aa1b3c12386d0836b06d4204840b00ba17543428713049e092468787d90fc21f6c417825b066a1b444438889110a218c4328f2f127a446c92a845d20560a2c2ba836510e106d62ea86850e2606d44c4861f0a2621b20dac5110a3a37820bdc5d50d0a446444c883d2a9e22cc45a88b701ba0c5443188650fc224f488d88450a06530208bc5d50d0a1c4c5168621081221bc439886510c622dc444893d24aa1b3c36885030a260cd42a2884112620f22073c74301ce045c60b868502ce05ec06f801b219a059c08b8c1701ce2d1c1b8801b0e461d0c01b83d7049a0b720bdc77d006d059e00c8b14822f039c00d92e50ee6484451e40e7822e039c608801901be006c9ea8166822f039c6088019059e045c60b817b24ea22cc3fd92d3092905ee00c801b01ce304408b8c170ee6101c06f867b0d1a1b94193843b102e1fec96990c71675039e1678713003616dc60b86850a56037c9a5817b036a2e845258c0306c2029400d85b7182e037c2f290411f92183c12283810ff23cbc92a85b30b6a039c5d141b58036037c866417b8036006406f8167a19a2c2206fc019162a2fec06f95431821037e1bd831d0bee059c1958943159605ec50c833f16b20d841a58c17036a4d9406f8a6708020ad41fd819f13da16b400e434b863a0d2a19fc73f067d0d2e3369600867f4b7400d432b863a05ec00d832b182e4b942c589db18062b145d28b51049a48d2195c33f0e7e006c96e831d158a0cc4126931d16a10c763388c150bee059c60d833f0bee24dc00d94df182e0dec601858b13b60c741958b50863b050418e433f82f62e9218ed3a5284a51520bdc34b02f619c460a417b861a2c5400d90d918260d446088167063a0cfc60b801b07d20c3439f836716b205ec312436786a230441b0954b15890d461a5866f18290d2e18e833f182e006c86c864107d2469c69b86bf16a2162c601831d0e7e276c1e68e04867f0c3400d90d907d2086c3c689da863b474c00d42f7813a027c4c08371183e42b4ac8819b0c59006e17b8c11063a006cb0042f79832006c39a889b1e5e227443c87fb10c617dc0b38019182a2fec58a918708f6214417b8c17078e304c938835f21ce0cec9ac42f798321cd444e8863230e11ec5fd889f0bee059c6018e8b0e1e1c142b09359022319fc17c401b9832006c0b38c110222105c17b87792b5a2b1217bc9ff1821044600d8c1905ee006c60c8111067e306400c8c11146a482412292e315890cfe60c801b022230440b389ff158a43e424f43178ea6127a088c4171821006e60c85f700320c5c1cd834b0222305cae6801b006e28d2088c73511461e2c44e87ed022200ec122830b067d0d2e18b839b0bca535c2fb834b006e306439a889d0ff61c9c01d824507020d7c42d434b983200643e38aa2867f000c5844333a3ee0bba18ec7c718310c5e60c801916a20c5c44e87fb007609149688b14862f30647948b5085f321ec45a92da85ef0ae460842bf9cea0a9c685428784d600ea129c3772b2d06060c08139858a19c412982f911560d2c131813908e2023c3254139858a19c412982f904c622ac1a5808b0271094e044809d013e192c09cc19b032e04e20e1cc470b5a070a10bcfc5057e18ca109c25300190606040800681870204ab080c30426499a061d56101020604061841b0ee24e0427f8764830355840c040c3818604b42c741818102499a091cdd506ce350a040c1230f8e048c0c08771083637ac9c0876501020294ada850f042a18a2040c12303021dc420d876527020204875852326fd060609180810032060401d8119048a18d20c0c7250dfa048c3b8856f0ae6182c3a04123824606e4040935482771d9c29a8764824744cc048952681031dc420d80810276029409191d10ed20c7484380348247020409d80a505ee060420d81230e5a1dc400c85c3042e576414387410b1e19e401a8bb90eb624e209dc41b0246549c0dc81810ee204ec3b280c3266d04ee17b80810836048c0c0877100321adcaec813b220a0c5c3ad893900690c5e20d85a11eb90bde2e281a32559085e1f382f7209a419a040c41b0ee202043b286ff01860fdc50880348103106c09182170d42020210bc41b0ee20d248f88317042e1dc44648f5d0eb614ea18bc1810836048ca9381b906925884210933685ef0f9caec8e82830300ec0c091d50ee2006420d87410c1619bc85b80a52939060601d877108361d043058181216d011e0238316852b15c421f425d9a7238440b18e60831b05742b887a4812b0064036c18d2a3201b4097867703b654aca3c92b7069a099415e82fb012a16bc1f040958a4e025483a418d8e0652d2097c0b9017a173a031c8c100c501b603694b481cf4abc1a8406d81ce1c0c0368ed30bce1a6c6ec8d0280db01b4908957500db5464036870103b21dcc2d2812f0db614a4299825d0b1e1f1c83e8c19239e582433b818d04ca4ac212ec265132504be0ec806d025e1494946412f8a6e151cb0480e680db1c0c76985e30df61c040ec95190d360a5433b87ab27a209743b985a506660d04373806d084e307c6c080e905f60bdc30483f3025d01b6003806c86671eac76980b3085227f4036d54d00d909762f195190e06) (ReplayFast.packedGroup 6 0x24c9aa40958b0e0072049c33119160b3c00e843707ae3abc528820512563bac342846e810b011c1678c91003a1c8c34c8371071e0292002c0050039011e972801d810a011c64587b326aa011c00e935f01261c3400c8731113a218cabe8b1f0126011c00e935f0e1a1cc444e88632afa02146459519248a2b32049c699010a011c645935f2a32006404983c715c649145994093812602140238c8b0f662ddc2198c8c8127011c645808526be09f41cd8418808f1a64042935f04fa02540038093059e011c04c8c80812702649af827d012a001c04286cb0136033c0498bcf12c62ddc203817b214e323413d8405115d024e049809a819f026c04c935f04fa025400387430d32007c34c82a31661026e04c935f04fa025400380850d32011c5704099a6be0ae404ac08501360264320809506e24d7c39a889b1e5e227443c809921ce4d34640935f010a0f1c34c40998132026e04d81a126bd026e6b487430d32021408f93548133024c6428019010a0c5c34c40938f8e4d7a036c01f00d902169af80930f8e02640428019166102169af809b19161c2c04c873511461e2c44e8879010a006459a90b3163d021604c80850531026e04c935f010a1cd444e88630e86006400e8b3b1662504c58f4099810a321404c809b26aa4d7c3a1801d04fa02140038735114621cc44e8863282630d44e38c41085606aa04dd35f010a1d0c00e8735113a218c64a8c912826311204cc093059e4d7c0428735113a21e43fd88631136322c385809912da325464892090bae461c127847b188a214423f84fd06121e1204cd35f19161c2c13e8699012602140038735113a20fc431889f0352026404d8c8f12d225ac90482a1048a324c1468c4318d606ac200842708523cc4457867b0d1216f40eb801b0bb212043c4832d066a1b3412f82830f3a20dc7ff84e30a15026e13e808526be001c39a889f19161c2c04c889b1e5e227443c93b521960cd4200809b06e2439c809814f1919026e049935f19164ed4385873511363cbc86588a30f164c4c91881e10a260b3c44e8879241209248599353127e0bf204ccbcf17a619fc1b882f88127091c042d35f00320214049816d012625c434c87bd26be024c04282b91921024e13e935f019e024c04c82dd248a026c55c830f02ee3cc4932867b073a2f420bbc27d124a1d0c9af840102ed0c3e34c827d26be024c16e924501362ae449287bc81374d7c04982dd248a02647c3889b1e5e229c199809b155a0a8457183710bb63cc4200814f07f1026e06786990ce2238c3de935f0132033c33888e30e161d0c13e809b11ba05da16ed35f01323e1c44d8f2f003209f458682dd062a2c0ca0a91f70cf60c3a18ac09905ba006448287bd0d310b7613e8019161a4d7c7c388a7103a228c3c5870b154e0cc413f9257201e2ccc2008b0303570a341b887291fde1b4a04cc09904fa00640354099a6be024c9228699191604e456f4093810a06ac6458019166209f45e7864126be1a6409c8ae1012602645bb41ab810a259c9af86991f0e226c4538f2f03561ef416e41aba6be3e1c453881d11461e2c13e8bcf15c20cc40d5827f201e19ec646905d16ed033e122935f010a09f4067831524122f3a18ad35f010a1a647ea920912ce2ddc39a8441113a1fbc40c87fb07020d7c3de8ae11e3e22e48304085803209f49af87c7010a2f545868ab90656091401c8fd5169102169af803b26be021439a889d0ff61a643e38019166a0a1ca6b8245070e04640fcc25928f637a42aa9408810b0c549af85e5050e535c3e3831d0656091412c81f91e4e021455687350e4e227440a8706810b02149af41f9865609149af8315063a322c385839f26be0a1ca6b86990f8e2ab439a889d0ff60e0437a810d15a62b8c932898f0802006c0fc848720810cae01d935e863b1f1c00c8aa70e6a227445187ed0f160f141854315a6be1f1c00c87110076091418a839f1faa2a9a18ad35f10462cd2187c39d16650b7634c8b7704fa2f3c9af818119160a8c8fb82ef166109f613e935f05ba259c6b482b885bb09f49af8699061e0d2416e81b901af10544ae80d6861f09f49af824713fe320216ed35504fb033c9af827d0006208c9be427da6be1a64136c7c70149091e0528698808f1794023420f841e49ca116c53f0035074e06e82188133007439a88a7103a228c3c5839b1e464e843eb90610a2a150c18781d30826256c04c421393020b143e98429084e00a490341b5873605aa0bdc40724821e3c7e84177800e0b1433883fb1c3608b401a416781ba075410c40e783160fb206fc63121f600ac256403784da280a00dc0df003600140738c130036037c2c580371ad2126a01bc5f700320e6c00d8205006e240206fc01b02ce436406f41178e42122468095ee81bf2e9406f8c1b00362d440bd8a5d003205dc92e811682f72d4400d80df080e00640bb836102f6230c2d9909118f105ee00d858b0bf2300a0b3cc1301cf039c60d80df81be006c3b6874081cf039c0b341178b16276a073c0e7158a045c1b0839b01ce1c4c06f801b219a05ec3a08c1717f6300c0da88b3116a22dc3fd880925a20e0c8a58245023200fc12382131829091e00f8e1b074e0e4476b8572842721e42ee8893088a3f9c2ae855b044e084a0dad1f71749045e06f801b219a05ec60b81171749))))) (q (q (q (ReplayFast.packedGroup 6 0x26e76b84e911be3d14319409981060204003801d104e070a040c065000643e404080990aca158c1a781aa8133019400190f90102001c041872d1d164d54003801d00ca000c87c817b003200ec0a2809a8103001c0ca801c80cb01942b0800704520072032c26d035500f60018019167a2c2c55282d9164d001e01e961f01064d54001803d28fe05b42b08229000d00f6001808301020294a7e838d26a9000e03280030f8e00f400e8081ab360292001c0650032020400e8d69079e1284001841521c24b141f1831900760ef412c82e3029a4984911851f216d02062c480650f8e115c03280192c3200ea032c08300ca1b0c99b4065803206d41a4814f010235a420a895d00c902060408083194606d40a7801d06920204396816b29f205b404c87910f7222ba0b5c081036a020c5b9873311363cbc451878b086e06e40b58c9e8373020c64e416b859e020c4ba8422829f05ac041814e836b020c99b8081014a06aca3484f68357020c9aa417b893e1ef2048c17b14a62354048417b9f0e228c3c5827f06624ed454a41458596522208ac22b0f45035e33686a10e4e05d206ad13d2c3613844d140918e6a228c3c5839b06024992041c083012215840a240918572024401a80830b5a08a40024091848a006439a889d10c6180c23d8573023218f40c84083812217dc04181b90e6a227443187fb02f62d4c0d580d501ae0914301914118b6142423d894d0e5204540eb40d78692129c06b40d58356020c0dc8735113a218c04885630aca03541228cd9228225320d5c9ff010505ee01a8245241226aa088d0b70009020e0d580070e6a227443181b52282091401a829d0122020c0d5800706e21cd444f81b5022222744319141048a461c23d817b006a425c4518873113600140f087f52699078602085d7010630f44a88b2718ae317c2ac82490f0a271c33e8365081a10e20bdc035000e35a41b8872903ae05ec5db41d78c861c1a0bdc26f006a35a439a88a7103a2284793809f039607dc0bd843c836b312c0d5c083012219c4365872d05722294804408381062edc0488083035600d41228735113a218c8a088c9177a27fc63041ab989a02440d5808311920ae41b881a126ad020e04181ab989a54640484083810631420d0c5611ce5020e0418c4d086e001c7c3889b1e5e227443c8743034206ac4578c4b0b6650d484f8919078e320a0d5c437000e3e1c44d8f2f113a21e443184012026312c8a09435048a00d41e3819f269906863a181a10802404c46289c283433e1c44e8863012222bc2d981d91896461c8a0847b048a0f9401a408381220ae44c08401115e3cc433d94ef189a020c9cd800481070dc46b4819501064cbc01a41118e1604420c0c5a5000905e668680048123105c0bc85f70572105c0c0809125f6065641384f68303029439a889d10c600d4ae5865a82f710040d54135826a0b4c0934177818614120b8c02717f105b60cf82c5084a0fec91988292061053e9aa856104524cda0a2c5ad000904fe7678ecb0b3238b209ac131026a12dc6cc8e8105ae3ada09aceb51b220b5c73f41319d763a1c16b8da0824f39ac72e84b71cc5047e5fe82ad0ad608d208bc6770bc60f0c8bf860f022d046e2a0801c819f1c74a514099a0fa049c902403f802a005c2fa401d807e0074122801916b9025629285a2803b007404a866f007e006404c80cf2696026e24894d70135033e00e90410129026e911812503f102663e3801c812b09b400e403f8076007615c801d17b22e0404a803f036a06045754095836a00fc9ad801906da057400d81b503521c4439988a30f16226c40288a7103a31b40c88975193e0d848308f230fae0514201853d0a860f7a035d32d046900fe6518b81003a0064203806b06c2033c93e91ef2262226c453815f1e5e20148f78fd5007e0d84388914b103a49f4a0a8407115e44b4177900f1ec2148418181d50c3209e406e825b072a437a00ec1b926aa007404a91ef03722e0204ac30d0132025408c90b72332026a067cf871725026e2b08035024204fa04cc09518b2007401a82451faa06e45204095810206e465188c90372327c00d81b90486311c4818f8711461e2c370915d0cf632741ce8c9a803b0c340c84005803a0012023d2110a95007634c80470132057404a801d032a30fc186801b16ea319c0a0809b0a7e086c643409b8132007404a830d07d2086c0b84099803a162c4fc409391a6006a023c01d23a600160028bcc80170bdc455400580324c64002858b00390016049800516ea002c0238093003a32042db8c870662261c259857d1909024e023824d0016024c64384b316ea00744b085f70935024e00e85190d3102161b084070ff9011e023800b0e8627e421b801d1902319c4ad808516ea04d41b08141227e161c44888c3100e202c3c788090036092412785bb0b7a1fec41988bb10323de493a843d0876046c1ee813102ca0cdc11b84970981021600e84370d3233bc24d804795be27e42fb8005003a16dc34c8677008e161c0ca801b0a9600740428c670f6205046ff873b0e81011e002937c8017011c00e800b19161db48e68ade808f011c005c01d1916002c6404047859e1a64052801d19161db42914005808e0014042c01d190e537c56f4047812a006c3d886cb096a152c00e83d71dc500160238005010a) (ReplayFast.packedGroup 6 0x1dbc00c803b2a3200e439384310f664c7c215837101ae4aa441d83f9014a372436b80f30b3e021c6c0823d0e0e00fc97282750ca6545a01cd5190076005c3b781c1009a029404d824102d2024400a802b06ee00e40db8101014210bc0fe83f88143005c3b78169004605d436e81ff002a028401c86c103820aec6c08fcd01de006c06f9019041602c49ee80988203029400b876f0dae03a41fe87630b3e03ca04dd51900760134052801703821dbc00c86ff0e3e56243d9803529fa03a4aa683f7005608c421693c50e3e005c37e8d810036501c80c857300a6414c0808c270dba0aca01dd5190076031c05994eb0076042c3df80a50ede4c2404d410b807610bc05c86df0dba09cc0ba90010dfe17143af809a82031bf40c240e9885e03147b781ef23a100ee3b78019007602ec06486af048210b437e86fb200253fc2e49211021654642688345064a03a44e782c7008a586a074c2410df61f2ca8c86fd0d5e10b400c8325058e2884156403ba9fa03a40809519007504063df903d01ea3ef2074c76f0836030c8d58399068d00ee01d94fd014a3a4c6c08f9100c209cc12b80b7020203a45414101814a005c0748101295629aa080c5b70032029400b85dd055a421c09088bd095a16dc00c93dd0ede1c7c52d873d1f5a006c9b7820b07160b4c53f843f138a459c4d640e98b6e1c7c3b7873d0032029400b80e9000a24e415640e98e3e00642c880e881e7069c79587c281d3006c156811f117a296c7d684ad034e06b201dd4fd1b02005c00c80ef21363ef4a1d901b04ae046c01a8daf2b0e001426e803a81cf00440118019055a1ecc13a40d59d363a542cc8e28817f060c2b940b185aa0b4a048c23d02d1013600b81c10ede1d7437d85f302d100e600b86732696581a00bc80d08361dbc3538017009a00e433a86e4809b19cc3724039a9fa005c40682710d4e1b9c01c922f177100e63538725231a301c35380170dce46344068039009a149c3b7820300320eb414b8319014a02441f592530b461c9435380170dce1dbc10194f1045e4634a1d80e907a6006c16a82d3041615c421f8e6f1c96399c32289bc8123005c3b7820300c3029404c404d8d4e005c373880d04e2463400c8659009a0f4c01c894105660ac452d82310f9247e40a3404d8dce2ee418f84cd23fd00e60858060802f53f400b812d231a09c401c401784e24634a7e80170073170c7f9401781620352005d519012200e433a80171ad210a400588ab06a60d04352866709d20352005c0392b92005c1b883fd1ad20bdc19e80bf009a4264005909f034a13ac43f400bab9200e400b8d6905ee0cf4026900506e20ff421488c9001610043db821324c2051c1b783af0011005e01c95c9119227dca068465011202fc908816d074e005c27640bfa57a0cf200bc88d017e1caca0680170ac611a427592cf1f6a1974080836b07523b9a072c59101a900e604c82c502b9002e1a680e5001610ac0b5800b0856039489a82f70071002e46480e7001503960f388c9043e03cc072406d83f601b2005c14503ce2324005821f01cb0394455817b0121002e0a2800b06461b9a005c14503ce2324005822101ca05ac0bdc76f05c105ae4558038801744d4464820d2a3227dc005815daa3200e20a2c1e7119203cc1108189028a0c7c158414583ce03cc464821f2a3244d482586751f7a00e416286668123026401cc0390676035201cc15d1192024401c80d523c242442c49045028a0fb40a08e0282bb0dc40d080d4829f1de48e6414da1220012001c0031941051e001818e828b000c506412d800604b208dc003195104360018cb68203000c83e40d580064d7a04dc0032675026600192668123000c63a408380062d9201ec003187500ee0018c4e8073000c5c44035800632ba003c00317362e7433f8b9e8007001c01a8083013600e401d800311b24772001c72d0916163ca7e848b0236091439a889d0ff605ac1c0803907aa04349fb800701324b5c6c4803b221e05741b28387003619cca46839b04b2522c0018f27281205347fe8e03007a395c9dc8f911d9a3ccc03b8bc6807b06c4080814680771cd444e87fb048a001c00c81190cd500e60a7811b06e2001c01a825904d600e498f842b0e4e3c9c38390a111a2236201cc0071f3a053c08d837100061cd406a803b0b5a00142b087e3007a001c01a88a30f1600e40488a99153a56c45f14039848a00ec0a7811b0e6a228c3c5889d0fda001c001801900720c2c51940d5807a001c01a82450076053c39a88a30f1622743f68003149a29c4537830b06624ed4536403d807a1cd401d8007006a091444e87fb0b620e1c453881d00062edc9908c4c807b001c01a8245029e02642d8803c8077053c04c80d502f6046c2f2814529ae19bc1438f272bea1c9c086803b0e5a35fc002837309d65024947858e82f7053c04c8007003200d412282590d1e44f40b586870d6a488a0b5c0071355035604c8007003200ecacd848b04b209ac34790b70b12035208dc0030235053e041809b800e4cda04cc007010600d413293368103169c0024065a402001200ec5610009001e003801d00ca020439380990076535c2f2828704b23c9cafa409981064d54003872d00ca02641c88e8b23d6000ca3f801d04aa56b433880810332026c84f85c30eaa3d141ed8263042d)) (q (ReplayFast.packedGroup 6 0x469c2c3817f025201cc04c41458d8603060a280028133000c2c380931e4206ec04c80c083330154050417780060fa4001858723a645b42c587752ac6308c895854b27ee05d60408eda82bb000c0b5917e829f50ac50741439c26035c70b413f83760872026c04d063504ee05585b504b904d67908120825300740dd821502f20284183811b818a3e32086c0ab020103963ea813b00e503062b681bb02ea060204fc0d711ae371a04cc13f01861652041c59501ae3b6471785991da9020609a8d2480ff1c0c37f86370a663f7203dc0a1272a0202029c0550101013606092ba807f0d8438b8f82807b005c77f40359c763c542cc8f0e806339a473285991c45000e04c8003014a0394a7e800b80aa00744ee80550016094c49d88ac803f22fcaab400b80a601ec0504007a8fe015400e80a104a6277403d944c8007001c001803526e5000e0038003085e10b420d80310eb251fc3a0800b006a3dfc0e392f7038a0bb401b81250b1e0ff429685310d161214a05400b8062001c001842f003e1f5402a800a803f0394030400b800e106ca3f842d20e210bc0058641003e1f54065801d01d6028428692a5079500de04482b6806303940a64003800e05dc6f58037057a000c172803d0062001c072805500c2199201ec6ff006a0fe2018c0070ece01343b54003806e0af415a8deb0016001c00c8031003e000c01e80e500aa0fe4382835f0dfe0204050876500c201dc26d873f019641ec04e887b05f607241ad837e807b00dc15a801f0006002c2eb8019006219ec324887b007e01542d68083076e00f201fc04d001600dc15e8deb0c82001c1fc86ff0ece00fc07280770e821af417682eb038e0844075869080cb0bb40e3404d800e1d5401a83f90e0a0394040403787f600d607280548017001c09c8034800f002c0ae801f0006002c01a85d701ca01540868065258a2dc403f8401013e065405085b3025e155c3828053009a1d341fe868b056a00dc91e803106c2001a04fc07f01ca01540329233011e40c4296817880ff0194005803501ca01540868deb07f21c14050808100fe136c2d9929f0235019607280550ef21d0403283fb07f20bb438281c701420204296921c80cb002c0728055021a100404f82c105da0fbc0e381c9035e079c03281950142173c029804d0251019601a84db264e046c39492cf272a13bc0328129a84604a47a6409f880200d402a83fd0e0a1bfc38183710142020426d92a500da3e84993831f0c7e046a005c0e500aa0b1423895ad07f6023c04d800b04021de203fc92f246601fc0508081254a496c29694f10f8901b61fe83fb03ea439200fc01f00da053c00f80e500aa06648e6812f028614b4050870500a601341fc86ef0d16112c224809f0bf5050e0cc8055125e48cc09780cb0c3640c490e820f0e0a1c0c1bc837707f64bdc17480a128c2050a00fc0e5003d067e33b82fb013e0bd4160874105a208cc2dc417582ea3b7a00fc0190062007c01a8055239a066403080770eb21d543a88deb07f60fe415a82bd0e0a0d7c38180cb0142027426d92a50a1a072469481430232046c12283850bba464a0ccc055032a0194040808f0e0211d433b868b0dde4ea4309419580aa00120c7c107257506369e08080821f4f040ab810f0e0d062615f8e8701ae3a020c2cd451a7e33fa0c1ce6b1cc6035c684417b9baa370c3668dda82eb3b842cc8e3282db1db493f93e5007e03143ea416b8ad6178c390870709121244a7e8d0082d3122c2a5414787d244aa0a2c5870a9504d606b8ee2825b07a43ea41278a4e1f52090c01d0301042e28680a08037130c00d4101897e006a079c4c5003503a6263801a81cf12dc00d40df8972006a06bc4bb0035030e25e801a816311f400d40ab8932006a054c59109e500162d48004814316ac002409b89d20012043c1a3000901ee275800480f3139400240778b8a0012030c5c30009016e0d2800480ab067c00240538ace0012026c569000900ae11c802a807f0024805403b8b6e013201cc00904d100b602d805480570a1411d402380120ffa00bc48100350056105801a8013546400480390e3e008a004c039077600243b786ed06b21b8c05294fd213600fc2e28918801300e41dd800906ee0c443b7801700761c1404880a5002a03a4015873d089e00b405580530db21d8c03091571fe501862e1891880a7039c1c986e6805b00ac9ee94e500721dbc015873d24161ab415282a7077602943c3800906ee0c440748379002a113c9ee801700761c14048909b00e201e401695bd003602c43e08127254235bc3658e491c7e39ac726892d1ccd00ae01c80238776018200ac0c30411002601c83bb00120c4401d80170ede05a412080a500321ecc769831b01820fdc079955f1fe6032c373876103b21694704828900e22ff41e54009801219cc9a540098056008c00a8241007600e41dd80a5002e1dbc00486e70d5a02a403d808700ee01e4075801b203212b48d580530e7a0a9409a408781ee5454061844e80a701dc07591ab00a501ee01f81db21350026011803b00720eec05280170ede0d641ab803f051200241538f8900a601ec00d9019051d002601383cb20320134004858920720fb40c6404d8b0e406201fc76f0ec61d9c217909a807700e41dd80a50ede1c9c21592a91076372421a4039802e) (q (ReplayFast.packedGroup 6 0x206049802b04ca0a242f484b1031a0ac2037c02b012607f414494cf0146442c0778651042e4264771803d057e0adc154402b812601bc0d0802b269618541898069013e5322015c0690342024c037873f03561bec30893f70512152c77181fd007a04cca6485710056020415b827681eb03d4a8a414584b21cfc0ae409f852602d4611409381260afc0348093140a00640348093138a06840a68a0713de27242ea80ab22ce051c4dc409380d206840dd8743029a051410a8135096206c4040857102fe024a040cee3034201a410a84b10e8605a4143809f0102098c120885505763b02120d1c31a321d146934081834212c403481db0482008c37e83590ae611ec6118081056506c603481a103c9051672b8069034236ac160905303761d0c79e811100e6010c1628d531b4e38040d881cb02890b166d582c120a6057c6e642779bfa09dc72842c1829a01a40d08dab01463b8c76d82b78342039c7018e571da2057c2b88dcc84ef057c6e3425b84ee002463941bb83fa068401e414783b619d40a341a38012152a07ac0f50375053603481fd034200f4139814d0346096c701854b1dc60afc0a08277845a30da12dc1a1170237342b88ed1002e2d6a0d1c1a10032064408c81a31392047451f8e0302c23494021825a834709cc15f81fd034200f400c8191034601cc7e78141053a38020d1c71706c204640888e030282057c0e48085080e09147c182772991053600c819104e62e1c0d18a0b18e60adc1b0925d0282230ca0b8a850b66053215fc0690342152c0998ee2857b0ae401e42bb81ce3b6a15cc4df0d0a479215bc1a3080e2e1a015c02b27d10ace7648c231a390aa676c8edd0e8a3b0a09ac21702690a8e79090e903010a8606392ba853b16d401e416d98de10744f840c381863bfa028c5310e0a4dd2001c16d000500ee01d8002800f01440034117822e000a14cc051089d018e0288062851f01445dd42898b6e000a0f6c1ed000501be037800283cb01440f2428780a251da142c0510ca909fe028866884fb01442c0800284f7146c00142758bda000a139c659000509c6241800280af015c00141e380a2078a137c051067109b602882d28067000c028803284d7000c02884e68057014401542698642000a0b7c05102dd098e02883b484bf014415440398072000a12ec3bf0005096e02884a284b34564001425780a2284a102c20500050956028840e84a701448e5424780a21baa121c05113ed09067c48002847b014439b423b9686000a11cc0512a4108de0288a7e846b5174001423380a20f42118d55d000508be81f8002845751c4001422980a245ca110c0512391087e028947e843b0144a26421b80a243e210bc05128190856028942284270144a0e4211a4da000a107c0511bbd08360288cee841701447b8420980a24322101d2d900050806928800283ff49fc00141fda34e000a0fdcf73000507e63b6800283eb1ce400141ef8e46000a0f3c7210005078638f800283b71dcc00141c980a22f120e1c051176d07060288be4837f01445ec41bb80a20d720dcc051044106de028821c836b01444eb41af80a227520d6c05117e106ae39e8002834f014455e41a580a22afa0d1c05117bd067e39d8002831b01444f2417d80060a9416f416980a2276209fc051027d04d602888b08263000c1eb83eb02fa494c0c6411b81561a1478b410d85fe40d2064c131146101d606380b70192149c03a410ba0be04d2074c051000e0292036cb4f00050196028801d00aa0534050811b00da14b490e8064807b000c01e85b71946068c0018019032200f485880030b6e328c3b9860125062bd2034c58b000500f60289335007a31442d6801d000e0154085814c807b01a46518cb50a96154401e8c5080d301a423d8881266a01a423d81be80d34cd403481bf132e1702034c051266a32d45f1899700d20c9c1988af504ca067a034c003196a15440b48c770daa2224418810d020203a465580690e425774040829b1d75068e00b8c508343161c001417787ae000a0b5d2e50005054e4548db2828f000c32c8d2b1db505162da8a7280a3000c1f4805081a705ac0014099986205940bd405180a202640a2917501a6000a0a2c00300a2162c0a28f3d0b0e152c00192e5028d051600191d3000601442b880990b0e0c3421b814523021c7c6e69331023a0b6a0a2c1450006014442a858b013230e486c87750e7a545437f844720fe0fe20a3c00321b2051a0a2c0030b16161c04c805121b24fdc2b893ad026626bc0a28a070156132a0a2cdd11b2e06c472f412b845a2bc203acfbd0241014600183e902ee32e400191810dfa161c2c5835500a2204c2b940518006460437e857300060d0c8c086ff23a6051476983e921b202642c3830d0b16138403a831302560144a0481531f8505de00191810dfa0fa486c80990b0e162c7a884b102ee3eec1ab854f0b1a024a0bbc0030b16026461c91810dfa43641f491d30b0e1634a8a4145800643641f491d30132162c3ba834921aa2634840412981b6053c78a409980060fa404c40ed81da34cc0738d3a81873c1c06f8d42806b061477e80c3006903b606180d71df50266001814502ee1dd439e86fd0ae604dc3a0916d0b0e162c04c845508b203b487181c707e6034c0498de701490266001814502ee1dd439e86fd0ae6) (ReplayFast.packedGroup 6 0x51c09f8817112615dc040403f805a0d8434b80cf080e3d842f7803f100e20243fd881925a210ec0d9806e819f00b40d080f30baa0d8434686850e2619ec0e480ab0c4621d43c783a3019e03fc0368069035d03fe20081ad22420692079d3d5005b03cc01681be81e700b4342868d051206b433d80f30ff22014855836100d206d40e4839b0c2e19ec89f8141019e46943a2861d1c26494c8df40f38afa4b42016c6170e8600b414480f325a209147e482b881e70d843fc835b100a05147b0402d81e60d8434686950d0a1a5c389867b0276017430c827901fe51540a2835b10e24b447bc824b029a46cc0a8857703be040c016855f029105468d985770b66155c92e8a750b26014a0a6c0f30cf61c4c34b86850d2a1a3409d814506b64b44125805d0c3209e407f945506c221c408185571ef20c9c197814d1c3e16cc0ef85770b260da414880530302116c92e8a8f151a026c48981db0dc905360e88fd7072a0f720a2c7130d2e1a54079805d0c3209e407f9455080e206445a843d0876486c19781d506c205147bc87f90f0a15dc2c98396828b057c0d983de81ff101c1b088070f1e20243fd8893117620649688f7901fe486c21e843b04960754197832906d221642ad855f0b7d04ee203836109aa3d8401f884f101216cc40c843b064e06cc64f837b03b61b9433681d9151a31542d6819481e71a34342867b01e604ec0e0822f034d04ee14481ad2a260692079c67b0d0a1a3409d80f2827f10f40a2843a82770d8434686950d0a1a5c389867b027604fa0a3ce1f028a46ca09dc289080e01a411789bb11ee04ea09fc40700d204fc0a39513137e23f409d414780d2101c4ce813b142904fe0348407143e269409dc143227d03ce0798c7f15ba544c63d40f3851208bc56b408183921c4c20393d50baa0d8434686950d0a1a5c33d813f00ba18740a19455010210ec40b88190ff6224c41883830aae051c09d81db023205841178adb0cda1b8c268853901e5051e63f8add010b19c4049874081031a540e48713080e4f5434b8685027e01740a19455028a387c1b0843d102e1fec1c185d511260204042414583a2074a0a1c78f101222ec40c874b087a059c21d413f8baa0d842038713007e0e8c42781d51016202443988190c4610ec02f81d282770a240ed81c900d2006411789c513ea27c44da866d049a1b94193931c800305f400041318262000209ac189000104be14c8000825709d400040f587560002077d567000103b6118800081bb05cc00040c3853e000205dc187000102e60fa8000815f0a9c00040ad8536000204fc2a50001027614b80008127067c000405983ce3d9202bc4d90025002e000818b001606da028cdd519da035c6e940339d22363c73d8c211d65002e00081a10316085404f81e703ca002c0288057006604fc0bf803c806700cc2b940518002062c10a816903d209f41e587d51e4201440cc400b8002062c0058215254215ac02c81e90faa066202cc001031608540d0856b00164a8404f94e3203215c4056819f03ce060402c826b04ba03c40ff816f013a082c1f883f31e860bca02cc0010316085414381e510aa41dc04f91eb29c615c40bb8ce303ce04d43628e470c7233f414d802f015e01640a7809318e501660478f191dee351402c8dd6815f0a740478f19286e4afc77b80599d7a3c2c0ee816100b102b6000819f242100a60148f1480af00040c581e3008600f60138012801700040c58215033e56b401e826b015a02bc005403d800207dc0cf818b013e068400095ad02ee00640c8803d0436002c05c80bb080e2e04a838056817300040bb80b9017716b40e140b9887a16b440c8b5b13ce30dc4258f68815b09743ea822a813f0004a95829904ea0292049c17b011e0584618408f828633da045c6bb0a62080a012c1f90049020e0bb8000810314842bb81df01fe218c12782490b2624f42df84610516215a037c5d50102092412780dd00de09341b087170106017402f914b101621cc311408381ba02040ea8361043202b48fb87d1116622d410387fb10121272037c1d506c21c5c2909275116622d43fd889310123de4a2a815f00dd02062ea840706c21c5c7be921b11861d3470f8249049e22cc0e880dd0ff63de47eb806f872a1f3c103406383f2056a012c0e503fd004e07680c2800307f400040118a52080a000c0690022004c14692ef002600441468063004a0abc4a0800100de0ee41d985eb03d6344a000c2730026006405c81f102a2091c10294e119b21294000406f802607bc1de95331a5d018e0ce8012804b0684012402b839228944f74025802201a4009801904ce0814000401180d20042010c12b159d00460d0801302d6152c771802b0bee004c0f7801908f2018c000806f011600440108025011e099c8ce8082805700ac04081a100560a2415e827a8103004c0f78fc920820dc4af7402b834200ac4678223002500ae01e802b002607bc00c847900c601bc00080110042009405780b9017602f41338957233a46440dc813a80df004c00c817901160002031c013003204bc000402b802600644cc81a10001004e03480128053061406b8f051e16166471c40279e4241dc002c0350009004e01581570052004c0138159018a08d4031402b8342024c0a28069012600ac132828900de02040ba860701e9)))) (q (q (ReplayFast.packedGroup 6 0x30c02392110c2e007c16a8020803f3aac75c8e85105a3a5a009c09300d2068400e80732422011c0a7813304be3bca007c0930006079c03481a10336001c38181eb003a01cc023800b20ee15c431d80c3087e053c03740078006079c034820d001600140eb8571205e3412001c0690342000c00780af000d003e002869c800f000c0d0809f0086004c25880070126003c015828f0e3202ac7408d991d6e0b5c136863305e64a0c11c82b5046619f44d4400f8006068404f8043002612c400580931cd6398c7268e3f1ade039c72e8c23018602d47248023001e308473780ab04b61b1a00ac09f0086002c7358e631c9a38fc6b78e2700be039c28880e11cba15c461180830186054c05991a91c923ffc3ea82ff0f3e073c14140138342000c00280b700d200fa003c1a10006001c034800b00863452003c21f003a001403480030ae602e40d080bf008a038c08380b3016e1f54003802500720fc4adf4007800a024c0d08003017e02cc00e80b70faa15cc022806901c6030c04180a3013e006402580af2422194410b8007238209bc019400781020072001c005000e068400c80690172000c85c823b280e3c849fb84af222243a4258837906e200d406382430bd24aec1fa81a90ae611dc02580a5059e020474d8ead185e368c6a283050229000e0d08069000e002c00a80570ae2000c039806f029e10fc07780f503d60fe2001c01500ae02e40098069000e0014049808301220df402d802d003e02cc217805303f6000c089823d023d016e0d0801500ae15c4005843f030602e40098069000a1244a3d91390266016c015828f01563c1a02dc20d0439007e0098069010602e4049837d000a024400a8057000e00b43ea80b7003e014e2b8800b01261d0427d81cb112e0ab2016c1a1002601a404180b901260df400a80570ae2002c21f808f08f601bc1018a0b0cf604cc783857b02d90056060801380d20684049921100a600b4003800900e6002c0f58013002a39b402ac295029d014e00c8069012d00b6003800900e6068401694071e424fdc01a402d80d2001c00480730342002c00980150306172c7368e670b32389a00ac007001201cc0499211034200ac147829d01563c2a009c093242200240d0800700160052003c1a1000e048400e8013005a00de029801900d21384049803709dd014e00280930ae64acc01bd0c70a9500b6034800702424694005801d02f207ac02b8571087e47a2009c019000e04848d28179003a002c03a80790136084402b8183278a01a42b8823303d600ac114828f087e04cc08d4007803a002c009853100ea018429a81a1030601a40158229051e02ac0038f0c80270074002802d014200dc84c85cf03e606848d2854d0026007c03692a0806f0074004808300d2494c00f402d803a016c04385cf03c200240418063003f068487480690016152c0c1801300560a3c2b8843f015604cc783401d80160014049874100a603a402a8065038e007c03b8061006d002e00280930016007409780690342085402384b1002615c4016805300aa084a016c12f04fe001403482150172024c3a0801d001604b4016808301e2024401c82ad027219bc035402d825e024c0d08047003a002c0348215096204b403780130ae2094c9089403029e0a74639822d024500760d080eb000a05fc0168572800b024c37e87050ad601a40d0856d000a002c09790b9041e011c0cb822100ad00160d0801900d200742b5807100fa02ec00280950029001605d807d003a1bf40388073034215942b5870500ae3c849ba82a1000902ee03e801d00e201cc049856d034201a4908804704a604a4042c43f026501f62b681a100d2010c0e5848c80e3024c37e856d034201a400e87010012020c1be80bb010a010c04f80c3015e18ec06781cb00e2562c05b821102a601f40178011146e385c7358e991e0e368475d8dd501923c3c07d81d101a20a3c13c810c8023049c00840cf8dfa02ec04180850186024c0d08069013e02bc021837d001215b4382875f03da10bc0a98a370a9e385c74c80c907423bd2038c7010dfa02ec061863b013e53f400e80250faa10b401c80cb01b201c479340bb8dfa0684382823b01164dd2042c009034215ac2a58012810316b4a01401580e60054015829d1e163c0406f8d4480bb0074790805d024101be78a8d4501ae3c2a014c073005206140b2814e80bb14c47908192807f308c05f402d8176308a00dc2d504d9001e0d080070036020c342802d0d1a2e6433d90ab0cde1794935860f00361a343428b990cf620ac16486170e8600fc12a8882800f006c0418685005a1a345cc8b8f000e0214559403f8b622d8a003c01b0baa020c342802d12fa1a345cc8069139a185c8a48def023a21244418b6f01561c54003402d80321a34016806d167500b633d822f0512020c034801b0d1a01b44e58b8d21fe2ac48a4811d014a291200dc1bd005a00fc30e805d019e155c2ea8617039215642ad855d01ba11ec49e808110d221ac12782c3106a200c3c98f7903420a8c00d806f026246b206ec5590aae0e6c42885730ff203740d08f2f0546384c1d085771f09033e2ea83610e2652fc4498fa90ff2212423d8f790232044438a81c8810327ec968406f820243dc00d405d807e0174079802d0baa0d8434a86850d2e1c4c203814328aa) (ReplayFast.packedGroup 5 0x42bc2f591970cc201440c185cf229e00a4090401b80060684138812b0631005e00280070ae6000c0f3806b0c1603b2008c005000e15cc00680030342079c005801723d6538c00a80130bd6060c31d80ad0021005e0698002802b003c04993ce8027000c0f3801480230004034801a801f00340078289000e0004049800303ce01a40d08019001600142b9928323d64064a71801100261b9c35486ab0b46032c07b80158092030cb0940138006068413480010db202b431c957f009a042a008c093000601a400681a105120014003857323d6055413480090002006400586ed0dc602bc35485a30b9e4a8421f8c6300dd003e0008093001e4a0c8ba400f800e00142b9400d8182000c004946f0342006413481d902420004abc4007800201a40d080190ae2001c9408045001a015c0078011031e004ca3780370241004e0d085710002006403480072502011400681a300ad004600081a1003201a40039281008a15c400693c700ad003e000801900d2001c94080450ae2003402b80c7031e01d2006c00703420064000806909c23c8425590210242031c0c740078126000c0f38069034200140078379021217ac89192830a96003405b8813000d003604980050006079c0078379021217ac89181a10032000403484e100f602a4941854b07fa1d0417382b50bc6041407c85710232168c02b8813018602cc31c87d50cf60054000800300d2068400c8617046e08e49fa8261089a03546f8887b008202c4112835b266200347bc8fa70501003e0d0801900d200042b8813d008a003c2d180570a96024c3a0800303ce001494186d70cda53c4891400f8002000c03481a1003204f402284e1018e001c80f8075002214a4a7880830411001e00181a10032000403484e10ae2015c790808b204200d402e4001801600040e28125001d0006049800303ce01a400080c704ae06841068047003a002c002819b000e01fc1f880c3004a039400785730396013c9b584a900aa01ba007c093000601a40d08019000e000403f80c306ee011c09b8571050a12a402b40018006079c00e8001001e066c0cb800707e20092007c00101260684023801d0e8201a400581c525ee071c071857100ae009c3ea80b3085e0944823400181260684023801d00d2002c0398001038a4bdc07185710079000600e807300d20064005800503d6066c003837107e20fd400785730096004c000801707b239b200bc0930342011c02b8f21003a4844005829d280631cc4008d55045a058c1c440018126000c0d0801d00e6011c9088001003e0a74a018c6d18e6005c1168efe803f000c057809f05e6029432080930342)) (q (ReplayFast.packedGroup 4 0x1a40d0800b0a9e015c0c1847b037a08cc00891cd2b5a41cc11b823900ce005415a8013089a093c33d956f0d061a0404c83b0802b003c00181a1001a153c02b80b300020044839950b05e602747ee40138002003c00580930342060c03480572b5a08e48e682370e8211ec15a82eb089a3a1c36681348023003c00580030342079c006854f030606f402b847b01660314003800100d200142a9801704da0b5411f801b059a08dc2f58661049a1804afa810f0295003e00680b3000e01a40d080050b09003600380030342079c0028573002254b423380bd001a57742488d010c5500360018069034200140038573002254b405b8c230002022c233810b23be3c84007800d001647ac2498155257600bc00980311baa036c07e814f1c79004e00380690342002c0424011800a001c2b9847b001e00340008093000601a40d0800b00220224021940f009e41cc08b8183059e56b4178817129a633f4066823704720554100808f087e33cc33d81d1026611348628f071d0e3aec113851705f9004600280070ae611ec007800d0002024c03481a10032002c00882cf239a56b48f594e302aa004c21f8183138a04cc015823704723c1c70b8a310bae15fc2bc82aa802300140038573001a000c0f380690342002c00b8011011a006c8f580150026) (q (ReplayFast.packedGroup 2 0x2b402c8fdd269d0016007800d018e000400180690342002c002800904d24f1c02b8183254200ac0c98121053a01ba003c0070022000c0d082690512003c00680b30002079c034800b000a4f1c0538057030600ec26b826d06220b52008c00d0166024c0d08675287d001e007800d039a02cc00380010126) (ReplayFast.packedGroup 0 0x1a1003201a4000800d018e168c00680c7018a000c0498007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34145 : (runProg 6 (evenMask 217) (s34145,get4 s34145 0) p34145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h94 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,Z4881,Z772,Z772⟩,⟨Z1553,(R Z5662 u102 102),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7254 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5037 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1724,(R (R Z5817 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2828,(R (R Z7550 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),Z4268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5315,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1933 46),Z6780,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2961 121),(R (R Z7815 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4657 u48 48) u112 112),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5488 u48 48) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z6993 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z809 u112 112),Z4899,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1586,Z5695,Z1586,Z1586⟩,⟨(R Z2635 u52 52),Z7300,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R u84 Z1007 84),Z5056,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R (R Z5841 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2853,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u106 Z470 106),Z4359,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u71 Z1174 71),(R (R (R Z5366 u48 48) u102 102) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z6843 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u93 Z637 93),Z4691,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1358,(R Z5587 u102 102),Z1358,Z1358⟩,⟨Z2336,(R (R Z7029 u52 52) u116 116),Z2336,Z2336⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5727 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z7416,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),Z3998,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1054 93),Z5245,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1840 u44 44),Z5859,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2873,(R Z7733 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z503,(R Z4524 u102 102),Z503,Z503⟩,⟨Z1212,(R (R Z5402 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2046,Z6875,Z2046,Z2046⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z689,Z4782,Z689,Z689⟩,⟨Z1390,(R Z5607 u102 102),Z1390,Z1390⟩,⟨(R Z2425 u48 48),(R Z7108 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z4998,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1668 1),(R Z5747 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2764,Z7471,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4095 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5286,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,⟨Z2924,(R Z7760 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z548,(R (R Z4624 u48 48) u112 112),Z548,Z548⟩,⟨(R u57 Z1239 57),(R Z5460 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6926,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3257⟩,⟨⟨(R u7 Z725 7),Z4846,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1434 84),(R (R Z5636 u48 48) u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2524 57),(R Z7192 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z781 u48 48),(R (R Z4885 u48 48) u112 112),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1562,Z5682,Z1562,Z1562⟩,⟨Z2596,Z7266,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5041 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1746 106),(R (R Z5821 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2833,(R (R Z7576 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4286 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z5340,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z1942 46),(R (R Z6791 u52 52) u116 116),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3018,Z7826,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4662 u48 48) u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1316,(R (R Z5492 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R Z4926 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u93 Z1591 93),Z5701,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2652,(R (R Z7330 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1017 84),(R (R Z5201 u48 48) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1803,(R (R Z5845 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2857,(R (R Z7676 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z477,(R (R Z4443 u48 48) u112 112),Z477,Z477⟩,⟨Z1184,(R Z5382 u107 107),Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z6849,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z652,Z4729,Z652,Z652⟩,⟨Z1368,Z5593,Z1368,Z1368⟩,⟨(R (R Z2345 u110 110) u125 125),Z7048,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z4964,Z873,Z873⟩,⟨Z1641,(R (R (R Z5733 u48 48) u102 102) u112 112),Z1641,Z1641⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7421 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4022 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1064 93),Z5256,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 Z1846 108),Z5863,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2877,(R Z7741 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z515,(R (R (R Z4528 u48 48) u102 102) u112 112),Z515,Z515⟩,⟨(R u84 Z1219 84),Z5435,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2075,(R (R Z6883 u52 52) u116 116),Z2075,Z2075⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4806 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1421,(R Z5623 u107 107),Z1421,Z1421⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7132 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨(R u84 Z905 84),(R (R (R Z5005 u48 48) u102 102) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R Z5791 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2770 u125 125),Z7480,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨Z1911,(R Z6738 u28 28),Z1911,Z1911⟩,⟨Z2928,(R Z7767 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4633,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),(R Z5473 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6939,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z740 71),(R Z4853 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1438 84),Z5642,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2542 121),(R (R Z7200 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,Z4889,Z795,Z795⟩,⟨(R Z1574 u29 29),(R (R Z5687 u48 48) u112 112),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7275,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨Z961,Z5045,Z961,Z961⟩,⟨(R u106 Z1758 106),Z5825,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2838,(R (R Z7603 u52 52) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),Z4321,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z5351,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R (R Z6827 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R (R Z7840 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R (R Z4667 u48 48) u112 112),Z599,Z599⟩,⟨(R (R Z1336 u94 94) u122 122),Z5497,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2295,(R (R Z7014 u52 52) u116 116),Z2295,Z2295⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,Z5706,Z1597,Z1597⟩,⟨Z2658,(R Z7356 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5218,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1816 u107 107),(R (R Z5849 u48 48) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2862,Z7702,Z2862,Z2862⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4485 u48 48) u112 112),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1197,Z5391,Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6858,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z663,Z4745,Z663,Z663⟩,⟨Z1376,Z5597,Z1376,Z1376⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7063,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),Z4985,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1653 u94 94),(R (R (R Z5737 u48 48) u102 102) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2746,(R Z7446 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z336 7),Z4030,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5266 u102 102),Z1077,Z1077⟩,⟨(R u108 Z1855 108),Z5869,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z531,(R Z4549 u102 102),Z531,Z531⟩,⟨Z1223,(R (R Z5447 u48 48) u112 112),Z1223,Z1223⟩,⟨(R (R Z2080 u102 102) u112 112),Z6902,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3243⟩,⟨⟨(R u7 Z710 7),Z4812,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1426,Z5627,Z1426,Z1426⟩,⟨(R Z2453 u107 107),Z7153,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3787,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z909,(R Z5011 u102 102),Z909,Z909⟩,⟨(R u65 Z1700 65),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2807 126),(R (R Z7510 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4226 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1121,(R (R Z5295 u48 48) u112 112),Z1121,Z1121⟩,⟨(R Z1921 u102 102),(R Z6754 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2941 57),(R (R Z7780 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z574,Z4640,Z574,Z574⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5479 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6957 u52 52) u116 116),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z748 71),(R Z4870 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1485 93),Z5647,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2550 121),(R (R Z7225 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z805,Z4894,Z805,Z805⟩,⟨(R u93 Z1582 93),(R (R Z5691 u48 48) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2626,(R (R Z7290 u52 52) u116 116),Z2626,Z2626⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨(R u84 Z999 84),Z5050,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,Z5835,Z1773,Z1773⟩,⟨Z2848,(R (R Z7625 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨Z440,(R (R Z4341 u48 48) u112 112),Z440,Z440⟩,⟨(R u71 Z1167 71),Z5360,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z6839 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R (R Z7852 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z629,Z4676,Z629,Z629⟩,⟨(R (R Z1340 u94 94) u122 122),Z5503,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2310,(R (R Z7020 u52 52) u116 116),Z2310,Z2310⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R Z4945 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,(R (R Z5720 u102 102) u107 107),Z1614,Z1614⟩,⟨(R Z2662 u116 116),(R (R Z7381 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,Z5239,Z1046,Z1046⟩,⟨Z1822,Z5853,Z1822,Z1822⟩,⟨Z2866,Z7724,Z2866,Z2866⟩⟩,⟨⟨(R u106 Z485 106),Z4501,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1205 u20 20),(R (R Z5398 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,Z6866,Z2030,Z2030⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z673 u30 30),(R (R Z4777 u48 48) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1386,(R Z5602 u102 102),Z1386,Z1386⟩,⟨Z2417,Z7075,Z2417,Z2417⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),(R Z4991 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1658 u94 94),(R Z5742 u102 102),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2755,(R (R Z7459 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),(R Z4080 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5280 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),Z6715,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2908,(R Z7751 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z544 u107 107),(R Z4619 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1227 84),Z5453,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2095 57),Z6912,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3247⟩,⟨⟨(R u7 Z719 7),Z4837,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1430,(R (R Z5632 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u57 Z2515 57),Z7171,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3803,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z932,(R (R Z5029 u48 48) u112 112),Z932,Z932⟩,⟨Z1706,(R Z5802 u107 107),Z1706,Z1706⟩,⟨(R Z2821 u102 102),(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z387,Z4231,Z387,Z387⟩,⟨(R Z1127 u94 94),Z5302,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u46 Z1926 46),Z6764,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7795,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z578,(R (R Z4651 u48 48) u112 112),Z578,Z578⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5483,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2204,Z6976,Z2204,Z2204⟩,(R Z3315 u112 112)⟩,⟨⟨Z759,(R (R Z4876 u48 48) u112 112),Z759,Z759⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5655 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2570,(R (R Z7246 u52 52) u116 116),Z2570,Z2570⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,Z4882,Z775,Z775⟩,⟨Z1558,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1558,Z1558⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5038 u48 48) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1734 u42 42),(R (R Z5818 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2829,(R (R Z7555 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z402 1),(R Z4272 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),Z5319,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1935 46),(R Z6783 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2962 121),(R (R Z7817 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4658 u48 48) u112 112),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5489 u48 48) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z6995 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u112 112),Z4901,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1588,Z5697,Z1588,Z1588⟩,⟨(R Z2637 u52 52),Z7302,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3862,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1008 84),Z5196,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1792,(R (R Z5842 u48 48) u112 112),Z1792,Z1792⟩,⟨Z2854,Z7659,Z2854,Z2854⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨(R u71 Z1175 71),(R Z5368 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R Z6845 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u93 Z641 93),Z4696,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1363 u28 28),Z5590,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R (R Z7034 u52 52) u116 116),Z2339,Z2339⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z4961,Z859,Z859⟩,⟨Z1637,(R Z5728 u102 102),Z1637,Z1637⟩,⟨Z2731,Z7417,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),Z4002,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,Z5250,Z1056,Z1056⟩,⟨(R (R Z1842 u44 44) u52 52),Z5860,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2874,(R Z7734 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z509,(R (R (R Z4525 u48 48) u102 102) u112 112),Z509,Z509⟩,⟨(R u84 Z1213 84),Z5403,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2049,(R (R Z6876 u52 52) u116 116),Z2049,Z2049⟩,Z3211⟩,⟨⟨(R Z700 u110 110),Z4791,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1391,(R Z5617 u107 107),Z1391,Z1391⟩,⟨Z2441,(R (R Z7126 u52 52) u116 116),Z2441,Z2441⟩,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z4999,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),(R Z5750 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2766 u125 125),(R (R Z7472 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4096 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨Z1897,Z6726,Z1897,Z1897⟩,⟨(R Z2925 u116 116),(R (R (R Z7761 u28 28) u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z551,Z4625,Z551,Z551⟩,⟨(R u57 Z1244 57),(R Z5461 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6927,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z733 71),Z4848,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1435 84),(R (R Z5637 u48 48) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),Z7195,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u48 48),(R (R Z4886 u48 48) u112 112),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1563,Z5683,Z1563,Z1563⟩,⟨Z2605,Z7267,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z5042,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z1752 106),(R (R Z5822 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2834,Z7582,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4287 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5341 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1947 u54 54),(R (R Z6804 u52 52) u116 116),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3019 57),(R (R Z7830 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4663 u48 48) u112 112),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1317,(R (R Z5493 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7003,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4929,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1592 93),Z5702,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2655,Z7337,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5210,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1813 u107 107),(R (R Z5846 u48 48) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2858,Z7679,Z2858,Z2858⟩⟩,⟨⟨Z478,Z4461,Z478,Z478⟩,⟨Z1186,(R (R (R Z5383 u48 48) u107 107) u112 112),Z1186,Z1186⟩,⟨(R u71 Z2016 71),Z6853,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3069 u107 107)⟩,⟨⟨Z653,Z4731,Z653,Z653⟩,⟨Z1370,Z5594,Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7051 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,Z4979,Z881,Z881⟩,⟨Z1642,(R (R (R Z5734 u48 48) u102 102) u112 112),Z1642,Z1642⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7432 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4023 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1067 93),Z5257,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 Z1849 108),Z5864,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2878,(R Z7742 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4531 u102 102),Z519,Z519⟩,⟨(R u84 Z1220 84),(R (R Z5436 u48 48) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6894,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4809,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z1422 84),(R Z5624 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7134 u28 28),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3469⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3783,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z5007 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5792 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2771 u125 125),(R (R Z7481 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4211 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1109,(R (R Z5292 u48 48) u112 112),Z1109,Z1109⟩,⟨Z1914,Z6743,Z1914,Z1914⟩,⟨(R Z2929 u116 116),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4636,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6940,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z742 71),(R Z4855 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1440 84),Z5643,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2544 121),Z7201,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,Z4890,Z796,Z796⟩,⟨(R Z1579 u29 29),(R (R Z5688 u48 48) u112 112),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2611 u122 122),(R (R Z7276 u52 52) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z258,Z3835,Z258,Z258⟩,⟨Z969,Z5046,Z969,Z969⟩,⟨(R Z1761 u102 102),Z5828,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2839,(R (R Z7616 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),Z4322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z5352 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z6832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R (R Z7842 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4670 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5498,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u46 Z2296 46),Z7015,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4939,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,Z5707,Z1598,Z1598⟩,⟨Z2659,(R Z7357 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5219,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1817 u107 107),(R (R Z5850 u48 48) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,(R (R Z7703 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4486 u48 48) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1198,Z5392,Z1198,Z1198⟩,⟨(R u71 Z2022 71),(R (R Z6861 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u46 Z665 46),Z4747,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1379,(R (R Z5599 u102 102) u107 107),Z1379,Z1379⟩,⟨Z2401,(R (R Z7066 u52 52) u116 116),Z2401,Z2401⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z4986,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1654 u94 94),(R Z5738 u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2748,(R Z7448 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),Z4046,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z5277 u107 107),Z1079,Z1079⟩,⟨Z1857,Z5871,Z1857,Z1857⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7747 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z540,(R (R (R Z4594 u48 48) u107 107) u112 112),Z540,Z540⟩,⟨Z1224,Z5449,Z1224,Z1224⟩,⟨(R Z2081 u112 112),(R Z6907 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3244⟩,⟨⟨(R u7 Z713 7),(R (R Z4831 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1427,Z5628,Z1427,Z1427⟩,⟨Z2507,(R (R Z7156 u52 52) u116 116),Z2507,Z2507⟩,Z3488⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3789,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z910,(R (R (R Z5022 u48 48) u107 107) u112 112),Z910,Z910⟩,⟨(R u65 Z1701 65),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),Z7519,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4227 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),(R (R Z5296 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1922 u102 102),Z6757,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2945 57),Z7788,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z575,Z4644,Z575,Z575⟩,⟨(R u121 Z1276 121),(R Z5480 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6958,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z749 71),(R Z4871 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1487 93),Z5648,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2551 121),(R Z7228 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u112 112),Z4896,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u93 Z1583 93),(R (R Z5692 u48 48) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2629,Z7291,Z2629,Z2629⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨(R u84 Z1001 84),Z5052,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,(R (R Z5838 u48 48) u112 112),Z1779,Z1779⟩,⟨Z2850,(R (R Z7630 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z443,(R (R Z4342 u48 48) u112 112),Z443,Z443⟩,⟨(R u71 Z1169 71),Z5361,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R Z6840 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u93 Z631 93),Z4679,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1341,Z5504,Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z7024,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4947,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5723 u102 102) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R (R Z7390 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),(R (R Z5240 u48 48) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨Z2868,(R (R Z7725 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u106 Z486 106),Z4503,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1206,(R (R Z5399 u48 48) u112 112),Z1206,Z1206⟩,⟨Z2033,(R (R Z6867 u52 52) u116 116),Z2033,Z2033⟩,(R u108 Z3116 108)⟩,⟨⟨Z679,Z4778,Z679,Z679⟩,⟨Z1387,(R Z5603 u102 102),Z1387,Z1387⟩,⟨Z2418,Z7077,Z2418,Z2418⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z4994,Z895,Z895⟩,⟨Z1659,(R Z5743 u102 102),Z1659,Z1659⟩,⟨Z2757,Z7463,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4092,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1099 u54 54),(R Z5281 u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,⟨Z2913,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2913,Z2913⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4621 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1228,(R (R (R Z5457 u48 48) u102 102) u112 112),Z1228,Z1228⟩,⟨(R u57 Z2097 57),Z6920,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3254⟩,⟨⟨(R u7 Z720 7),(R (R Z4842 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1431 84),(R (R Z5633 u48 48) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2516 57),(R (R Z7172 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3805,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z935,Z5030,Z935,Z935⟩,⟨Z1712,(R Z5804 u107 107),Z1712,Z1712⟩,⟨Z2825,(R (R Z7537 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z5303,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1928,(R Z6769 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R (R Z7801 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4652 u48 48) u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1288,Z5484,Z1288,Z1288⟩,⟨Z2207,(R (R Z6980 u52 52) u116 116),Z2207,Z2207⟩,Z3317⟩,⟨⟨Z764,Z4877,Z764,Z764⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5656 u48 48) u102 102) u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7248 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,(R (R Z4883 u48 48) u112 112),Z779,Z779⟩,⟨Z1559,(R (R Z5680 u48 48) u112 112),Z1559,Z1559⟩,⟨Z2592,(R Z7256 u28 28),Z2592,Z2592⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5039 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1740 106),(R (R Z5819 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2830,Z7558,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),Z4284,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R (R Z5320 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6786,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R (R Z7821 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4659 u48 48) u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5490 u48 48) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2213 u44 44),(R Z6996 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4903,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1589,Z5698,Z1589,Z1589⟩,⟨Z2639,Z7304,Z2639,Z2639⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1010 84),(R Z5197 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1794,(R (R Z5843 u48 48) u112 112),Z1794,Z1794⟩,⟨Z2855,(R (R Z7665 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u106 Z473 106),Z4440,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1177,(R Z5370 u102 102),Z1177,Z1177⟩,⟨(R u71 Z2010 71),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u93 Z644 93),Z4709,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1364 u28 28),(R (R Z5591 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7036 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4962,Z864,Z864⟩,⟨Z1638,(R Z5729 u102 102),Z1638,Z1638⟩,⟨Z2735,Z7418,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4014 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1058 93),(R (R Z5251 u48 48) u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5861,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2875,(R Z7738 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z512,(R (R (R Z4526 u48 48) u102 102) u112 112),Z512,Z512⟩,⟨(R u84 Z1215 84),Z5411,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2052 u48 48),(R (R Z6881 u52 52) u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3231⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4792 u48 48) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1392,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1392,Z1392⟩,⟨Z2443,(R Z7128 u28 28),Z2443,Z2443⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z5000,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1675 1),(R Z5752 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2767 u125 125),Z7474,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4099,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z5288,Z1105,Z1105⟩,⟨Z1908,Z6732,Z1908,Z1908⟩,⟨(R Z2926 u116 116),(R Z7762 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z557,Z4627,Z557,Z557⟩,⟨(R u57 Z1245 57),(R Z5462 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6930 u52 52) u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z736 71),(R (R Z4850 u102 102) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1436,Z5640,Z1436,Z1436⟩,⟨(R u121 Z2538 121),Z7197,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z785,(R (R Z4887 u48 48) u112 112),Z785,Z785⟩,⟨Z1571,Z5684,Z1571,Z1571⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7270 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),Z5043,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1753 106),Z5823,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2836,(R Z7594 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4288 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),Z5344,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6811,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R (R Z7832 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4664 u48 48) u112 112),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1322,Z5495,Z1322,Z1322⟩,⟨(R u108 Z2288 108),Z7006,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R Z4930 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1594 93),Z5703,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2656,(R Z7354 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5214,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1814,(R (R Z5847 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2859,(R (R Z7685 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z479 106),Z4463,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1191,(R Z5385 u107 107),Z1191,Z1191⟩,⟨(R u71 Z2018 71),(R (R Z6854 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071⟩,⟨⟨Z654,Z4736,Z654,Z654⟩,⟨Z1372,Z5595,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7060,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R Z4980 u102 102),Z882,Z882⟩,⟨Z1649,(R (R (R Z5735 u48 48) u102 102) u112 112),Z1649,Z1649⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7442 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4024 u48 48) u112 112),Z334,Z334⟩,⟨Z1072,(R Z5260 u102 102),Z1072,Z1072⟩,⟨Z1851,Z5866,Z1851,Z1851⟩,⟨Z2888,(R Z7743 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z522,(R Z4540 u102 102),Z522,Z522⟩,⟨(R u84 Z1221 84),Z5441,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z6899 u52 52) u116 116),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R Z3237 u61 61)⟩,⟨⟨Z705,Z4810,Z705,Z705⟩,⟨Z1423,(R (R Z5625 u48 48) u112 112),Z1423,Z1423⟩,⟨(R Z2451 u112 112),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3470⟩⟩,⟨⟨⟨Z163,Z3784,Z163,Z163⟩,⟨Z907,(R Z5008 u102 102),Z907,Z907⟩,⟨(R u65 Z1695 65),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2800 126),(R (R Z7486 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4219 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R (R Z5293 u48 48) u112 112),Z1112,Z1112⟩,⟨(R Z1919 u102 102),(R (R Z6746 u52 52) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2930 u116 116),Z7773,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4637,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),(R Z5476 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6941,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z745 71),(R Z4857 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1443,Z5645,Z1443,Z1443⟩,⟨(R u121 Z2547 121),Z7210,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,Z4891,Z798,Z798⟩,⟨(R u93 Z1580 93),(R (R Z5689 u48 48) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7278,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z267,Z3837,Z267,Z267⟩,⟨(R u84 Z997 84),Z5047,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨Z2842,(R (R Z7621 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),Z4323,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R (R Z5356 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z6836,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R (R Z7846 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z626,(R (R Z4671 u48 48) u112 112),Z626,Z626⟩,⟨(R Z1338 u122 122),Z5501,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2297 46),Z7016,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z4940,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1604,(R (R Z5717 u102 102) u107 107),Z1604,Z1604⟩,⟨(R Z2660 u116 116),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z1818,(R (R Z5851 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2864,(R (R Z7710 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z483,(R (R Z4487 u48 48) u112 112),Z483,Z483⟩,⟨Z1202,Z5394,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z6863,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u46 Z667 46),(R Z4775 u107 107),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1381,(R Z5600 u102 102),Z1381,Z1381⟩,⟨Z2413,(R Z7072 u28 28),Z2413,Z2413⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z4989,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1655 u94 94),(R Z5739 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2749,(R Z7450 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),Z4069,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1082,Z1082⟩,⟨(R u108 Z1859 108),Z5872,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7748 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1225 84),Z5450,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6909,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3245⟩,⟨⟨(R u7 Z714 7),Z4834,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1428 84),Z5629,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),(R (R Z7165 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3792,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z915,(R Z5023 u107 107),Z915,Z915⟩,⟨(R u65 Z1703 65),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),(R (R Z7520 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4228 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1124 u94 94),(R (R Z5297 u48 48) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1923,Z6759,Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R (R Z7789 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4649 u48 48) u112 112),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u121 Z1277 121),(R (R Z5481 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z6965,Z2200,Z2200⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z751 71),(R Z4872 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1490 93),Z5650,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2556,(R Z7238 u28 28),Z2556,Z2556⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z807 u112 112),Z4897,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1584,Z5693,Z1584,Z1584⟩,⟨Z2632,(R (R Z7292 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,⟨(R u84 Z1002 84),Z5053,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,(R (R Z5839 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2851,(R (R Z7632 u52 52) u116 116),Z2851,Z2851⟩⟩,⟨⟨Z452,(R (R Z4343 u48 48) u112 112),Z452,Z452⟩,⟨(R u71 Z1171 71),Z5362,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z6841 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z632,Z4681,Z632,Z632⟩,⟨Z1352,Z5506,Z1352,Z1352⟩,⟨Z2332,(R (R Z7025 u52 52) u116 116),Z2332,Z2332⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z4954,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5724 u102 102) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R (R Z7395 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3947 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1051 93),Z5241,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1831,Z5856,Z1831,Z1831⟩,⟨Z2869,(R (R Z7730 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z487,Z4510,Z487,Z487⟩,⟨(R u84 Z1209 84),(R (R Z5400 u48 48) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2036,Z6869,Z2036,Z2036⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z680,Z4780,Z680,Z680⟩,⟨Z1388,(R Z5605 u102 102),Z1388,Z1388⟩,⟨Z2420,(R (R Z7080 u52 52) u116 116),Z2420,Z2420⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R Z4995 u48 48) u112 112),Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z5745 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,(R (R Z7466 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4093 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5282 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1879,Z6723,Z1879,Z1879⟩,⟨Z2914,(R Z7753 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z546,(R (R Z4622 u48 48) u112 112),Z546,Z546⟩,⟨Z1232,(R Z5458 u102 102),Z1232,Z1232⟩,⟨(R u57 Z2099 57),Z6924,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3255⟩,⟨⟨(R u7 Z722 7),Z4843,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1432,(R (R Z5634 u48 48) u112 112),Z1432,Z1432⟩,⟨(R u57 Z2518 57),Z7176,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩⟩,⟨⟨⟨Z189,Z3806,Z189,Z189⟩,⟨(R Z938 u20 20),Z5033,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1715,(R Z5807 u107 107),Z1715,Z1715⟩,⟨Z2826,Z7541,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4241,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5310,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1929 46),Z6772,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2956 121),(R (R Z7806 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4654 u48 48) u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1296,Z5485,Z1296,Z1296⟩,⟨Z2208,(R (R Z6990 u52 52) u116 116),Z2208,Z2208⟩,Z3318⟩,⟨⟨Z769,Z4878,Z769,Z769⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5657 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7250 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u48 48),(R (R Z4884 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1560,Z5681,Z1560,Z1560⟩,⟨Z2593,(R (R Z7263 u52 52) u116 116),Z2593,Z2593⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5040 u48 48) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1741,(R (R Z5820 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2831,(R (R Z7559 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4285 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z5324,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z1939 46),Z6788,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7825 u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z589,(R (R Z4660 u48 48) u112 112),Z589,Z589⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5491 u48 48) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6998 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1590 93),Z5699,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2651,(R (R Z7305 u52 52) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R Z297 u102 102),Z3864,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1013 84),Z5200,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1797,(R (R Z5844 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2856,(R (R Z7671 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4442 u48 48) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1182,(R Z5372 u102 102),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z6847 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3057 121)⟩,⟨⟨Z647,Z4711,Z647,Z647⟩,⟨(R Z1365 u28 28),Z5592,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7043 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,Z4963,Z869,Z869⟩,⟨Z1640,(R (R (R Z5732 u48 48) u102 102) u112 112),Z1640,Z1640⟩,⟨(R (R Z2740 u54 54) u61 61),Z7420,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4021 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1060 93),Z5252,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5862,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2876,(R (R (R Z7739 u28 28) u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨Z514,(R (R (R Z4527 u48 48) u102 102) u112 112),Z514,Z514⟩,⟨Z1217,Z5431,Z1217,Z1217⟩,⟨Z2062,Z6882,Z2062,Z2062⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4793,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1393,(R Z5620 u107 107),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7130 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5001,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2769 u125 125),(R (R Z7477 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4191,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1106,Z5289,Z1106,Z1106⟩,⟨Z1909,Z6733,Z1909,Z1909⟩,⟨(R Z2927 u116 116),(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4628,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u57 Z1251 57),(R Z5463 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),Z6938,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4852 u48 48) u102 102) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1437 84),Z5641,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2541 121),Z7199,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,(R (R Z4888 u48 48) u112 112),Z787,Z787⟩,⟨Z1572,Z5685,Z1572,Z1572⟩,⟨(R (R Z2608 u116 116) u122 122),Z7273,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3832,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z5044,Z958,Z958⟩,⟨Z1754,Z5824,Z1754,Z1754⟩,⟨Z2837,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z427 65),Z4303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R Z5345 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6822,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z7835 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z593,(R (R Z4666 u48 48) u112 112),Z593,Z593⟩,⟨Z1328,Z5496,Z1328,Z1328⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R Z7007 u52 52) u116 116),(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u1 Z827 1),Z4932,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1595 93),Z5704,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2657,(R Z7355 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3880,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5215 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1815 u107 107),(R (R Z5848 u48 48) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2860,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z480,(R Z4478 u107 107),Z480,Z480⟩,⟨Z1196,(R (R Z5390 u48 48) u112 112),Z1196,Z1196⟩,⟨(R u71 Z2019 71),Z6857,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z657,(R (R Z4744 u48 48) u112 112),Z657,Z657⟩,⟨Z1373,Z5596,Z1373,Z1373⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7061,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,(R (R Z4984 u48 48) u112 112),Z884,Z884⟩,⟨Z1652,(R (R (R Z5736 u48 48) u102 102) u112 112),Z1652,Z1652⟩,⟨(R Z2745 u61 61),(R Z7444 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4028,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R (R Z5261 u48 48) u102 102) u112 112),Z1076,Z1076⟩,⟨(R u108 Z1853 108),Z5868,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7745 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z525,(R Z4543 u102 102),Z525,Z525⟩,⟨Z1222,(R Z5443 u102 102),Z1222,Z1222⟩,⟨(R Z2079 u102 102),Z6901,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3242⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1425 84),Z5626,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z7143 u52 52) u116 116),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3471⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3786,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z908,(R Z5009 u102 102),Z908,Z908⟩,⟨(R u65 Z1698 65),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),(R (R Z7488 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1118,(R (R Z5294 u48 48) u112 112),Z1118,Z1118⟩,⟨(R Z1920 u102 102),Z6749,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2939 57),Z7779,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z573,Z4639,Z573,Z573⟩,⟨(R u121 Z1271 121),(R Z5478 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),(R (R Z6944 u52 52) u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4869 u48 48) u107 107) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1484 93),Z5646,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2548 121),(R (R Z7213 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,Z4892,Z801,Z801⟩,⟨(R u93 Z1581 93),(R (R Z5690 u48 48) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2613,(R (R Z7285 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z268,Z3841,Z268,Z268⟩,⟨(R u84 Z998 84),Z5049,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1767,Z5833,Z1767,Z1767⟩,⟨Z2843,Z7624,Z2843,Z2843⟩⟩,⟨⟨Z436,(R Z4335 u107 107),Z436,Z436⟩,⟨(R u71 Z1165 71),Z5358,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R Z6837 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R (R Z7848 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4672 u48 48) u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5502,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u46 Z2300 46),Z7017,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4941 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z1606,Z1606⟩,⟨(R Z2661 u116 116),(R (R Z7375 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),Z5235,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1819,(R (R Z5852 u48 48) u112 112),Z1819,Z1819⟩,⟨Z2865,(R (R Z7716 u52 52) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4488 u48 48) u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1203 u20 20),(R (R Z5397 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2024,Z6864,Z2024,Z2024⟩,(R u108 Z3103 108)⟩,⟨⟨(R u46 Z670 46),Z4776,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1384,(R (R (R Z5601 u48 48) u102 102) u112 112),Z1384,Z1384⟩,⟨Z2415,Z7074,Z2415,Z2415⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R u84 Z892 84),Z4990,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1656 u94 94),(R Z5741 u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2751,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z339 7),Z4075,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z5279 u107 107),Z1088,Z1088⟩,⟨(R u108 Z1862 108),Z6713,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2907,(R Z7749 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R Z543 u107 107),(R Z4600 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1226 84),Z5451,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,Z6911,Z2083,Z2083⟩,Z3246⟩,⟨⟨(R u7 Z716 7),Z4835,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1429 84),Z5630,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),(R (R Z7170 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3801,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z917,(R Z5024 u107 107),Z917,Z917⟩,⟨(R u65 Z1704 65),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R Z7528 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z386,Z4229,Z386,Z386⟩,⟨(R Z1126 u94 94),Z5301,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1925,(R (R Z6762 u52 52) u116 116),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R (R Z7794 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z577,(R (R Z4650 u48 48) u112 112),Z577,Z577⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5482,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2202,(R (R Z6969 u52 52) u116 116),Z2202,Z2202⟩,(R u126 Z3305 126)⟩,⟨⟨Z758,(R Z4874 u107 107),Z758,Z758⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5652,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2560,Z7242,Z2560,Z2560⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),Z4898,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1585,Z5694,Z1585,Z1585⟩,⟨(R Z2634 u52 52),Z7299,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨(R u84 Z1004 84),Z5054,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,(R (R Z5840 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2852,(R (R Z7641 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4344 u48 48) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1172 71),(R Z5365 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z6842 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u93 Z635 93),Z4683,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1353,Z5508,Z1353,Z1353⟩,⟨Z2334,Z7026,Z2334,Z2334⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R (R Z4959 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5725 u48 48) u102 102) u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2665,(R (R Z7409 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z5244,Z1053,Z1053⟩,⟨(R (R Z1839 u44 44) u52 52),Z5858,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2872,(R (R Z7732 u52 52) u116 116),Z2872,Z2872⟩⟩,⟨⟨Z493,(R Z4521 u102 102),Z493,Z493⟩,⟨Z1210,(R (R Z5401 u48 48) u112 112),Z1210,Z1210⟩,⟨Z2042,(R (R Z6872 u52 52) u116 116),Z2042,Z2042⟩,(R u126 Z3201 126)⟩,⟨⟨Z683,Z4781,Z683,Z683⟩,⟨Z1389,(R Z5606 u102 102),Z1389,Z1389⟩,⟨(R Z2423 u48 48),(R (R Z7093 u52 52) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z4997,Z899,Z899⟩,⟨(R u1 Z1666 1),(R Z5746 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z7469,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4094 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5285 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1893,Z6724,Z1893,Z1893⟩,⟨Z2920,(R Z7754 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z547,(R (R Z4623 u48 48) u112 112),Z547,Z547⟩,⟨Z1235,(R Z5459 u102 102),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6925,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3256⟩,⟨⟨(R u7 Z723 7),Z4844,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1433,(R (R Z5635 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u57 Z2521 57),Z7189,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3505⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z940 u20 20),(R (R Z5036 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1718,(R Z5811 u107 107),Z1718,Z1718⟩,⟨Z2827,(R (R Z7544 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z396 1),Z4264,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),Z5312,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,(R (R Z6777 u52 52) u116 116),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R (R Z7810 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z583,(R (R Z4655 u48 48) u112 112),Z583,Z583⟩,⟨(R (R Z1309 u28 28) u30 30),Z5486,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2209,Z6991,Z2209,Z2209⟩,Z3319⟩,⟨⟨Z770,Z4880,Z770,Z770⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5661 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7252 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34145 ok34145)
