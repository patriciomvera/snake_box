import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33586 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 5682272791614206427148) (lf 155653)) (node (lf 15637815463) (lf 1116991671687872536) (lf 8781532989073698357310) (lf 15637815463)) (node (lf 1495237412451287052) (lf 8634112153373526245428) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 1035945570495938646) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 900819990360948790) (lf 7453232284685629177876) (lf 614411)) (node (lf 1369155862660481040) (lf 119855223881752) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14967038103) (lf 981884782781349942) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 16845438984) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 1053952273296474184) (lf 8191210135125922136086) (lf 46731190542357)) (node (lf 66524279136281) (lf 8265105201110486532124) (lf 66524279136281) (lf 66524279136281)) (node (lf 7181492323) (lf 1117021358502264890) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 1130496976098770982) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 123154631360608) (lf 7231979452087373643814) (lf 2080595991)) (node (lf 117111478853827) (lf 1008900882987483180) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835899593) (lf 1026930674659786824) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 8781316786604770230280) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 864785695783780396) (lf 747674507715854348) (lf 1597575)) (node (lf 10994736881380184383498) (lf 105557411708952) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1695823) (lf 1008906378532044854) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 1035947768579670106) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479093893) (lf 1116992772206690358) (lf 7453367392674450538516) (lf 112710479093893)) (node (lf 12148170915) (lf 136347495825432) (lf 12148170915) (lf 12148170915)) (node (lf 136354475983048) (lf 1116992771602710582) (lf 136354475983048) (lf 136354475983048)) (node (lf 3244303) (lf 1130485979774369812) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 1053954472319729740) (lf 8191102050933888303130) (lf 954848892909928580)) (node (lf 12953559197) (lf 1053928083168247836) (lf 12953559197) (lf 12953559197)) (node (lf 1603338648727339044) (lf 963875881829974080) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473723) (lf 16845717546) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 126453166243942) (lf 855777391849963562) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 7379517383576880857140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962027) (lf 9150566957436944203852) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506547) (lf 7010501413119470108680) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483200005) (lf 1116987273641295883) (lf 1044912086343680012) (lf 2483200005)) (node (lf 1351104630041640972) (lf 918844280247222296) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151123) (lf 9150449851752004452406) (lf 5839151123) (lf 5839151123)) (node (lf 2056427) (lf 1117015860944175200) (lf 2056427) (lf 2056427))) (node (node (lf 1695883) (lf 128651921014842) (lf 6125057705276382412822) (lf 1695883)) (node (lf 1098977826827436180) (lf 810733702350274588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853197) (lf 109958679560250) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 1130494776001740822) (lf 3522841) (lf 3522841))) (node (node (lf 31337759301653) (lf 1117009265149542484) (lf 8560289133987883630618) (lf 31337759301653)) (node (lf 105565935550638) (lf 819749697698054188) (lf 105565935550638) (lf 105565935550638)) (node (lf 7449944167) (lf 1035933475868033088) (lf 7449944167) (lf 7449944167)) (node (lf 3457353) (lf 138004682096696) (lf 3457353) (lf 3457353))) (node (node (lf 10773348927598900822020) (lf 8456634379) (lf 11811618864) (lf 10773348927598900822020)) (node (lf 7047028745) (lf 8486367063997741006900) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574823) (lf 981901275455766612) (lf 69826572574823) (lf 69826572574823)) (node (lf 100064618266648) (lf 8781415865796572561416) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1368199) (lf 963869282075574283) (lf 7010438369321756573716) (lf 1368199)) (node (lf 8707709976289488437388) (lf 1026937269984591896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 186922681532436) (lf 8043735279319965663286) (lf 186922681532436) (lf 186922681532436)) (node (lf 1040449) (lf 1117019159881777254) (lf 1040449) (lf 1040449))) (node (node (lf 1543675923) (lf 105561572507659) (lf 93468555034646) (lf 1543675923)) (node (lf 105015642841239) (lf 864776898818342940) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 117656200593466) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 1130507970409906202) (lf 3309863) (lf 3309863))) (node (node (lf 981870491076804746) (lf 1008926172358901850) (lf 130852890460196) (lf 981870491076804746)) (node (lf 5033730115) (lf 918828890439909420) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 954873079682203720) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 16846274670) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 1116978477548142616) (lf 1071961172301299768) (lf 1368103)) (node (lf 120410416455883) (lf 8043744285419708792884) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 8412697199984778100822) (lf 974899) (lf 974899)) (node (lf 119852807421963) (lf 8560145008904202862600) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 548875) (lf 900805696709787676) (lf 675616913677795340) (lf 548875)) (node (lf 15637717129) (lf 900819985864507416) (lf 8560289153779092930622) (lf 15637717129)) (node (lf 121509793849541) (lf 1053941276368257076) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 117656200806486) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 963870384875814966) (lf 7231916391796985692180) (lf 1663115)) (node (lf 12953460911) (lf 123152819290136) (lf 12953460911) (lf 12953460911)) (node (lf 14430150857) (lf 8486529194683838267446) (lf 14430150857) (lf 14430150857)) (node (lf 3211529) (lf 1130485979237498892) (lf 3211529) (lf 3211529))) (node (node (lf 83417800140907063963435012) (lf 1117002667811340360) (lf 8191237156723686408214) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 9150548916650155622428) (lf 66524816023577) (lf 66524816023577)) (node (lf 15369789635) (lf 136347898544186) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 1130511269750145062) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 123154363039840) (lf 7453367402570055188518) (lf 6375596055)) (node (lf 125908377182403) (lf 1026915281496997932) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117020816129425608) (lf 1035937873914544200) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342697) (lf 7010438362724686807048) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 918828891312324652) (lf 7010528436916257636364) (lf 1335443)) (node (lf 783720904639398026) (lf 128649974464536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 909391) (lf 100063074795574) (lf 909391) (lf 909391)) (node (lf 16712130775) (lf 1117012562409291866) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046280383705464964) (lf 105562444922938) (lf 122055723565076) (lf 7527046280383705464964)) (node (lf 819754100241744018) (lf 6715389547731715719196) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275530) (lf 981890277923356730) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 1130496974890811412) (lf 3178773) (lf 3178773))) (node (node (lf 954862087519248516) (lf 1117004867103031372) (lf 7010555466210603302938) (lf 954862087519248516)) (node (lf 864795044384964764) (lf 6715425585324827770924) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 128108474425509) (lf 9150566950839874437184) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244351) (lf 138000520904752) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 126453166358630) (lf 1044928579018096682) (lf 12013838499)) (node (lf 5302198339) (lf 8412535051706494795828) (lf 5302198339) (lf 5302198339)) (node (lf 9224435015574619766954) (lf 1035940072937799756) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3408249) (lf 6272640657369000624136) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 819754097288069172) (lf 8560145011103226118156) (lf 10000343173)) (node (lf 103915460059301) (lf 1008916274136809496) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 8412616117599299239990) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 9150621013826612281444) (lf 2056381) (lf 2056381))) (node (node (lf 927837190414745734) (lf 9329049658) (lf 7010501420816051503126) (lf 927837190414745734)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101304989) (lf 963882476215304250) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 1130507970141470742) (lf 3293467) (lf 3293467))) (node (node (lf 10330428896601853558792) (lf 981902372551442443) (lf 7453232293481722200100) (lf 10330428896601853558792)) (node (lf 12819284142) (lf 94565516656684) (lf 12819284142) (lf 12819284142)) (node (lf 7449927719) (lf 1116998268758130752) (lf 7449927719) (lf 7449927719)) (node (lf 3342667) (lf 1130525565012131902) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 136348771008632) (lf 7231979457584931782704) (lf 125905692565667)) (node (lf 13490495625) (lf 7822320306140008218676) (lf 13490495625) (lf 13490495625)) (node (lf 131407411994799) (lf 1008922873220038740) (lf 131407411994799) (lf 131407411994799)) (node (lf 105562176487448) (lf 96766150443016) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1188963496839159812) (lf 1026919680147488820) (lf 8559964871516177481748) (lf 1188963496839159812)) (node (lf 16040468655) (lf 1117009263874179096) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 9150539923744552026166) (lf 117112149942421) (lf 117112149942421)) (node (lf 925793) (lf 136347898544240) (lf 925793) (lf 925793))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 7010555464011580047382) (lf 10403094675)) (node (lf 135801968320663) (lf 900805694897848348) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 1117012562409111610) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244331) (lf 16845586458) (lf 3244331) (lf 3244331))) (node (node (lf 156132597514260) (lf 1053962166686400523) (lf 7453250308979743342630) (lf 156132597514260)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243913) (lf 8486466154184659615816) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490139) (lf 6124949611188743929864) (lf 3490139) (lf 3490139))) (node (node (lf 1324114369164140578) (lf 963864884028997656) (lf 13556596792) (lf 1324114369164140578)) (node (lf 129207314784459) (lf 8265123228703135580212) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 981902374967394390) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125353386082328) (lf 8781532959386884407304) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 9518817198302440800260) (lf 981870486713761803) (lf 6125012663782550487052) (lf 9518817198302440800260)) (node (lf 127554490237064) (lf 981884780365135896) (lf 127556503011396) (lf 127554490237064)) (node (lf 121509793800333) (lf 98964503134260) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 1008926170815397978) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 1008906381418037302) (lf 909808493555810324) (lf 80999653353768227677749252)) (node (lf 12953460881) (lf 125351842578456) (lf 12953460881) (lf 12953460881)) (node (lf 16711868617) (lf 8634112154473037873206) (lf 16711868617) (lf 16711868617)) (node (lf 3326217) (lf 1130496974353940492) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626131) (lf 963882476215304203) (lf 127553416003606) (lf 99516339626131)) (node (lf 11511308769138242387992) (lf 1008892086894460956) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15504007331) (lf 900825486107148352) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 1130525563401519142) (lf 3424567) (lf 3424567))) (node (node (lf 15101075613) (lf 125353654616164) (lf 8560199068592405823526) (lf 15101075613)) (node (lf 117111478853765) (lf 1035922480751755308) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098538) (lf 109959619412040) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 8191029983444245594120) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 963864887586111532) (lf 8781415867995595816972) (lf 1089541)) (node (lf 1053937981793255562) (lf 900825483422728216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 7527136373262611120182) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 8634103170363527299168) (lf 16577650871) (lf 16577650871))) (node (node (lf 647185) (lf 116557561364538) (lf 8781695095570539806740) (lf 647185)) (node (lf 1387139475112869908) (lf 7895981168451274506268) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245001371) (lf 105560632983610) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293461) (lf 1103492969312894996) (lf 3293461) (lf 3293461))) (node (node (lf 10256777031044749778962) (lf 981901273039798283) (lf 999883785980280858) (lf 10256777031044749778962)) (node (lf 69823350956087) (lf 8633886968994110799916) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474179749) (lf 1008911877164236864) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 1130525564072607792) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 1117021359777448042) (lf 8560145027595900534826) (lf 15235080355)) (node (lf 6912925775) (lf 864790088797077556) (lf 6912925775) (lf 6912925775)) (node (lf 15906726061) (lf 8043744303011894837332) (lf 15906726061) (lf 15906726061)) (node (lf 3219847) (lf 91268592222216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 900818890580885556) (lf 8781532961585907662860) (lf 11074117765)) (node (lf 130304007577741) (lf 1117002666804314136) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 9150485880549023481910) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 1117018059967430756) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 1035933476740448320) (lf 91269531746326) (lf 3288473609)) (node (lf 65424767508503) (lf 819740901605031964) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 963886874261880890) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1130525562327777302) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 1008923973604081750) (lf 855774093315080228) (lf 50031738740763)) (node (lf 4362592305) (lf 8633941012189639344172) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777063) (lf 7896125307828606435400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 16443326538) (lf 3375445) (lf 3375445))) (node (node (lf 15369347237) (lf 864776894657298456) (lf 111062486171696) (lf 15369347237)) (node (lf 1663051) (lf 918833287546896436) (lf 1663051) (lf 1663051)) (node (lf 131407344681134) (lf 1035944470044786772) (lf 131407344681134) (lf 131407344681134)) (node (lf 112155286503435) (lf 909801896486043656) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 1188989885655154697) (lf 1116991672695062580) (lf 7453178241490100633620) (lf 1188989885655154697)) (node (lf 12819226791) (lf 1035945568885194776) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 8486466144289054965814) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 1130488177992351752) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 981894679258415176) (lf 882787994900561942) (lf 12013723795)) (node (lf 1107986125593821334) (lf 9150503880653881835548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610177982670) (lf 123153758814266) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440941) (lf 1130494776941264932) (lf 3440941) (lf 3440941))) (node (node (lf 10537361549) (lf 119856096591962) (lf 7453277330577507614758) (lf 10537361549)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 8412697192288196706376) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 7453115184498247565320) (lf 3408225) (lf 3408225))) (node (node (lf 12282355879) (lf 94566456066072) (lf 15570108472) (lf 12282355879)) (node (lf 129207314768067) (lf 8634085131775761973300) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 9150593984532266614870) (lf 2007219) (lf 2007219)) (node (lf 9329049624) (lf 130851011411976) (lf 9329049624) (lf 9329049624))))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 7231817308207136849932) (lf 1335429)) (node (lf 32438613270563) (lf 1053942375476805656) (lf 8781695125257353756746) (lf 32438613270563)) (node (lf 1062962225558880396) (lf 918834384642457654) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 8634103167064992415834) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 1035927979182309430) (lf 1071938082557067284) (lf 95118293082253)) (node (lf 3959857203) (lf 126452293746712) (lf 3959857203) (lf 3959857203)) (node (lf 16711950537) (lf 9150639002936354357302) (lf 16711950537) (lf 16711950537)) (node (lf 3260685) (lf 1103492968776024076) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670533) (lf 1008918473160097803) (lf 738675005042491418) (lf 117108525670533)) (node (lf 1414164371814563866) (lf 8634112140179386712092) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 954868681635692608) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 138000118251562) (lf 3277113) (lf 3277113))) (node (node (lf 15033958556) (lf 125353654730852) (lf 792726996664057898) (lf 15033958556)) (node (lf 125907840311429) (lf 1116987273641852972) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407546245347) (lf 9150539935839179931724) (lf 131407546245347) (lf 131407546245347)) (node (lf 3482023) (lf 84671522357256) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 1053936877918584843) (lf 855760899175546892) (lf 4630585349)) (node (lf 24741897609229) (lf 1035933474257109016) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8412580088802280210486) (lf 6107603027) (lf 6107603027)) (node (lf 8121032761) (lf 1035951067114553440) (lf 8121032761) (lf 8121032761))) (node (node (lf 1187975) (lf 119856096297018) (lf 7453178242589612261398) (lf 1187975)) (node (lf 99517816152213) (lf 7379508363183486566428) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224362949183415074970) (lf 954873077803057210) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 1130525562193559572) (lf 3277079) (lf 3277079))) (node (node (lf 117657878806662) (lf 1053958868151468043) (lf 8191210137324945391642) (lf 117657878806662)) (node (lf 11732696719620923932702) (lf 819749694074175532) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 9003056068993060733092) (lf 1026926275673751616) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 2007096) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 136348502524016) (lf 122057199960106) (lf 1351717)) (node (lf 1468229559387799618) (lf 7379562419573154644020) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1067481769849749676) (lf 963886876006727764) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 85771235328024) (lf 7010528434717234380808) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 5682272796012252938260) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 112157702848536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 186922681647172) (lf 918834387058524214) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 9150639029324633423974) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187977) (lf 105562445316160) (lf 6494019608349008805910) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 85769423634460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938767) (lf 116556688949306) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 1130494776270176282) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 117657073221718) (lf 8781505953182282924068) (lf 85232590957989897410068490)) (node (lf 12953559217) (lf 900814491930394668) (lf 12953559217) (lf 12953559217)) (node (lf 1108013067185963174) (lf 918844283602698312) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 1130531063375659082) (lf 3490133) (lf 3490133))) (node (node (lf 125906229502117) (lf 1026906483658555416) (lf 909831583300042808) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 8486457135990288580660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210993) (lf 1117009263874408532) (lf 7584210993) (lf 7584210993)) (node (lf 116557561364504) (lf 1071931485487300616) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1138699) (lf 100064886734902) (lf 738671706507608084) (lf 1138699)) (node (lf 1450033) (lf 1008926169741606936) (lf 1450033) (lf 1450033)) (node (lf 6376054807) (lf 8265123229802647207990) (lf 6376054807) (lf 6376054807)) (node (lf 3252619) (lf 1130500272620437512) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 1026930675532202056) (lf 1044917583901818902) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 8634031075386093895708) (lf 31339772813337) (lf 31339772813337)) (node (lf 1859683) (lf 1053968763756265530) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1130507971080994852) (lf 3178801) (lf 3178801))) (node (node (lf 14832345237) (lf 1053965465221333003) (lf 11140530214) (lf 14832345237)) (node (lf 55531042054213) (lf 8412724198492798189612) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257893) (lf 1008916276150272072) (lf 15638257893) (lf 15638257893)) (node (lf 3391845) (lf 6124985639985762959368) (lf 3391845) (lf 3391845))) (node (node (lf 11879637157) (lf 1026919677798285336) (lf 1071984262045827128) (lf 11879637157)) (node (lf 8634058123378647646346) (lf 8634103146174271488052) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023603) (lf 1026938371241181270) (lf 2023603) (lf 2023603)) (node (lf 9329164312) (lf 6272559594774731063308) (lf 9329164312) (lf 9329164312)))))) (node (node (node (node (node (lf 286725) (lf 85765799510027) (lf 6051207673089068548108) (lf 286725)) (node (lf 15637733513) (lf 98964502642712) (lf 111063425695806) (lf 15637733513)) (node (lf 182524098199564) (lf 1035926877858742324) (lf 182524098199564) (lf 182524098199564)) (node (lf 1859763) (lf 1053959968065929302) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 918834388870463542) (lf 6494019607249497178132) (lf 1155211)) (node (lf 1369155863667154960) (lf 1026943867054456856) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 122609976631447) (lf 8486511180285328752694) (lf 122609976631447) (lf 122609976631447)) (node (lf 3350935) (lf 1130525561388253192) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 109960223391816) (lf 8560145016600784257046) (lf 46732801155093)) (node (lf 35737953542169) (lf 8412679153700431380508) (lf 35737953542169) (lf 35737953542169)) (node (lf 7181459523) (lf 128651317035066) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 1130500274633703462) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 7453340380972290916390) (lf 4228112411)) (node (lf 125907571876035) (lf 8634103141776224976940) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712016101) (lf 8634112164368642523208) (lf 16712016101) (lf 16712016101)) (node (lf 3359079) (lf 6124994647185017716744) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 900814488306286603) (lf 7453232280287582666764) (lf 1204363)) (node (lf 10994736881380117200906) (lf 116553870163992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 647243) (lf 1026920777309962294) (lf 647243) (lf 647243)) (node (lf 7986798647) (lf 1035947769519194202) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 1116992772475125814) (lf 107762072190996) (lf 112711552966797)) (node (lf 12148170899) (lf 8456634392) (lf 12148170899) (lf 12148170899)) (node (lf 136354475966664) (lf 900825483422728250) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260687) (lf 1130488178797658132) (lf 3260687) (lf 3260687))) (node (node (lf 954862087519248530) (lf 112157702848523) (lf 765696602806763546) (lf 954862087519248530)) (node (lf 12685058221) (lf 1116978477548830748) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 8265123235300205346880) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506491) (lf 1130525563669954602) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 1117019160754192486) (lf 909820588183715882) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 7822239241346715402292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234498250) (lf 1008918474234003532) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539315) (lf 7231862342004387381256) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 1071933684510556172) (lf 4630683653)) (node (lf 1351106279510409228) (lf 954873077803057176) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430150867) (lf 864791192469504054) (lf 14430150867) (lf 14430150867)) (node (lf 2056411) (lf 123153758945376) (lf 2056411) (lf 2056411))) (node (node (lf 1433735) (lf 128649974464523) (lf 6272631657866327261206) (lf 1433735)) (node (lf 9002857884217955877012) (lf 9150395794262824747036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853149) (lf 1117002666804314170) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 1130496975025029142) (lf 3195163) (lf 3195163))) (node (node (lf 31337759301641) (lf 116557293273172) (lf 8781650062872800903194) (lf 31337759301641)) (node (lf 12886466742) (lf 819749698637578284) (lf 12886466742) (lf 12886466742)) (node (lf 61029942616103) (lf 1053947873438023744) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 1130511271360757822) (lf 3195211) (lf 3195211))) (node (node (lf 11611185315) (lf 9329164400) (lf 999895880608186416) (lf 11611185315)) (node (lf 57729259970569) (lf 8633941016587685855284) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 8412724220483030745172) (lf 69826438324327) (lf 69826438324327)) (node (lf 100064886702104) (lf 792708304966385672) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1122313) (lf 963869285632622644) (lf 7231799298206673846292) (lf 1122313)) (node (lf 11879702699) (lf 1035944469373550616) (lf 11879702699) (lf 11879702699)) (node (lf 14832804051) (lf 8412670160794827784246) (lf 14832804051) (lf 14832804051)) (node (lf 991345) (lf 1117021358502314090) (lf 991345) (lf 991345))) (node (node (lf 1812111379) (lf 105562445430848) (lf 8191120063133374562326) (lf 1812111379)) (node (lf 105015642742935) (lf 7527172387765978988572) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 1035947767908483130) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 1130511268944838682) (lf 3326247) (lf 3326247))) (node (node (lf 119857170497674) (lf 1008926169741606923) (lf 8781650068370359042084) (lf 119857170497674)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 66527500755045) (lf 954873080621727816) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 1130534363252768862) (lf 3391835) (lf 3391835))) (node (node (lf 161631833481250) (lf 85770362912792) (lf 13153894456) (lf 161631833481250)) (node (lf 129206509478091) (lf 8265105214304626065460) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 8486484176279750525014) (lf 811091) (lf 811091)) (node (lf 119856096296984) (lf 8781505937789120135176) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 286739) (lf 954848888546885643) (lf 7453160222693544607756) (lf 286739)) (node (lf 15637815433) (lf 918834384642424856) (lf 8781650082664010203198) (lf 15637815433)) (node (lf 130305886871749) (lf 9150639001836842729524) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 1117010363788755030) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 981884783653765174) (lf 7453277320681902964756) (lf 1155085)) (node (lf 12953460909) (lf 123153758814232) (lf 12953460909) (lf 12953460909)) (node (lf 16711868629) (lf 8634103147273783115830) (lf 16711868629) (lf 16711868629)) (node (lf 3227913) (lf 1130488178260787212) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 1117002668079775816) (lf 111060741341206) (lf 83418980732527781374738436)) (node (lf 11511056563710617616408) (lf 8265123215508996046876) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15369789603) (lf 7822320312737077985344) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 1103492970520854566) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 123153758814219) (lf 107763280150566) (lf 6375858207)) (node (lf 117111747322053) (lf 8634112148975479734316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 1053952271484534856) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 7231799291609604079624) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 7231889365801174908940) (lf 1597587)) (node (lf 8633859947400709554314) (lf 7516667928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 119855224062042) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980976582794) (lf 109955995090955) (lf 127553281785876) (lf 7527046286980976582794)) (node (lf 1482805) (lf 774704901707366428) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 1026926274868150330) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 1130500273425743892) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 112158642372619) (lf 7453277323980437848090) (lf 1237015)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 981890280339488832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 1130507971886301232) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 128650377510923) (lf 1071950177184972842) (lf 15235063971)) (node (lf 6912811075) (lf 8486322028001467220020) (lf 6912811075) (lf 6912811075)) (node (lf 9224444022773874507946) (lf 1117004865827897420) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3449251) (lf 747672308692598792) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 819754091852234763) (lf 8781505939988143390732) (lf 11074084997)) (node (lf 95119232770189) (lf 1026930672914726936) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 8486403093894271664182) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 1035953267077333092) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 136348770959418) (lf 90170020102166) (lf 1187857)) (node (lf 34638441930791) (lf 7379517370382741323804) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832804045) (lf 1026932871938015290) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1130511268676403222) (lf 3375389) (lf 3375389))) (node (node (lf 1261038683667202056) (lf 981902375839809622) (lf 765702100364902436) (lf 1261038683667202056)) (node (lf 1581121) (lf 1116987273641410604) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 105561572900928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 1130531062570352702) (lf 3457357) (lf 3457357))) (node (node (lf 125906229436579) (lf 774704900767711256) (lf 7453340386469849055280) (lf 125906229436579)) (node (lf 128106595131529) (lf 8412616116499787612212) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877774) (lf 1026937270790029396) (lf 131407344877774) (lf 131407344877774)) (node (lf 105562444922904) (lf 8191147077034557440008) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 9740205143287027277828) (lf 1026919677798285323) (lf 8781325800401094754324) (lf 9740205143287027277828)) (node (lf 11745452199) (lf 116556688949272) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 954863185017077814) (lf 14832804037) (lf 14832804037)) (node (lf 925761) (lf 1130480481410842632) (lf 925761) (lf 925761))) (node (node (lf 12013707411) (lf 954873081494143048) (lf 7453277321781414592534) (lf 12013707411)) (node (lf 855784546461073558) (lf 900805695837372444) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269373654) (lf 119855223881786) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260715) (lf 1130525562596212762) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 1053962168901124186) (lf 93469628776486) (lf 1279038238836817932)) (node (lf 14161633475) (lf 954857687458938924) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 963880278936961096) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 6272523563778688778248) (lf 3539291) (lf 3539291))) (node (node (lf 11745419427) (lf 1008900880973791256) (lf 999910174259494968) (lf 11745419427)) (node (lf 120410416439491) (lf 8634058110177997701172) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 8412724221582542372950) (lf 2023669) (lf 2023669)) (node (lf 126452897726488) (lf 111059801817096) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 6272586616372495335436) (lf 1106053)) (node (lf 127555161342088) (lf 1008906378532012056) (lf 122059347443786) (lf 127555161342088)) (node (lf 130305886822541) (lf 1116991672091082804) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 9150593986731289870426) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 1026920779659116598) (lf 9932570644) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 125352782102552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101239497) (lf 1035927977370370102) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 1130500272888872972) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 963882479772155980) (lf 130851950936086) (lf 117108525670547)) (node (lf 34638576050203) (lf 8486529180390187106332) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 900825487046672448) (lf 15772442819) (lf 15772442819)) (node (lf 3178809) (lf 1130531060959739942) (lf 3178809) (lf 3178809))) (node (node (lf 15101075601) (lf 1117018061242564708) (lf 8781559997477323096102) (lf 15101075601)) (node (lf 125907571875973) (lf 1053936878321745964) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 1117002667207360584) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506539) (lf 6125012661583527231496) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 7010555458514021908492) (lf 872488965)) (node (lf 1417261) (lf 954868679756480536) (lf 1417261) (lf 1417261)) (node (lf 130856783569098) (lf 7822284278442500816950) (lf 130856783569098) (lf 130856783569098)) (node (lf 1117028512710705334) (lf 1026943867859796064) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647199) (lf 117653516009483) (lf 6272586621870053474326) (lf 647199)) (node (lf 1387137825643986964) (lf 8486276978811053899804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675210) (lf 1116998268757737530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 1130514567077117972) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044239291965458) (lf 981901276328181844) (lf 1044919782925074458) (lf 10256777044239291965458)) (node (lf 69823216705591) (lf 810742498443296812) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497435301) (lf 9150593972437638709312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 1130531061630828592) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 128651921178730) (lf 8781505956480817807402) (lf 12013887651)) (node (lf 1468220762757857346) (lf 954862082686664756) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 15906676941) (lf 8412679184486756958292) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 8781397851398063046664) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 900818886352863243) (lf 111060070252556) (lf 13221601413)) (node (lf 103915460010125) (lf 109959619084312) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 900819989488533558) (lf 14698569875) (lf 14698569875)) (node (lf 1126034063100707004) (lf 125352782200932) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 9731940489) (lf 1053947875249963072) (lf 8191102048734865047574) (lf 9731940489)) (node (lf 34638307680295) (lf 819740902544556060) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034775) (lf 1008922871206674490) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 1130531059885998102) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 1035945568885194763) (lf 11006312484) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 864785694911365164) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365787996386) (lf 8043699260418551283784) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391829) (lf 16845979722) (lf 3391829) (lf 3391829))) (node (node (lf 12148056197) (lf 900805692213133336) (lf 122057602613296) (lf 12148056197)) (node (lf 58829979623499) (lf 9150503893848021368884) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1035944470984310868) (lf 131407076245678) (lf 131407076245678)) (node (lf 112159514787864) (lf 9127264264) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 13490004101) (lf 1116991672963498036) (lf 8781343814799604269076) (lf 13490004101)) (node (lf 16040452263) (lf 117655261069336) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 963870383332311094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 1130493675550572552) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 1008916276754251848) (lf 909809593067438102) (lf 14161207443)) (node (lf 1107989974220062870) (lf 8043735265026314502172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 23623114846) (lf 1053967664244621370) (lf 23623114846) (lf 23623114846)) (node (lf 3457325) (lf 1130496975964553252) (lf 3457325) (lf 3457325))) (node (node (lf 14832345243) (lf 1026943869403299936) (lf 855775192826708006) (lf 14832345243)) (node (lf 46734412128323) (lf 963864886713696300) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642313) (lf 8486484168583169130568) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473761) (lf 76974940848136) (lf 3473761) (lf 3473761))) (node (node (lf 15503581351) (lf 98959939239960) (lf 15972810808) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 1008905280094470196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 1008923972731666518) (lf 2056439) (lf 2056439)) (node (lf 136348502523928) (lf 8781650052977196253192) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1597573) (lf 85770362912779) (lf 7453178237092054122508) (lf 1597573)) (node (lf 58827831877675) (lf 100063074762776) (lf 127558247841886) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 954863182198292534) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800679) (lf 1026940569324912730) (lf 8523800679) (lf 8523800679))) (node (node (lf 112710479126669) (lf 1053942377691824182) (lf 7453340371076686266388) (lf 112710479126669)) (node (lf 3959873587) (lf 128650377510936) (lf 3959873587) (lf 3959873587)) (node (lf 123159665344712) (lf 1053942376819408950) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293453) (lf 1130514566540247052) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 1008918476045942860) (lf 7453223280784909303834) (lf 117110136348821)) (node (lf 1414162721943142426) (lf 1035913683719208988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139264581) (lf 954868682575216704) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 1130507971483648042) (lf 3359035) (lf 3359035))) (node (node (lf 15033958544) (lf 1053968765970890854) (lf 7010555475006696325162) (lf 15033958544)) (node (lf 125908377182341) (lf 94566456623148) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407546245323) (lf 8043744298613848326220) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359091) (lf 8191047997842755108872) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 1053936880133685292) (lf 909804095509299212) (lf 1409392645)) (node (lf 26941055082509) (lf 1053947873035026456) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 8486367065097252634678) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264484920) (lf 1035951068054077536) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1433745) (lf 123154631229498) (lf 84672461881366) (lf 1433745)) (node (lf 103915996881045) (lf 7896017197248293535772) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956382669815962) (lf 1008916274136809530) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 1130534358286712852) (lf 3293463) (lf 3293463))) (node (node (lf 963870385950048390) (lf 1053958870366240852) (lf 8191237158922709663770) (lf 963870385950048390)) (node (lf 11732696719620923899934) (lf 7084369473998944649260) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 9003074083391570215076) (lf 1026926276613275712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 2056248) (lf 3293511) (lf 3293511))) (node (node (lf 55528894341157) (lf 136347495825419) (lf 8560289142783976652842) (lf 55528894341157)) (node (lf 1646665) (lf 7896071253637961613364) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 963886876946251860) (lf 1957999) (lf 1957999)) (node (lf 94560952975371) (lf 7231889363602151653384) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 7231862348606289805445) (lf 954862082686615563) (lf 6124994653782087483412) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 112158642372632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 186922681647124) (lf 9150503894947532996662) (lf 186922681647124) (lf 186922681647124)) (node (lf 1040505) (lf 1053968765098475622) (lf 1040505) (lf 1040505))) (node (node (lf 11879456905) (lf 1116998269764829248) (lf 765694403783507990) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 85770363158556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 981902372551442490) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 1130496975293464602) (lf 3211559) (lf 3211559))) (node (node (lf 120407060603027) (lf 117656804900950) (lf 107763145932836) (lf 120407060603027)) (node (lf 106115624304816) (lf 7822338316140471222316) (lf 106115624304816) (lf 106115624304816)) (node (lf 1108016365787996326) (lf 7896161336625625464904) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539285) (lf 1130534361910591562) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565637) (lf 1035913683047514136) (lf 12751192120) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 954862084565925940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161841) (lf 116556689178708) (lf 7584161841) (lf 7584161841)) (node (lf 117656804573208) (lf 7453340364479616499720) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 106507) (lf 864791193073483830) (lf 7010501419716539875348) (lf 106507)) (node (lf 62126769446957) (lf 1026940568519524376) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 8412697182392592056374) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 137997836550152) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1071939182068695062) (lf 1220629)) (node (lf 66524279136309) (lf 954848890426392604) (lf 66524279136309) (lf 66524279136309)) (node (lf 6913040483) (lf 126451354222650) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 1130514568150859812) (lf 3211569) (lf 3211569))) (node (node (lf 12684861581) (lf 1053965467436007520) (lf 999890383050047526) (lf 12684861581)) (node (lf 55531042086981) (lf 8486511174787770613804) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915977) (lf 8486529204579442917448) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 7010429355525432049672) (lf 3424613) (lf 3424613))) (node (node (lf 11208532105) (lf 1035926877187244056) (lf 7453367415764194721854) (lf 11208532105)) (node (lf 8634058124478159274122) (lf 1026919678603984948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056419) (lf 8634112172065223917654) (lf 2056419) (lf 2056419)) (node (lf 774704907143184412) (lf 6493920523659648335884) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 548869) (lf 85771235573788) (lf 6272568601973985820684) (lf 548869)) (node (lf 11879620745) (lf 100059450884120) (lf 127556100358206) (lf 11879620745)) (node (lf 1495237412451287052) (lf 9150620987438333214772) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 1053959969005453398) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 954863185621057590) (lf 765693304271880212) (lf 1269899)) (node (lf 11879702701) (lf 1035951066443415576) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951382) (lf 1008906379606097974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 1130531058946473992) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 109958679560203) (lf 8781505945485701529622) (lf 46732801187861)) (node (lf 66524816023605) (lf 8486466129995403804700) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504023779) (lf 136347495825466) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 137999849816102) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 1117015860944044043) (lf 8191210143922015158310) (lf 6375596059)) (node (lf 117111747289283) (lf 1026915280557473836) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638241481) (lf 1035937872975020104) (lf 15638241481) (lf 15638241481)) (node (lf 3178857) (lf 6272568599774962565128) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 8191102043237306908684) (lf 1335435)) (node (lf 129204227498147) (lf 117653516009496) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1035927976698921014) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 1053962167089184858) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 100064618856502) (lf 8191237155624174780436) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 136347898544152) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 954868679756480570) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 1130493676355878932) (lf 3293455) (lf 3293455))) (node (node (lf 954862087049461892) (lf 112159515082828) (lf 7453250302382673575962) (lf 954862087049461892)) (node (lf 12685058205) (lf 85770363600924) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727093284) (lf 8634058116775067467840) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522875) (lf 1130531061228175402) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 126452897923174) (lf 11408965674) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 7896026217641687826484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234498218) (lf 1008918475173527628) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3252619) (lf 90169080578056) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 94566456066059) (lf 7231979437793722482700) (lf 4630814725)) (node (lf 97318390292645) (lf 963880277192015896) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 7527172402059630149686) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 1117015861346893920) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 128652189450298) (lf 6493992586751244533782) (lf 1695879)) (node (lf 1098981675319459988) (lf 810733703289798684) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101305045) (lf 109959619084346) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 1130500273559961622) (lf 3244315) (lf 3244315))) (node (node (lf 31337759285257) (lf 116556688949259) (lf 747687701855387684) (lf 31337759285257)) (node (lf 12886466734) (lf 864785690750566444) (lf 12886466734) (lf 12886466734)) (node (lf 7047274535) (lf 9150639008433912496192) (lf 7047274535) (lf 7047274535)) (node (lf 3244363) (lf 1130514569895690302) (lf 3244363) (lf 3244363))) (node (node (lf 12148056227) (lf 136348502573176) (lf 1044931877552980016) (lf 12148056227)) (node (lf 1477237857281671176) (lf 864790092018352180) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 69826438324303) (lf 8486511196778003169364) (lf 69826438324303) (lf 69826438324303)) (node (lf 3892510731) (lf 7010555456314998652936) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 40133852209157) (lf 981883680853491723) (lf 7453160227091591118868) (lf 40133852209157)) (node (lf 11879702695) (lf 1053958868151468056) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 8486457137089800208438) (lf 14295916741) (lf 14295916741)) (node (lf 991329) (lf 128651317084266) (lf 991329) (lf 991329))) (node (node (lf 1812127763) (lf 918844280247222283) (lf 8781415873493153955862) (lf 1812127763)) (node (lf 135802505322663) (lf 7822320292945868685340) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025162959) (lf 1053962166686400570) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162411) (lf 1103492969715548186) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 765703199876530214) (lf 1286173)) (node (lf 13624713411) (lf 8265096202707324796972) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 8043744296414825070664) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 1130534363923857512) (lf 3440987) (lf 3440987))) (node (node (lf 161635054706722) (lf 810742494416699416) (lf 1044942872669356088) (lf 161635054706722)) (node (lf 120410282221763) (lf 963869283820683316) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 981902374027870294) (lf 811059) (lf 811059)) (node (lf 123154362794008) (lf 7453367386077380771848) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 82472767504396) (lf 548883)) (node (lf 96768164659336) (lf 954863182198259736) (lf 8781695118660283990078) (lf 96768164659336)) (node (lf 112713566560397) (lf 1053941277307781172) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 8412724223781565628506) (lf 2007253) (lf 2007253))) (node (node (lf 42334217707533) (lf 1008906381149601846) (lf 855765297222058004) (lf 42334217707533)) (node (lf 11879686289) (lf 1035953265466703896) (lf 11879686289) (lf 11879686289)) (node (lf 15101255881) (lf 1026920778115612726) (lf 15101255881) (lf 15101255881)) (node (lf 3260681) (lf 1130493675819008012) (lf 3260681) (lf 3260681))) (node (node (lf 83418980840614172431630340) (lf 109960223506504) (lf 8560199059796312801302) (lf 83418980840614172431630340)) (node (lf 11511308769138242404404) (lf 981870488190664732) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15772475619) (lf 8412616123096857378880) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 1130514568285077542) (lf 3359031) (lf 3359031))) (node (node (lf 12953297041) (lf 123154631475296) (lf 111061815083046) (lf 12953297041)) (node (lf 125907840344261) (lf 1035922479812231212) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076604459) (lf 1053952272424058952) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 7453160220494521352200) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 954857688331354156) (lf 7453250294686092181516) (lf 1597603)) (node (lf 1053937981860438154) (lf 136347495383064) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972619) (lf 100064014319670) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 1117012562812010586) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046286980775231620) (lf 109960491499578) (lf 130851816718356) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 7084324429206577840156) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224209946) (lf 1035933474257109050) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 137998641856532) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 112159515197516) (lf 909811792090693658) (lf 47832447000599)) (node (lf 35738356244535) (lf 8043591158634331406380) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307766132933) (lf 8412724209487914467392) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 1130514568956166192) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 128652189499498) (lf 7231979454286396899370) (lf 11476983971)) (node (lf 6912925769) (lf 8633895980591412068404) (lf 6912925769) (lf 6912925769)) (node (lf 15906726117) (lf 112158642667596) (lf 15906726117) (lf 15906726117)) (node (lf 3539321) (lf 7010510420318724866056) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 98965375107124) (lf 7453367388276404027404) (lf 13221568645)) (node (lf 97318390243469) (lf 1053952271081603096) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8633977046484216512566) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 1053967664647323748) (lf 1941725) (lf 1941725))) (node (node (lf 1140957193) (lf 9329164346) (lf 747680005273993238) (lf 1140957193)) (node (lf 34638441930775) (lf 7896026204447548293148) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832803997) (lf 1035940071326974010) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 1130514567211335702) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 1008923973335646294) (lf 7010528450110397169700) (lf 1269787)) (node (lf 35738356228145) (lf 94566456180780) (lf 35738356228145) (lf 35738356228145)) (node (lf 131407277777123) (lf 1116998269160849472) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 16845930564) (lf 3490125) (lf 3490125))) (node (node (lf 12148121765) (lf 819740897712504856) (lf 8560145030894435418160) (lf 12148121765)) (node (lf 15638012041) (lf 900818889037381684) (lf 15638012041) (lf 15638012041)) (node (lf 131407344877742) (lf 1026937271729553492) (lf 131407344877742) (lf 131407344877742)) (node (lf 109960223064088) (lf 855758700152291336) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1188989885118226436) (lf 1035926879402246196) (lf 6051225691885624573972) (lf 1188989885118226436)) (node (lf 12819226795) (lf 981902372551442456) (lf 12819226795) (lf 12819226795)) (node (lf 14832803989) (lf 8043744286519220420662) (lf 14832803989) (lf 14832803989)) (node (lf 794689) (lf 1130484879457419272) (lf 794689) (lf 794689))) (node (node (lf 14161191059) (lf 963880280480464968) (lf 8191147084731138834454) (lf 14161191059)) (node (lf 1107989974220161190) (lf 8412634117704157593628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269373646) (lf 1026943867054456890) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309867) (lf 1130531060154433562) (lf 3309867) (lf 3309867))) (node (node (lf 156132597465100) (lf 119856096477274) (lf 8781415882289246978086) (lf 156132597465100)) (node (lf 15235375299) (lf 8043744281021662281772) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 963880279876485192) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277151) (lf 6493884492663606050824) (lf 3277151) (lf 3277151))) (node (node (lf 12282290339) (lf 1053936877918584856) (lf 1071967769371164728) (lf 12282290339)) (node (lf 129206509461699) (lf 981883682330198068) (lf 129206509461699) (lf 129206509461699)) (node (lf 2056437) (lf 8486511197877514797142) (lf 2056437) (lf 2056437)) (node (lf 128652189450264) (lf 122054918258696) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 693631312187310092) (lf 1138821)) (node (lf 127555161325704) (lf 1026920777309929496) (lf 127556905664586) (lf 127555161325704)) (node (lf 1062970472097464516) (lf 864791188308705334) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147495) (lf 1008926171754922074) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1026920779927552054) (lf 999880487445397524) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1053968763756265496) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 1035927978309894198) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 137998104985612) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 981896874993221643) (lf 8560289131788860375062) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 1026906484464451612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442787) (lf 7822338327135587500096) (lf 15772442787) (lf 15772442787)) (node (lf 3211577) (lf 1130534359494672422) (lf 3211577) (lf 3211577))) (node (node (lf 12886179984) (lf 125353386295396) (lf 122056931524646) (lf 12886179984)) (node (lf 125908377247941) (lf 9150638997438796218412) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630361895557480490) (lf 8412670172889455689804) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539307) (lf 7010456377123196321800) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 7453277316283856453644) (lf 1409359877)) (node (lf 26941055131685) (lf 981890277923356696) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 7896071254737473241142) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 9150612004428334268512) (lf 2039929) (lf 2039929))) (node (node (lf 1216014782356914186) (lf 117657073008698) (lf 693636809745448982) (lf 1216014782356914186)) (node (lf 1387139475112755220) (lf 774704905331245084) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224371956933029675162) (lf 105561572507706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 16442884116) (lf 3211543) (lf 3211543))) (node (node (lf 118209782145171) (lf 1008922873824018516) (lf 1071941381091950618) (lf 118209782145171)) (node (lf 69823216705567) (lf 9150395803058917769260) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229124) (lf 1008911878103760960) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162439) (lf 138001460478008) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 128651317035019) (lf 107763548586026) (lf 15235113123)) (node (lf 1468229558850879554) (lf 981883680853540916) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 15906676909) (lf 8486466160781729382484) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 6494019600652427411464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 900818890849321012) (lf 8191264172823892541452) (lf 11074183301)) (node (lf 130303739076749) (lf 954875276826345496) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 7822338321638029361206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735103) (lf 1117018060370149476) (lf 8523735103) (lf 8523735103))) (node (node (lf 1187981) (lf 105562176880704) (lf 8560036930209727168534) (lf 1187981)) (node (lf 34638307581975) (lf 954848888547131420) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 1035944469373550650) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260709) (lf 1130534358420930582) (lf 3260709) (lf 3260709))) (node (node (lf 85232590831888008332066826) (lf 1053959969877868630) (lf 999889283538419748) (lf 85232590831888008332066826)) (node (lf 12953575613) (lf 7822320301741961707564) (lf 12953575613) (lf 12953575613)) (node (lf 9076870068535266394278) (lf 8265060189303468556360) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 1130525565817438282) (lf 3424597) (lf 3424597))) (node (node (lf 15369412773) (lf 963856087935844376) (lf 8781650074967428808752) (lf 15369412773)) (node (lf 58829979639883) (lf 918833288486420532) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 1053958868554301524) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 116557292929048) (lf 999873890375630856) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 13490069641) (lf 98964502642699) (lf 6272631656766815633428) (lf 13490069641)) (node (lf 16040583343) (lf 1117010363385823256) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 9150548930943806783542) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1130494775062216712) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 1008916277022687304) (lf 10066788374) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8412670146501176623132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 125351842578490) (lf 1843423) (lf 1843423)) (node (lf 3506477) (lf 1130500274499485732) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 1026943867054456843) (lf 882796790993584166) (lf 86322065875085)) (node (lf 46734412161093) (lf 9150566939844758159404) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 981894678385999944) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3514795) (lf 8190984947447971807240) (lf 3514795) (lf 3514795))) (node (node (lf 15503646887) (lf 900818886352863256) (lf 1044957166320730168) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 1008905281033994292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023651) (lf 8486529212276024311894) (lf 2023651) (lf 2023651)) (node (lf 136348770959384) (lf 5534689831825006821388) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 1204359) (lf 819749699509993516) (lf 738667308461096972) (lf 1204359)) (node (lf 10994520700901422022666) (lf 1116992771199516696) (lf 130857453863016) (lf 10994520700901422022666)) (node (lf 8707854107422429315212) (lf 963870381587251254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800663) (lf 1026940570264436826) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552868493) (lf 100064618741814) (lf 8560145015501272629268) (lf 112711552868493)) (node (lf 3959840787) (lf 1117021358502264856) (lf 3959840787) (lf 3959840787)) (node (lf 136354475983060) (lf 1116992771199991862) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162383) (lf 16845471756) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 1035940073810214988) (lf 7010510430214329516058) (lf 117110136283269)) (node (lf 12953559221) (lf 1035913684658733084) (lf 12953559221) (lf 12953559221)) (node (lf 57731139018789) (lf 8486466149786613104704) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 1130511270018580522) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 126452897808486) (lf 7453277332776530870314) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1116987274044571692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307900334283) (lf 9150548943038434689100) (lf 130307900334283) (lf 130307900334283)) (node (lf 3391859) (lf 6272631650169745866760) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 94565516541963) (lf 9395699724) (lf 2483134469)) (node (lf 1351106279510458404) (lf 105560632983576) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 8633941017687197483062) (lf 6107619411) (lf 6107619411)) (node (lf 16712130793) (lf 1053965465624068192) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695889) (lf 125353654517818) (lf 8191048005539336503318) (lf 1695889)) (node (lf 1098981675319574692) (lf 8412526031313100505116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305051) (lf 1026930672914726970) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 1130488178931875862) (lf 3408153) (lf 3408153))) (node (node (lf 117659959222406) (lf 116555749425163) (lf 111061009776666) (lf 117659959222406)) (node (lf 11732696719070832541726) (lf 8486322023603420708908) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9003074085041038983332) (lf 8634112159970596012096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 138003608223800) (lf 3342663) (lf 3342663))) (node (node (lf 10773132750418740527108) (lf 136348770959472) (lf 855780690384846896) (lf 10773132750418740527108)) (node (lf 7047028805) (lf 8043645206227906461748) (lf 7047028805) (lf 7047028805)) (node (lf 62129856929895) (lf 8634058127770183745620) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567328481304) (lf 7453250292487068925960) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1122439) (lf 954862086377865268) (lf 6272568606372032331796) (lf 1122439)) (node (lf 8707709976289488486540) (lf 963886874261880856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531270608053633044) (lf 918834387998048310) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040497) (lf 1117019159479058534) (lf 1040497) (lf 1040497))) (node (node (lf 1450129) (lf 1116998270033264704) (lf 7010528442413815775254) (lf 1450129)) (node (lf 93696104703966975552176150) (lf 7822284264148849655836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364451407) (lf 117655261069370) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 1130500273828397082) (lf 3227943) (lf 3227943))) (node (node (lf 85772310036618) (lf 117656200593419) (lf 111061680865316) (lf 85772310036618)) (node (lf 1597507) (lf 8265060173910305767468) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 8412670170690432434248) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 16846143582) (lf 3359063) (lf 3359063))) (node (node (lf 125906229436549) (lf 1053928081825431576) (lf 999903577189630008) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 9150539922645040398388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1117009264277127252) (lf 974947) (lf 974947)) (node (lf 117653515730955) (lf 104462731952136) (lf 117653515730955) (lf 117653515730955)))) (node (node (node (lf 221195) (lf 864791193341919286) (lf 7231862348601457147924) (lf 221195)) (node (lf 62125695672337) (lf 119854284357656) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134423) (lf 8486484158687564480566) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 1130507969201946632) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496403) (lf 1035937874786959432) (lf 7453340372176197894166) (lf 15944596496403)) (node (lf 35737953558553) (lf 9150539909450900865052) (lf 35737953558553) (lf 35737953558553)) (node (lf 7181475939) (lf 126452293746746) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 16845668388) (lf 3244337) (lf 3244337))) (node (node (lf 14832345229) (lf 123154362925152) (lf 1044926379994841126) (lf 14832345229)) (node (lf 97926681079912863791333380) (lf 8634085127377715462188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016103) (lf 1026930673720262728) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 7453151213295266594824) (lf 3457381) (lf 3457381))) (node (node (lf 15637733541) (lf 1053941275965161496) (lf 107764890763326) (lf 15637733541)) (node (lf 1679437) (lf 9150611980239078457396) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 1035945569556414550) (lf 2056403) (lf 2056403)) (node (lf 810733698323546123) (lf 7453151215494289850380) (lf 810733698323546123) (lf 810733698323546123)))))) (node (node (node (node (node (lf 286731) (lf 900805696441352220) (lf 6493929530858903093260) (lf 286731)) (node (lf 15637815461) (lf 864791188308672536) (lf 130854635290686) (lf 15637815461)) (node (lf 182524098150412) (lf 1035926878798266420) (lf 182524098150412) (lf 182524098150412)) (node (lf 9224480056518695862450) (lf 1117010363386036310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 954863185889493046) (lf 7231889370199221420052) (lf 1400971)) (node (lf 106114751783085) (lf 1053965465221333016) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255893) (lf 1008906380545622070) (lf 15101255893) (lf 15101255893)) (node (lf 3178761) (lf 1130534357481406472) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122309) (lf 109960491827272) (lf 107762206408726) (lf 46732801122309)) (node (lf 66524279119897) (lf 963856089681149980) (lf 66524279119897) (lf 66524279119897)) (node (lf 15772459235) (lf 8456634426) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 1130507971215212582) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 8560145025396877279270) (lf 4228112407)) (node (lf 125907840311491) (lf 9150611975841031946284) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016073) (lf 9150620998433449492552) (lf 16712016073) (lf 16712016073)) (node (lf 3211625) (lf 675614714654539784) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597579) (lf 918828887084204043) (lf 765688906225369100) (lf 1597579)) (node (lf 129204361715875) (lf 119852807700504) (lf 129204361715875) (lf 129204361715875)) (node (lf 778319) (lf 1053942375476838454) (lf 778319) (lf 778319)) (node (lf 16712130791) (lf 1053962168028708954) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 100064887291958) (lf 111060607123476) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 6641602571436743295004) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 963875879145439290) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1130494775867523092) (lf 3326223) (lf 3326223))) (node (node (lf 7822230220957683957892) (lf 1117004865827602443) (lf 8781415875692177211418) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 1116978477951549468) (lf 12684992669) (lf 12684992669)) (node (lf 128108474425541) (lf 981890279399964736) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211583) (lf 1130534359763107882) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 126452293746699) (lf 999892582073303082) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8264961099116549947444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023324234301610) (lf 1026932872743518284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375481) (lf 8191093033839028895752) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 94567329153068) (lf 7453340366678639755276) (lf 9463472261)) (node (lf 97318390292621) (lf 981894675969933336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 7822320307239519846454) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 1035953266137808996) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 7516667915) (lf 738672806019235862) (lf 1695919)) (node (lf 1499191) (lf 819740897981153308) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 954875276826345530) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 137998776074262) (lf 3277083) (lf 3277083))) (node (node (lf 1261038683667218452) (lf 116557561708628) (lf 7010510435711887654948) (lf 1261038683667218452)) (node (lf 105565935550638) (lf 1053936877918699564) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913024039) (lf 1053947874377547840) (lf 6913024039) (lf 6913024039)) (node (lf 3293515) (lf 16845881406) (lf 3293515) (lf 3293515))) (node (node (lf 15369281699) (lf 136347898544139) (lf 1071953475719856176) (lf 15369281699)) (node (lf 15638012101) (lf 864790092957876276) (lf 15638012101) (lf 15638012101)) (node (lf 131407411994831) (lf 1008922872280514644) (lf 131407411994831) (lf 131407411994831)) (node (lf 9328607256) (lf 7453277314084833198088) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 40133852274697) (lf 1008905281637974068) (lf 82473304375316) (lf 40133852274697)) (node (lf 12819243183) (lf 116555749425176) (lf 12819243183) (lf 12819243183)) (node (lf 14295916693) (lf 954863184077553718) (lf 14295916693) (lf 14295916693)) (node (lf 991297) (lf 1117021358905032810) (lf 991297) (lf 991297))) (node (node (lf 10134659219) (lf 918844284475113544) (lf 792716001547780118) (lf 10134659219)) (node (lf 135802505322647) (lf 8486403079600620503068) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099727) (lf 119854284357690) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195179) (lf 1130514567479771162) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 1026940568519524363) (lf 7010528451209908797478) (lf 15944730714125)) (node (lf 14161584323) (lf 954857686519414828) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 8265105225299742343240) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 6051162634893771505672) (lf 3473755) (lf 3473755))) (node (node (lf 161635054829607) (lf 954857684640038936) (lf 1071964470836232248) (lf 161635054829607)) (node (lf 129206375243971) (lf 963869284760207412) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 9150566962934502342742) (lf 679987) (lf 679987)) (node (lf 123151744958475) (lf 107761266884616) (lf 123151744958475) (lf 123151744958475))))) (node (node (node (node (lf 548899) (lf 963856091493089308) (lf 8191029985643268849676) (lf 548899)) (node (lf 127555161342116) (lf 963870381587218456) (lf 122058944790596) (lf 127555161342116)) (node (lf 130305886871693) (lf 1116991671688364084) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007221) (lf 8486511200076538052698) (lf 2007221) (lf 2007221))) (node (node (lf 42334217805837) (lf 1008906378532012043) (lf 882786895388934164) (lf 42334217805837)) (node (lf 106114751766673) (lf 1053967664244621336) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950551) (lf 1026920779055136822) (lf 16711950551) (lf 16711950551)) (node (lf 3293449) (lf 1130494775330652172) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840616371454885892) (lf 954875276826345483) (lf 122055857782806) (lf 83418980840616371454885892)) (node (lf 11511308769138242404376) (lf 1008892085954936860) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15504007363) (lf 8633977051981774651456) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 16845684774) (lf 3408183) (lf 3408183))) (node (node (lf 15100780689) (lf 125351842578443) (lf 8191264187117543702566) (lf 15100780689)) (node (lf 125908377215173) (lf 9150620983040286703660) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630363545429098570) (lf 1117002666804641864) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 82472499068936) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 963864884028997643) (lf 93467883945996) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 8456192024) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714443) (lf 7379562420672666271798) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 8486529217773582450784) (lf 16577781943) (lf 16577781943))) (node (node (lf 139275) (lf 116553870163979) (lf 8560289130689348747284) (lf 139275)) (node (lf 1387139475112869924) (lf 7822194192156302082076) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558295504352788506) (lf 1053947873035026490) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 1130507970007253012) (lf 3277077) (lf 3277077))) (node (node (lf 10256632915856673923090) (lf 963886877818667092) (lf 10335223834) (lf 10256632915856673923090)) (node (lf 69823350956091) (lf 8486313016404165951532) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307766132901) (lf 8634085138372831739968) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 16845766704) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 1117021358502264843) (lf 7453340383171314171946) (lf 12013854883)) (node (lf 6912860227) (lf 819754095744565300) (lf 6912860227) (lf 6912860227)) (node (lf 15906726093) (lf 1117004866230616140) (lf 15906726093) (lf 15906726093)) (node (lf 3187075) (lf 7453232278088559411208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 864790093830291508) (lf 107761535320076) (lf 10000375941)) (node (lf 103915728511117) (lf 109958679560216) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 900819988549009462) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 1053967665586847844) (lf 1941693) (lf 1941693))) (node (node (lf 3288473613) (lf 900825487919087680) (lf 7453232285785140805654) (lf 3288473613)) (node (lf 31339772698647) (lf 8412535038512355262492) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832738461) (lf 1117004865827602490) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 16845553686) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 1008923970718318603) (lf 8781415881189735350308) (lf 50031738724379)) (node (lf 4362592313) (lf 8043645201829859950636) (lf 4362592313) (lf 4362592313)) (node (lf 135805726957799) (lf 7822338331533634011208) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539277) (lf 1130534361507938372) (lf 3539277) (lf 3539277))) (node (node (lf 11611185285) (lf 85765799510040) (lf 107763951239216) (lf 11611185285)) (node (lf 127556839309448) (lf 900818889976905780) (lf 127556839309448) (lf 127556839309448)) (node (lf 1076488969238724782) (lf 8634112170965712289876) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 109960491499544) (lf 882780298319167496) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1188989885655097348) (lf 98963563118603) (lf 693635710233821204) (lf 1188989885655097348)) (node (lf 16040452267) (lf 1008923970718318616) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 8412679167994082541622) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 1130485978969063432) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 963880280748900424) (lf 855766396733685782) (lf 10403111059)) (node (lf 1107989974220161174) (lf 918820093407363100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123160269340878) (lf 123152819290170) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 1130534358689366042) (lf 3375405) (lf 3375405))) (node (node (lf 10537361557) (lf 1117012563684425818) (lf 792724797640802342) (lf 10537361557)) (node (lf 1017928978064244931) (lf 963864885774172204) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129454227529) (lf 8265123239698251857992) (lf 62129454227529) (lf 62129454227529)) (node (lf 3318163) (lf 7010393326728413020168) (lf 3318163) (lf 3318163))) (node (node (lf 15503515811) (lf 94565516541976) (lf 14898937912) (lf 15503515811)) (node (lf 129207314800843) (lf 981883683269722164) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007267) (lf 1008923971792142422) (lf 2007267) (lf 2007267)) (node (lf 9060614168) (lf 127552476479496) (lf 9060614168) (lf 9060614168))))) (node (node (node (node (lf 1204357) (lf 1053928084040663068) (lf 7010456379322219577356) (lf 1204357)) (node (lf 1400875) (lf 1035927976698888216) (lf 8560289160376162697290) (lf 1400875)) (node (lf 990904631520952460) (lf 900819985864540214) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147479) (lf 8486529214475047567450) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136398098442) (lf 1035927978913873974) (lf 1044916484390191124) (lf 81000834017453136398098442)) (node (lf 3691421747) (lf 126451354222616) (lf 3691421747) (lf 3691421747)) (node (lf 16711852233) (lf 1053942375879884854) (lf 16711852233) (lf 16711852233)) (node (lf 3244301) (lf 1130507969470382092) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 981896878281670732) (lf 8781650060673777647638) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 1026906485403975708) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8634112179769926238370) (lf 8634031095177303195712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227961) (lf 1130500274902138922) (lf 3227961) (lf 3227961))) (node (node (lf 15033663632) (lf 125352782102539) (lf 8560289140584953397286) (lf 15033663632)) (node (lf 117111747289221) (lf 1053936879261270060) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355938164155175485482) (lf 954875278705459276) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3285391) (lf 7453178234893030866952) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 1035922481624170540) (lf 96766418878476) (lf 2483101701)) (node (lf 26941055131661) (lf 1026926274868150296) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8043645207327418089526) (lf 5839167571) (lf 5839167571)) (node (lf 8121147497) (lf 1026943868799320160) (lf 8121147497) (lf 8121147497))) (node (node (lf 1187979) (lf 119852807700491) (lf 7010456384819777716246) (lf 1187979)) (node (lf 103915996995749) (lf 774704906270769180) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029609626) (lf 918844280247222330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 16845537300) (lf 3227927) (lf 3227927))) (node (node (lf 100065692762246) (lf 1008922874092453972) (lf 7453340374375221149722) (lf 100065692762246)) (node (lf 11732417495893935570974) (lf 810742499382820908) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9003074085041039229092) (lf 8634103152771341254720) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 138002265882680) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 128652189614186) (lf 111062083518506) (lf 8338730055520019054755)) (node (lf 1468229559387799624) (lf 1053941275965210676) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 15906480301) (lf 8634040113371674230868) (lf 15906480301) (lf 15906480301)) (node (lf 85763786211339) (lf 765686707202113544) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 13221666949) (lf 918833285130780683) (lf 122055186694156) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 1026932871938015256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 8486421108292781178934) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 1053968764158951526) (lf 8523604031) (lf 8523604031))) (node (node (lf 11879456909) (lf 105560632983563) (lf 8781397859094644441110) (lf 11879456909)) (node (lf 65425170161703) (lf 963856087936090140) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701911) (lf 1117009263874179130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 1130493676758532122) (lf 3309861) (lf 3309861))) (node (node (lf 85232590957989897477251082) (lf 117656804786262) (lf 7231979450987862016036) (lf 85232590957989897477251082)) (node (lf 12953575601) (lf 900814490990870572) (lf 12953575601) (lf 12953575601)) (node (lf 1071984270166999206) (lf 918844282663174216) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473749) (lf 1103509465611436106) (lf 3473749) (lf 3473749))) (node (node (lf 15369281669) (lf 981870486713761816) (lf 882809985133166648) (lf 15369281669)) (node (lf 58829979607107) (lf 8412670159695316156468) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913457) (lf 1053958869493825620) (lf 62129856913457) (lf 62129856913457)) (node (lf 116553869885451) (lf 1044909887320424456) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 900799099506311300) (lf 98965375664180) (lf 6493992585651732906004) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 117656200593432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376054867) (lf 963870384271835190) (lf 6376054867) (lf 6376054867)) (node (lf 3227907) (lf 1130496974085505032) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 999881586957025302) (lf 14161240211)) (node (lf 35737953558581) (lf 8486457122796149047324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 125352782102586) (lf 1843421) (lf 1843421)) (node (lf 3522861) (lf 137999715598372) (lf 3522861) (lf 3522861))) (node (node (lf 10537312397) (lf 1035951068658057312) (lf 909818389160460326) (lf 10537312397)) (node (lf 55530505183301) (lf 981879285223211052) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835916005) (lf 1008916275210747976) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 5682263782215928414216) (lf 3375461) (lf 3375461))) (node (node (lf 8486322024707295297670) (lf 963869282075574296) (lf 1071978764487606328) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 8486529193584326639668) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023635) (lf 1026938370301657174) (lf 2023635) (lf 2023635)) (node (lf 9060728856) (lf 6051198665889813790732) (lf 9060728856) (lf 9060728856))))) (node (node (node (node (lf 1335431) (lf 94567328596012) (lf 7453223273088327909388) (lf 1335431)) (node (lf 10994736873683535806474) (lf 100064014286872) (lf 8781695136252470034526) (lf 10994736873683535806474)) (node (lf 1062970472097415308) (lf 981884780365168694) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523800631) (lf 8634112174264247173210) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293049477) (lf 100064887177270) (lf 8781505944386189901844) (lf 95118293049477)) (node (lf 12282405043) (lf 128651317035032) (lf 12282405043) (lf 12282405043)) (node (lf 136353804878024) (lf 100064014762038) (lf 136353804878024) (lf 136353804878024)) (node (lf 3211535) (lf 1130534357749841932) (lf 3211535) (lf 3211535))) (node (node (lf 810733704834072708) (lf 1053954470104891403) (lf 7453232287984164061210) (lf 810733704834072708)) (node (lf 12953559213) (lf 1053928082228723740) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339076) (lf 963875880890449984) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440955) (lf 1130514568553513002) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 126451354222603) (lf 8781442906086034505770) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 819754092120686644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307900137643) (lf 8412697194487219961932) (lf 130307900137643) (lf 130307900137643)) (node (lf 3424627) (lf 6493992579054663139336) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630618117) (lf 94567329038380) (lf 999876089398886412) (lf 4630618117)) (node (lf 1351106279510458380) (lf 105561572507672) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839151171) (lf 864791191529979958) (lf 5839151171) (lf 5839151171)) (node (lf 136905708437736) (lf 1053965466563592288) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1433739) (lf 126453166161978) (lf 8781343815899115896854) (lf 1433739)) (node (lf 1098981675319574676) (lf 8486313007608072929308) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832853205) (lf 1053952271081603130) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 1130493676490096662) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 116557561593940) (lf 122056126218266) (lf 13745439023113)) (node (lf 106115691372719) (lf 8633895976193365557292) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 1035933474928508992) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 138004279394360) (lf 3408201) (lf 3408201))) (node (node (lf 10773348923200854310916) (lf 9060728944) (lf 882802288551723056) (lf 10773348923200854310916)) (node (lf 4899512329) (lf 8412580087702768582708) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574827) (lf 981901274516242516) (lf 69826572574827) (lf 69826572574827)) (node (lf 98965375057944) (lf 93467615510536) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1237127) (lf 963869285364187188) (lf 675621311724306452) (lf 1237127)) (node (lf 8707709974640019669132) (lf 981901273039798296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531270608053633044) (lf 7896161326730020814902) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 126452293828710) (lf 1040481) (lf 1040481))) (node (node (lf 1204243) (lf 105562176995392) (lf 7453250300183650320406) (lf 1204243)) (node (lf 105015642841255) (lf 8633941003393546321948) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424664121374) (lf 1117010363385823290) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 137999044509722) (lf 3260711) (lf 3260711))) (node (node (lf 119857237680266) (lf 117657073336406) (lf 122056797306916) (lf 119857237680266)) (node (lf 565315) (lf 918828889500385324) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8634031099575349706824) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 16846225512) (lf 3424599) (lf 3424599))) (node (node (lf 8412526040113556504708) (lf 85769423388696) (lf 1044939574134423608) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 954862085505450036) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 8265123247394833252438) (lf 974931) (lf 974931)) (node (lf 117657073008664) (lf 8191210127429340741640) (lf 117657073008664) (lf 117657073008664)))) (node (node (node (lf 352267) (lf 900819990092513334) (lf 747678905762365460) (lf 352267)) (node (lf 1369129474381414416) (lf 1117012562409111576) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16577716439) (lf 981884781841825846) (lf 16577716439) (lf 16577716439)) (node (lf 3293443) (lf 1130514566271811592) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 1053952271081603083) (lf 104463671476246) (lf 29139004497941)) (node (lf 66524816023607) (lf 954848891365916700) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778806339) (lf 128650377510970) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 1130534359360454692) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 123152819290123) (lf 1071947978161717286) (lf 8117414155484147122316)) (node (lf 112713432342723) (lf 1008900882047959084) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638257865) (lf 9150611991234194735176) (lf 15638257865) (lf 15638257865)) (node (lf 3506533) (lf 81372987424776) (lf 3506533) (lf 3506533))) (node (node (lf 11879637129) (lf 98963563118616) (lf 8560172060188781084734) (lf 11879637129)) (node (lf 42336231399437) (lf 1026919679543509044) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 9150621006130030886998) (lf 2056371) (lf 2056371)) (node (lf 810733704162213916) (lf 81373255860236) (lf 810733704162213916) (lf 810733704162213916)))))))
set_option maxRecDepth 524288 in
private def p33586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f49958f20a65f19e4996c6a101694cae041864104da08b4125820ca64b02d434e86a10ce219e434387371deb3bd40365315877619f42f985fb0aba4ac47b08f2f0c86190498a9323264a267c72b8e2119f6397c2e283c9263e09b476d8f1d02a20d7c994c0b5076a1a84993c7a50e6d4c7e958834506920d2c16382830df219c434e86d9016a079c98f53258bae0f347af532387764c72990c6e10ede1cea98ec07f263a3c3c98b86dd0cf21a847748f5d0852061405a531f82a23b6298ec6431e1e4c5c214931ca62b19f498a531d8dc21a0439d83b5076e0d8c23a8f53085a13c298ac0470106190498c93151e423c3c13681e5263706741185319a62a3c3c98bc1a303c94c5605886e10d021cec1dd83b506be49247a65313843633ea988c36308f20ee2987c02904614c160c884eca563021495852fd86c60f6a33ecf6104e219f496f9305261e0d141a482e303ea3cbc1a5807f1d3a08dc98685d71d9e3d7c0c081fd1dd23bf4969816525f94c363208b8d261a2e4a987cf61260a19f496f827100c20d141a481f51e5e3a741a58643046e4c24210842b261e03240c984ed1eb94c3e32088471076170c41b530d8b862e6a985c033019a050c955530980fe08dc983c0cf255d4c1633e92df25863c82981c0df01ca4a6476d530181a2050c05a869d0d4219c433c86870d6e4bfe0348001025d4bf6067803d25eb024413f869525e71ec437d52578c8230a45a0821b192d1ad635a80b49e671e9435b4ebf8c82352c6a185c31a7d2cbe35b87398f4a1a8235ac6a324ae04ba33ec27101aa1ad404192f300c23d841a2834901920d2c17192e9165e08cc33e46ff8d021bfa33ec67d1dd2060476746b38d663bac0c48ebc8d6706040c28ed08cfb10841638ebf1dba3b140728f2903f607f473c8f33028615041e0812f0d661ae4338867d0d0e1ce40378ef5800a0ed275fcea508424abc0fd8b369d4b01f403f8eda966f03447404b2f834a014404186490c8a17fc2fe85fb0bda02a495482bf01f2077c92a81fd070e14d235ac27101064bcc0308f610c9219142ff85ed04b24bd41a2834906960b1c17182bd01aa032497492a91d4a1ad45978ebf055a3b1c59b8ede9d7f3a847518b3783023afa597c641166e2cc40fa85c3165d3afe0728eb725f63cea35aced71d7e1ad2752cea51d7e3bd411a8edd03023b1277acedb03023b0a75fcebf03023b5a752c6490c8a096495485ff0bda0af41a58ef51d4a3b5c35ac07d0d693bd676e8ef51d8a3ca475580e525f54aa6041817725514bee1568141061604bc966d2f90e253a9604182351db63b0c78c80e51d4a0294018804f008e3aa49668e769d4b19040bb8ea9055a05044fe89ff0b7e280a35ac4210c92191412c80830bfe17f477a8ebf1dae3bcc77b80e525f602a405283fd02ee03e4752925502820d741ef812f1df61ad42c686750e860f6a97dc031009e011c7528e73259b050496652f98f5e1aca955c069016a4aac34352f78f2e1b1a97ac27103da0d22979c641035a08c2930d26104fd4bc61458344a5df02d495786a1069619e41a186dd25db0b1c0f152eb830204ba974c17125a54b9e01a814500d14b9613f926103c54b8e3d786d8a5c31ec436152df8c92191432092db84ba0984043826d25b54b7613092db834e08c239ac7af0e694b6636192d78f621a7a96ac26706ae0d12969c64325a302140af52a78bfe17cc02f806105e24a9a967c6b90f2e1b7a966c0d1259704bc03492c98d661ebc34352c78f621aaa962c7b50f354b0e32092bb810e4aea960c6bb0346078c95fc6810dc11e363d9878ca57b1b8405a86810d494ac632192b0a57709b411652b9810a4ac295bc1a303c54ad624084f0a56713d427652b181de058a957c27f255b02d437c92ab8f5e1a72954c04f01494a9e0618348a54b02ec1a452a3a5424a2e32d928aa5432e7494fc65d17314a764f8865d13dd4a6e0ea9262a533190c94bc08502c54a2e3318b9a83634a2c38d41af835e06c4303409b8136107a94ac14f02d11c0e3d98702a527183c14f82bea5230d14947c0c709dd4a360d5802e8e1b1ed438647718ea61ecc3b8528b8f6a1c02944c43908b50b6e09682da8f3f1e7c2f447558d9a1afe3d587548d0b1a1435f47698ed21dd439152878ea21d863da8760a50b1d443aec7b50eb94a0e15892818e121a143ac845a97132e2432e8b84a4ff49dc303527d856249ee36687058f561c1293cc43d095549de014802b0a2d49d6312812d08f548d62fd85ef246949ce1908652a4e309b4114422b84d608aa937c43708b149b600b802b073d49ae04381a704da08aa124c1a7049208a2934c4c5032d499e2638196a4cb0ae4075811ea4c7183c18e82bca4c31b6492fc7af0df1497618f8652a4b702f40cb525980ba036403b52578f2e1ae292ac0c1018a00ba0d5c1a90356181a929c62909d5494606c8194a49f10c4064445581da1152926c4c70835492e06c8196a4930364923c05d079201da922c0e70241490e263841ea4831904681523f86b248f606e8292a47709a42e952399cfe129c7415237899e0c9c3295235864248ce2678652a46309bc116522f835a08a23bcc7b30ef148b62db922b898e194a914c3d3095d489e2238449005d489614d832d0629482e90585492309488e0d6826b03ed4886269843d0951) (ReplayFast.packedGroup 6 0x81476e4beb8106034c99a805d269a19242f686430bfe19041a280c925aa4d1c0c88099057e2fc42188beb09aa3baa9aed3471d454d6e1198ee11cfa4d6474b80d302e24cd29acc239046e3be41028f2aa6a7190c9a98ee1010a4ac4764816325d203a474b8eaf019a04fc9ab80690d0e1a243d787b10db21aac95b8f0702be3a5c11c82371df207e4795415f810a190c9aa8eaf021205940af5355810a190c9aa5357810a190c01980351d2e3abc9aac0e902ea05829a9d34d269e4d461a2835704663b7411b8e8b0c9217b42ff86411dbe4d1c75182bf028a27f29a7c6490bda17fc32092f325624c1415f92d51d563b14794814113f94d3613a826701314d2e2e08f60a60b4ac42ff85f30c8209e404c827506924c14178534781aa4aa29a2cedb0b1a3b9a91cd2391ce14cee3208b37886217421ecc279013209d41a492c3261209e404c82750bfe17cc16382f1068a0d2c9588ea52676032c05880cf1e424d0c060842f08622cdc7878e9d1dd23d747a992b7008e02a41b184a70dc20ff43b7874707b14d0e32085d0a6774ac413f86fd0f4a1b7475286412676079c9a0c53f0b994cee3208ed90ba2108421892af030a3c42985c43109d94c2613c809904ea19041a4930583ea1732981c0d326694bce0749298a5df19042e64b3185322cc2746c7af0dc919e633c8e8d1d213c4e2a481e69da71e9436e4ecb9d863aa473b8681827e04ba33cc23b046e3bca33ac7a50d1519c605a8b2f0265150e3218542813319f404c8f0e8a8711d423c84f11e2102662a180991ec219f432186410bfe17ec2f992a705e24a9499b80bf018e09b433883fb0aba006c1ae83650cea3b2c76184290a924c5c37086810e760ed41dd83bf00ee39ba33acf3b059e152464a85bf192519c633e8099266e09b405f85f30bfe0bc41a1834b254a4a9c2a186791ec23cbc32486450bf63b3479b8675059e068c0f186d90ce21be47478ed301a2033c73f8e9b041209640db93449da709fc141821b0b7e30b2747c5fb0be615549a08f5896630abc0d883168e371ed438d4543813219f42ff85f30a860bc41a14543813219f42a18b3126763b0a598c543013219f47b085fb0be61574598933b1e012cc632085ff0be60bc41a4826d1e3215241678c908ceb4cec78f45438cf20264797867d0c8217fc2f9807f05e24a942a18ecd1e1a3cdc0d182cf256e1b6c33a86e7043e08cc11b8e9b25524c0475945438cfa026499b80c7017e17cc2ff82f1254a085c03f834b1ec23cbc32186410bf60fec2ae802b2532150c7698ec116623c14982820908523a3c73a4ed38be617ec2ae86410a92395c97793148a8717cc2ff82f10c824cfc7898ed30a860b3c79f4f138c823c4c2eb85411cad3afe3208d3d1d7e17046a34ef18dce4bcc1404ed38c8217ec2f985551da6150e2eb85431cad19e604c8ecf0cfa026499b826d018e17cc2ff82f106864c2c7b086790302062477882cf1dd2190c320929925a603a40c884ed1e463ae42c6930182822862778c6431dbe3bc479e46799e7619f404c933704da17cc2ff82f126163d8421280811e5e0b3c9809343260639dc95b86dd0cf21a8459b80b4a6074cdc13680bf0be617fc178834306964a94953842507a2192432286410bf6082412c81b7268a4d1c9a493030b1a4c2459f8e8d846a3a329a4c04924b14d1e2bf933f0b1a3c82981d3031de64bec75453458bfe17f42fd92e9008e4aa405480f9005e01dc1bf836ea68717ec2f98555267e163479293418bae150c649533f8c82326c64b85c119214c2e7b0842501020264797867d0c8217fc2f985ed1d824cec780858d05e23c141a192a5266e0d2c0638b31260a3a3c73a82091e2618fc2eb86391cc53a3e0688143016a4abc985869d04663a3c33892a90d0e3a9c99ec03500d14c16321818103123b647888ef1a60a4b4a598cf051e02192432286410bfe17b412c8ef1057a08d45988b3f05f227b299dc26d266f17fc2f982f106914cce2a48f0c8133026499946958f621a52956d2ad05014cce33e8f0e81333d842a48098a58b17a49628776a6571524780531f80a2029298ac07f03464c5c986c21f0db61ce63d886e68b8b1ce436e4099a5623d84797867d0bf617cc2ae932b01321714977c6430c824cc413e821b1c3e01fc7878ee9262e10a499986dc8b8b19049898e5681334ac477486490c8a4cac10b930d04b24cdc03f93150cfa17cc2fd855d1ec23cbc321933b1ea602642eb93311e1e3d7c0d193170852082436d8b370cea4bbc3738151043e16fc711409981064ac432186412646395c7108cfb1cbe026498e80a30b8a2cdc1fb80c7263d4cee320858d0bb2395a986c67d0be617ec2ae930d1ec14cde96f932b0cfa17cc2fd855d1e5e3d8498682371d394c363208b8b172216fc986532b8cfa4cdc9958f20a6731a743d78692a6571904043826d045a4cac96f5337a62a017c3208f21010e09b4116823125be00640698076a66b020c02380a495672acc55f81bb16254cc63208cfd0b7e33e2991c6431c4233ec0a78b1aa63b017c03b86490c8e4c66023804902fd4c5698a92df25863c8495893150cfa3d84797932301a2033c735807326314c561dd867d25623cbc7b0931526622cdc98e53338cf2054499646838e7a02d434186a69deb1b6437086710d021a1c39d8ef4a663)) (q (ReplayFast.packedGroup 6 0xa749a6834902be28a414e934d0bda17cc3208b3f05164b0c5c98edb118608040fa863f1dda2e2c2b38b949187190476c93150a7e230a59fc15f053a4d341a24a29853a4d3432092f1172d0a7614e85ed0bfe17ec2f986450c8228a47708b3f05162eb45c1832f1cca0bb40fc820103ea3bb429b8e5b0ac2393a5c1c29d14523b8459f828b175a0a142ff85f3170607d41764b838c82173475f8eee967f28a4770829d0bda17fc2fd85f30c8a19045cb8333167e2e4c17681f9040207d47768537171615845c14bad8c822eb419683331a8d2eb63208c9b065e30f2514d2b1010a0a7432185ff0be619041778a2905162e5c59f833302c63b2479a80e91d5e05044f64a298bfe17cc177829d0bda17ec3228641145230f46a18d4706663b2479a82cf1e0e07e4100863f0a6e3d2c6a2856d1a6d28a62ff85f305de0a743208a29065e0cb464d4a298bfe17cc17785ed0c823b245148b3f175a081c0e8863f1e96322c64c856d192d2eb63208f350c9217b42ff82bd175a0c0c50c4a299e6a19242f685ff0be6190416782f705fe3c1c0fc8201057a302a14ec6490bda17fc2f9864124822d1c1458285195e0d1414e92b105de309c1988ec91e6a0b3c17b8f07176e07e415e429d9dc22fac76f415f8bfe17cc320815f248228a49a6829d256226cc17881f519fe33e4461c5cd26950a76514934d04664b0c14e864102be230c76d8bf91db2068c11183490dd20b1c600c7a50dba4ada5fcc6490bda17fc2fd86450c8207e41008ed7057a14dc6008bb694530a740af8a2917f133ce1988c2697f33b8432088c5046619242f685ff1dbe2fac6578289045a3b6c5fc93511dae0af411c8bb726b63a2a5fcc641046623147708edf17d632bc144822d1db617fc2f98c2717f22fc60fc82ec97d7490432485ed0bfe17cc3208331184e0bb40fc8201057a18fc5db83051a0128a632085ff0be64ac41778c27118a190c32485ed02c603a415f8a29176e0be479d429d82be0a745f88bea980306ec6794bf184660b6495892410c9217fc2f9864106b60bbc6578c2706623cac78d823718012fae0af829d0c9219047708edd1dbe0d6c1a68cae91834c5c18cc53f0b950a7611992c3053a3b6c76e8235046e3b5c745805101324d3432088c501aa3b7c4608beb14510a7632092b125e64c147628eab1e520504514415f8bfe17cc320829d269a057c95889b305e207d496a831897d702a43238645268e0324751842f028a10549248e709787198c732415f84660a749618edb02be08d43a3d2d51db9057e119829d25863b6c9a6815f1dae2f0c1a4834505c63b6495b86e10ede1d1c1ab823325863a9476d92a7269a026476e82371d16020c02880d5015203241fe8421085e4bf47734bc3a69a17fc2f9864106920bc40fa81f90633173404c42d185320aba14ec15f06323b8411982d917d63c6a0afc319053a1c7c3d58711058e0a6c5f892b113663b245e18f3505a24c040af4bc3858e26cc9588ec90d570b3c79a42d9810a190492b415fa5620b1c4d98ec9010a08cc2f685f30c823c1c16c8bc31df207ec0d281fd03f239f4117863f1e564d5c0a18f1b01a208dc0348e970d124d543d88eaf0d5603840af82f705f635125e1d2990bfe19242f681b9057a0b1c4d98085046617cc320802901d208bc7578f1b055a08d45e18f2b05fe0804605c63f18154c0616389b3010a08cc32486411e6a0b3c1ad8f07051207e4974822d1df23a5c11c8f1a98034ba474b4bf1858e0c6477089b3a69a0d2218cc2330c822fc418c82c7066626dc4d98c011db608bc01481ad1db20b5409b8ebc980319044db82332562300492bc22f00524a62600cec3059a3c6218ccbf1065608cc32486430bfe17cc3208319065e3ba404292b105de30f41ad828902c608b40748ec31e324c04754431986560c649588ee8853b0a741958bf106360a6c14c8ee92562021432485ed0c8617fc2f9864105de2eb415f80e902c52fc61958bf1269e4d4c1978bf9046617b42ff85f30c823b7c600925703f2081c176863f19320c1c50c525797f219242f685ff0be619041ad8c3d05da07d40fe8d3d0c7e3bb46a285671a85300632485ed0bfe17cc3208c0106b62f0c61e81d505da34dc0fa81fd1a7a18fc77685631a8930062f685ff0be619040fc820705da18fc7768bad1932075492b856d19152fe611986490bda17fc2fd85f30c8a190476b823504723b7474582bd26ba0bb40fa82010c7e3bb429b935b17f230042b18c0aa6b73b7c119935aa6bb3b7c3208bad26b70ab49ae53538656190464d93531dae08d476e86490bda17fc2fd85f30c8a190417682bd0402303429b81bb1c9d4d4e19586490bfe17cc32082ed1dbe07e476e835b069a351a9a7cbf10c820ccc1968d47269e4d46195864906b63b7c0fc82cb1db14d3e2f685ff0bf619143208ed724c630340dd8e4f0a6e160c76f82fb1ccd2fc619585ff0c822fc4199832d1a8e4d3c9318c0d0c824ba454f82f91d2a08e477b534f8c8219242f685f306b6081c732863f0cc6399a5f8c32b17d74ac418c82330bfe17cc177865d24ad0c662ff85f30c820bbc64d429d8c9217b42ff8641062e0c6414e829b05322fac60682bf057a4bcc770934d17e24d447384bf18466081476e8237268e3a2a5f5c23326a64d6c9a78e7117d63a2c11c82371dae) (ReplayFast.packedGroup 6 0x3d82784c183012e01f49b68f091e424dbc7a7c4291ec13c26321842d09e211d4044864107f60d941ae8f2115f24dbc05a869d0d421ebc3d286870e6e3d3c1d983b9077e1524784536d812e4db49ad9397271a025c790808700fa060c05a86a10f4a1b7439b8641271e3c3499981e503ce067400782c705aa08c41dc8ecd01864e2a9c7c07d1e1e0d8c04380b50d421e9439b86430c8215241dc847509e2031c118819d25794e3604b936d1ec14e2623a86709dff1a843d286dd1e4e021c57c8f150c823bfc131819f0462078c00f8029058e0b5409b8ed4a70b09cc2e8536da6f24db29c0c2d525954de62118f52a6db060c03e80b50d421e9439b8643086213c423a86411ea60d8c1dc853f26da17529bbc43126c3190498443399ec60ce4214807d0346152495e532f8b8633fa04bc0971eb94c962e08cfea6473c447b18f438bf617cc3208b198aba152467c424784c6091a19cd3811e21025e04b937716320ce47a1867d1e8d3d0e9bb809716320ce4395d2d51e8d0ce60c2807d06260ce40688f610cb23cbc39580d11e5e15041008f5e8e5717ec2f993888673109c05a86a30f2e1cac7a18f610cb20ce4797834d1e753d0e7b0865927092c6604b937716323d0c99180d11e8e099c7975323a6ee4de404b8b191ec202243218641018e0fec1b2835d084e061403e80b50d3a1ebc343932f0a924d847844f438be617ec2ae83131ec219649c98cfc96332c647a180d11e8e4b547974f43812e4ddc58c8f61084e061403e80b50d421e9436e8f0f1e8e068c2a48349058e07a258cd3770be619042fd855d012e0c4c7b0865927211a4e1658f40812f109c0c2807d012e1a4c9538f1b04e20d249ca82c705c64dec7614693a6ee025c7b093790112109c0c2807d0c8619047908693018e09b413183fb1e0e3cac1b2854901a24c947a146939e424ddc7b09379272a190c3208089046200b41fc83fd045a08cc2f985fb0aba109c0c2807d016a1a743d78693271e3a7420680a3271a2c6499193938a923c3a58cc6410b7e1704998814f1631025e9bc8089084e061403e86430c82025c06383fb06ca4e4c95382651e3a3c5c01c83bf01a24d8a9c9d3790112190c3208097018e0fec0168f2104c608bc9c980d11e5d4e4e9bb85f30c82190c9bc85fb0aba02241fd836507ee109c0c2807d016a1a743d786871e9e19649c6c6470c8a190420f80a3272619049c64f4fa6c23d3a04bd395012e4e5e9538f20a72b03440668f211e5e091c74e4097a6ee17cc320864326f217ec2ae8089084e061403e8f610cb23c841168231005a0fe404b9393829e4e466818cfd0b7a341a9c7c0330129025e1fe8233016a1a743d786930be617ec2ae8641012e3a74051938d964a2c842de8b1ca71711d409e538999fa4e1e1008552a70b190468185fb0be6341c10085bd0aa633f29c1cf5b0cb20c4c2fd85f30aba4ccc67e5381a5aa19f29bfc6750dd14d7e068842326bd4dde9bb8f5ca65f109c997937e9d2703440668e92a6ff1cdc36e83b5077e4c5c7845377a6ee09a406380bf094e190c3208f5307f60d9418c818500fa3cbc7a680d1084e4c961df9324a6fb0c6495e537b81ca4d729bcc4a71ea54dde32084a71ea64dd621785d0a6e709d42e8537181aa03229b7c0870c8209bc118802d0c8610bc1fd536d84de3c829b5c64104de17429b4cf6308f23b52353c6a701690f5e189864107ad4d9e76884a71d994d962df8ce6a6c702d434e87af0d0e01b29a2c13f02613bbe0af93451ddd0f762c683dca6c300e41df806c87af163432a8d02801b0c4c006800f02b20f5c111535f87824c929aec4790ce14d6e21484231eb54d5e34e80b4a69f068c95ed2bd03c91ece9a780b48f3b1ecc3ce85e897f302445fc86e0a6a3190c9a8832d066233aa61bc643186e34ac1998ca8a6ab0c4c19b525f806e01a277fcf2724be3bfa9a9cf45059a3cda965d2ff0ede1b840f1800b00064b2a97fc68f0d764bfa2e2c5c503cd4d463218c81065e307a9a7c6a30f2e1caa9a5cf2b05aa3b1299cc26706914b5e00880b525ae19ca98fc76f0dd9497e0d3925ea61b017c2408138a603060c03e93008e7b1cbc39e424781061904123822ca61309a42e85301866e054c39692fd8ede1b22978d33901694b6618980b525b2054a953c08715f1497e3208087048a08ba92bc65b1ca549062fd85f30ab13bb609f8eac9d7f19d434b4eab81ca04ba751c31304393a2e21e84d309553406133834499e701fc10e4caf8c921914320826104be326e131823095f3190457c471d8f661c7264cc7970dd530f60488c0b8dda2fe63b7869a97d7020c06b824d263d2be60d6826b046127764ee80ff02062be24eeca65020a27723b1c7b30ec52eb635280b4972b3b849588ec897073af49798ea096a33b1c9588ede8ea71ecc3a94b4785320ac214ec299062d057e14e815f1dd23d1c958864916a22d1c2ff85f305dd2d462ff85f305de0d2c3208bad19e649025a3c35b11851b96372925f04fd230e32088c2967f19045a38b97065e2d42514c1a313674c3495b48c3975a32ba0afc29d02be3ba49a686490bfe17cc3228641010a4ac44d992f3253200a4178823125d24c2412e89ed1d8a3aac0a08f28853b057c2ff85f30c820a749a68a2911864ac44d9834505e20a2c0fa8b930b9a4d2c5c548c382be))) (q (q (ReplayFast.packedGroup 6 0x17cc35285fb0aba00342fe8f611dd23c3c7ae854925621964767848508f2380261bc5f30bf615747918ca9186d1a06210800d02be2cbc03f80b50d421e9435b8e1f0b1a3c3476686811d65387e76a8ebb0d023c52597c421018e030403183391e023b0c04082d5016a2cbc7654d25830e3b547668ce98b1a3b0a340c2d50d0133969748e9e99534cac7934c379e4e3c04761865905aa32525dac47926892be62ff85f305de07da352c6a51e8d1db60428163003a4e82352c64104d21cac35285d08e5700340668e9d25d23ba2352c00d0862055c21080c10d4a01fc32180b50d421e9435b8ee91dfe4ac40b18ecf01be03a437cc479268a3ada361c7350d0d1a969b086c304d20034060842f08620ce40ab86a48d87033478446a581021084134800d016a1a843d287371dd23bfc9a092b126223b3a19cc00d0c8619047738f1f261e058a0abc18703163b449588eea801b055c0688f2f25aa003210ecf071ec2190c2fd85f30c8215742a48e1e801b055c06680d1001a19242f686430bfe17cc7978f471e120c4c10e81f904020af479d863f176a33a41838a26843b3d1c32185ff0be63c3c1768f3b0596307a0abc157043906760b2819482af06740ab84212612108c2138f531e9a3d72141d351186d06760ce821d9e9e055a0cec1571e4210849b541578672055c04c815704ea0d240ce82c700fa3c3c17193091d9e3bfc072818126b906760ce815704ea0d24163807d0c824adc370876f0d4a02d40c28eff0ba1067698d815704ea0d24163834506961904790808715f24b0c118872b1e1d055e7a3819d02ae0034189864319d6190467293651ec106760ab876d00fa4c6c19c819d254e02d434e87af0df200347938f1b0c92190c320835b1e320d346928d2b0b7e0a0a0abc76d00fa4c6c0ce80b50d3e1ec437386c3272e3d1c006807d0c860c4c45c815902ae002c0718165043a08cc11b82351d6e3a7477e930900aa02f4052419d833a00342f985fb0aba190c3208f0f1c423d823b6c1831e8d06760ce8339001a192432185ff0be63d1c18982ed06b64d44654419da63619047878f211e8e021c1378231045a060c0ce82330ed94c6e19c8f2ea5cb0c4c16a8c1e8edb01f405a86a10f4a1b7400692af03c60b1c9a847439e6211e4762472b833a08cc9724339a6360ce42108423084e190c7ae8f53271a13b219cc33903061caa26fc643062619646754339a6360994953807d0c86137c1a482c70e864d0c9c580e50eda0ce49c484f08e87137c98d826506920b8c16392a7001a01f43a18f6127161db419c842d1e424dec7a9538b89be4c6c132834905c63b3a9bdc0b507ba4e8c34f476d80fa4dea3a1c07d1dfe4dec76744dfa6360994006807d0c861db405a869f0d421ec43d287430e6e3d1c26f8f5d09da4e349cb8f5306c60f749c544df80fa4c6c132876d2686137a3b6c07d0eda02d434f87b10e864c6c006807d272e3d74216936d07ba3d4a77fc4311eb91db698d92a7001a4e9a26fc0b5001a190c9d286a30f2e1db400686431dfe196426f86691c554e9e3218f47274a3c821eec36307b90ce619c8f22a723060c0c28f48a6374b5498d45c58b8a02d29c7cf611e0e190c2fd85f30c824e3a98dcf47263610849b08f4ea6374c6c9d3818300fa4d8405a86a10f4a1cdc9c88f60a74f003432185fb0be61904218936d1e1e4e3e2ae8e20a6373c3c0c1807d26364d8405a800d0c8617ec2f986410aba4e9c710c5491c3e388c2df8e20a6374e3c2fd85f30aba3c3c0c1807d016a1a843d286dd018e030400686430c824ea42a48ce31c460c4c19986591e464c6c0f453a9830601f405a93a7801a190c7b18eff274b0c4c32b8ceaa71f031c062818300fa17fc2f9842f1ea63d741b180b50d421e9439b934126220ee47678475271d4d063209340a7471ec43a143f781120fda9d0c0dd01914e7e06e8196a73b17fc2f9938f85da04f204bc0b5165e04c2006d38f001a025c04c8f46812f025c006864126e63d1a9cdc2e306914e469c8835d06c63d4c9ccc6430c824e5604483faa72310a432184f108ea4e4c1dc4097801a025c2188f4701324e3e006872aa64b4e149928d02a70b4cc467d537985aa1634613400d812e190c9598097085a0032784ce9d048e3c82006c00d019a034404b936d1ea63cbc74e824707ae3c82006d379012e00342168f090c8210a47b093851e9b02243218641085a0fec1b2835d0056008403e8f0f1e9a068c01c83bf00da1a1c3d7866f0db2004495b80e5058e04dc76753798c86025c006842d09e211d4044864107f60d941ae818300fa02d435087a50e6e4de29c6c0890c8619041fd836500420fdc32282650192035c921537987660efc7a6400da6f20032984c64127090036784800d07ae3d4a18cd333269d003604b8641001a0c647ad843127090c669c682731ec100369848f0900fa060c05a86a10f4a1b7404b8641001a3d6c786843111810036784807d030602d435087a50e6e1a7c3d886e70d86085c19580970c861904006936d271613c413b847506320ee29c6cf0900fa060c05a86a10f4a1cdc34f87b10dce1b0c04b800d27154c2604b8641271a3d6c2189308a71b3c2403e8183016a1a843d287370d3e1ec437386c3012e00349c582691ec14e2e321864126da13c423a83b90a7e17547b0536d8862) (ReplayFast.packedGroup 6 0x3d6c99982d518490f5e34984df1dde17fc2f9809705ea0c4c35086a50a860f5c78a454385aa3b542a18f428d4b17cc2fd855d0c82309c612858d1e2a15141058f648d4300343208e751cde4de4743469389be17fc2f9809705ea3c6c7808ec305aa3c9c2fd85f30aba32a42e2c6551929137e2ff85f3012e0bd426f8ee11db23af416a85f30bfa4ddc2428eeb08f2195c63b44df812e137c2ff85f305ea190c2fe9377090a17143498f451e0e3d247648479094e1aac63646938bfa17cc9bb848506261a849b386931e1a3d5416a847918391a863218c1f19b6289c0968ec105963b1a349c6470c8a19049b384a71e220b5461383d318321a0620d8681082917162ff85f305ea00343218e751cde39f491c92e489bf17fc2f982f51e363c7c7808ec305aa3b0c32185f30bfa4ddc2428f2308f2129c63640979e421714777809709bd19f614480c889bf19f432184df1e8a4e3c25392b51e91137e2f985fb0aba0c4c26f8f0d1eb615249c244df8c864ad4189864109be163468186592645137e2f985fb0aba3d8c253820b09bd025e2e28f210cfa1a8405e805f0bfe17ec2f9855d0d4a1394925819b02ca0d2c176813701be1a4c7a28f0d1eb6025c189854918491a4e2f985fb0aba3d1c320831326021a4c2c693248d271a4c78a46af85da04da352c20b0d4a3d149c18f548d4b1a947a48f630626163499146a58be617ec2ae84a709be08742c68f6089bf190c18984df19c63c542a28f648cfb00342fd85f30c8239d473e8e7f1d0e0c4c2c68b188b8b4d84134800d0bf617cc320867d0b8a39c233ec43101ba3c8402f800d0c9217b42ff85f30d4a19f47a48f111d060c4c35086af06960bb479e81370596037c0738a0526023ae415f80ff173d1a9606e800d1cfe3d1478686a10d5e1a9404b86b398021ca2357c19b24a2123498e46a58696025c9aa467d8cfa3c82350c05f27391a760068e808cfb19f47a34681808e492233ec4a70c864e922e2c20b067315642e640979e1a0b2c79b400d812e4b5419c80970d3a4c1434080970b8a19f434e808504e20184969834506920634064843105c6003476281891e611a7604b868104e20d2417192a7001a1acc1fd8af88673025c04c80970c8209d49ba43198f2e1aba006c097001a0c642e286d90cf90c6600685c5012e0c6404c400d812e003435292d51c41003604b868104e20d1403086431d960214969816325e6037c0c680c90842003405a807f01020ce2006c09704e20d24163869d0d421ebc3d286870d6e003409781431dd9003604b827106920b8c0068b8325ce2d42352c0d1012e00343a34681812e3b2c9a692b1266e025a2e2d2d5012d0fee2189308812f3d1c352800d012e171495386810c82190c044872b1d96058c710802b01be03a41fd8421085a1be405a807f00f6387a37cc6a10f4a1adc76786f91eb91cae9588eca8db310bc984468182ae10b474945c58d4a025c18c86410c8602242ff85f30bfa3b2c958816305ea00ac1fd842d1d9e3c3c7b08f5d090a0b5432c847918ed001e00381e486331904006842f26de4e64015836525323b8c76e8ed91db600e41df80d100da1a1c3d786d91181025e39586a5001a057c18c92a715f24ac47108d25012e190c74e92b2812f2be4321808502c603a406f92b126b600340af8097010202d435087a50d6e150c2e2858d26d24d1475d45c59d522ed4791454399d23b5204bcf1f1d9a3acc7aa807f027e11e404b4319801a0c640ab8e9d1d250c66352872b1d96190c042816301d2037c01492b11c421a04959872b0d4a3b2c04292b11c42190c0b1802901be03a4340935b0eda02d435087a50d6e150c39586a51d964ac43b68643010a058c06f85ff0be60bd4710935b06321d0c16c82330b891db62fe85f3090a17ec2ae80811eb63b347aa933308f2254a2e2c5f30bf6157474f92af255a1524998832d0b891d0e796934b1d8a1d0c040867086333b2c04292b11c42190c0b1802901be03a4340935b0eda30dc672807f06311a0632080c704621a02395c72b26121cac59792b11d261a947108643010a058c074934304de1db47868ecd1d660b5409f92ca9d27003432192b302ad38869748e928edb0d8c21180810c8602140b180e901be4ac405a869d0d3e1a843d787b10f4a1a1c33986b70dba1db471085439d823a9c2a193449c43190c042816301d2037c95881a3002200d475082d5256d1db6321808502c603a49588ea90eda3b0a597c72b001a3b9c98486a5001a3b7432192b3001a3b649a1826f1db6068c211808101a219040ab937c8e571a9406386410182190c7658163005208c4006843102ae1cac977853f0aa23d7c7908f531e5e01fc9af472b818e190406086431d96058c014823101d2037c958800d0862055c3958421165e01fc05a869d0f5e1a1c3958ecf1d6e1db609f933c8d4b3d1c3528e2104ca1db47654e1fa5d23a42672c00d02ae190c042816301d2037c9588f271ec6387c03f84270d721e5c3518ce50169388635286432566388274fc643010a058c06f92b1001a055c76a93691e2a0b543388ce5819a33923b6c6430ed92be60068eee8d4b3a7c06380c50d4a3b2c95886430182058c0148af90bf617cc9c34ecb801a3ba274fce211d3b031c060800d02be190c320936d085a3ba47a981630b1a00a41188f209c43)) (q (ReplayFast.packedGroup 6 0x300437443fb8306437c7de83fb23450ea68c191cb226e46bc7ed90fd208e01f40d180d1030203940198237043e1ba437387a50f6219dc345869f002201b41d480b48bdb447c895901b224a01ec11b8a2886a30b64111434d89da13bc22584b885b33264363416382c60b640c1821d06a245c48b48faf219e45dc1a680d102864d5497f85438ede1cb21a8c18306a2150c7e390eb206a050c06692ca8a87060c1a683d521be3ef41fdc0d102864b2a1eac1830d664d521a8c18300fa468c879831301ca4adc0ac92fd0dc10cd6328835a85b3460c8e58fdb21fa4764068814303020b3c96542838dba1e94394421d843a433c1669176843b0b5416590f282c7447c89b8f97225644b485c82d501a2050c0c392ca82bf135c5b641578e5e1d220a8d2d5012f003432485ff0be6191404b814d2562055c1ad82ef02be054473f8f451e5a3cdc7669353069a30540b192a71e3e086c2a183fa82c717fc2f9809725620bbc0ab864906b6054476693531e5a3d1479b834d182a061c0068e7f029a057c04286431e1a4ba496981631d3605bc06f80cf1d66087497d8f1f1df61a8c104826f1d1e3d6a10ed2b7043649820a8c097029a17fc2f992b105de057c0ab8085001a190c04092e925a6058c0b2816f005200740a88b951cfa3cac74b8eaf01b2033c01d821d254e3c6c2c682371ec2024413984230d2e03240fb87a5086214fc39b93111e91087604b92e902a23a5c969816f1d5e00ec0a68b9502ae3cac79a800d1cfa190c04281630052059404085ff0be64ac417785fb0c823c1c167821d1e360b641188caf04de08247b085551e96175c37c8c9e843b033c95b823717f1054604b92d302de4ba4040814d0bfe17cc95882ef02be055c324835b0c8a1a7414183d507a60d44953825d066a061c10e81fb0cf20fec1668ef71d5a3a5402080cf02a10fee59d8b39065e2d0a10ec0972562055c324835b25d24b4c0b7814d0bfe17cc177815f05060f541e98351066a191c3228f29059a087219ac6490c8a4a9c12e80811d8e3b147508e891d860d3401d80cf046e2d4c5a2833502a10d4604b814d0bfe17cc95882ef02be055c324835b25d2191c32286a1043b106c10e4157812e4ac4042800d0c8617fc2f9815703f207fc1778e7d1cde39ec7398187059a4ba496981630db205bc06f834b25f639b217ac02b0749055e04b92b1029a021400686490bda190c2ff85f305ea4ba4969816302de00a43958157172a39f47838e971d5e3c6c10293591e6a0afc77c8caf059e1d0a0abd2e925621a8436c92b1029a057c97480850c86058c014872b25a605bc1fd820b0d42037c1a58289067249040ab83508e870ab459441578c8e191420d815686a31a8479b8ecd1d6605041a8415782ae3d82395c64119351b660a6815f0c8e191420d8f53043b087414143fb801a191c32186451cea39fc7378e6d1cf60b540a08a1107a6106c5054351830e17ec2f98555025e1ae435b87970f4a1b7c394833b06a23c5495b8f2686a316fc395421d87a608746184097801a19243228097254e0d447708e711db63bbc13987431dba07ec99d835b1dbe3b5c12c8eeb069a08d432b8b5286a3025c953800d0c9217b432185ff0be619143a38e7d1e8a3c6c1a88f2b040607ec31f835b1e6a3be412c82bd046a1db42538f4907f61b623b6cb2d16ea0c145a74351801a0d423a3c0970c9217b42ff87430e8e0c4c34e820303f60d6c15e8f2f0bda17cc31f8f3b069a32cc5d8830714411d1e04b92a70e86060c752800d0c9217b42ff85fb0c8a39dc78b8f1f040607ec792853706b63c6412c8ef3057a0d343a38047268e3aa41568bbf0a3a492478e47478c863a4433c80cf167e2d3c1ea92ae8e87025c0ff869c8db33d842c68f61254e3c6c795800d1cfa19243228641040607ec7a58ef904b2175c11a8b928d4b38543308d228a8707ec12c435183fe39f204bc0971dd10d3e0439230812f3d1c2a180970bfe17cc36c8f61069e0bb41a887430d4a3c3a3a1ccb11a960ccc61f46a5918616fc79d82cb18850d3e36c85ff0be63c0c1768f2905960d3c352421d843a0cbc62e472b8c821be4199932f27091be664985c3267d1b66324835a8d5f08ec98346ab98fa31fc2b08c7a8d4b195462146a3810e1924322864125ba08b22a1c5431ea51a4e2bf8076867317ec2f986410671091e02e82468b8b1a8c05a4543812e190c2a184312565150e7ae84a70c9217fc2f982ed06b60a0a123c48d00ed08763218641184e307c1e98c18812f025c7a341578a864cfc2e185bd193d025e10e80970bfe17ec2f9855d02ae0bd41238f0d1d9a3d6c99982d50b89091e3228647048e106c2f985fb0aba3d8434986a18d423b041668f048d430b547674693a726150e321864118fa32441e98c5689bf198c7154157812e1904043826302ae08c210ecee9043a3d1a1ebc4791b3508763208097010e098c11881571ea64ddc2f985ff05ea19040438263045a3d74253828b0505055e014801f0bfe17cc3574151a5e2025204bc5fb0be6190404b81571dde060c7a28f071e363d842c6855d043a15240a88cf882af0f5c770937702ad0f5e9bb9390812f1a4c26f85ff0be6025c17a85fb0c8215741eb8f451e0e3d8476485490b1a1aac64843d78be6137c2fd855d0d263bbc2ff809705ea0c4c1eb8f0d1d9a) (q (ReplayFast.packedGroup 6 0x1b4e3d286d28d5b1e9435647318f5e4d5a337c7af0cdd1c9639887248e171cc438546f78e621bda368c7310da11b0639886c08e671dd43ac472f8eea1d32367c7750d9d1cb63cc87908e571e643a547298f321d0238cc7990ef919fe3da867e8df31ed43c546f38f6a1e0a376c72f0f111b5e3b786d68dd71e5c38c46738f6219ca2f4c7a30bd11b9e3d085e88cff1e6c2f440118cfe004233dc67b002119ce33980108cdf19bc00846e581ca4baa115c08704551b8604392708dbb01549324249810e09221f9c08907e502b604180ac8153020c05445378c1614da160c60f05810b0e30782c287eb02241fa43f981120fe22d2c6410b4907de03081f68463021c1184229810e08a2116c08704591b66043922e845f021c11744b58c8612d22d4c6410b5112de32184b68973190c25c44b38c8612ca09ec05f027901de02e8076814f020c05340a581060292055c083015504ee02f813a8273017c09c45358c1614d229ec60b0a7914e630585388a77182c29d44738c1a11ca2d3c6410b4d16ae32085aa8b4719042d142bf8c1e0afa162c60f05890af630782bc8c7f182431f415d810a05720b0c08502c112ee32184ba8d8f021c395469f809a4922345c061244519de0068e868bdb003474144dd801a39ea1d7c00d1cf10eae0068e7686a30034739433d801a39aa110c00d1cf9058e0068e8482b305dc0b1413784a6194a05ac0b5240504ce372821e81fb011c069933509ba073408f40df8a86077a05ac13302b217b405a912b22e2467481a807d03060c4c0d182230dda1dbc3648350816b46dc35c807f016a41c488f8f97203600d40d180d1046e087c37486ed0f4a1dbc345869b0d42024407e83aa816b1ae402f81830626088409b807f0626068c11186e70f621a7c37487a50dba19dc0c180df067a19c406880b5262e1b1c01a83ae8d8f3ff401983af875e0042338cf7d02ce3dc2110c07f2046420411b80e302ce088416c81528bdb04cc338912b22e246740d1805f026e005c06f80e70bd919c633891b68d77144c01746b981ce0df235bc5af0ca51ace38386a38f321bca338c159026619c48c646a181a24cf2338c1a301aa01fc041805f026e00a400b80df01e2039c2f68ee51f2e41c4068803502c605ec1d5821f225a0afc119823505960514054911b1432077c2d785070b510eae0d1807f0dd21e9433b868b0dba004403683ab262d058e06a8083014e02940ca81630b6e0c7c12c45ed81aa020c189833d02ca029c0528197032a16dc263831f0ca6183c30685ef1d6216a44ee8bb68a8716cc329416381aa020c05380a5032e16dc129922a82b304cc0ac912b22e2467403e81830626068c11186ed0ede1b240b1903506a30df403e80df01ce054c0b3908a82c746740d1805f02c604dc0b280df06790566099815906a246da26ec04701a6020c99a80a7023e0fee19185b704b10df602f813686a3068c03f805f01b204dc06f80e706a20df480d9071019e08dc01d819d843e1b9c37687b10ede1bec34d827f01220d2c0ce437d83460cf40b2925106960f54165903b02ce42421a8c05f026e005c07880e701be008c01481a302c605940be817b067a3b9402f80d900ee068c03f912d057e0b2c95b86dd0f4a1ba410f80d9046608d4054911b03be16cc1c68414867b01fc0c1831306a2054a0b1c0d924a24cd418f835a82b345a488f8183062601fc02f81370052008c00b80df01e2039c84081592046033c11b803b02ce30f4110415980be036403b8f0b02b249449259335014e0c7c91641598776036403f8f0b02ca05ec0a986c50d8e1e943cb87330dd6088c110800f00060684119914901520ff415f81df0a320e341be9188826704cc0ac9183239644dc8d790fd034603940c0807d02c6411c11b821f0dd21e9436e91d9059e4ada0b1d1d903460b3c95b86df0f2e1b7435c87a5025e1ba40a0821f213608cc9a3415982b244ac8b8919d21d601f40c1831301ca068c16a82230dce1bb43d8876f0e4e1b249aa815306960594928415982c60cf48db807f03460fec0ac90b887f70b540d1807f0752406c11b89b287530b540d1807f06261a8219ed169223e433c811807f03060c4c07280cf046e088437386ed0f621dbc37d86c902a6059406c827f043b0d2c0ca4163a31a46dc0b190b9030e0b5419e81a300fe034c95b86dd0f4a1ba410f8233225a050410e433d834601fc06992b70dc21b743b787a50d761ba4097821f01c208cc10ed2a920e1058e0d1807f02b30c4c11186e90f4a1b7410e92b68267480c0b183a922e245a47d7911f219e0874072818301a20c4c03f83fb02b2054c0b28133231e03540f441338bda19c409984dd0d76150c19e45ed89b613643d9833c87f701fc36286c70f4a1e5c35b86eb1d56088409f8233268e42021d4c163043a0ea47cb912b224a42e4068807f0346061c95b92cb0dba04fc3d290710dd24d1c119821e875301f435183fb233907a627a819682c70ea410e85ed0752058c03e818303d245c48b48faf219e408c18980d101ca00cc11b82210dd21b9c37687a50f621dbc35b87270d3604cc9aa833d0122136c1a58165231e13d40cc41e9830601f43598fc7233a43ac81a831303460394066803304461ba437387a50f6219dc36e869f002207a41d780b48d6701f41fd86a38626068c350c2230cf3) (ReplayFast.packedGroup 6 0x68c901831304461ba476992b7059647a23d2c327247d1e8614f82bc8f3f008c1be47998cd226f23c8cebf01251df62d785a88eeb141c29a476f81c24b04097475f80be032239ec2cb07a91ce627d85228dbf033401980688da7048409480eb05791a3e2e985d10cf314342d4467181ce04ea020c04123a114be1b383a285cf10c406f42e185ce0b84303452984ea493a1dbc5070b5101068db804122790ec63d992b687171bac36f41338266042216cc2990629087e1d185b32499087605d8344833b00b41d0417b8c12194a099d2f90d5103f608881c5005d037e13a85d2816b120409e40718b52141c28a81de808303f4020918d016a01c405d80d101be03440d1813302f61a1c9718e8d03c6087c16382370d721e920bdc0690066414a099c1a302f61a1c971819d03c60b1c099419d83464b8c39c81e282f70344350806900663ff2038c0fd0082463405a821d01a2068c03f819d00e240ec0a1900b0d72039c163930d256e0b6482a40718346067474c80d1001a05ec80f80550f4a1ae407382e705c20b1c09c92b7257e1a3c034807100720eec826836708fa11bc303852b0745087607e8041231a068c0ce8ffd043a0b1c95b92bf0d1e0e2c350421da31a068c020819d01fa0e2c10e419d81a201fc11b803303390e2e7fe81452075087605a918d0266066c0ca84c902fe193c19383250f420d0411b82752076169c51d8a1905ee27f2099c0d100c6068c03f834b06aa04cc3cf8233046e3ff43d2903b0d420df4343801701e21ebc97182bf03c6087410982fb0a5e14a42d489fc85b3061495f873c84b7054c16c8222848f132c329421d86fa00a40ef82130b0614bc29485a9153903f602080d1231a068c03f80d501fa0874853814523d105f60d581de81fb0354006838b00a2094c07e8233268e02940be8247257e1a3c350825b1d621df2123c05101aa03f411980a502fa02a49a38253048d096e06886a100d200e485042478346078c98b82c704b60df412387af0b6614c420a40fd81a2068c3cc821f06961ba433a80fc8717018c106417b81a208d43c840fd81aa1dd40ca817b02ee066c264800d0d423ac43294041a31a03f402080df019e414a06fc1a300fe414c8f48237043e04cc17e8678808303f48c68feb016a010410483b704664d1c104921501be0ec2020c041268e05dc1c543b7a62a091e2a2921481bf04ac981817d268e094c06a80471ea63d4433883b705c2066c15f824701be00a409c43b1a3d2429c0a0910a81fb0ec4067905307623fac8c686d302ee03f4073825a8da7032c3698233046a09f48ae930302fa05ec3b78f531ea2194a369d18d0082068c10f86e91da6078c16380cb04b61b4c0be86708df7031c1a4467184a619c2369c04704a6029c3a586719ea63d443694041a14e457402091e8890716c412c43b1a31a02d424181a300fe1bec7b88237262a087c374931f1e663b4c34d81e3058e19c435c8f8d0302039409883b1175919c67b886710ebe3df237dc6fb0f62068c10f86e91da6078c16386b904b51ece36f86eb06151bee06c86fb0f661ec43da48c1860a27fa3dac1a300fe087c09986e906963b4c97687a08f4b40ec3d2900a8f6703640d1807f032a0d2c09987b1846e414a3d5c545262d1e860cd89ed099205fc32787a10b4d1e7e03f8789026608dc80f475f8076024237dc1a304661bea12dd1e90f4a442a12bc25b0c9e095a241d18d0ebe120a1c5c0d3009e029c2db82590ca20c8c069804f014e01dc094838b08291d7e0d1807f01aa08769a381770466087409946e39de2087a241c4831fd5094e02880d504a61a060bd80a489071e7c05a918d008e035411980a9260605f48f4875f0f4a120c371876f0d011b8e119827b0dc5120e1048047260605f40bd807f1eb23d5c88686d3058e0b9c17092b7057e4afc06f8029035604e42419217030a1cf62138bac8dc703540238077260605f40bd80a900ba020c1db8775147610542d4910b06fe0e3428a87af005d0ede10480d5008e01dc1dd930302f602a402e808322161eac3d7837d02720b1c19f8475256e032437184210e7a15141db47af805203c415f81de8f570e342d992350a691d7e023875f00ed1e9616792b7259e1b923d1c27501911e8613a83408f3f46340d186fb80fe1bea3cdc53107451e6603f827f02661bf400187978cea01a23c8c1a1006e087c9bf80688f1716c412e478980fe08d40d0813285030a04335827e8e730b1c1a346fb843e04cc39c86fb0cd60a023c1c17b02fa194a3bec77b0ca50d9e1b483670c0d1dee0288255082602a209bc255026d1dd602882550ede02a42d789ed04f628ea398c1850e611dbe0288255015216bc54d476d80d24b2437246d3808e0df401480f1057e037c12a865281bf035406f80a8808308d402081a1055a087c0de86d30dd10566027815885e704e431882ec85d70bac2fc82f2816b02d48db475f879a083a05ad18d012e02d416381a3256e1b6c39c822324060c4c89e475980f64bd2357c07b0d5d1d3603f8ea28d27017c34943dd81020f723a5c4cf24cd1d2626692688673031c19c4747801a48e20a9c07d02a5025603d8094843f01fc10f415580fa0552048c07b01210f6e04083da812701ec049422380fe088a3a1c7ab0f3d1d063d5875e8e231eac38847378f561dea38bc7a50e2d))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc76e839f0ee224dc47a8965123610e41ba84590ea21d842548ee923160b3c8f147718f3e01c444388911052226c2748669127e1f7c248879f00e2221c4488829113613a4314863f1dba200433489070cd225b4492843906ea11643b884f28fbf22444a844e9864203040418087010a1ffc266848b02fe20c4274811b111622543ef886305f2469c1898237113e0d5c8e14829912202240418027002a021426888290ffe20043e184b71dd620c4407892f098220741cf891311de023c1ba904e905302dc0cb888700e21e7c0438883099e3bb44bd88291066086c870916b059e4692414c0891dde20a41e988c323193bbe044808704363bbc86f91a3059e45a2777c3d3123619a4492497b92f619a44d64eed9106193404480870b4e030405f8089010e1a3a441c32111223bbc31f86091d66020c042817f0ca63bb4441495192a219a44ac4eed89a23bbc31f879f018202fc01380870afa174c73f8601090a3bb2777c6291ddb252c4a884d512bd220e75986090ca6022404185830b72220c2378416931b020c0428ee9122e129c85d48919136263426888911dd7022404284c3096d3ba680683ff220d26364c680709dbb133c441498d88ea221c3cf80c1017e0d24277898c910f02fc01281f7110e31ee313863e931b021c0428895113e0ccc18987f9025a438a44fd1dd22020b3c8c2489b816e065a44ad131217a0b3c89048919122259426d898c9123134c334896c911740fc80782cf2049221e05f80250afa07da441c0890106220c1e38416910702240418027002a220c04480830b66106a441c3a3082d20762c3863e8f87030404480850bee13bc25d407180e21f0c4484801816e3aa426181968f8719a444f40719dca228c759879f111612540c88801029e20740448083004e00540438085110e01c42638883011e404c10d889b076e22541d28edc80e3221c0c88801029e182440e80b700460054042807109321f0c090807702023ddc0a19058911703040448085111612f44d98ea3096d01c60448083002a021c0429123202a086c04782391136220c88c85af18f601c2773c4d1086a3af43fc4ee58cb6198c4e14ee38112020c2d7841a9dc30ccc70f4edfa02a400416790109dbb0dec80c4edb8dce3b6639984589daf1ccc3734ed5899e106a768c5d30b553b3e38c87069d9b074412b4ecb852e03fc1584ec9852e0ac2762cebd0fd93b0e27e85209d6702fc0448349012d217627e821b0b211ffe0448085097e3aca3ecc7ff10ba1efc08287d890bb040407f885c8fff1ee43ff810310190b6e31282da9d831c2475fc7330de53af6312812d020211ec942845a9d7710e408192829d730ac475bc70b0eb53ace22284b88a9b15343034eb184360c6c2c889878e5a1c823ccc799130d3abe38c851e91c70ccc471497192e20ccc4454a9d88462a72755c60f18f519be0d1866e9d530224042844b09713a9e33188c89d4b014c05441b3836606d43034ea389ea13ba750c19f0cdd3a7e21283630a920ee2122c263048a3a760d382289d37012c03b4e978cb63a5a74cc5710ada361274bc6631cbd3a562b3856b0ac635f2749c6631d23196c6c84e8f9d123a3c32e86611a913a3e734866b1a993a26331865b0cce352a743c4fd0a453a161bd837511ed3a0e3358e289d03198c6934e7f8b5616bc1f94c0b846e302a679c0550249302e0488c0b19e539f62c683da9cf702ec1a34e798d32024a73bc26706811e5e3cb86969ceb021c13680c89ce716bc2d24e7180b200ba737c50f0c5e181a736c4290a820ed2735c29f064a0afa710c0d70151387e10d85bf2365366e0bc86529a4b10c491d4d2389f61482379c43708b5152e2a586f30eed33e622584b4825303a40ae41238252005c0914ce984de0922672c51f0e6e1e3a1d3c5b7073b0e7400d83a699c717d429b4cdb8e160aba4d3c6030a75267e4d3865d133d32c61f489b2995f1d4c3bc851f0bc61162654c44508e5326e3188484993318c41774c7d863a07541624c7b863a194a636c29f0581317618e82be98af0e5429d4c4383622d1a61ec5bf0b2530de35f871e9863141c2d14c2789820fa425944ad89aa12b260fc07d01021cec21c8c198eca1afc22d4c15823211ca600c50b0a1200ba5fcc44509652efe0c780c8976f046c1614bb5820a05aa5d8c6f704812e7e0ea82bc8d971c6c3654b958a0e14da5c1c29906352dd6040807b08052d46040807f16a12db6145835a96a313f42ca473b887212ba003c73b264e4afc003932c969f020c9b84b3f8c9e194420a4b2f898212e2596c053014d2ca61fb939506ca490a58ccb2903022c62594cb29216e062489c4b29830e060c0c590bc963306140c1910095f303340689036953b0d8c1e08a29876a1b0e361806c944f14342d14a19819e0ffc01f80949423011c05344e789ce112c2594a0b81de05724fec5b7083927b628685d093bb03d40ae412f830e0b5409749b3889612f427084b292a703a40b7815c918747a4167910a876f16b41db40f782ba4b4407b84b28dc708d40d086e284a303740bb825103291aee28a86ba84a30d6406e934702ee013c128824d014e1b4c265860d0dd11ed697192b68f671334329424f8526093c32947b180fe4b623b7c325057901068db80412279088e16a876e8083010496a822323191ba61ac86528447) (ReplayFast.packedGroup 6 0x1ba412741bf8172008400983a101523c2c28c82330d621b5c0df410b8042004c2088f08803f2f5c01a8069078247c43448ee3003e2f5c02f90f501c20eec9638695006a008400e8013081a0e7c7858457207a042c78281650495103600e83fd081a40f4049816502ce092e0ae912e803f2f5c02f90f501c201848bc8689258e1a1c01a83bb0042004c8f4808106c63a847839153234a1e6c298845708d60e84085810d02ca0aac125801f08353c3e8fb91eb0b1a469a786c18908f204c2785c0b90042004c053839f02ca115c0854f0988d60e7a125c0b90026092c0524f0780fe068c3394f058076059c0854f038a6a003e30084728013002400792bc97af2f5c02e8fd29e03017c02e8f8e9dff141429a4bd797ae3b8a0f1c19f03c53bf63ad870b05692f5e5eb8efb88de424a5ebc05d09ba0eec5eb90929df3196c33189be9def06ec15a8ef59d9e1492779c18727013bc67f583ff1ee52f5e010801307460e7c2d98bd69307260c331897c9ddf0ef47f34eed8a0a14da5ebc01d00260494090860f17ad3bae25884ec8ab7197c4e245578ab617d42ab4ee780664aaa771c3bf23c51e6e01080130f351e5e3cb80929dbf16dc051841e945306ec292499d933a0eb44ab4003801e000c5144edd8172066a762c4fb0a3d3a1633489be9cf31cd41d949ed8b6a194a4c6c6290c7d25ee081846092cb18ac4c647e38fc6348a442c55913da156a062c97b1dba0314762447f803a004c09083250249031606284ed094a13bc245847f0172017c010801d0026065c0b2863f1dc63b7c092817702de26342c183a3110a259487a903d225e478c01980cd01ca06041df815511d24bdc7428e7892cb0314061806100be050c8689107077e21fc2be85d312c9221602e88851fa53b8e02f805d1dc23f4c0a08f8e9dc3051409f90f49dbf017c02e90931efe050c8334ec59d8a25ea76ec97b018a12442778ec580be01748f7910f1d4f050c7f64ce992b6197c4a64ce5921a197c4794cdb8c5618fa00fc013003e16cc2db81de98171c0c1584bd7864a48ca5d6c4c30ca52bd60818955157b3adc5a349a78b6a07644d382bc931b018402f829f05e1221601080130746018402f805d1f1e3ec47f382cf10fe22141bc889292f71fbc33487e492e301844b6c5050ab1259602f805d0042004c1678f8f222615242c183a3220e0efc2be88fa92bf10dc4aa928524e9255608186f292a33bd40f2494b808e034c03b4947817a066a49fc27127351b261b283f280170c4c11b86c902a600040058c0a8d931b2497b931f0d321d340018090927706245d64937889a24ce1b68606925f015c23783a4925313041f084e6924b1cb43b349218df21c0228dc7010e1619fc3d6851b0c75246e48d892113b2040c57a492181fe0414530491b93f22af40808bd6922f017c09c80230191203e047880e8887110c489c6310c0d23d61bc85e189fa147a2efc5df0bc24a0a461c44b090922d61bb85710a3d22c63208f6104ea173244ac379195d222e28383b719d2168a443c3e90839220e397877e90c713f4672858e90630a8c08a82c2905b13f43bb86f90b1d205e19385b7014609721c9c383072600ba407c16d0eaa117a17ac01705e9203602980ac8cf302240438678900b479c1df8fd890033eac1df91748ff713f429087e399b61e023e9c6270af618fa3e3c083010e16d40ec825e8f7b020c043828b09d3073412b407180e213a475388ca8f73439c8b782d523791dc68d49041046e4712274c07109d222ec33488c88ebb0b348a3447b8ea21d7423d44e990f21e7c0448023002a02140c8848f100a22d424a88b102421f1c21b8101025a3af482c906509a2129c27b84b7117101c63cf807109d206443b8848f0f7220c43fd8089004600540428495024220b43de8437020204b475e905920ca134425384f7096e20ca3dcc48f03221e7c3e9880f0fc6205c10d80b7004600540438495093204843dc8077025a417486d81451f091f8e247880f016e02240138023002a021c1db8815092a126440681210f72202403b83a3025a0de48318f8b028a43c23e9c887091e1e7c3f184a5029e02140418edf011e021c24a849909ee13d444a8801043e248448987d3043604b4859421f8112020c0138015043e105a400c0150112009c04380850b160edc77180410746244c3e9812d13191f8e443848f03220224043808510c6200410d80411106125424c8089010e0edc3cf8083004e00541d1888b098e12f44a589170fc604b4774488b9dc6222a448c0c1017e022404385f50c4e3b42445c79f0106008c00a81211116252c49989170fc6023c080812d1fe9222e044808509ea12da441c48f011202144b589550ffe12f425b84b91276134421a8ec490c70ccc24a8971097a123c0448085096e12e44af8ee7128d2006443879f017e021c1a48800905304043794801a2ce437416791a08ee313a40c880711dca030405f8087108620643b884c7137a3b8c1a489c90ba23b844d847df898e3b8a3b8c79f017e02240418087010a24a40478771043626c41db87df12de053c80a9001059a0d2480b47df932624a405f8083004e00543ff8941074a0d244e4837b066641123b8c79f017e020c0439027200a0b341a4902889d33b943cc80710f3e020c0138015110e2244414889b09d21f7c31488010922)) (q (ReplayFast.packedGroup 6 0x40c7a74f978a3e3d3e7a7877e9f1b0a5c311867e91d3007c4744f8b852e0aba7c3cecf05693e160f882ea9efb18bc1784f778c5e3d527b8c10313a53c8679082b29ecb0de42304eb99d7225527b1c6390a413d8614b82f7055d3d7e02880ac92670a5c17d82ae86d70dac4994f5d85623d3c3844f5b8a02170c2c74e359caa197c71a4f598bee12d27abcecf05653d463bf87810e161ccc7a882b29eab07d42ac4f5383a209627a8c5e708bd3d3e39984609e9b0db428b4f4b820a0dec2304f4986f649ba795c31f1e553d1e2b6857115d1378626b8de0982b132c1cb8c149e8b0c7c0bd47378f1e1cdc2f04f439e7a197432d8dd89e7b376c3318ddc9e6b3cd432e865f1b8d3cd66ed86691b91390679a8f3d0cba196c7204f3d9e6a390c3318e449e6b197c33486651cd1221e79a88869e6f197471f4f358cbe19a47324f339a6a2fcc32e8bf49a6b197c3348c109a6734cc33286670cb634d2699cd330cc219b47224d339a9a197c6994f318056006c0924e178b86385a797c0fb05613cb63338d429e570a2c1304f29889a00ba0d8c1b105b13c9e22f8f258e661dfa791c7a90e061d4c1588f218bce116a78ec65d18253c460e8853c9dff15dc77f4efd851607441304eef8aee31ea76fcdd50b82373a75ec5bf0b86361274cc5bf0b8638e26f6c5bf0b8637426a3c1050206278a698c44f0c0d34be21c873b250e116268cc4db1bd930c6227813519352746082810313a12f0e382876497632e0c0d882d0938b271468d865d1a312716330866b1bb526d62de8dd2935f19746eb49ab97be19745ed498f8a0218844bfc2991dad165e28085c30b2d1d0e3a1878f0b29222e4bf866b0cda222a4bfc97f0cbe1974698497f9a9619a469a493d86f249ba493cf111b15248e491866d0cd638f2491cd2f0cbe351a48fc2fb1d91076e1cc81db0a75246684690990cb24252488c9110cba196c73149119786399a487c90f0cba198c4e2490f937e196c4dc4905920a19743358bc6920b30443308bc491ff196c3318c1091cb20e432e8663182523861cc841e918f38dc32e8e329117390c3308d30910f38fc32e8e3c908b0de474348419dfa118241ec56f11e909ae0d6826b046120e6608865b181d20be3348dda8fc715843f140fd83a603f23d8c1830f611ebe07387ae8eb3033c3ac454b8ac2152a111c187044520ae1e08eee843f131c10f48278c9e222a411c4c1110d110e30684428fa3158c74c47c7886e3af2349c0d90d250f7621183dc8f87133c76f47bb8c521f0a3cac5611a451b662d68c30849309b4124457b86461f1a202c26b0db109068da83bf1f7d08fe437807b00fe08fc20285b10b5a20f44c781bb04821bbc38d857a8f2701440ef474f87ee0fd4222836508e5000e2a480028b2725fc32f89c08af71cbc463440590de08fc4d5857b07fa01f403f8593107a16e4463840505321c8418d45939356164c2bd472f80fa01fc5c14405810201ec03f86a30e561cb412084050b2a06e41b884f90a0214e42bc899e8deb196c4e04593810201ec2da898f16a21e4c397840506f60ddc49e89050926125c4bf8665137508fe4378593047e19744da45938b5a16c443786f50e9e1bdc32e85928deb21bc5ba857a8de3197433588e08b2701ec03f8845132e100e0dd8240847f15ec11f808100fe100c5a88c3d108a16d44cb44038af6020403d8402847f020403d807f047e164c201c4030f2508fe03d807f0de2176411f46f1810201ec37a84038e5e100a2bdc57b0b66248c32e892a8af715ec4c7865d132d15ee03d807f0af61bc449185af135620f45a881bb17621e52378c5b7124515ee48c857b0f7616c42db891f11ca2d443c786bf0de2198c49346f18922244424b890f12aa1f422bdc91900f601fc0dd82410dde1be45a886f109f6267c33188230c4e18fc2bd88e50b5e23fa378c07f00f606ec12086ef0df22d4437887370a42157c2b0856d133e31ec411c9af0b5e249a3ddc9191046209c2d7883916a21e3c35f87bb0cc621023ddc4971056124441789550f75246678e89190b6216bc41349199e3a15bc33186691e4216dc48f8919124e2d443c7873711ea12544874f219072210441a8b510f1e1cdc47a849510553c762b7807b00fe06ec12086f10dde1cdc37c852516a20de433186691e3a16bc4d78939092a25e278ec90f12321254493486f9e3a21ba78fc66910dd3c7632e88748d0303543404f1b8c06156273fc5070b5a14da4a8ce7f0b49094630282f082b309440ac40038006254278cc6210c2e18747304f178ade15a42b98e489e2b3c446c485bd1b193c462e085bf1b0536a66c483771b513a562b0856f0ada361a6bdcd7f1d2a35ea508c0d314213c2e02492449e13111425a4f058a2200ba780ca1f14060bec552422b835a08aa775c42d1dd5269e19189a69dc316bc28983e70b4517360d281f68b97172c06385cc8a9713ec69185c10a953a8602980a497af01f4072818125ad0f2e02683cb00ed1e6e02f8f010d630efc8834411899611ca206c171014d093e21c845884971b6c0f241bf90be0eb4436401f97ae007c02e805f037e3b847c341bf80ba007c5eb810b827e3f4a00fc05d1fa60f048f8801f01a247041dd8ee3003e033481e810b17ae017c87a80e100c245e479c803500ba137406180b9040e454c0cf81bf0826) (q (ReplayFast.packedGroup 6 0x39c09c44198642366a20bc4190c9a105a990c2cb03c50a3e2a48e9f2642079a143c28f050e03229a1c05724da04829a0c04900ed4cfe19181cd05794cf629a903707254cee0828b46a4f70c8c3294971a52a49ec5a347558872040422d87552529242615382a50c5e25c428291b50726242465953358b4a10142ae441d8106022420e4d31996634c2999c7f511ba0c0c43940d381a602a2005c0cf00154cbe261932ea663180c2fa82eea563130c9584dff8c2637fa502c32f14094cbe27380c890630e6c418532b868a0bba986c44508924a5a0e4c50b039214da96cc5ff05d9384e05d819a9be3015c0924de79be2379c70952b19d524b640174d4da61a353288dc44d06dd3c66318911a92433c64958423d843608f21ecc4e119f10ebe4908590867b0ebc1ec833ca64f0eb470553258e161eb431d51998712111c239514b843a066a813d199229608ec8135323816e066a98dc08926352ce6198832f16714ace0ad92b29227112c489434d869a12da131c26304514c7e10d831487b34b0c1ec823707554c760d3822ea6370d94017413181c204c298bc26d04614c569cc8096a62311cc24385f70c0a112491381a5261f04e41784dff9e3237fa853d0a7097147ae18991eaa5fb4bf45ce530d9a120cb465042f385e60baa984cfc9077e473a96cc4c308a6056c96c90e309714b6626192bd096a0fd40ad925498834b646204c17865e305a982c6f90b214c0617892ff81e6181a97ece6704363422978d2f123dd34c63188d30a5f7044401752f585420a8c0174831864a0e244184cb3854a32ca5bbcb8116ee134c5b94cb3854e00ba418c11b1061310665983331881379e26b8de6906320c416182a1005d4bce6d283d31c294bc68f9865923b54bbe08d82c4a5db18c422782a70c0d49860518ed4a37b18141764bc7978e49848de8c12978f28fc6a68307178d49861829260983b0cbc1988c1ca5d704fc3b652e9865a28ba972ca6d14f2136c53752dd950232962698a76986732941998c32a5b30cc41978c2aa59f18ac95f52cb899205ea075c0eb01da181a960c5b10c82194a2bbc5770c4e156295fc2a705d933ce679817e93fb133c4fe52bd898612ca610c299052e308295ac333113d4ace22984b4a563185470052ad94d6197453352ab9b164aa632e8d8ca53319745ab5287a50e19ac3308aa2a50f28f4942c65d147d48ce0119232a507293c93ec65d14a549d66b592718cba35b277acef5055d49be24a88e4916b13f445a52698c26185c70452678c26186464f52658ac615b46015261978e0c245014f2d8cc63cb22cac2170b2937fe30d8dfe8b2b0f442ca524f9a920c0c550524989fa163a920c2131d36083a91fc5651cb948e621c84371bc948d68db82bca46700540929064a46319745f6522f8cba2d62916c65d179d48a66c886611a212ef65de866b17d9488e2dc8eaaa2ef2e640dd8c0e9db3364c32e8d8e96d73b647164b67a2ee093a4dccb6b16cd236e46d866b137148560c88e8ea40707f41784ed98cba38a2695d185179d349e69386610cd638aa693cd2b0cba349a741d2c50f2934a67418d28942b0de42b28ed8924b249491449f9942a2ea418089f8a307460c15751eb81c64c02782c62d0c0e143c78251d98372498a8e8c38508e546f66a68303154946de0e281d3005d46d631781f52347143c2ac51a18afe1562737c44d1cdd46760e982c28e6f1cdc8b4518f918e197c3348e52a31b321c32e8c849aaf0dec1bc8d56a31337045409185852e0be475c51839d9e3a1a6aac37b06f235528bbcf251d0d3b5e76b845ea1cf15bc80d4e999d32439c72151758abe31ea8b8c1b9057945ae26a84d71bc93a2e7158e8b1c11057e26a815e94db135426b8a6ca2d313f42c8516783761fea8aec7030d79452622f8f250bc1451e0dd8f8a9b670d9c1d04c6398c629840968db2a27b0dec12791399e4a149289bca892257197454551259c2a197470848418206210223dc43708f5448e05e84ee8e831d049105121803e240a88fc1d50a71446e2268606a23318fc314849a96d719745b551138b7e26d2887d0bb00a605fa886c43d09a649d2879c4d1090943ae2fc863e9d73040c75c50e78b7a38ea871c42d07e943860819288a1bf141429c50cf8c5e156285ec7a90c7542ee0bf80d501510e7e00c802d073d42e60eb853ca16736941ba8d7891c3161429a4337899e16cc05088e085070a0c19b50a7885a13ba850c0830112106a84dc01f0f99424600f885092bf135c4af508b8c26186430a8c94a10304e417550718a0216f42c84be197c22fbc2698be697c3135c26a8be0a0cb0214041817e9213075c29c48a186de00ba3f9c90911421fcc17c801ea0bb18bc0fa85050af21552797c4350bce3cbc23950598afa31ea82ad303079d0fe61b283f88e831d043b2505386fa121248fc0ff123d411e7678d229bc313546f04e498a0239226f8c4db09aa37c281fc17508e5285617d8307142937ae26d8deaa0770a5c07f82f924fa05aa81bc50b038e14da81ac4bf088a409602c902380aa11ca76cced90bc1407e21b901b86f223d476cced90efd406621c84371bcd026e267809aa02f0dec697501583ee0832808c6651c6d402e081845a88b310e41bc8458a00301641d14ffd86f632ba7fac0d501493f1e0808a029f7b04147a88e869f57) (ReplayFast.packedGroup 6 0x21da3dcc08d1042157c40f88c904f621e43cf8b95109a0bdc05f80250c7e1ee431381f6904322144548885274a234c43e808d1042086c46c88e3010e176c8cd48858106021c03885b5063e0972046c083010e3b32008c011011a221478d8f93937a4ebc7ce4f1b817e0d224ccc0bf00e20d024c9c5f91e351eee04480850bee1eec48ec4bd0971221605f8349016e00549d79323093201da046c7b10119039632e8998811b157c4c989bd0ac2268c31781f511090046046801101ca4eac3d8c55f19b503962af8cdb13450236008808d0a8a26a42a2865d1341023605f80c10ba602fc01281f701123ebc21180831ed202147c980871f521b5c7d985411336169c2d885af106e24741a480e5011e02343d88fac81cb02147c9802301ca0df47c14ed1818202fc04480871da11b5e7d4858d1f65004605f80110dae18bc1a446d78abe221400880bf0dad221606080bf11091b5e0fa8348837b11bc1d14011a2ea2724044808300f2021c042855f276221cc46593ad11461e7c1998f891ede3f6c7ca8fb91f9a039416783631f5a3f147d0803d034208e400886d703793f160438fb901063dbc0fc81cd1f8a08dc42153ad8abe4eb29d8d3b1275b18bc9d653b191464ec49d788dca7630cc417b8fcca75f2db403853ad83ea156430182ec9f6b23744d6c66b137920fe41f89ad043623227cec66b11b93dae7b58f9d04763ed29d5c9930ac226f2674c5f50bf233a229ac5b30a69003e2658395001e315a9d4c02b08a2057459753a787c2138c25953a5810e02241db53a181b23a6a9cec1f50b113d56304860d093d17be32d8c108bd717bc2f58f54a4cb196c5514bf7a4ca2fdc2b38bfa9107064424e4407880e220c29252e58bca0aba6e3c65d1b8d4b764ff865d14054b1627d8afda58a147a4b9c9731621297657e8103158527de4fb89d5020a2972141d2e525ba2a2a0f3c2d50506079a18dc29904360c6a9cdc4cb19354e668be90f905aa477a3d9c60d064e1eca9cbc0eb005d4e4e30682f12602110c09c539182522cba9c7c32b0629067600c819ca71b07442da85369a6334c401740d38c9a194412e4047808e034a98ad31506ca025a9c5c33305360c529c4c43126e50a0611d80cf1da61bf414053878b6614f29c2c0e901da12d29c1c4cd08e545ce2a29172a703183c15f86490c0d4dfe32e8aa491c316b447051bd8bee46f2003c545000d32b66a08cad066630ea001c42900054df6066806ca6f709bc118521983ea083a8c9c3770a3d46468c991910a9248628c9c5450a82464a9bcc993108606ec439537780661d629b8c02707414dbe0198090a6ab196c9aa536d8cb6198c592536b81d6047a9b4c65d13bd4d9e0d98228a6cb10b425886c8a6c312940b0427f846e09fa9afc5311d094d760d986e0a6b72a9432e8aa0a6b30574990c01726414d5e01580170b5e16b41d053558cc62a8a18bc29b062d4d4e17d89fea6a3016401783891d094d2e03f807d20253fde7fd8ff70f123fe2990c02b07410aa6016802b05520d9a923c07f046a4aba860d0c705964302875c04d248d433619385b1259541a62c3894a95cf2b9c2b78b1a81df03bc09c400981b2066a003c00700120ed27bcc36d097212d429c8f0786ca438a43dc5ad10f52626282898884973c1c1254b6d863e2db27acc94b04193c261f48b2e9817040c6054ec1852e0bec75c4e8580b2077a5cac1d521d60af43278b9499d30af4327853699c7046c735436d8c0212d425c836d21c5326e32085af02f50e2e165932107160c325cfc33f06b52e56671863e961f0c743d049898af214da4c1c31d12fb07543d0497787e212ca4b9c65d161d1da682c876892c341642c1876999b61a2c10744ab80b24c6a1d9c769095508b62118363076506d61168229036a168a4a6c3550ca524d62d68585172923ce2d885850a0e074429b487b8a0e16923e4c4bf1e111f063e082f9060621ea3e0c7c105ee1f22446cec11d91219e2c38cda8ab70084332855a8fcb15fc2ab455b99d200842ad802109ae3a123cdc3bf2421187e26692728ab703142ad447f859a0b2c86940218042260a23bc6030bea0bc2164c2990cfd0086010847700c2017c16480c509a212444a687e5092e01747c18587003a004c86681451312416c26d812102f218fc4b0816f1eb111de010858719b611dc446402185920314268806100be017400e801311e6007c010861f129a18a42458485126a10d430287e50282050c7bc845b024a11fc09087570ede2e7c31f90590e3206e44b9855f1a4625da010c2c900c2017c02e8f830782008486a461f88f20312164c0c509a2018402f82c9111a18ac66d82f10afa161c302897711e6326c1d6894c85930b24167801f11e611de248894d025a1f92164c7e5059200862c388f30afa25dc2c1802100261e6c1d683a309162532164c0c500c2017466d888d20d2219c10881b903aa26244b9861f26960b2431f90590c5225dc4be894d09f61e5423b92c4a697017c87c854518f625da834c2ab269641a400f849711e541a6433801d002624d4092810320d14d2e17c8cdb111941a602f90690a8a41644bb5345814e09822bbc50500c215da77ec31f1df9152e30d854a93fb028c4fe51b58afe46d20edc5b703b5315e2d98c56904716bc41143d9897a0f62959c4c3256507262da81c89b37)))) (q (q (ReplayFast.packedGroup 6 0x48fa45ec02d045208bc1378ee08d0722f421486829c33300429c4e179c3a385c70c4f1ba67a40dc60083932171213694d8585109914f629c853d0c06193c1614efd86f6147a766c39708213a5618e8b0f00aa4a4a3f2c1f50fc939f68ef91a9062644ca738c323039a1e825f8c31d053e2c3c5f8835a9cdb107c20d83652729378e015801b023d2f6e5ed810102062b025edcafb01fe2f6a6cfc089085a03226cacb2301fe303a6bdc64f06b5042e085906721ea05147c7410b82163dfc0a19092821705040854d4d89a638226a3cde309ae383a67ece1122d638aa66cc02b07e5332e92d84ee995b17dc30282ee93db182c4f64cab8a1a141c2c44c4184020d6a201d29916b10c6e14c81bb0636086c20181670565308e0828abd08c13066307927a982f16d429d4bb7864a2eda5ebce7f1ef12d4e10d938a969b05345c14b4587d21df2510c5b724c1262630185f505d923662da81d11311229e45388d906620ccc51043d7894e0f5a5a1c31d25250d861b08e7c8fa335ec3e88e951b1d2cee2e585d3085e16a259cc3e30b5e289a51fc42f04d228fa595c5070a752bde2d8826095db4e541fa84c1096900de01b876d82861db255fc20b03fe155a557c1b304612a9e068925e953b13142394a6d81ba1d7a524c0f125fd28fe02e80db0191281e03f932c940b0d9c73849e5a0b212824e5c07f269d0ee62a4835f08520ee24d6cc430539153e27a84848a9b153c2a649a3857a4a4c02a81209333295c5768d9f1b2a1d54665496fa0fa421c11a908892d732b467e832d192925066478d3b065a33da485c90b18720ccc655490b86620cbc61148ef995a0cc41978c2491c7238c59d8b4506662d4a471cb3916860cb45a648d9914e4ba451f45cd8b9a0852453c8a7143d234e6208d4c91a3033480648cf919e08e411a9006919f400c11b90c4919b2264535481f903e420c7fc823b20e9207e093881f1ff603447fb48bf917e23345578103154d233607f8101165522fe4f389cb020a279245ec35f1cd922ee1bd8437229111fe23f889e9153276c57b8103157d229e5028a069133351c7e38ac4895310e460c84a8843313b410c80c890fb0cc460b487998d633641968d1a90ab338463b832d1a41213e7558321024520de529865f149120ce0e38e7e8f970f047f647bb82361eea3dfd28105651ef60fa82128f770c9426690648f6316cc3d847b98872040422d46ef843602240418087010a023c816901307a6053c46240118022198c37747b189960e5420e46ef8022196c4e146798b6a3bf22ddc5bb0f7e16ec184884e8b770c1418387ca86c702fc3dc434d8106021c3c542198c86030404480850699049e11c823720ed02362d8867880c716dc91b4011811a1ec40088855011a08644d188dd13064eaa008c85500220864046834b0f62018c2af836303aa049c10a436384324eac4d1408d8432215406080bf004a157c3cf81f70af60d0404688cb115221e445f8b95117a159446688ad11a6126424891730c7e22ec27782fd0f7629b444f408d90aa15ec10c801100c60d8c46e808d11a115ee3de807086c7086442a801100c60d2c1b189ad011b02fc1a0802503ee03040448087010a157c10885bb039a233c31f862911221eec27885d52322023490584a70af620ca1b1c0bf10aa0d2c1a08219004a07dc00880630abe268c44c832d04220d8c0e688370436266c448863e8433157c63d82188b7716ec471887c8b77234c19688a686c7020c0439029006603340448087153a46ba10cc55f0022018c42a85bb04321ef47da42198f3e228c46580bf016e02240418087010a01c4421899911ba0cb44de829304f644a48cd9033239643a410c842306c603340198bd68b77232c14f81f5267e155c86782130422210c2dd84f90a1a09e40dc89b1047a086c98286ee90ab004442a888491a70cbc1988878919f151488e48558abe234c66d8854910310f47c64855816e066c247849509320f043e788ad1102233c42a88eb11de0bf457a48d3817e336c3dcc349275d1ace359823c80231ee42af8cdb002115ee45c821b12d502362a088d8802300442bd808d1086234c4d193a51362030405f80871196086c48585410b9e3f02485c0110af6023442193a51362232c10d88d31346030405f8083010e242c0fd85cf137a16f48cf90310476453a485c0110af6023442193a51362232c10d88d3134600449d289b1018202fc04385cf137a16f446c457b91a61ee400893a5018202fc043855f0af6336c14589b11346232c2e789bd1086086c2de8fc103fe23662a2916c8af7234c3dc8011024f157c66d89a3274a26c406080bf016e020c0118015010e02142e78293137a15ec2da938d03a215a42de88731196097c29e890b0ca20c9c1c6838f06da2064093894112de04140a7907291a71ee400888c98abe14147bb47b98022157c3dc88c90a0a234c9c6807091a714149c680bf016e0a4a464c0110f72020c2af88d30af616d477e938d0bea2322469c0bf016e01c414948c98c7e02fc1a0802503ee228c46e88731196268c17b832d22e51ee605f83490f7122164de865d13912136301853890433dac40fc81f1ece08d47b6481f846e08e47cf47b980223e4c41087b90cc2229c40f808d108d207e19693a5136e020c043821b244a40a48cd871f04761c148a68f6103aa) (ReplayFast.packedGroup 6 0x9e4067806b034e101474e86e104de45e48ed91f3030e0b54048912f02ce0424057831d06b5042607081330dc9024684990f501c2010c4ee92d1057e0c7405786b5084a10ac18c406ba07a424c02182ab234a02440b3912f02ba03d415f831d015e042492886970086424c15591a50122059c897815d01ea0afc18e80af25a2033c01d90f501c23f4c12583bb00d61a1c34492f9258e043422b866f09623c348f7466fa34a08dc849803b019e02541fe91e91432478c0ea82f48497469411b90930076033c34b809507fa0aac0488167225e010c0ae80f525a200ac00b807b21ea19bc1258a07031247bc25891e91432478c29583a08497010c15f831d015e424c87a80e11e723cec12582c725da1ad40c3818923b647bc27a92908cdf109c2118319a3de12c48f4424b8686238c8ed41a98686476a084c67524a21a847e940afa4a2042a048c237019e424c01d90f501c2024434b86ad1da6042408593a103f60f348bc87ab23e101a602180511fe9012e34686a080870c9415f82a3058a39ac84981cd03a601a402e80d906fa07ec104804b015243d48bc91f1010603848db835d117a46940d1869f23c6010c2a2824a80d30c9415f82a3058a059484982ab1fa600d433790f50216038408486a906321a34034806f0d4202bc066801f238240f412281f9010646948bc81a9236d19be19282bf054639ac1be41a986ba19ba025c325057e0a8c1628e6b251a1a0c77e903d0352180c3029297077607ec1048205009645e48f891c10962033c8f78189084e001a341d28d0776017481e807b064a0afc15182c50352180c2fc86051cd644bc0bf837d0992133426190f503020824102804b23e240148e084ab019e478c24e8683090a4c2c8f9404b8096017410491f1002200bc34f836ea51b0c949d082c4a1130c8c0e682c49dfb0df487a412f81c2033c01d8f391e76042435486ad25f21a5c0488237234a10149ae9179025e476a72cce5921113a861bd8f4f1df9105620d8ea108294a066f1874e87a710f40a783d2982f074460b51938aca13ec8c9527f8a2a06da93dd0c508bd3e5e1bc8f969cdb19443278e6ca4c34c945a3525f90fa331291fc68d154d2f7600a9370976710bc1f948cd8106095a44cc899119a2bfc07f8bde95c3008c08f4ad38b92289a1d9c14f08720ecc18b493b8dfe24ea564c1c3039e00ba4f9cad315c20ccc56449cf9766273c4f94bb381fe04045d9406d877601b255ecabd2511297618f923f1d1d28065008a5d020203fc5ee4a0194d227840828a009b2b36545504ad3865e0cb4569523f891e0c7c4455237891e222a912c9dd24fe0572905c37918452b562c1938c939f482c56a8103139d482e08280ff14454746100826b04ad472e990919aa35f1a2c0fb827310f53ade2308eb72059468e75b82b299f305741ec49418902282c67c490b921625028cfc5f90be217fc3028aae9e8f3d1c58a45558c0617e42ff8605036609ac9bd8554a337057425c519181ea0582309c6190c2631da8bacde71c5921360ea884c8bd715fc2f54f9f87ca4ea213fc0cf04fd002e0c1800a9e2316dc7884e758c823e7a1a0c05d1ce90b8e1718340947f022451f516d8996474219ed2df0679457625e93a691c3141c47050cd8c8243328a8c03326f9453e31691a2924318d44904bf9897e2fe27cac1771f2945360b78f9c8eeb16b43ba514980f64d2a5cac583172944a632085f30bf615642e5511d898a4c426b7c2a726011ebe00b87ae9227190c48945bb8b764cca490c613124135966b28d7509ae35ba874c0d51659103606a840ca1b301549464773846e4dba128c5f704a11ca63948772a19f431449e4f1b8b0a3c6a788c38d0b0a3c427edc5851fb530360fa82ea9813302432e8c0c9e930dec7a490c59d5e1d5a861c37b086e04044074f538b6a0c7c1458f52a17304142304d498a423b3c8164c3f9c56053c5924305a356410c11b91c685ff0c145e28c0f05fe2eba182cd49187e0c1464e4d4985ee0bec6a44e599cb239742e18e629cb316fc2e08e58a113398473485bd1ccd3b9e03d80cd1dcd420e1f492d0a0ef4cbc1f780c8a00b194431f85f9057d208e1f4939108a6048402b804f10453f1e2d485a304de174a7e2c46f1f8d06f602b81bc919f3f144679004a0e303740cd5033825a3db2818c05708de49b4092502d85320aca7c3cf870f2940a62c18cdaa0270834492c27103ed0f4e1e989250b1d2cae2d68b2aa01b0a6c3ce500783761de43819003a5ca14827fdd14522a20b548634d978ade15b46c94d579aae35841bb8d969ff318d47204ff789223902450c11908de228256ec0ff02062b7277ac2991de93f6e1c6938686c310941b04fc780ae3cc41d14fc58116233c861823b21b13e8e0458237204d00f6019803d007e3e8a7dcc019005204827dac0bb03293ece02b852e97b315f466d48a991522f64080810513f52f6653180ff17b13ea606a80aa9ceb036473a434184e20d027d0c32d0666344a116c3bf04591b0e02a805102fd08b6361822c9e53086c838459181da3ca218ac591130e0c527cfc5b11e893e7607481609f2b035402780a69f2737cc7bcc6691c113db607f82f9028e45747644f61983a30d278bc5b1052539166f38e448fa31f4478b8f610ae215ac7234f619e2e3d847284f6b8afe08527b0c5191e2e)) (q (ReplayFast.packedGroup 6 0x27d246dc37b148123562db8c1891873afc37348a589f61884741489d8376352244bc21b062903de07b84b6912719a46b348899ffa42f243fc5b71e8921c60dd810525121d5c3ad87190e160acc15a85e51ec521b618382fb141121a618090bc90bf143499a48598642133c64d4317829e1ee461b831690a319a465d466f8cde3b0a424c28b039a2122427c5b70146097a337c66f0f0121268449349042920366b0866b1a15201e6be866b1a191fde056880d009e11ca3f9c0ad101a014459542e78b5e0fa45a285a70a1a0b9a3f1c1bb0fc51fbe009831912ee00ba3e6c6070d77004c35d4737802648d21b9c013038a46dc28983728e63193c42746f78026045c97d455b80524a5a165ca490271049e1df918a80c33fec09390c12191017e1ab82ea80bb16bc2638eaa8043046c5db86052705007e0808ea08027004c37b890e8027004c01086690cbe26fa00ec21b0e6d004e77c805f00ba0074009801f121e1f340308965092a049408540618596229200fc01f121e0184247855b0e6241644ce47318cba41645ca89a5132a15a405c84951285156e4ab865d12b506fe21b90e681730de427d90ce803f0b1c030801f017206fc17c87cc837f416424781be81731fcc4384061921a1974481401f921e007c030848f09223392030c6f721361fbc474801f11da018400e80130172259443f812d0936156c0c881208ab7007c030805f20be06440808806817323a400f88ed00c202e402f801d00260494848855b020606440f487308fdf125c00f849519c91fae2d686528fd312fc65447db8c0a11ca3eac4e111851f363f7865d0fed1f0619380a30b6e09823d5c3270b6a4b2a3aec56109f63aba398d05f08f24252030c7ab0cce018446d40c582360c949c180c38c0a0afa030c7ab01862594315805f00c2094466d82f1052a03142c3866b120503162af801f018a123c24a85830afa1cc43f5830310d91cc600f873106061fa43ed85770fa91cc642f886910b215de21b862109f60de457e42cb8cba2272061c2cb018615f42bb887f112e3b7424788888aef15dc3d582fd0fde19ac3d545778f560b2c33591208597161c061c0b9018612640cd40c381860d1c3d58577003e1f0416587310782018402f805d1f5a0b3c7c442cb803e018402f805d0eba0b3416583c11f051f063d580c3068e15dc00f87cd11262e543e088488aef1f34030887f121a23dc19885770e6223ec8b982f7172a21423e6c06111aa21fc48683310e6218fc31388fb22e60bf43e648d5803e18fc313862911aa225c17e87ea91ab159446a875d111123563988889875a2222062c05f0ab643cc06247ab91aa197446f479b9e9e14923b9c4fb1d411d76195806100be4e643a6c2cd05964352398c06100be4e64087c10f230d1bde24884990ab51b1627d85610a3d0c6e3bb87810e361bdc385831a8d6b1e6c7f746ad9cb24832354c5a30b5209bc9b346a185360a645d346998b660e542658f02834b142c0d285368d13095c52e8af704d51a0e32d90108d032c2c58084db162119ee682856f1985060e5f0818317d119d681e80cf238119be37b823c8c27023c7ff44258856109490945c5a17204148d1453b8a3a1974294cee51379147677289c88963185c3094457a44e11ca1eec35f07b9114e78c8d308877395432e8e5087bb10a4994437d8cb6198c6d643738c86181c18cc45308a200ba171cee922150b5e2db924285a7441486e83dd21f9096e2838ad31f8d094e2838c168497092c7e681411ef5092e09f81432119091e83090ef028a3e2211ace991c79088e09f8ee6835301f439841a3879a425a0d0c0cd0005060e5fa84db17c5054e6f58e36826713542698d6c825f18341234127859e1d72087c2cf2205043602e8049272d00ee1f7803a81e32f6c4ef810513fd038e300859d09710376593865d164502d63e38e06815f381c32e8e0a8123049c7ff406b9cc239a42b08e5480d32e3c5cc8561170d010e06083ef096e12e429486010b5500ee25e84e3096d002e849804300d602bc191831d00760b1c6368069207a282c8978167141644bc9288fb5032a3f4c74e80cb01ba46948e0800b0ee6476c34b82e31da64adc8bc403b815e0c74191804300d60aac849809101e20b04034903d0686282c89781670076038c03e91db0306043436292f70d5a1a6408780b5234a002c18991c1158e07e410291791fa6068c16982d7019a096c33d80930a0610ec1b98eda816b282c897807d048a3a7413791c123e6033c2e2842b016a47ba086ca0b225e476c0c189f302a5042615f82a306f902be15f82a3252602461be806b80d6024416281cd00d1024604891c100d643d40218323063a094c340930322a631b400b8fd30216057489781a9154e1a1c74680d11de645e420291a5034208d43a6409180d643d4021909317d6454c16282c118da193c191831d0d02180c150930300a6098c08591e30a76469473b91db1216147411191f1040245e2035c043212640f40359153058a0b046368323063a0a8c150815d225e059c04891c104c6469411c8aa915562ab41968e7723b50246849903d008601ac16082a302ba44bc0b385f90c0a0b1418e832321ea0aac057812e80d7073484990f500d6470412281f9234a45e404892d50446476a048c205021501ae849903d007601ec87a80430556) (q (ReplayFast.packedGroup 6 0x11242238736887f07441a7c28b042907962db86e683bb198c1a741cb8e1a04b416e819f03ca1b6c3398503087e19fa010c11b00424e0c0ee81ca869f3fe41a785098c6a48521c9c60305420a8c1c9911e849b0934710434f869e3ddc31b85090c6e3ddc1a78011109a3a22284c38f0a11213663e929b109a3ee415183928c6f277c31b46e7863a183c0e6828b267e155412c46378cb618d45928f430cb6146c64f8ff90cb62a8c080865b0c6e0d3c2468e530cb618d470486f3086e1ccc7bd891109fa1b9a7bdc29b1a0d3dde47f8ff9069e124c331834f1ff2123428d8ec18cb6327c6ed8e091d822a8a73bcc8d1b962a447608df693bf39dc1a7456393be158c7294c6f8c2e18646374f71852e30a27b1d2890de637a27adcde102a525ae00c81c3268923be477896a9d6317341094d478a023ac268ccd4709aa34621c8c9dd02520afa1c0c11b064a031415f839107022432781cf1b03a607147814f5988964acc8294f1b864a1dbc162811712193c0e19286f7121a0afa5a2c0bb032d0b0e15082c2955b124c69948d98376023c80e47438536225a2b9c29b0e8515ae0828f5c869f3a4c2b58573069e277a0e5c1cb11d10d3e749834f11b23c6a097c5b7025d210655690de869f210474441ef83de06dc1a7855690833fe40c888411e363c0c42085731ff23d6428d86350cb6239464f8b25173636b40478aa3207605345a28c3f987e341a7acc55f10823c6c7a3c50511813c6e2b9857124ad3c36332865b1c853c165d7830714353c0e008850918fa4a6c77ec38905421f9277cc3c11fa53a0e4a582149a6338742698df8968b131422287c90972138c5a2484192da3a2442081911d052106698884103aa157c77685b321be49b418e82c500ae0482779c1231ffd21067498ef3037234c428286350abe15cc472865b1df221045514ef986e20dd429a8dac9de73a4c69885730abe437c1b8851b0c6a239432d8639193e0a5c7ae810315453bc614c8bf49dd312f48cd4ee786ea369a76ec6611a713b6e05d81f3248134c632d8d311b0215cc7294d318ada15c46c8452b8c1614ac6984ed993120b2a75fc0bd0525347630b86150cce3472757c36f120509a613482129d2318d424f4e8d81d60482741c635094523061ca85348a130754284451b8cc6230428d8e778c6a38662498e4097d30f447ad48c9888e1124285451b97d2277c464851a918318d428d8d9f0cc62302420c30710812306460896d8c6a3d0a460d26512da196c7048307118137ae26492729b67086c0a791269b3f23944c18e8e92db198c7fc851b12da277c2b5865b091a36426cbc65d1b112fa62b58e9092db18c42af853d83ea25b2285c1d7038e00ba284c0110abe14e429e85090a161f921c3c38717d1359e30586410a0e4bb2698c4650c0d34362698e3a9a1749dc0754ce5a4ee4bb2291cf250a45330e25e865282a7054c7064cbb8f9210b465441b5836a169a659c7e926b21f22654c445097e466c07484b899472e1c1784c3785060c1c0c14c198c1a190c222860697c701242394bc5925e0f3a5c3c29f0272039c15f47e5823a1f922f5c4451831146e2fd85630ada277c31a851b0bf615c42f58b868a3717ec2b685630a36277e32d8e5e8a3717ec2b88635170e0044744851b03ea18bc31a91b517c6239228dc5fb0ada146c32d8e088a3717ec2b88635170e17ec7fc851b09260c1c2b6865b1bb6230657a8d068a3717ec2b688c11ff218e451592690a36124c533451b853210dc99d851b184523060fa862f1ff217ec2b680111d12277c46081911e8e2b048da8be293bf064458348c19d1217ec2b68ff903223d1c4ef8ad9053223042498afa91830c1c75c4309861228f41838bc486130c2446047e5822a00ba2fdc66324ad17ae2af81f5229e18bc00885eb1eee1f942fd86030a1a14444c4938926e630c492a8073042226741e74c198c1a190c81a817c982f044c0094be3853e2d0c5f180e705e130066b7930e97eb10dc08287be97d3240c2294be391f62c3a4d2c44d13492f869528196977f359426a84db1acd2ede1458f591e552e1e32d8b86974f19746624b99898e23525c7ce931db12e1e6c08d971b212d3e2e385c9019121f643e8c2f10fa3e84651487da4be0cb443e8c52968b4a048714b01836608ba57bc0ff24c11d0e10d87428c3f183430f4a0994122e8417e89f495a703e4766802e832b02f40ca43ffa012431c11c90da85c70b8c569814307fd2b4e7788fe687ff40f48f483ff23c52b2694b817e958f06ec77a4a0985ee0c0c50442a985520e82427c327109d2aae1088aab041d2ab6108820f009a2aae06d807695534e7410a4aa79b66004a524c8df1ee10b0e7dc82c288af0a4433e40d781ae02aa009c01308ad0c66009831888a7004c2294a1980264362503c0131591010e0098042940b004c83b48a1802622824f9c0131c3126fe0098d9e8b23004c2c849a580263c124cec013140912ae00984aa8f47004c3d149958026300210cc013043119f6009867c92ef004c9a8428780260a1a4b2c0131e35256e00992b092af004c997494380264c6a487c0132239243600992f49063004c4184903802632ca47dc013236d0e4e009839291ef004c5a748ed80262efa07ec01301f9032600980c8805f004c01748e98026489a471d0a508f2418a46fc1050202) (ReplayFast.packedGroup 6 0x416418e8be106b62ba431f85f9057a0afc9d0846f11e92ba682c831d040e082c162846f100a19a474c4ad79a6e33f24cac995151b37bc32f8e08932b0c744ca939f06b5265606a905918ba4aec0f7899514e32a8c531c65f151128963348c828a23180c1b7450f8c06143c2888a158fca0afa4caca15025a436c1d68994942b0eb46494995a6262e32360c65d194106f624f9059037a1b044ca81ef0b963c5487d927d141e04b49384a0f8cba314a506ca43188e04b46ad41bd837a1b0247ac805141a16f42df8e01153204b464a483d89ee3aaa3a8c65d15251d0e32e8a768397197463541bd932a07bc18e9059172a172c0e5863f109217e415e82bf03a6048401581bd0ea21d0c50688f5107a15bc2b48df4907b47e441e85bd1be923d621b812d11e9283687c83bd21e11d462e58a0d18c615bc88991f8839741642e58b95132a07bc18e855f0aaa1d443a181cb107a19746fc41cb972a10dc0e588f5a1ce225e32e8c8e839710dc2af8b95025a189476390fb0c7a16f42df81cb1c951d0e50a8a770e86283c1998a248ea341644ca81ef112e283447a8c5f1b763344199829b0ea123d609688f4941b172c6a689b521f5225e5358a0d14460ccc14d8896907b20f43bb86f913d22c145588f2915ad27a608088448e8729c44f48a0f144a14042de8742839713f41bc90f115fa0a540e54a15886e439c5464751a0b215546da875116c523d61d68c64912f41642aa8a6313ce1d4628085bd112d1b064ca8751149e2ba46278d6b1ac220a4080812d0eb61b040a34751932a357c3a88b0714e6040482c8b951bfa37dc2b2884586f23d3c47a4751932a357c0f78a150ea22b440969059164a172c58d85c321f51d464ca8d5f142a20a43a8871b0eae1c6418e9059172a362c2af863f109217e415e81b9108a394c6468b8516a633d26c5c43720360eb47234a15886e41645ca8a97142a2a426afcdb91bb6299c0f78c67025a41646a6c5cb1bda43ea6a2cebd1b2133f66f78e4309b633f26a1c66919d134de8b58d4d19f9345e32e8d7899d3197c6c84cd38cbe394a663c6fb09dd2d965b28dc3003a334a491c923198e33a2687c2bd057e01549224cc79a1e331c7314d0f8922125c24c89951a1e2a6c71e8b1f192e380c6ea8e6509ae1f1a687c4991529342e1bc9139127933a649189a71221331e32e8e66951f015c0de802b0241269e4d38a8f197738f432f8e64991704b487d4c5d99b618ac14f8b0f063a07f465149a7951e2a520ecc9a703b20fee1fd82c497b73d3c3624555863a0a2c84481cd0aaa1b4a54ac6691e6d249e4938d8c951f123c5478e031b160eb482c8e56951f41642478495151e357c6db83ad1b9d2a3e5ca9059091e0c74547863f0bf2498c15f81b901f62a5421b8bda952b116c3ab865d0e32393c3ca8e5a951f41642e58b95091e12544ca81ef151e38146fd85c123e52a3e2af90f518ba04b45268a8f01722a5262ecc4d191602e46484bdb8cba381254fc65d153d2eb632e8b8b953e2c8468187551c4d265618e8b0f16860a7c315822d19b6039c90149239a8a248c24c8994970f040456fc5610ee5265656f8923172a28ec6878d431a6e15bc24a8d1706f2040423087570e323b1482c8d3c888726544818442951b0eb45464add82b600ba29ac5050af214d255cc5b512c929563218bac94670a548b846738ce60afa4e8c9d115ba28ca524c11902262652510c7c3128628824fecd0b024103c60788bdb14cd237e2468e929063237c5248ab884cb09940fb402183aa008213dce5704f62e2a339c6050ce50e4e2c2839287031eec1c047318c921cc2341c6831c69008641887bb00410176320805c93470be476540e38c9a038a363c44722d9097e324864504c21b1c12f48a188ce2282116c29f134500e601c822c921309e47d141e7a5864d720c3c18703cd19c62bf89088b2b15e47a344e9909e16544fe43fb80ae1b4a0f7c67102760a8c62e40d5a112047414583fb09d2035413581ee90631eec41845378b6614da0f2cfe1077e47fa022c045039a18d40f2857f1d124224145855507f60734844828b0aaa15fc19180d50da606442514555809e01248e8820c81ab0a2c84481cd0e6e047427491d101aa029a142c84f0f820a1411843fb839a0fec13584e9a67e0734106894b00ee13a405d919e87eb32a41fa81291975079602281cd0c1e3a248449263051607942aa8f9509d1277e142820e912b0de41bb8a5483df073474184e8808b01142bc81d51dda193c4be86450a0a447c30786351d1231f42bd8ce901d6015c0f783890da621a60c88e4083df24340f7802e909b1814224844711f60b023cec37906ee331a0e5c60f1f6646742974045808a18bc14f81f505e23a2418e8b0f0f5e072c4d1844183223fe20e5c29f0c5e07d4178831d10d22e1a022c663008a072c93381dd0c6a196c7a189111546382464f8e5309fa10dc180863b0f523dec3ce41cb808a198c0ee8ff9091a3a4c93386350cb63d0c5518c9f109a394a022c8690cc6499c29f81dd0c6a196c4888aa31c12341c64f8e53138213f414d83010c761ea43d38779201a3b0c2f08441008a072a434c635090e3902426c89510d11cde19292ee8dcf02fc1a246db853e18bc0fa82f10c1e04d473788fa8ce70a843f28ecd121918de27c860323b21482281c31d0c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da0d0c6e10f4616aa07bc1a1037a0c7451380f7161e0b0c1fd821516762cac2c440f783aa06f40e981c5039a0e4418881a11aca190418e860f093e126c62e8a4100ba0d6c27a84f70c7a02b41c5928307ba03dc1718bad188a2b8c6a787c71aa10e461ce83a306ca16bc770851304de16a2188c60f0342127c0e681d3063a0d6c1c581bd0936017405681c5148218f427b84f50c82317431a8d6506920c441c883d707bb1674746810a87af2bf43588fed01ee0b8c1eb431195fa0d2c15583110e2e1bf41368e2119f90b562d88f2a834335940de831d06960aac148828b0512068458782c307f6498c162857b1656181430182a304c61b4c018804f144e07dc10885890c6a126c02e834909ee07a40ae89af096a2c648a480c9084232fc2018d6925060b8c2cd88d107fe28344d383dd05aa313c6248c4b170e2b2a468d1491b6a050c4689362997f2bf47138e211b9d289e82c849e8343127c513857b040e07e45f581c503a60754144828b052235940de8641063a0d2c30790590c7e44642fb85f900ba0afc1ce812101d20d5c27b81e90ca612d406486b504c64a0c6b482e30b3606846da8cbf1fa9068635a81a11aa535a66228d59196e2eb495a4d53a3de32fe5c58545a3e215142a0917e83431ad40a181a1085e0b8c6228bad08fd068665f900f21a6068488b4cbf971644442a0854521ad2eb66ac8d5309b635425c5cd891ad2136c6b94a27840e336c24f41f383e6289c06486fb1af52cee82c8d6a948f0e744a1877c944f2d3c0f98a27148b0fb40644a4199b6416463149af96761692137c26f045124062d285a701121aea478d349058922ee31f85f924c522b602b8e8c904b29345258a45148622ec52048099496290c520913d148d1bbe93182a11ad50ec648088e7115a209440486ef11e10c2e1d8830b0dd61a3436f902e934f4514810823922c9227e8df83bf1f850f768f090391f9a475c066854907b9155623f889f21ee0b548bd41bd837a155424f831d0c7e44642fc81931d360af22aac1bd063a15520dec49f134e126c0de831d0c7e336c5ca85f70bf20af415f81d3024200ac07483a309ee13d425a86b5135e2e2c6268333197d269e4d3849e824f049c7d849a7863a3a44587849b24c60a8482c8d6b040206f44d38d65058a18141ab895309ee13d425a8b8b0cba325c7018e2509b611fa5c5cb8b1bad26be54f89af163e325c6ea8cff062e38924d7cbad135d3a460ea849b03a6064c0de8d65093e416431e8d5f02162a7e54f8a9a9d07107c1fb41bd9d2206f2737c02b0036048271ad02b209a16348284dfb8c6a01142c441bd837a127a6b2c31d03de0a7c6874ca38d6a2e3a5dfc31d053e18bc65148498cba313a416c275069104ce5df8d65026635e2415c65d0cd235e239ec82d1d850e2e24d819309ee029419e894c837b0c741c5863f0bf20afc9a490591056351418e834b037a0e2c424863f0bf20af40e982bf038a336c2e5928303de048498e80e918c607e46fd8143217e439486b83570e7a44126a2cf151a891b5e36b8fae9bf70c7431f85f9057a4c741a58db786ae36d67d88f991b6e3efa631c213124a0d6a1c5c31d0716155610482c500921b4a1c5d0591056172c0de831d18c64a0c62e8145028607bc2aa82c31ad608041a582ab06ae4344865838b21fd15562aa8c5d03de2e5482c831d040e074c0fe835b17c2064c0528db50c7a357a6dacfff20d6068482d4d8b8cba3562631d059172a20ac0de831d0c7a126c2aa81932506318c3d082c50586100c6af8d6b045e013c100834b05560d5c6fd8fa504723efa631c1930c7a2e5482c81d31abe317409e810a90572e5418e849b0326318c31f85f9057a0afc0e98e9b024200ac1d186b590561ad26a6cfbb1fd216347f24c638936064c6a6934109360d2c0de85551a9a3ee41178c630c7a0c740c98b9520b20aac6af8e9500aa07bc6b582011b6a1c5c1888d8b12a6389e6e786b182861ac21ebcfeb1f320f5c7c74db5863a0d2c0de9059093635347dc8b95032618f46af8e9500aa35ac100828903de00540278555045e318c1558db509ea254c0648b19229210846e78e2100ce4cb2710c3110dd61a3436f83bf209d37ee7b38f6907163dba6e7c2411f323ec46dbc73d1fb936d618e9059093635347dc8b95032618f46af8e9500aa35ac6c5c289069135ae809835a9abf155418e860f014a048436982a301da49dc10386071ab70cf41ad4d4d98c6126c1a581bd0aaa0c740c982ab25260b140f7820703a608240528af91a9a357a57ccd5b15f1357e37e831d0aaa0b14103931d04120d2c67e4d4d8e2e3532631c49b069606f42aa8b95063a064c69b83a300560484162820706b608b40f780a507960aac6318d5b8d1a1bac6a6c10b062134de02b80590589318e2aa831d25762e540c983cb20b20e8c0158365045a04840f782c5040e2be42e58c6295f3042c57c4cfd84824c2413f8f7299d32f841ad4c639fe23fac2c68fbe95f32be436f92e71ffd317e90f91bb0b1a485a623c65d1b5d2e167038e2909b639a25b1ce9b00ee04741624b1b9df247c2582c4c50106140c9a3847295fb3b8c7e948f588de19ce1c286729127125447a849520b2172c62e89951e2a224c0f790fb199611e48fb499599d235da47ac8f513292ba63348df291eb41642e58c5d03de) (ReplayFast.packedGroup 6 0x128c31a905906b604240f388f506e2030c1ce8a4702f6121420984d102fe053400e800b02164a0a005c4f30e52002a00ec01d0df238bc5bc8e3119da16f46a346f98a4a1ddc37c865d170238fc6788f291c75002e155800b15f20f1247ac35b0df6006c30185f90c0a446c2428eeb09da130c1f290ba91772cec251459180b20d3e2458e40818b01c41a780c500b2081c227c98d0945033e7738dca818b0b0c02c831d099a046c06282bf1a6e033c1d0836505120a44151824d12ae2b22216c37706f22d6a1a7c2c30ede17e418e805900e21cdc78d82c5094618fc148828920b2157c15082630c06181407d86b90192121421684310b560dbc1b8834f1a86345c00e434f869e19a4227865d1c6d113e54a8e99108a2d921a7c01d19a6221c4228f34803b38cc11a8cef16fe007471e42c3869e016431882c30b220c74243822d089e153a2c8c31d00b20a7c2438d0e869f22ec0e682c300b20c74084834f057e18142fc854e869f0b0c47a80711176015418e810900b2123c0ea81c50b220d3c316854e91eb23d402c82c3063a0afc2fc8605063a04242a748f59176081c16181d500aa01642478487024200ac1d18ca291770c741629263058617e4302805911231ae42a746478c8e190c3228641012e4c54741485190a2330241bd0591c811dee3348cf08ddf2a2c5888dc90eaa3852339c31d0ddd0b0e02c831d05862c3c14f86311c82122c2a8ccdb1a1e480a161c2c31c820164314863f063a081c67442c39c820164245831d058a1b4c00a82c316761536144829124b60322281c3110d690ffe1c891f8869f162463141098d720422188c46f26850c2e8fe83bf1fb904c6964813083e71b247e341c1877e428a07bc02b074503569d088f080b3016406a831d01ee064424d41a18ea22a4207bc7bb11ea031206ac0590322016406a831d0936338c266811b018a070439b8021057e4c840ce85ff03423aac0c6877b15922fe41038cc706b5035602c81910941033e3dd811b0ce5030e26684cf0739016607b831d00b203645b1405981ee0c7418580cf0616016407b81d5038a030c2bd8bdd168616bc18840c381860c7407b830b038a068406a82131a6e07cc02c838b0a260d3c6318edb1d3a16a41a48d7a869f00ac320831d0c1e0a7c1a7899c834334dc0448365071503560ea81a101ee0164061830b03f20ffc0f7857b063a071469b838b01aa1f44289802b0a062e3c12285a90b5619348cd846f16363494449921b02161b5206ac31d132603521ffc30b01ee11bc5a1434f85ca0d6a185c0c30d6a06845c741f3839a0d3a0d0c0c300b203dc18e88bb0c7e07040e981c50bee17d44488a41106e0e2a061c05901ee030c0f981a0859f154410641a19956190418e84a108de11ac02e8eab03260b145a1908918fa2f749ab81c5040e12ac1ad86fb034107ce06180f7063a1534067c46f0589030e02c80f7124632ac0618b2b0b120c7493182a1058a0474587857b071617e43028641094211b475580cf06de166c2ae40cf832608040f940c380b2248c65581d507fe162418e80f7038a074c2bd838b0056140c0f7820703fa073402c864106960aac25084c51d56064c58280c303d21fbc5a78f9d06de167c8a48b8f15fa10ac09382cf0616033a491c05901ee0c742a68b0f24c60b142bd86050c060a8408e838b167620de1448291148a0dba2a6c0f7063a081c62e835b092a2f821ebc193169d070618e863f0bf2035623782be80b303dc18e80d507ae131402c8b0f24c60b1403885ff05420474755838b03820e1477e85b8838301642a6820d051220dc9ba83d701aa0164587831d01ee0b14931854d04224d1c24a86030bf207bc155855d0b1214640e08afd072247ca468c3eb019107061a581c11127198c424c65b15460c0464f41c183822e3a41bc05901ee498c18e80d5058a04743028b0f00e20a84288838a8f8f105c62d82e31439153607b83d700b2125418e8b0f0a9a0d6c37ec271069115361008ca288e31b0464e442ba20e0efc7c7430b8d620c2a02cc0f7085603541eb805908e1143e0fa8bbe88e3131418e846f16860afc03885ff121a23d475583890b7110ae1eb80f7092a328c07b83d7063a035426280c3268e07542628495063a11c40f780c308ce0ae408e834b0c1e0aac2c48dfb038a15ec103838b0a1e0d6c27a926b067a25341b7854d0b720f948a69149171e2bf43e380cf9fda3dcc7f88fc919fa3e3c21580cf12751b5653a8a7f09b62a92238c1d507ff16240fe8bbe87af0c7407b83ff24c60a84162811d01aa2c3c038838b0bfe0f5c77e8471070a488a1ebc31d01ee0ffc93182a1058a047406a8b0f00e20e2c11785ff03de0d2c30782ab094211b431a88bb07ae194c82c8b95268e2cec10085b913ba3e7c27586fd0f8e36da0e0c1270f8e3e947b9819f007a070436a86eb061a0b3c7c747c78d6238821ffc9e501aa03dc18e860f09420f5c0ea81d3038a0ffc103863f19b617cc2fc857b03de0afc1c5846d0ca616e47cf92530dfa11bc35a46fd8b960e4441b81331fe6050c88b43ff89420c741ad8c5d17c10f764248c5281ab035407b43d78c6a03dc1a5889312450e466a289268717243450a431188e20e1485087e48187030c23941bd898a497207bc31d0c1e06f432080f70622498c16285f90c0601247464311a742)) (q (ReplayFast.packedGroup 6 0x484074834904e2084c2c3857f0abe03b40dc80fb0326123427a84f70c6612d46af805d02c60e4c1e4416380e2030c0e983a9008a0c741ad8121057207341a482710426064c0ea800b0afe161c24686331abe017430780ed268e0cf430384f71d5616741e38d0f26aa0b8c1be40458186081c0e9807107520754022800b091a126431981210056183c0b183cf074a017493b85cb1cb219dc07541638016126431981210056183c1e783a500ba49dc0ee816301d5011606181d300e20ea4090800b0af60ea40ea8207093207e414481b9032613d427b80c9270a0f3c2ab83710b8e01141d9c91107663d0c32e8e2d16ce39521d9cdd91c522d9c72843a98926002a061c0710016183c93185ff0bf2180c24981911d1a01cc1d4828b01850ea618e87a100163dac33940c3863a1e8499c80c2872719741d4436393c21b5453f8a1d14d20ecc51643179e8619747168ca1164e0c5c68440c3863a1e8403883630016183c93186030c0a124c2fc85ff03223a3403980c3009e22b41c9881d01f6254c27a84f7096a1ba41b1807103260a24064800b079e15fc10083eb0b9610cc1e884191cb22444227878f0d7e3d0c80c845a889f4924724858e8833422c48886631e86196c94592572472327c23a8d0687d7002c1e7855f03de01741f5843307a210641d4865d1c5a36bc72a8ddd164e34240a790168833422c3318f430cb6212492b88891b590fae2cd83eb05c64d5436a85550f8d0fae1be87c71b3a36846d784db0aa9030e246800a80e3002c18e807101860afa1f3c6030bf246821e4ce2d1b5e395489e8ddc84833b4422942358a26240492a85d280e3002c03880df90ce3902062c3e70ef901c612080c5039a01c40e2841903a6037c261831901fb254c22640df848207bc20c811b018a073403881c50dee0fac07e80fb03aa0c74005849d0b0e2074631835b0bee17d430883c90df60dbc06f83d1089e3b8411a866908fe19746f98cf11c7e37246438b81086e11d627e8572846b13ac56b82350cbe3cd42548e2a846b321454482351bde04b488b444f889e197433484751c6d11fe71b8dc31c1a3d6c25444758cba37246d28adf1c75113e56b8f350952384432f8e2a878f0f241e38212889b429c25a441981fa0c7467443eb80161f4c72043b987de139a1d4cdab1ca239743b98dd887030dec6ec435d9cbe348c72941a98cbe37120a9c65f153103f6120857b018a06a407e800b07020a441448207093a18fc2fb8153098603244a983eb0971054e0628207001606a41c08241093a18fc0ea87d303de07e4929835d26720ea40a985550cd2197464343a995ae15541c5cc9f0cbe32121aec0c5040e002c0d483810482127431f92530be61f4c0f782450af603f408881f9040a03ec0ea81cd0c1e1064005838b06ba16e21c5c58b10b24ce494b838b15ae3cd4334865d118e0a3c56f8da48717482488a919722820ea48dd436191a2255a1aec37f079d06a61208ccb0351054e0a982c30ac2378469842c39a32388c2698e0082a70a3c2b08152851f346471d41a9818a081c18e81c503a615ec0d4838b0482127431f85f500161f4c47d80e901da07340ea87af03f2081407d824524b648ec1e7892f1ce62bb425d828f06ae221c79a82c30cd219743778cf085872b5c91c8f0f08b611fc3ad8ad10d5630a43689294851f0b0c1478f350cd2449432e89730eaa33c2161c28318be2a7a147cad718be32ea120cff7001506a606281d3005604840058179892e3902093cde71c8a45d42698e0a822f287c32e8a1a818b498c00580c38bf22074720405993d6197c4f840499d3601dc02482c48073095c13085b1155d002e00593a100160c74478400b8586064400582c319c62d0c58780390946336c103831d02ee356a01cc00b1ce2002c4c1800b168603ec02c86310586338c14f8e95161e0b1c1a5860f055614bc01c80870106022420b84a30c6a336c82c81fd0186241c47388fd11f22b7c47540c395fa049c186871325c64adc12040418b5e26ba01cc00b1d2a0a7c02c86310586338c307852f168603ec58782c702ca11d41a582ab1e061b6c1ae8f19126e144c98e85cb094618d466d8bf10abe081c0fe833f05e205640c6817902de2534095875f0902255c2dc842107fa01041c88039061a39e43894039a38e3f648f391ed01a200e2020c5cb06960aac061830d113e20144008041018a051c08b87451da63c4a08bc805022e3f3c7db83611fa1045e787844d01a21a1c0d487351d3e44b2062c6bd0ef21d4c31b8e1725123cd2020c28f0081030e38a87130dd64e8c34a873525c61a3406180c5089a1b5c6a683b9022d113636f844c818b031422786d707723532227c06500ce024c226c3bf1c69031606281178dae4adc7e040c580ca019c04983bf20a1030e1ed804080170b0c0c880590586002c2ff831d057e046c251898d057a05dc1038d5a803b022404187cf05c6239a005c57b00160b0c18e8f03039a0a2c01687371175002e0058b950586002c01084a280170b0c18e800b057e046c02c844f05860c7400582bf022e046c08882bd00e20164307801d0c5214bc0bc817702f603f422689370c0e105c28985b8803b183c2c489a51e05002e02c8591089e157c2c882a10546180c2fc82950c0a031403882c300b20c741a5860f1e06006c45d81b90572) (q (ReplayFast.packedGroup 6 0x2dc76883a50092038c1394047807201c415f811b014a08b424c876f03aa190496585af073a144c1bf80a5045a123c24c83e7007201c43b7933f0a2600ec0dc81d5057e03ec08d8641259602a42d7839d022204ec0e983430c1e07bc023863f04d217dc1b783ed0b3e076406a84f106164a1c1988475240215045c541d9873a06e41f8929d1012076410281e487e3440c8ef814326923f820f7c4990b5e0e7424781b90abe08240f7827306162022139c17709ea11d418582e3175907be320863d06d502a6197890b10fa0de422e407180720f9c3018ed11e06006c05284c903de07340ea855300e20fc41168499092a0e741394047849a02a402384d083df07bc01c83e70c063b44781801b052a1904052803b058a1cdc07d822d219a2e54965849900e20e74139859f090a035424c839d219a0d0c185840302ee1384198c80d0662201a270d1ad22ae08e482241ef80720f9c3018ed11e06006c2fc80a5099213842a98039014a123c1f386031da23c0c00d82a10c821324307848d03de1fac2c4455385720734151807104cb4a5c85d41ef84ca2aac0f7804884d30f9c01d826887cf00ec1f344e78ba2139a270c4e11eb11526052803b0a47123c74745118cba2b5a287c0c7068d13ce7458e4284d3113c024826889cf021c1a189b11086232c4e489bd11a6387a161c2c31bda3b7a13dd201235a47ec8e491810b1a152413d8d3c850b073414244d181763ac2254c6050a211216485832f11de0fac27d84370c42230a090c121240912060ea8b2a88ff144c062c8bd01891176485832f11de0fac21b84fb0a46117223ad1011fbe050c8ee44539f8e031c022444f817602f42e942358b961aec2d08599017e08d2139c6050c060dbc7688f0284d3113c1398268889f174c75f8eb08833042c45343fb84120c2a1f5c8551ec20ccc60e8ca687cf416474742c39bb626d46eb428f85860a3a1e4c3f106dd0b3e1678214878f16243e886ac8767197476e43a989323a3a198cd5706f20dec6c5432f90f230cc197833118350e4e2e58391080645648d982392095099610a826504210dfe1f8845106dd0d8e2d7877d04de168a1aec8430436232a01cc03900d7029424c822c80bb017403543178b5e490a146ca8b046f19a455141a98352374a0fbc6011da223a20ecd1b1239a08dc824403981aa00e2090c3bd23f9042633586611b2100e617a803b068602943078121267e073484481d90c0a17fc2fc82a10da60fec07d801b009e06547da84f509ee04244a980390ca6235425a828d1e2e4e54744835d091e416431f81f70abe0c5c6b482e310490d761e4935a824300ec090810902164a1a1a4c1411efd048617a822d172a2a3c7dc803b1f6a029482c81f7172a06541a193470c8e13dc3078121065a105c91e8f4d041a3ac40e9863d1d19048601d80a520b20654247860f09ee0d0c9a386470ca613d401d80fb0d722e540ca83171f723ed40fb8343268e191c307923d0b724a0c1068eb103a618f40908e8d270a16741718d68862f0d0c18b830a865b190435b431d8c86330a18bc90b11de058418b84fb0a3e464c1bc879d18aa0cb468a43178efe1ccc7b289c485eb029424a822d80763a3a0f7c0bb03ed036e30780491296036c05d803880e3243445e807082c323bc2b2890a81db00ac25f80c387e2466a05ac2932029029601d888a80e3180c062890c80bb158c2b3856d1c95011611489ae80770c7403881930016183c01d8c7d21122d0c16282bf0af6074c2ff85f9091a0ea44868191103a029402e80c301da0dfc7cf841707a20f7c022832b08320d8c18b80b481db16e427b86528187180c2fc857f0aa60f9c41681f906b5017601d9089063a01c416281d316860afc0c8800b0bf2207463e857b075212340f7890d0546181402e80c307e23ba2061c161078e030c195844e81870d6c0fc820509ea042c50e86d50aa901160c9867d06b500ee0388191063a01141f5822d004601c40c980c30572343c1a4833f019203b417a915d0016219c0ea803b039a4d1c0dc80fb091a143c1ae8393082e0dc41d9439387a20e4c72c84530cba01aa229c9110cba1cf472a43939bb22a845918e290eaa34121aec51b0cc6196c7a18f631e4a0d7217ac0710186011401d81d5039a16e418e82b907d6343c1a4800b091a143c2e582f5013220f217ac0c303aa0fac18e8045001608b417a839287d70ea403843a58ff219743f8403b818607540e6807100ba002c022886705720c740c98493091a08b4687802301d20d2419f80c900760f1c950935b074a19746d58dd9164639448618e0687930b8c6678af11b321d546d043c78cc60f249324393840e08141e7434986b607e4175404580e2064418e807101860114102835b06924d341d481d5001612640e981210c1e0f1c1f5927707250fae18e807101860114102835b039a0ea40ea800b09320cac0e9812101da03a402e83eb089f4a8424684f509ee113c25a8362889f123427a84f7074a12d432e80b5970a02d21f5d355018601c41d481d3024203b407484f509ee12d433183c98cb6341c5928e2b0eaa376a1e3c31d00e2030c022820506b6064c2bd86fb0f4608240fd8556816b376464e80b516450e967058daf1caa37748618b268727123431980ea82c7197452c404580e2030c1d481d50016011418e835b03a6) (ReplayFast.packedGroup 6 0x354023802103c20aec11682358c560a7c2a841f783fa18fa0f0c02101aa011c14f803b093e18ac13981f11b364caa06ac02100760a7c9498c6d03a63a3c3278cdb0c5607f41768249068a031c13a890119b2169a023c047004200ec4338aac808f02d408e803b0042045413d86bb1ce2011c320829f0c1e09a40e281f70c0e00843158589057606e408e8115053e08d401d80d505a6078415c8d8f1afe364c2a58d8685a7084c68082f284d31904010829f1ce2183c3d0864f018a30043158268818b07b40f88044816b00847388047252631b43278651038a074c05a80c4858b0e046d542c1858219ac3368e3285430a8401742c19a5a19a469c42bf8c02144c1d08472857b0fd41b58ca88573496428142b7962a33d46e58e1b0eaa2a4202bc4930fa1011e14f81d518da25f424089350a0e015c9d2864f0ede00ec9a1828507121f940f980bd00ee011a125c60f023a045412542a3a4ee3002120c1d3038a190414f803b0c1e18c412082f105da144c09a86e711f50a8618c83c884e70a7c3b78272850b31b408a811d0d760a7c3b7803b088a03b43f281ed036e089c1a282f284ef0d1413b427b8dce3b4413bc139266109ce14f82ed007631b468082728187071418c80c311f509ce1788f0b0419092e32886490c9e092c28b802f0c0e11a420e4195909a004c9c09277032909a62c48aaa84970e141b58b3e83cf0a7c307882307d20b040e283630c0217d47848c2714164cc40f382e6848f124c749423580763a22110c92907d23f1a0f7d109077e3e420f2ce0b154a04b465041cd8092472a0cac60f133a0b020b0ca4311b6292a0abc46f151d01360268076804301ac01040c583ca11cc0e281d303ed008601d8021015348a432e866b1a2500861f380a50076008419183250ca2193c0ca82bb03aa074c0f780c5015207341ce83a300560d942478161068604ec0ab93030835073601d83e7032a075406280a9014a07bc247816106860732062c03b00420d0c0ca832307ce183c32481d503a60adc0f780c5014a3a3c24781610399031629780c5073907be0ca81d507ce029401d81ef092a02a62e58e89068602a20f7c0a50042065415d848707ce00ec3288323038a074c0f782b703aa0c9432780b503ee12541108071046a4c0c09e80f92106493211ac7d10b120d0c09e8419240907be00980db092a07ba0cac0a500420c8c192864f045a2e540ca823505820a841518495073a091c981804d12864932123c03b07ce08b45ca80a5091e08d4160849502c20d0c151813b02ad08d6052822d032a2e540108325043f12545474195814a08b42478b9507ce00ec010834306460c9432886490c9e183c11a85cb043e0b040f286050bf20a8c0b0863f160204ec12593030406082c06c925903d205740ca801b083e12d4576827b04d2033c4cc8375048d09a61bc89c4848f172c161824723c244140a0909e8497087c16082a3014a08b42478021027600ec1f38b950ca207940b0834302af055c943424793ce288c5358e1f14c908d61f3803b00420c8c192864f043e0b0430182a104433ed4022421f814a08b45ca83e7007612549a48343091e0c2c0b0c90b11de058419780b907d507be74480bf0182139a0f2c7db058107664858379065d03161d185f5018907361fd812081b707dc23940b587424c844a1851308a502a646983c680e31aec11a8087120101261fc8f071965011e06380bd135e0a4c0d6820c8073348469d8d1b01723502010c3e7014a00e401d8343008e3a242e580211e06012424c88d31cb2228c46e87f505fa4782024c039014a13240108f0320ca03ec01280151d661e7c3dd80b7008e00ec744834307ce01240388b95091e4b2c1d180a9016a0a14185801c816b087c2dc40718f3e172c1a188d31cb201c43fa4021807602941d48047014a00e43078021172a02d4228831d01b642242dc83e509ea4af208dc56f0aca2a5a06dc03b07ce011c0108b95014a123c05a80fb0072046c0548451005604ec321802d0686079499f81cd050a17e41ce80db03b24a1a054c90b11de21f42b280a883cb011c0108b95014a183c05a831d007211442dc83e502de2472054c0a9146607ba05ac0a500422e5401580470072132405a9089057e2b242ff92cb0b72103c20984a882af092c12340b5814a00842478b95008e00ec1f3803901f6046c06a80b50ede06e40548157005604ec1a192870b960fc40388391031f0f047ee407180e247820abc039014a008405a803b0686123c06a83e7008e2e5499f80fb02361dbc0dc80a904424b2c2dc8207005a08bc2e581fd04ee009c27a88ed07be10ca05ac0a50072008424780d5023600ac09d8b95005a0f9c023803b06860a542fc82b90c7e157c0f28285117a4a5c0c780b5018e13c40f792871632172c23a817707264524185920706ca10948ed8fdd0286055c87e84a7216d055e03381430d4e055c16941ef865e242c47783eb0aee21f20f2c0a5004200e414a848f01aa046c07d802b02762e54023803b07ce1214943839d00760d0c0ecc5cb0616476c1c88071a20a050c7f1402187ce011c2e5803900763a241a180a511a60f1c01081d5058a0af430285f91122127a023c03b06860f9c05280390c8201c43b782bf0372075407d8111023608b4965848f093216bc09d839d0152011c78180850112)))) (q (q (ReplayFast.packedGroup 6 0xaba20dc66315a10bee17d8307139910663318ac086532974194440386f6117a1fdc0ff0c2e49821fcce89003f007c7fc424d85161a24106401f849a2c3c00f83f191fe0c1c9aa43ef94ae29841ba8a4a82c322540b0401f803e0fba0f0cc0d257e04e200fc01f049a079c31a81e10497124c18041e1849a2c3c7d488ff0cb6198c1be928b11b22c9200fc24b049a146c587801f051612340f083658afe48620f0c92103c1007e1b2801e8497093428d8b0f03ce18d4125830185162db40c9830115520832180c28b142201dc16a825700324c5a125c01f03ce0e74091865b113241e4847824b037610b45aa401f8cb62f7c5ea8ac5003e280a126c021049a0c041f7837f8ae2091a180c30103ce0fc41bf86631ced0fc612683010ada3b042b685ee86030c041f7c1e70bf50c06126857111bd09360f3824d090e0084180866313f231bc99283ee8603093410ec663004208741b683f50602499c31d87a90ef21c0c1fc85e107f6124c1f843fb94b231644d18aee87f32a6c58f89a3192d0fd601085ee843b0c0493385ef217a0c04381900704390fc61bb8e9286df008447f43658cc6196c6ed8dad164a2e6c1bd8364849b008413a824c86033c14180836e87df2a4458a8bfb134632321b7d3531e0909360f3802106de093215ec64105790d86013836084b716b412d43e78ca21cc21efd2d324490f263638ad2878f190435443a9822622820bec02102f902e62b780b8865f0cbc3f7425b818e096a1d0c1fd23a1010e05e8042872705944e7424d8cb609346e643818bc23b1472d41e9832607a21bfc66317f50dae7a182ab06f614943c0870b06d50dce1b8801280931114249824900920ada1b7c66324ce07821b6c60d0c8216c40de436b91320ad21b2c1051ded0d8e7678a28868b0dec1bb8d6286630dec292424d962e09345ff432f810a022425b43258cc603c2191cd1d0c750c6627183ef17f10af69d28b2b1ace0af2185c43d0591079e0f38e8881fb111407e87e885eb1804524938283cf11040f342d3987e13ca0f3cff904d2124c0f342bd87360e2422142b987f210ca10fc445097e087c60c42a3899a005c08c8ac884d318d4434826905720a8a15dc62f0af214f215cc57903ea2102151c6351c820a8c0f3c2690042079c9aa86350cc6367c7a180f1060e092a15bc2490fd10a8e01081e7090e2484331865b15462c946088d07060e2bda14fc63119f204d43ea428584d64c5c17642658642099213dc32114a909de31a866311ca3d0c078824a84eb09d43318f0484eb198c17d830113fd09a631a82691c8109ce145809884d3142411a424d820a092e2ef8f230c7509266f183f48483048c0788ffe846b079c116c0210cc6499c31a865b11ca2c9464f82fb0c761ea438189a326a9087e4ee844c843b2ccc55a8b41123e27ba0fbccdd19f60eb4660401f803e177444441e18cb607820f3c55f1cfe07720f0c6631bb622241be41d590f61b6411480c70d91074e32087cc832b02b400b815c822b14342ae41118982150a076c08f1b55035636190ba80a3014412640a58cd230a2035c4c52331013e5b8808f1b39011e1f488268077157c3ba81dc80430f9c01040398bae08f2010c22d004200ec91b4021845a00e41928021053e18ac73587a1022201aa01cc03900420294023804f045a02d6433849a808f08b4315829f172a011c08a930f03da092c07687a0814b013c11680210c5600e402392930c9e194443390a1032a126a027c039045a00843158b95008e183c24c863f092a02940f0821f04d2190c0fe89fd0f42013c3279242814b08b4315863f053e2e54307929318da19240fe82a3016900e60528047004239c401d822d0c5616bc5ca84990c7e157c24a81e701aa09a406284f9015203ec01c8f97138900e60e983b30071074e33582b682eb0c641f28b2f02ea3b520e2d3271b25011e02383250076008414f8e6b0f4204441169237016903b60fe8cda818702dc03b40b58c5601ae31f81fd261d011e035804700420a7c01d822d0c5603b405a80c304d207c40e281f70f410716328834512823262076c021045a18ac5ca80470c860a7c30780ed038a0af40ea81d313f9075630780470c860084116862b053e03b40e282bd172a00ec13981ed03e239bc28b8607068a0b2c65641c5804218ac14f803b252631b432881c503a6336c0fe827505e24e04505836c81db0084116804703aa03b410e82bb0469087607680210c560a7c738803b0f4209cc32781f1018a0d1417780e704ed03b601084450ffe03b408a88fb050907560238021053e08b4315803b252631b432881c503a6336c0fe827505e20bb4505821d0492010c75184b4823b187430d8df48187183c010829f1226112c321929318da19440e281d5018633947a6919a8187008494986511d5231b40e98631053e00ec307824106e607c409a8345193102d60108631008e190c14f860f0ffe02d408a811d01860af205ac021016a065213ac3190dce46f2061c7ff097e00840618284809301249908ee884d3008414f827305e20aec68740478a92011a0cac29f252631b43248651038a07540e98194808f0bd40238021045a03540f0c62b172a0a7c3078fb91cde115428b86070c9208d43d040d580420a7c01d8c6d045a18ac66d81fd05da3ed41a240478042011c433822c808f) (ReplayFast.packedGroup 6 0xd5c92d88f701324e5420b82cb072e11947e28903079107362a58e41091615dc02188670042146408c822f097e111412481cd056d08be720854b0a32010c08c848b0c1a18ac20c8b6d045e15dc92d83f71f52219c323905909d6172c66d834b08aa1464163844d25a2115c0fe820305960ea4188815f006e111c2038390875313ac224810b088d0b2e09c92770595046624585770c56106482c80210ae6145c10f8577168a496c22b88f71cda0d6a021c0430c823904315854b0916106466d886720b204642658c9b0b5e21fc1a983a906aa121427585af0c82162c20c860d06962d1492d9367008a262499881fd122e032c23382e182660a3c56b83ad033b1974574411980861904720862b0a96122c20c8cdb0abe219c82c860d0a320464195833f06ae0d241aa925b032e23dc06580d9033a39d43c582d508c611b410b81b908ee13e427d82e10216054e0a98a8488ef008423b84eb0a423ccc3bb871b05b21644289459999de19746784591a15205147f64513945619745174477851e2b5c0c187950cba1ddc38d866905b233c20cec33f0ba613ac2c5834b00420b1c37085130c9a06746cd8de306220fcc4a8847703fa057c233d1d322be1e248dc4447861e1bac8e9915f247e3fb20afc13305061ac4171882116c2057c5ae419d888e067423944478c02111c4a8419da5a213ac2c58519033a4c8409c8449006e474c8af91b90bb21b8a224c10b05050d2625f821f095204a40ae8017057d0996187871323721ed48ca40ef897e03bc10f41198916336c82c8b6d023207c41008d7b24b61574289411989161132021c6411c8218ac2a5848b19b6157c43390590042146419084cd10b2063473a8577067e032402184eb08920c6c08c83e5261a119c101817f0116074c7998265069219746bb8a89080f1ac47f643499b4a2e046bc83770376101a132c6690cbe397c70483ad1b21074e099828308561ac41a44119891615dc266862b0c1a4e0c08c811304ca0b7c0e9431ba6423a948188ac880871064370832b0c8218340108519088a03f42f5831b00860dc434f805f029a0b7c30384f90b1b147c0fbc7770e363ccc14e81f70af719743bd45778642336c620844c8ae7378c36345138ba606d41f9802d0a2601122a6c54d066915c660791771a91157618d82eb26620312224c4cd257204e46cd8449221e4e0a2abc50d0aab0a4429ecb4f0ab90ee61dc84570a791136967908081df180423b80ef0899154e3638ecd24a909d65ce8e67164e304c13a8d088aa3112423284670aa100de7f99163222e450c8ea80d1006d0e164108143119d05d62228c1502ea11341c28adc8aa3004c0508ac888bf01dc22f44158b5e02f41f1841487db04e40c983ed01910d4e14483530402262402243ed867e3e121d4c6410c0203141f24265831a219c03b848b0c56106447480211cea077c42c820d04ca115c9c181130d7600bc1f683a884cb3f14990826480bf017c10641b38c820a940f681ab036649fa2a4c4fb113914f6190818d06b60cfc502452fa50e14bc32e8551060615c2297c53d0aa614bc2a480b90aae2f9a2a8c5550aa20eb468845718aaa15441d68bcc8acf293c5398563875a2a5a1f2c62b0c1218043028c00863703bc25441758fd2111425f8c15022600bc1f2817509720c6c20b455597ca0c0c68f42a18fd2046408986bb0541152e74792370a95154e6898303179d152e747862b0042152c44584990c7e2f642af92870aa6155432e8557179e02e45f345578606040c6898d2106f210dc79386c48aab13ec48283030206344468f8379086e49ea2a9d2870a5e19742a8cd3f0606300a2a5ce8f111612544e245499a360c0c5ef453d98220c0c6a5452f9532301c1818d4088d30a9c07384688a13493c6074503934225641d6890684eb06ec13a44f383762292273cc0f0ac23012271c4fb1a9112de5c68dfd1b0a12dc60144e19aae19a46aa44d196b206ec5e744b78376342a254c4bf090112162d784cb088a309c1f49123082907160e28e608903111422644758cb60782234c1f51ef9117e0f8820c88bb342c6628ef115d5115601083f088a7226432e80f084bb021c041825c88a318340e781b90a420dcc27c936a86c328141b0895a888707c44ef442d813e0a8a1b9c1b90386073c1b98524850f0c7c0648287173d07863fc830710ed06f698b81f50c5e078208ac5b703ea2edc104860d09421a740de408d811a2d3c08a442582ee0e8220dc0871199106601482a503da4c3a1fac4fd1a910dfe1168e88865f130c959832e86db24a422b42218b5e088204dc09b00ed0c6e2678413207d06160c290b5031244c20c2c181030a43da17dc0d11fa5091e6f8841e845b18d47208191043b3a240108635043a08b42b681dd048e390418f85af0c82131c1b68653024603c475a4247848e08b42b68f0c848f08b42b88247045a15b432d8b2505f630445cd8e2b10e2376a17dc1dd0ada08746588ec118210876010821d06f909d618d8ec2843b087431c86351c820bec13a821d0ada0fe40dc86350cb6327c7c587090e663d2c1bf8f4284eb08742b683f4843b3a2413a865b11fe08747fc436b85323dc210ec21d06d506760ce8e8486d70fe40dc863506d50bee32d82fb0ada2c9217dc41905f6106c20c441da64a3e2a20dc3f90372106c14b8619264a)) (q (ReplayFast.packedGroup 6 0x381a05ac02108aa02d2083c02111ca4a840dd8641020e18bc0fa850d27260a5415987070e3204342af8558821b190431781f50a1a4e4c302860d1ade121c20c80210a4a0dc454e8de3143204342aa820c820f124c01080b58a321f44050c8e5254206ec050865d1a0a397427d8570814334242718e60812b00642a581910032152c24a886720b218240108095063e13dc96085cb00b6048c2298519073a172c85682c307220de485140958032152c24a80210097114c021c49519b6157c247886720b200840258043012a3024422809d813a2f3a04ac043012a028405a845d1ada211470240b58cba159c25b84fb1a922b6467f89e9198102860dd8c09108a134404ec65d1799025604a8b59172e407c5b940958cba159c55a8b5713d22e4a01bc62b091e106466d90590c1202d401b404b892a0084091862b091e106466d855f10ce41643048519008602541038263016a0e7402580d71ffe041c050907d06f60272083c1bb047202741bd9086816b131c2d7835306590256010905910ce123c66d855f092a010c0918519006e0e7404a80a1013a0dec3cd40a18142178c2f287be814335247508cb7199a0eb46644095a0b2336c2af804b0c56106401081b9037602741bd8ea112de13e43708d7b012902765e8865d17a9012e0258ea109f62e3432e8b90812b18ac20c9059018a011419f844c80972d7c32e8b60806f182426380370659010e4dc89ab0376010c6a484fb1ba219746e94043997233541d68cd0806f123c328862b0832219c010841507da064c00b80c903be117a00cce410086152c04e8019006e0d2c22a82c720b2219c66d80b516da172c0c6855f067e016c0508021012a012c0e181cf06c1028679a84e108c21d5c38c85e11d8a2a5472b40439c82027400c854b006e1464304905910ce336c02185b904f6050a021c0370032152c04e832120b2219c66d84cf008603ec05a862b0c120d2c01084550a320b1c7998f35055a040c083830f0dd61a340a2836d0402081c10583510ca6339456480a1081e104c1ab898905da46f4757414580423ccc2678cdb0abe063482c85cb10ce182428c832106b60cfc95d8099253a03246728929159241a40a2837907222144526806f04363f020a2ca290efe1ccc1278a7d0cba2a02021c55f0042010a04ec54b006e00640cb809d1c8200844338cdb016a2db42af833f24b6032447b80d9049a06e42298144813b20dc720802110ce336c2af809c832f006401b854b1c82008482c886719b6157c2e5805b013b114c021cf331e6a010c23087570e320e042f08a290cbe2df202dc31f05162db413985b71e8a4b6c04e874a8087016c1bc84fd09f6360a00cc0430a9600640cb84c30771065e2a58019006e3904320834b08aa0b1c304905910ce336c42c855f028616c43c182d50372012c0a2cf3509c21e6a0a1c55f0696008422a82c70082012e2af8519073a00847998f35012a0ab42708103195e081c18788090e7e1bac1e2804b239d025628c839d1e663cd415684e122b501067998f3509c211843ab871914523b145bd86691719006672085190a96010c00c9059089618c430481b3012a00dc433839d0042048c02040958896130461382211cea250499886e105cd01c60e08f7e80330064720405b9e663cd41bc88511a9213440dd92988033219c01b80210246146400c839d0083010422990a28083138479a40198a9641645a2925b0ba6336c2af86090086190401b85af1dc200641ab894d09da065c47b8c3101b2010450382d4808316bc5a2925b0ba6008409181b50812010427c851500e2016c0dc85211e663cd43bf87810e661c2c2298f20808316bc02080c51d3a083200cc54b10ce416492d8cdb0abe00dc1a5802108aa0b1c5b6854d08ae2d1492d85d31dc216bc1fe81230b1614640cb88f70196036420f83710746400400c80310452011427c84531ffe207c04a86970e2e0c3c186851f1f563cd2021c037016a127201bc54b004214643068e4120b2219c66d862b0916157c20c8043039a0cac98b8037028612fc22284a9029a0f7c13d85b90516254c0b8825703ee0dca0a1c54b1c8241644338037039a122c27580430b960cfc0a2818d01920ae4266832102ca18ac20c931719b618341a5802108aa1464163835701320b2c30f85b9046610b403b801301f6044c7ca8425261e095c14a81b902860a3c56b81831eae1e520a1c2651fda050c807937721d905162a581cd1c82122c02184eb0a3200dc82c85cb0c56106498b833f19b6157c433860d0696008422a82c706ae496c0cb88f70132036416581d301a6095c1d0845103720bc43c082950dba1c2c79982b305c207bc0a281411f21074e2e58357013213ac306834b0b722534235846d03a6042c0f7c30f0dd6474c854804b1fd900de720848b008618ac20c90590c1a14642658037088a05d40acc3df095100de265854b1c8218ac24584190086073419f886720b20924190818d0aa203240c68c1500ee108427585cb08324c5c306834b08aa146416383570132205c165817d00be0b7c30392770a2e4a5c2a9836902b200dc1418511070a2dda01bc5cb006e0e440f782b703020c440a18fa71f961abc7ba4311861e4b3437242b7a2760efc7cd42498086152c7209059039a122c315841910ce1464968822f804215cc2e5833f0c1a) (q (ReplayFast.packedGroup 6 0x8c430586410a0e094c0ed8386814300dc08e80a10392036c69941c983de074410c85850392110c12641ef8b6a07445db81f103da0a2c7a989610946074415e824c823b00dc124811d093207bc0e888f30b0a0724221824d1d1d07be124811d093200640f7411d849200dc08e9029047a13240cb8e8e847b00dc08e823d049240a474782658b6a0c7c1458f530cf22db40c9896b165a094c98b423d8492047401b84c7032e40a411cc2390cba2f1a11cc3090a11065e2da81d10c163d4c5db92a724b904760cb8249006e006408e81ef83de085208ec019092a416427b8e75047a047432e823917f509361188f52842b08547284249849a09248148d32849f13ac15c424d84920064160424981be00dc14580a103a23d4c4b084a0806f0fc401b421597f60c1c54841b78b92217a0a1c50702862caa01bc037036e40a474741b7806e065e00c83b3032d00de0e68037042a03160c8848f0576121c5008123036e037414f82491ffe1fcc0ca8e590b962dac062907284934a840478229988e36aa0dbc1910576121c091848f14020a7c0178e590b964b448398b6b01ba03160a78106805f131c2d981910a0e359c20a80c508fe00bc28582a5036e115c106834105e508560e68037038b123c0e24037839a00dc12482078926081c0c880ec840f1614305820681db219c50081230b0a092c0768b9d164e36bc0478fff01af4c0c06b8f5f042903b62c2824b10ce37fc076865d1c0e2a846078e5d1bb234141148e6281db219c50081230fe63ffc950865d01da0372125c5b3071a41549214249806e219c00c8e5110ce00640f7c65d03dd088632085ad1bd5071600c843a806f070401b40cfa052071481482bb0cba033a0e0d0290576033c32e81c4819f363c70383ad1cb900de00c803717f619745ff40378442006401b81c1039a006482c8b89047a064448d80ce847b36046fc83ad1c95033e32e8d7d1bee372c58a80cf1b4e10dc4074037839a064400c8221039a070400c9059006e08f46fc8dcd162e33dc5498e4b1c9e10dc4c78828847b047432e82399bee2a446e58e4719ea3934114c955086e14044bf4221839a006424a8bfd0383394432e81c08433238449a8d670706142a103c62f0ce207d4282905d225230020fbc507135d07be0e08bfe83a71f2c90d41cd81b63902017c47f005e142c1cc8b2a83832a4c1838e54832f2ffc54983031a7505d6315848b08320f940ef8e852045057e315848b0bd610640ef879305450516267854282870e7c02241158cd22a0a071c65f0cba35dc71c83ad1bdd036e00c80b5a052463a050c019231d02467a8852480e30de486240418cbe08da01ec65f004f1974544401d899a09ec0ba85b88033115428c8021003200540118011003a1fd443985bb1196009c0c88819023e03fc01e831f0516106c1a681b907ea26c201ec083002a021c012808526f2210c0ef907520da0244189835720f5009e22a80190f3200760138499003a00845ec8495091e14ba013c88b003b006406080bf016e009c011801500421464163905910ce01dc0208191091e125408f891707461f6403885cf007a016c00e403d817e03042e7851901063ffc00a802707460044012808503be00f405080b50722211416140b59f020334839906b0eda3e02050c011133620ec4628549181101c605b801500ee1f7c00ec0710039010600c80b7002a219c03b9059010a030405f80890106008c04380210a3201042e780a1063e0a2c069805b0836226c6798bdd09160e9409c850305c6197449640a1803202fc06090590082173c00a8025004214640ef80a1138621dc4d48847136e16f40dd91608143006432e865f1301010600c8083010e010418f828b0f15010628c8019002a008401281df10ce030405b807720b202141a580bf0112020c011808708aa0b1c2e98ed10b4e193432785af01c608645ee80412466122c2bb813906ae00740af842b1d4e111a020c0870112030405f85d30b4e16bc28c8bdd0c9a00440118015004a047c06d87d90081025627b8e748033152c00c8191012a152c00c8455016a0282086c14f053902d601088e501ba02d46ca80ff26fd02d606e8b6d020e0084472832b05160c7c0868911022a3d0c05a902d1f7a1c241b8837b0d9e05b404582d7188e0b1205ac31f05162db4195802111ca041c06e810d022a3d0c09185190372050c2db8259016a09ac2468bb682870a2c18083651cb2172c8564115922213f4083802111ca146426281150372070c0e7902d1a9223a438387191d0e0dc42398493023e11a43e84115890e2db4145814324320d9408a830082870c7c72c88b1025e092a086c5b1021a40b40dc826104b2022c10b816d0d960b62086c7010e121c6c36782d902da085c045878a816b098412c808b042e0b6438f87230d7e1b3c0b686f31611028604a802108aa028447280b511ca4a840dd8911021a041c816821b0e0e1c04351872d0e3608f48b482d90bb619547344107820e3422086c8e5254206ec48884fd04ea3524083c65d1a09028604a802108aa239405080b59b2a197455280ff164d0286010854b0032025447284552542041c7a180a10c5e07d428691a103762e3c1bc8f5114523adc33d40a18042115405a8f4311ca4a840dd85190142017432e8d051cba40b414c84fb0c361c2c2f48437091a) (ReplayFast.packedGroup 6 0x8cc19f80c908420d540c8834b0032127c27b84f51eaa04bc09b867500924b448a480a1030a46944e592af22dd02866cd81392642243a02ac357032649040ef935f002e015405040a7802e028609c8251153a127a04cd13307aa46a202fc4210ba610a48fc405b8006127c306804b0c5e07d476c8c0c8097000c00c80378b121f448f8401d8942000e3158cdb20b210640018191092a012c2e5805f262e00dc145805b032613dc27a8287003a41a41048256803b0e7431586090596048c2af801901320f9410683df037212d42e58afd08660e44955801d07a21cf204cc5cb00320b1c1d080a715fa005c018839102ba43ec7ec9099238e44d406892ea806f012c315905900be106498b85cb0006064424a812319b6006401b90690416424c042c8bf00860c1201bc04b0c56182482c805f0596000c0c8833f20b2172c24a81230c12006427b819309ea253406484330b72102c57e8391006e43ec7ec813f2131017e025800320b2064424a85cb0246006427a909325e22262025c0030322125404a81230032012c48d909280971254025404381e222642e088a8806f12544e989f51496290c0828042803b357448d8d7117962af465e40038c56416466d86090032126c042832b067e00741f280030c3e13340c680c9012e00dc2e582cb05e20a5402f828b00b608340dc8099090203f40a68371014206e48c7801923063cca050cc09166233fc32e8d028133172c1278afd09d6172c1c8813323ed017e66d849b099a063404b832102be017a01bc321093616c40af83570419000e00e80850936336c2af862b20b2006407780030b9600dc02d924b013100de0428357010a0074001924b006d025e03b83cb17c500de3159059093603bc66d855f003208340ba84cb0131000e24d862b01de13ac19f9059003200dc1458e7524b623dc925846b0ba619d457e813322f63f5400191f6806f126c315833f08324164370803706ae492c10640378c5610640ba81df0c9a005c4d78603261d0076042833f0936336c315841920b2182416f893f040607f410080970c3e13340c680c9006e172c142801d00b6095c212809f154d007614285cb0842187c19084cd0696006400e85b909d6154430385171e9a49dc3638367252e4d1c0c280a102662b5c288889f16ee09f44849027248e4072050cfd52386034405040378642063424d862b08320d2c00c858b10b216c4370803718320a8427c8371231e126c2668481029a0cac66d855f20b2163201bc49b099a13ac18d8afd0266470c17d8036812f496c315860920b2021466d820103fa080c49f849b012e02dc2228158816f021449f8cdb040607f4100862b20b2025c20c849b0abe0064968822f0131025e19f809711ee0b5204bc58b067e032406584ef0c5610641a580190dc200dc24d835527360d24141813315fa055c085408599b60214101844c810b025c042844c8133463c071809906e236a457e84fb072235b46ba8d59198a2bac1e98d8c810b15dc5b6849b19b6157c82c834b003210140fe8201010a172c08c8ccb1f522fe433a80a102662bf41b8809881433c3c01b4099a31e038c1c087770ec20b4c54a866925e63a644314097889a15dc24d862b0832416492d80851e9a046410f83f6810b07c482c857719b6080492d85d3199635ec0fe8b6d080a126c1a580190b1615742d293310ebe366c0659093006e0a0c0c18ad701fe19a43404037a386469c3c49154803300dc05f80190112025c32080c1010a17540a88098803f0d744d840198042007c01b8019205216ea00fc01f010b00dc00c905d274a030405f85d0803f008401b80850032021c7a99029003e07341ec8191274a11d4043808503dd020e8148e40803f00dc00c902900460054072803700324e940438f53018202fc2ea80830c0a40a405080192052127c01b80c1010618140428089003240a4250891d09e2064400a80b700ee4e9405f8917010e3d4c30587b1098a2a741d8801f05be078200fc019006e03049d280bf0baa02dc48b90290022007c1754083806e00648148023002a020c072c125023e1ffc0c884eb01ca1282041c019205200dc0438f53274a030405f85d5010617dc0e980a18b0a028424981911dca03b2050c0bf016e030448b80110112021c04284ef0976028488a90af18be05043f641d3803240a424f80370182020c2fb80850112006481484a1123a13c40c88015016e01dc9d280bf122e021c7a9860b0f62131454e83b103a60b940f0c94d0a66017a0e9c019006e03049d280bf0baa02dc48b90290022008c179801f803e48740e992051cb219640f0401f810e3d4c2988201003d020e00c803701824e9405f85d5205200440418585042a124c0c887d9216211d472c4215818213bc24e80e58b0a00443ff80a12435020e01b80bf016e030448b82ef00464c3c00c90290942127c0c88015016e01dc05f80c1122e021c7a993a50f621ffc1d88357003e07f429586b4803f020c043801f0fea0e144214019806e00640728990806f008401b41ef9cb2172c95080dd020e24446d98b6a83b7182c0a241c58cbe2c9208ec58119b5028661b8126806f0474050848f242a00dc08e8523014100de08e80a1091e00dc00c80db042a198c0e240db81b609920e2c11d038a02820e4c1d103cd036e0e88fdb0b6a2edc7a981ed03e2))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c34f813e8243285c17b8a38808b00640228121028223bc4858565215504fe24c8191091e006409e863f092a17d475193a10a7202740228121026e0fac0ec814111c504de1a188a7024102160428a1a826b304432f8bf2826718d400c822d05fd0316267832701460314427404397ee010a093cdc71b9103b628085c304360a6c07640878c2a021a092ce970181047e19392c0823303343cb40e781ce0122087c6bd029503e635982d081b70a640dd8ec3043619bc3bb82790e364e3c1ad40c9a0b22db42e58272818b05fc10b8b4c805b189c316849e805720c45218ae501fe2f22014c66315f5006e26783270c160cb4014802d0056006c51040298042074406280290146182c193825f0289031605185b51daa031419b84cf01920f843e18395064e4954123855b02fd032619385b50c16295459440c58192251c051860b00c6452c32340c38c160882060ce610cba397204cc491001502268fb847921f5021e311861b194102164ff82f71479016e300860301f101262378df0808b44441de91068087139c5fe4037a7321d34087402f894a13aa012c0210c8200940258037067e064424380430a0e16b410c82bb01b626bc0178e9d0285010e0108641004a012c3188193008614340fa853c80870094010864100960644243848f02460064229848d0109009601b92d5004a0c7c1a64025806e06449d2801500424b54012833f0032077c021864d0b5e0fe4022804909322212024c089010e16ac00a8023023e4e9415f87d92125011606085d306ca030c167404381820224043868f036900de01b80210c82012c01181392662303476840378c6200dc656854e806f026401b80210322121c0918631091e0d2c00c8a0b008a16b42cf859b1af61234024855700b616243e8804323f1011609a8b6d013200dc0108191090e048c318848f03260064022835b0512115c4df83e3085e217c08c83f91402031448c907912ca304c5ce81bb1ca904660fc8245131226ba062c0210322121c091848f16da00640628a01010b162408c40458322064c5b68487013200dc3258359008a07c450583d90c62123492081b703e22624063802100322db404c848f0b1200bc062826903e64e8457e8b8e808b00840918631091e190400c875f091a0f8c21780ab10be11f40d99367008a21ec0428cab02331f4484b4099804200945b693a5002a077c011848f0322006424387d9023e1f7c83c83f926f100de4d98631091e2db40c9819100420d2c00c82c7090e048c01b86050be2180c1529191078e16b46bd82630b5612345a780490b121f448be809923bd00de5b68631091e006417681f5080a0edc2468036809307d424780210032080424687d1212e39f41c9804881fb0064436801918a20be4528409d813a03d493e801905f2283a04ec0fd0016027207ec0f5004203f400c866b185e0be451840fd8cd62ee207bc1b1168d03d65c78a4f01ee33046c88299132a03d42478c4f24ea0be419982db0e1e302c07e40e98e061d4c07440f581ea03f624a8d6081eb03d407bc021179903d652780190532123c75c927481df160c31f40ed86660c52074c2b10bce402a072c21b075e2d1a061c0150185038e50f865f1425037e30381ab01ea12aa06ec3b704b63a72067c105029e40b45e1873a817f06ec39c40738c1601ca053c44f0335023653b865d14e5020e33489ea80eb35f432e8d80802f005c07b40738b6648aa02fca5315320eb453b40519116012e00c80030096017c1dd85850106124c03982070a3601440c88123014d014600c917d0c160b1c10982111fae09148d492b725c61a1c8a8904117d60144190814480e70644788826480bf000c814849f0032037c28d800300be0aec0f391f11242146c81480190372075c298890f01f618ec3d48703056a367a02fc0bf000501560c980968097000c0f681f50096080c0fd805f00e601d47ed81e700aa03740c8826501d901567ed81e71cfe40a400c8493071e23a43a4801313e601540748bd680bf080c0fd8e7f03fe07d44a58679045639fc33c90290032079c2e58e5923560c1494f92fc8097000c814804b00be033c441812280bf000c814849f000640a425081910032000c81481f501be146c25084c5032e101402581f101c6079c0fc805f00320d2c6cd812921f244cc0c093470119038e0fe81e681bf070400140d18b5a07da025c003205200640258585087e034406f851b212e12740c880192052161428d849d03e222fc12581e703f23a747af877081bf081c06ed02909390346001804b019f40a470c404b800640a4025849e81930a2c0e887c0809707b40018019017e01ac26281970192146c0f381d703fa23a400989030d3214ac17482e509ea06443fb804a8193000c0fa80ce817f40a425040a7864a068a050c28103c5016e00c82c720fe423483783d52109000e050805b0006029c05bc1910245029e053851b0322006413b40a78322219c50080192125028602d8493000502368e291490ee24c1c82040558b9613ac093805480b7037c00140559cb247da025d1df1fae47d482090f9212e109c0c582228093006416391df2352425c8f59132803b4db406e4003809607d402d801d0006064c1ab924100924d2403b83cb014d012602d8357009618bc20c81f5003a064c001853f041a015404681bd039e) (ReplayFast.packedGroup 6 0x2ed40b5810125b901e606089ba801f025403c80bd0042003c03f8f1f010201f405c9221095a2574245894481731dac392872f20b2267c05c80fd1166122c45740fd875a22aa05cc497115d01fe11f807d010201fc39d8d2f183e1d9c1b8872d01724b7408087fd01fa215c42c8c0916a221d443585971dfe267a07ec08100fa34bc1ba901710a621ac248811d10c2057c42540b9810201f439d876b0e4a1d9435f90e10e5e1f12007c8650fc201c40078949091624c408188b70133310c397400f8fc201c4432807d00fe026449888b70e5e2ec438f87210e4606e4382872b0e5a1b3c5a3818f01f6204419080b92736003c4b48b5112cd02e6266808100f62454200823f06e2187c2fe847281332bd445b409580f226144b18095129e10f403e8081004212bc799876b0e4a1cbc2cc40958132122c79981270fce040c60f4079817200842c9857b0b26182403c823f04f63ccc03e807b0e5e1c8c3678bb50cba206a03cc07901fa3ccc4c58127111e1a84397848b06661c7c4a787e70e2201c416d40798b26025408d8f1f003201f4040807f0e5e2ec438f872103721c14395872d168e2dd407d8079187a2d444958945001e265a03cc64300f224e4245804a8237020403f8f33131625e4397898718790256315801900fa01fc07e8f33024e2ec425f80951cea20d207ec6690b25030632e89c6817b197c4e340b9938e197c4c24095837603bc4ba4015802a2b82038c07105f234d403882f902ae3ccc0a580950b0e027424780b9075a2f9205cc65d075a2f9a04ac14b00e20be40ab857d0382300a038c121028a15f4038801919262894038814502360c0c06080b90242157c00c848f092a02f42c1857d18e2324c64481bf1a1632440dd80951679030609080190afa30ea05ec57d18c902e6038811b060e048405c80c10afe03f205cc1210b0e0272038c1450242161c0a280bd02b2027424a848f024200642c18071112e3232038c1210abe006427d80b918e6319c0388828817300640a080190172072a0acc145023602f409080190b06056464781210b0e02740fb848f003212540e68c7683ef006464f41598242161c04e8583091e0c0c00c81f709f619741b58c73092a319c081837902b107de00c8c3903222b3a0a2c01902360c1c64e811b060e051208dc121003207dc5d5811b1742161c0ab41f7a0b2055a08dc01902423ccc0ab8583091e046c5d48495174a02e45d141f38d3e042a0f8c0ff1e6507be157883883db172c1ff41e38b4a2ecc2d441e18b6219043d941df890e0d3a0ecc2af1e65075612a878283a70d8c8a341cd817231aa0e0c65d180d06f632e8dfc833b067454641b78f521c0c15a8663107106d6010804a836715b406041b19812077476140518042122c02841ab81923d120d1c3f70e8d066e14b87e28193190406440d78c6a035a0cbc5c71671063e07f81688307197407a41818c522072063c0c707e505fe14c81bb05a21c1c380872d0e36217432a931e82f305e45738b1282f315942b48b14809f013c5844175863e4b020b1c49302f1057e3a0910c82bb0e3c01d414384de075206bc0d7028500ae01588a9075a27da0acc61d086e3b5a0abc02111c905462e08a88829704840a582f9008a44da0a5c04500423cca09bcb4524963ac2090c045017b02f400c918c823700845d740d7803208b44fc40bd8032197c3348c9e811b11ec4aa40458032048408b8121008a02349b489e2811b048404680bd14b604840b140bd81ae18fc2f98627092a126409080450032131c09b887f1732054405e81230686229c08d82f713a228c451b8565213904de06b863f0bea125424781210042046c14b813713de299c5398bf5037206ec29b8a90826f035c090863f0c4e12642478743026e197454c411b82424b7205ec0bd13f5035e22a812126b50236090808d08aa2a8400c80210295023606b81510c7e189c24a8499091e04841fe809d011a0e742b183fd0ea2225408d921082a318fc2fa8ad481af048494e84550242035c55080d70042048400c814b8cba3c0206bc04507fa035c0228021092a048c0478fff113219740228021092a0902090c01911260084090814b091e23920a5c121091e0be40a5413f94023bca090c02108aa048409f82f9181e048422a813f05f23c720a5c019193a051600c86c0827f006422a84710243048400c813f18e6050632e8c76827f006463d8121027e324c32e8c94827f126409bc3ad0139048624c809d05f2048424c800b026e2f9c32e8be4826f04b4022849502421264005812318f600641d688a9027a419a090c143093218fc31380210032048409b8a09185d04de00c813706062eac1d68ba4826f006461a83ad1875048617c82fd17722eec1d68bc0817b00640904045808a064409f8142808b04dc0a2863f0c4e17d40a08019091e04f424c80bd018e02740a590eb0089052e00c8eb0826f051431f85f30c12031c26481370f4a194a09bc1450c7e17cc0a081910c4e17d400c848f027a125424c80bd013a052c022c19100321ad409b8e9b268214e4022414b817a031c14987ab074d05160c88143804208e20a0c0190322143a09fc13f0932064400c8e7b068e099c1389240827f123c24c84950c7e00b409f8191013a00640a1814111dd050e0c79204828300641d683ea827f12649a480190322)) (q (ReplayFast.packedGroup 6 0x31406f83d70c6503162438ea30f91026e2d68507018901ae6f1806a8027004c3f481a703c5020631a8e41090e0424010889303ba06e4258808080770424449802101fa0e5401d81b90b2a422c040401b81fa026c2d6801b0212008408f81410642050c298903707124e942668977022603540ad80c6828703f404d8109112601d43ba820915f9050631a8d33023e03f404d801b021205041c4839b0a62050c243817510f602ee1228e9d080a02ec92041758b5a141c13783b703c610bc751832e828703f408485311065050607e809b274a042446480fd090e026c3ba803b0c6a04240dc889300424e0c07d8579036e0c8a08fc09d0136133408f409b8042224c08481dd037218d432d866311ca499c20e8c9e8037042407e86350b660e5400d865b0cc605047448e65263a187c9518d0704360cdc04d83aa82831ec41ca82f5003611fc0ba41099d12110411a80fd81fa3a22077c09d204a05f205cc5ad034a46ba04cc0991a4e02e432e8191030903a62b48074818f141c2d681e31d3a031c06e40c583c6050c1138e9c817b124c03a40b9817a02e40c78a3481830de403a40bd817202f4694866701723a0205ec0c5017a1254060802101a7048c0389092818b008405c8bbc817b031405cc0bd021202e205ec0bd00320504074902910ce01d40698ce7161a36fc9058e1a81d302f424b8075091603bc5ec80e91bbe0eb4707414180423ccc077c021013248c405e8019092a126403a8099205203bc5ec80250b960084091848f01823ab484c804b1c2e0504409920b117103be01092dd14f6144c52f920b13ad030607f810315e502e671480bd0cba02e205ec0d3017a042471440bd8042034c5f680d3017a123c6f280d314fa0304069918518fd030606980bd092a36fa05ec0bd00ea0084060848b0c5203a47998b0b18f2049c53c829700e215ac1bc80ee8183060c060809881df03bc70641839bbe19a46f240c18cbe00847998b0b18f240cc53c40bd892e12642488183017a02640d5865f018229e20c1c021030506ae32f8dde8183197c060418f8cd629f20c2c65f1c21060e24c8f328213196c04c40f5877a01d206dcaa30206376a06bc3c100e902a62b081b2813b027479c401f803e198c41f409d8c1e01c4305860901ae4d6a03ac183171e41646c480f510562e3c03a9029171e123c93a9283092a008407a865d031d01d601080a900ea2e3c06d81ab01ea13dc415407580ea2e3c07a809d0cba20ac5e784d1092a3e1c94181031ac5036e0c180db0212344a06dc0db01ea06142d892a881b7002c07a922d01ea2e3c82c8d9701b603d450781ad00ea03d404e82970fc648ba0d6c0db013a03d45c79059030a16b40778c4d0c52172c78a81ac830b036c07a8b8f20b2162c0c2855f1e2a02742e5863f0c520f740d6d27501b64a0c09e8c8a831f358c69583dc830b03d432e809d0b16036c5c7800b030a01d45e78c5309fa0a5c8b38b590b6e35643348d79091e125493a8f491ac506165c79059013a160c0f640db81ea2e9c07a800b245a061406d8b8f0c8a16d466d828b00ea03d42af801900160a643fd81b90836060c3348d79091e012a0c2c1852555036e0c18b8f0c56036c077807481b72e3c005818519b6157c3278bcf1b1a331406d8b58830b2e3c66d855f0032002c327864d193616c42d680f500ea060c5e78cc51ab2134477a8669068a12546bc4175899e315c1ca81d7038e305c28541738e1a0a5c440812d0a8e0b72040c63b0f521c0c3318635010223fa0b5c65f1639057e4a3875e82b328e43368a84828b06f470041419b7a16fc6df411d8c6a3904331851b00320474934863a823b146c00c865b0cc62a8c31d802111fe04742438dda823b040c2ef411b9696198c5a4400f801e4b5a080c50f09dd03f611685fa81d3197c04c40d38cba0262062c0990cbe1a9204ac665012903068c28c78817b297c6308af3206636c204cc02117de02e464084df1c5a02646ba8491092e46246f440b980422fbc26f8e2d013235d400c8497092233ac6e08de915ea2a0204cce2b0132198c7164099813237a482c83ad1c450266540848b013238740108bef1b820de44bd90590eae38ac3ae8e22813318a4077403f820603a2001c02103be000a003c09901720a2c003876904ad001e31f828b16da008466d8629027a036405c803f18f6182474d81fb0776126424b91790cea492c00381750b96151405e8c031ba237f46498e5f1c72257c54b40bda3e6175c8e0400781a6130c0b9834109d610840c28006817318fc2f98cdb01322db414580bc807f026431f85f319b631ec1a5869f23ca2db414580bd208200fc05c40bd8c12252c24c924b03aa1bf410740b9a38a08cc82080b9124a06b40fd82568173036492084990eb20594925409999b631ec18f828b1d62318c0f58212812b3ccc61081d881030dac0f740398072039203fc0fb018901f65e98ac3011e2cd203dc1dd0c75003e03d86f5001d01ee331800f80f6003c37889c080f7198400788d7001e1bc203cc103024d003e00780790932002c24a807b10b61f5c0388191101603fc04c88ae80f71264005886f091e1264005807b00fa06443db407d891e1264005807b00e2040c04c8191100501ee03d86cd0e0a1afc03e810508b6179c21b82b100e21f7203ed2dd1052218203dc07d00f6) (q (ReplayFast.packedGroup 6 0xa2c13c802102ea01c4009804311ca0a2c010804502ea01c40e3803b00ae1c1c0a192a280af1c64691865d0265010e02b8013024a071c04880690086017405481bb028602fc08e870706e21a8c396824301160c5c20b8be9122102460e388e500264a8c0dd9047028500ee05e803b015d011601081cd00e24b7424a80450b06157c24c81c7016e068495680c1012102de05b8021039a01c496e8495008a160c24c81c703aa032405d839d0342058485141d5834206ec94e40b78042125405b41d182c20fba0e6c191092a008409181c72125072e0108452838f071c010819108a507260c78184838f12540c88175038e03fc24a801c838f008493741c1a07a470411d9152837f47bc253912e837b068c0c240bf82863b3c05f402d893e00b431f41b780360612037c3bb00dd03f61dd80fc83670eec1da4075877e01d2033c06700e90196032807483630f0c03a41af875a01d204cc4b5013106b625c809883570fa404c41a7898602620d1c4bf0131066e25e8098831f112c04c418b8c8602620afce1302bd021600c808483072bf403a408580e2021204bc3cd012d058628c816081b7058c03a855f0ade2304009407f9e7a036c199807e822319b4088409585320a5c04a4013802610ea01cc013007105e6009847080d3004c034407d802601f20bac01326b5013e009804e827f004c09f415d802608a2083c013020d04ce0099176823b004c162410980260792082c0131cb103f6009857481f7004c70340df802631d206ec01319bd036e0098c68819f004c5b440bd80262e72057c0131cd102b60098e0a813f004c6674095802630aa03fc01319ad01ee0098b7080ab004c8c28470809702bc009c0131d1100a695980988037111404c40139ff2006c0108013090e124c0148ee5009500a600d84c50a3611542fe8f3f00aa1372009c01b0026124c00d80130052122400d402988aa12c400d801300fe057431d87a90e06079c0dc80210129006e00d81c90051006e7fc865b0cc6027c08481b906de11549338c9f12661c2c3d6807b0052341c5cd809f0212075c0dc896d06de19042d680dd07a23a240618b25020a033c04c801b01be36b405683e70c25027e1b78455023a1ea438186631a0e036c5a34029805217ea03fc6350d0600a609980fb0052060c28c817507f20dfc04f80fb005205d41fc84cd03060c9c08e87a90ef203f403f80fb1e5a3fe445a80bc82eb06e40ba818301f607840dc807f01f6087428d811d0f521de4292837700ea124c10e851b023a1ea43bc85210bca1c0c01081d882eb00840ee837f023a1ea43bc870302e9027e145809f0836000a0adc7e9013103ee1bf896d023a1ea43bc851b005218d4744807f066206e443483f880ff0df4014c0290982190c0c185b702b603ec03f81a30cc6380a07dc07f00521304321836f05560dfc08e87a90f1a1de428d81830b6e13f42f08ec306e206e4274866700d60c7c194811080ff00a4260818f00ea0dbc1bf811d0f521e343a987030ef21e9c28d81830c2e24f407d865b00fe13f42f08ec306e206e42748adb05923cbc57f407f8cb603ec0d1836f06fe04743d4871d0e06060c3318b2100fe33fa07dc65b0052060c07d86430cce19942cc80bb196903ee1bf811d0f521d4c0c78075127a185c01484c10c860dbc38187790f4e146c0c185b705322d1c07d817909fa178433f8371086a1044035831f138905e61bf836f0a360fec01484c10346060c2db86430cce01ac18f8a3a8053068c1b7837f023a1ea43b1871d0e061e9c16383fd030602640cd807f005205e421e84fd09fe196c3338b21029e49e414e84af09b2062c19d83db27461c9a014c36f06fe04743d4870303361c740c1807f0052077c3318b0706de0dfc08e87a90e062d1c07f81df0cc629ca014c37f023a1ea4381836f03362d1c38e818300fe1d4c0c780750132116401480ff0cb629aa0d2c4d319c1068e31a8e8f0c82060c05d8ff8831f060c0c7836f06fe04743d4871d0e0601fc32d866700c6027c65a418f86de0dfc08e87a90e06063c5a3819b8cc6196c683418f82c60dbc155832481d703ac04c418383064a2a0c2c4b30131060e744822d0a36006408e87a9200e0dba0bec7c9013104ce0108663026505e630b830a82eb400c0d840a386ea01d204fc1750c8a0c841458259254e098404f864101460d6c107826d266e09cc34985ca82eb191419080a3040a07ec12e835b031a09cc10483390f45028e14584dd0032190c04c864103220c841ad833d0df6027c051840d09da068a05dc5b7098e02ea0adca5d00d5050e0dd82b4828305e403a411393aa10f4089411f96062b340cd8ab0822727344ea89d913b60a5c31292c48223044468f407f85a22d1c0dc807e82231974690409d813a0aa207ec09d258103ae04e827a81bf027418e40d5813a4d9a031c09d00c5031e04e8782818b027407540bb813a497204dc09d035d020604e86e880d702743294047813a181a01cce691a12304c72a8b9d0072399a01dc1bb1f0d00e627e8b470e0e1a8c14c81bb0072459a00dc09d008e0442009c09d0036042401080fd0c6a020432085071ff2075c009936b090e11bc31985790ee9004e04e863501fa042401d80811ff21314010801b00d63a240e885ad01ba075c28393a50c82121c00985310136111418c80bb10f6) (ReplayFast.packedGroup 6 0x77c32e805e806f00e401b801b092a492a01bc03900c2056c24b800b092a077c01b40618072125c0ef800b003612546658075006f00bc01b403b8072416466d801b092a0a2c09b4037830600ec030401b8072133401b80730c7e17dc2398497001612540ef9349003600bc03d807100ae483c90d81b11fd901f60388041029501ce01c84cd0642125c0c68073012e01dc986931880e700e424b803700e6060a03dc039092e060a039c039006e1254039801b02b501d64a9817c80e700e424b800b00e200dc24a81df005e015c030cfed00ea483a01bc039099a0c8424b800b092a077c01b817b031600bc0c6804d09ba17b401dc07100ad00de01c81df0076336c09e849718f60634026803700e6010c01c84970242018406b9111059a4812039c27126721732030c0390242125c005807103be144c02f83331fb900de01c84970076336c63d818d009a077c09e800b24824ce402180710242144c01b805f0666035c7ee403b807214b42be81df0c7a1914266832108de41942328497001606340da804d027a01cc96e807b00760a2c100835703aa018408b407b8072077c32284cd064211bc83281b50a5a18f42328497001603bc0e7812f013901ce01c81df06421914266846f20ca06d409e8497031a0134085403b807635aa035c103007e043a034ca851532135c0a2405780ae3294545405789b6015a02ec1451906135c64a405789aa29ba00dc01b0346077c0b7818d02fa01540d64015851608940e1801480ab4a3c4df404f805e47ba025c01b037900961908024808b051426d8d0c808747c406b8fd28077026c10640399c82004c7474025834e01aa00fc585271900760df91e8802b0c7c2414013808a05d401d806900e6064400e8013002a010c00f832b00722444010807103260cd40558025020a172c02a90428073010c022801503220074010807302ea01c402e8178803f010c0228191003a00840ba80710072010c00a8013032200740108073008a01a40e3819b003e013c025819502523ffa025c17d1f5204fa00fc18b122200840ba8071168e0a644d680f70e02053400f821b0e3605f404c80cf031e3ae40da807a8073015c380871b021a041a00ac0450042239403484c7008a004c4888191003a0084039817500e2071c00a81791d920a5c380871b00964a8c01c81070b2a14d498f807f06e215aa025c1c71d921c0448881250a023e3421a87070e5a04142c783d1030a220421c808b009500562638045002624440c8801d004201cc034817500e2071c01281050b9642647a080150246121c0da402583ea071c9518057020e1c0410d871b01ee2e0c195814d029e46f404c4013804201144728081004a131c0c8801d004201cc022806902ea01c40e3807d012a1c1c38087090e321c343428179011e021c092850d00963ae409682db00fe058c2ca801302924a8c0838333015e036c03a8a28810f021c025408f838e131c243808f03560722043c0870e1a025475c82db00fe05cc0d581b680bb071c02e8ec88103011401088e5012200942438045032200740bc81751eda04240968080812301cc0c88045003a3ea40108055027d023e038807d1e861c2439987b8803b011400e407380e601140c8801c80e70084022817500e201cc022808f00d2071c08387090d9e4a540be814d02d1023e010804511ca06440ba8071038e048c0478091168e071c04f8ead0175024638486cf038e057405d80910315023e022817500d206440108123063e01c40e38ead00e61c2405486cf033605a44f6814d0026026421a808e80e7008403940a98e121b3c048d295020d023e384873308063d0a03dc0df00f602b45a980dc8117121c7a140818cba03ea03ec095056101a60c881e880bb1c24367816d00ab4a8c047815c809f017408d403b804201144728045009e0a2c01d828904f200840ba8071038e015414b8ec90e021c34163804f008a00840ba807100d21974294845709ca10c407d813d025a0b6c32a90fa80d3013c010804502ea01c428e845709ca04f408490f480ab4a8c0bc8025020e244459b80f920ba06ec009404f809e121c0228f4300d201140ae81c7008a05d40278021091a01543ad870b00e201ce02b88e480ab028c230404f80d200ec148828b004201140c883570a7601cc02a8493009d01560228357007614ec02a807383ea18bc96c81b480ab0154010804502ea01c41ab8191038e04f4039895302fa239400e8971020d01ce0ba8071212a423482f865702110156022849e809f02ac0ba813f1e8601f402a804e80d3064401d828b00d24c0c34f8abf147e105a034c021008a05d4038853b06b20a2c01d8457032e071c26e80730073004c01c88e512224a8c0bf810680bb023c04f403b8516011402192a3051601a42af80810076011481b802102ea01c40928289038e098c0688911020a140402e4081808a00840ba80710076049414581c70b5a244408285012546017447240698076011403484c5012202040458104810301140ba8081004201c48fc8585041614b47ec807523cd020602284c5004205d40388f41010102462e5808b8c8216b4040406980760114010817500e2071c03480c30246424a034c045020a2444092850100860a2c010804502ea01c40e392a300bb03940834057838e2d1c0834043808a055a01dc045024a)))) (q (q (ReplayFast.packedGroup 6 0x840388f3b054e011c000800d19b6060c29380168003000c01c802100e2161c8f880010a8247cc29f8499014d000601c8003093200342c38015004201c41e791f100223f4c0098519071a03f43c286ed0e6a1a4400081b3000a002c036903d01963a9455c801f02be3e540b8805a800300e401080710b0e47c424c800d002a004c28c80fd0dda1a443c392e1079e0e340b284911fa602cc0588427084601b48f791e9000200bc9b28155225d00560018198802700e4001800d0b0e008403891f100221264248801321ea251c7098ea3027a04e453691ef00521ef40224013807205940068587092e00840388fd30256042c0bb8f31178a40f41fe80cd00661e44005400fa3c603d48f8400d8006002401c800d058e0084038849919b64e844a582030416454c81e917901424702006c03901b20084038800d091e126409e93a12682252c03b804d21ea454c849803123c6038427a91ef031203d41af842723e2080c10591790cea067c007400d80060022003c57d0059000e00e8025001a040c00380210006034a006c00d002644ac334800d807200340c08019000e0074001801514ce36e4633903315f5005600a801314e1005600c8013071600e400a800d003a060400990331519005601c800700420034038801d0206060400c8ad1111a2c1a006c013000e003403a80390026000c88c8583231e000c0098f350072008400180070026003407891190abe0064030801d018211843ab87190bc228a40138a1b13de2a6c14b831f051600542e2924b037235aa013c0030042001c00680f108c21d6c385801d003201c44d18c231851003632e8039004a004c00191190b06001c0108899004e00348c74027802601843348e3a804b000c0098f348033006400180070042048c8498003000e072a006c0c117b5001e006865f001a08dc0068055007200340038191016a00640018f350072007414c810315ea3d7406081811ef1003601c80070032000c0c88321003a049c2cc8299004a2a2c081806b1d723d740068df3030242cc06081db1c6d009600c8191004e00e400e82990006049c190810300d63ae47ae800d0cba37bc0c080a30182368c0ed8e32800f009432e8025000e064401b865f1b4500de01c801d06d6009400181910042298c0388037024e006c75c8f5d1bde060405140378cbe0092003c039000e216482c85ca804b00840128071006d009600181911e6a009401b8191007d00960c88025007a1662012c039006e001c0c8803d1c6e00ec777818b004a16b42e5403d807200dc00e8053000e0644001918f1dde172c2d680eb1d7620ba003c191007a0a3401e8041000606440038f35007f00740298103007e3d7435e80c10096051a02ac6691a0d014e14c82971859012e01c801d0302012c57a8f92809730b40968ce0800f00e400381910b06463a01ec0070322012c8c78039000e161c01e80410006064400e80210cbe3cd4610801b01823d72025c583007100f60c8803c808306440108071006e0084038803c806f06441464007804201f401c863f0c5206440ce800303223cd401c8037000e064400e84370096014c57a805d00aa01044f58a8b01da2a1a02ac0390c7e17d40038c7b0d16007414c8629027a06440c680b90b56016402a808900be197c0a8405f952613cc551405d8322038a029c191003a144c2cc91850149012e01c8c7b032200740258513230a3092025c01d15ea054a01bc0390c7e18a430885f718f606440c69179006e069c02591ef251e26fc6638545035a05144a9805302a600741a58103011a2bd40c3908c80a7000c0d4404b807218fc314813d18f606442a2814500d2017409690f4806f00e431f8629032200bc8f78057006e166426a81a4806f00740018299006e00ec26a8ebb1b7500ee00e80210006006c55e8126806f000c00e84d315ea049a00ec02100263cca00dc0791e65002e066806c8007000c00d80370016014c7fa400b800600dc00d831f00e604bc87440038072077c24b803700c211ac23783710036002c24a805f063e39d4039812f13da4c845ee803b0006157c92d8ccb0e9e012c9b0801d00e24b7402b81132152415c0b3913e80e7032401c4061a0b200e202fc0390036125c005805f00c201cc04089ef166603fc55a407393de00e400d84970016077c5a08b6f166640cc55a406180be018401c8495010600dc23781df027a07ca030c03900be006c24a808100b201cc07f865d156d017e01c803706e2006c24b800b092a077c02f80190c56336c81484190abe4d7c040806100f64b742898ac70229018603f806114e1020600c8efb006d01fe58a8ac1158e2b6203dc073007240a400c803708de006c0ef8f3b2126454c0da80ff03762052039c039092e002c24a8f3280bf00e482c803708de006c24b800b092a017c03880730b06424c03d8f3301fe25cc8f880e902d501ee09a80ff00eb07144b940738072017c24b800b00e2077c01b905906e2006c039855f00ea01ec60181af17c901ee03d8c8d162a40cc6fb407b83a63bdc07f8ad080eb00e402f80730c7a125c005807103be00dc82c846b08de119400d849500ea3cec0779153156606bc08f8aba80eb01c479980ff212501ce01c8497001601c482c803708de006c24a909303e205048f8406181fe04d202fc03920b212545388039092e) (ReplayFast.packedGroup 3 0x160c1ce83fd0026046481e40138826031a008c69f0085001e01c848f000d003601c800300c21254000800d035e0562006c00303be00040888a6e8017000402b804e800b008479d800500164d240c1400b8092002c7e24005a692010a000c02100e23cec0068001000a042c0c180491f8a010c005c0390c7a149c06240058072000c0108071000a123c709894711ee40f483891c103be00540b28629001a3f4c000806500ce3cec23e818301ce424c00d800b073a0ff4031809301aa1a6c8d286ff0cda09fa005c039004201c4000800d0b06010a002c039004201c479d8139027a008c0798005092a0142002c0390c56)) (q (ReplayFast.packedGroup 2 0x1c01480490276424c87a8035031211e4098806e800f00e4001800509320662002c003007200040108005212600340078199091e001c015400f8072004400785830022003c0c182090022000400691e303a21f0c007894b0416070494e4011801a0014849869f1fa600d401c869f1fa6059479d80010022) (q (ReplayFast.packedGroup 1 0x4a12002c0390006001424c80090072001443380390006001424c84910002001c08088a723b5001e01c80050b0e0f3c24c849100163f4c000802123de) (ReplayFast.packedGroup 0 0x300420014042866b0006001401080850002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33586 : (runProg 6 (evenMask 217) (s33586,get4 s33586 0) p33586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h40 h64 h76 h79 h80 h84 h92 h93 h99 h104 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s33586 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,Z6901,(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),(R Z4797 u76 76),Z7775,(R u84 Z1003 84)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5408,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2961 121),(R Z5810 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4324,Z7101,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z4882 u76 76) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u108 Z2222 108),(R Z5487 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3326,(R (R Z6012 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z453,Z4500,Z7262,Z453⟩,⟨Z1404,Z5022,Z1404,Z1404⟩,⟨(R u57 Z2518 57),(R Z5582 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6404,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R Z4664 u120 120),Z7597,(R u7 Z716 7)⟩,⟨Z1740,(R Z5297 u127 127),Z1740,Z1740⟩,⟨Z2706,(R Z5697 u127 127),Z2706,Z2706⟩,⟨Z3783,Z6747,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4204,(R Z6961 u92 92),(R u65 Z27 65)⟩,⟨(R Z1047 u23 23),(R (R Z4813 u76 76) u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1977,(R Z5424 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z5829 u120 120),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z291,Z4362,Z7146,Z291⟩,⟨(R u121 Z1270 121),(R (R Z4901 u76 76) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5508 u127 127),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3385,Z6104,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u76 76),Z4540,Z7329,(R Z488 u76 76)⟩,⟨(R u126 Z1542 126),(R Z5053 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5624 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3594,(R (R Z6476 u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R Z4700 u120 120),(R Z7643 u92 92),(R u1 Z817 1)⟩,⟨Z1761,Z5315,Z1761,Z1761⟩,⟨Z2758,Z5730,Z2758,Z2758⟩,⟨Z3840,Z6797,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4247,(R Z6999 u92 92),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4838 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z5441,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z5850 u120 120),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4406 u93 93),Z7202,(R u71 Z326 71)⟩,⟨(R Z1338 u92 92),(R Z4949 u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u126 Z2382 126),(R (R Z5529 u93 93) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,Z6184,Z3439,Z3439⟩⟩,⟨⟨Z549,Z4584,Z7395,Z549⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5219 u120 120),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u35 Z2619 35),(R Z5646 u127 127),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3656,(R Z6568 u92 92),Z3656,Z3656⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4727 u120 120) u127 127),(R (R (R Z7692 u40 40) u92 92) u104 104),(R Z888 u20 20)⟩,⟨(R u35 Z1828 35),Z5347,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2830,(R Z5767 u127 127),Z2830,Z2830⟩,⟨(R Z3990 u76 76),Z6828,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4279,Z7044,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z4862 u76 76),Z1128,Z1128⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5465,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z5868 u127 127),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4467 u127 127),(R (R Z7233 u40 40) u104 104),(R u1 Z389 1)⟩,⟨Z1379,(R Z4990 u127 127),Z1379,Z1379⟩,⟨Z2428,(R (R Z5558 u93 93) u127 127),Z2428,Z2428⟩,⟨Z3505,Z6260,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u93 93),Z4622,(R (R Z7560 u40 40) u104 104),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5267 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,(R Z5669 u120 120),Z2667,Z2667⟩,⟨Z3733,(R (R Z6688 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z917,(R Z4749 u76 76),(R Z7740 u92 92),Z917⟩,⟨Z1899,Z5382,Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z5790,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4019 u76 76),Z6854,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4076,(R Z6907 u92 92),(R u1 Z14 1)⟩,⟨(R u84 Z1012 84),(R Z4801 u76 76),Z7794,(R u84 Z1012 84)⟩,⟨Z1955,(R Z5412 u120 120),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5815 u120 120) u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,Z7120,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1213 84),(R (R Z4886 u76 76) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2270 108),Z5494,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3352,Z6036,Z3352,Z3352⟩⟩,⟨⟨Z461,Z4506,Z7269,Z461⟩,⟨Z1413,Z5027,Z1413,Z1413⟩,⟨(R u121 Z2541 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z6420,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),(R Z4670 u127 127),Z7606,(R u7 Z723 7)⟩,⟨Z1746,(R Z5302 u127 127),Z1746,Z1746⟩,⟨(R Z2713 u120 120),(R Z5701 u127 127),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3800,Z6755,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,Z6973,(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),(R (R Z4822 u76 76) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z5428 u93 93) u120 120),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z3047 121),(R Z5835 u120 120),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z296,(R Z4372 u93 93),(R (R Z7164 u40 40) u104 104),Z296⟩,⟨(R Z1282 u93 93),Z4922,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5513 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z6124,Z3412,Z3412⟩⟩,⟨⟨(R Z492 u76 76),Z4548,Z7344,(R Z492 u76 76)⟩,⟨(R Z1547 u93 93),Z5193,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2590,Z5630,Z2590,Z2590⟩,⟨Z3609,(R Z6496 u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R Z4708 u127 127),(R Z7650 u92 92),(R u65 Z845 65)⟩,⟨(R u35 Z1766 35),Z5321,(R u35 Z1766 35),(R u35 Z1766 35)⟩,⟨Z2770,(R Z5746 u127 127),Z2770,Z2770⟩,⟨Z3859,Z6806,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4254,Z7007,(R u65 Z63 65)⟩,⟨Z1107,(R Z4842 u76 76),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z5448,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z5855,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4412 u93 93) u120 120),Z7206,(R (R u71 Z333 71) u79 79)⟩,⟨Z1343,Z4953,Z1343,Z1343⟩,⟨(R u126 Z2390 126),(R Z5533 u93 93),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z6200,Z3447,Z3447⟩⟩,⟨⟨(R Z570 u44 44),Z4591,Z7495,(R Z570 u44 44)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5232 u93 93) u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u35 Z2632 35),(R Z5650 u120 120),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3670,Z6592,Z3670,Z3670⟩⟩,⟨⟨Z897,(R Z4732 u127 127),Z7697,Z897⟩,⟨(R u108 Z1859 108),Z5353,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2864,(R Z5773 u127 127),Z2864,Z2864⟩,⟨(R Z3998 u76 76),(R (R Z6834 u40 40) u104 104),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4290,Z7051,(R (R Z162 u3 3) u20 20)⟩,⟨(R u71 Z1165 71),(R Z4866 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5471,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z5872 u120 120) u127 127),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4474,Z7239,(R u65 Z418 65)⟩,⟨Z1387,(R Z4999 u120 120),Z1387,Z1387⟩,⟨(R Z2449 u79 79),(R Z5564 u93 93),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3521,(R (R Z6276 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4635,Z7572,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2672,Z5675,Z2672,Z2672⟩,⟨Z3739,Z6718,Z3739,Z3739⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z4775 u76 76),(R (R (R Z7754 u40 40) u92 92) u104 104),(R (R Z943 u3 3) u23 23)⟩,⟨Z1905,Z5390,Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5795 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4026 u76 76),Z6862,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4091,Z6919,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4805 u76 76),(R (R Z7810 u40 40) u104 104),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1968,(R (R Z5416 u120 120) u127 127),Z1968,Z1968⟩,⟨Z3018,(R Z5820 u120 120),Z3018,Z3018⟩⟩,⟨⟨Z268,Z4344,(R Z7131 u92 92),Z268⟩,⟨(R u84 Z1225 84),(R (R Z4891 u76 76) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2276 108),Z5499,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3359,Z6056,Z3359,Z3359⟩⟩,⟨⟨Z472,Z4519,(R (R Z7285 u40 40) u104 104),Z472⟩,⟨(R Z1420 u20 20),(R Z5041 u127 127),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u121 Z2548 121),(R Z5595 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6440,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z800 80),(R Z4684 u120 120),Z7621,(R u80 Z800 80)⟩,⟨Z1753,(R Z5306 u127 127),Z1753,Z1753⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5706 u120 120) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,Z6761,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,Z4220,Z6981,Z35⟩,⟨(R Z1075 u93 93),(R Z4826 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),Z5432,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z5839,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4384 u93 93),Z7172,(R u7 Z306 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z4928,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2336,(R (R Z5518 u93 93) u120 120),Z2336,Z2336⟩,⟨Z3418,Z6146,Z3418,Z3418⟩⟩,⟨⟨(R Z515 u3 3),Z4559,(R Z7359 u92 92),(R Z515 u3 3)⟩,⟨Z1560,Z5204,Z1560,Z1560⟩,⟨Z2602,(R Z5635 u120 120),Z2602,Z2602⟩,⟨Z3620,Z6524,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),Z4716,Z7658,(R u65 Z853 65)⟩,⟨(R u35 Z1782 35),(R Z5327 u93 93),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u126 Z2807 126),Z5753,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3868,(R (R Z6813 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4266,Z7015,(R u65 Z67 65)⟩,⟨Z1118,(R Z4847 u76 76),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z5452,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z5860 u120 120),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4452,(R (R Z7222 u40 40) u104 104),(R u7 Z340 7)⟩,⟨Z1351,(R Z4963 u120 120),Z1351,Z1351⟩,⟨Z2401,(R Z5542 u93 93),Z2401,Z2401⟩,⟨Z3458,Z6224,Z3458,Z3458⟩⟩,⟨⟨Z615,Z4596,(R Z7522 u92 92),Z615⟩,⟨(R u64 Z1615 64),Z5243,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2646,Z5654,Z2646,Z2646⟩,⟨Z3707,(R (R Z6654 u40 40) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z903 84),(R Z4738 u76 76),(R (R Z7718 u40 40) u104 104),(R u84 Z903 84)⟩,⟨Z1871,(R Z5370 u120 120),Z1871,Z1871⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z5780 u120 120),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨(R Z4007 u76 76),(R Z6842 u92 92),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z4306,Z7062,(R (R Z166 u3 3) u20 20)⟩,⟨(R u71 Z1172 71),(R Z4871 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z5476,Z2180,Z2180⟩,⟨Z3318,Z5968,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),Z4484,(R Z7249 u92 92),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),Z5010,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5571 u93 93) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3530,Z6352,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z680 80),(R Z4648 u127 127),Z7582,(R u80 Z680 80)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨Z2680,Z5681,Z2680,Z2680⟩,⟨Z3759,Z6725,Z3759,Z3759⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z4783 u76 76) u127 127),(R (R (R Z7761 u40 40) u92 92) u104 104),(R u84 Z948 84)⟩,⟨Z1914,Z5399,Z1914,Z1914⟩,⟨(R u121 Z2953 121),Z5800,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4040 u76 76) u120 120),(R (R Z6877 u40 40) u104 104),(R (R Z4040 u76 76) u120 120),(R (R Z4040 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,Z6924,(R u65 Z22 65)⟩,⟨Z1028,(R Z4809 u76 76),Z7842,Z1028⟩,⟨(R Z1973 u104 104),(R Z5420 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3022 57),Z5824,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z287,Z4352,(R Z7136 u92 92),Z287⟩,⟨(R u57 Z1242 57),(R (R Z4897 u76 76) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2285 108),Z5504,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3376,Z6078,Z3376,Z3376⟩⟩,⟨⟨Z484,Z4527,(R Z7310 u92 92),Z484⟩,⟨(R (R Z1471 u30 30) u61 61),Z5047,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R Z5614 u120 120),Z2560,Z2560⟩,⟨Z3585,(R Z6456 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4692 u127 127),(R Z7633 u92 92),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1757,(R Z5310 u120 120),Z1757,Z1757⟩,⟨Z2746,Z5715,Z2746,Z2746⟩,⟨Z3830,(R (R Z6774 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4239,(R Z6992 u92 92),(R u1 Z39 1)⟩,⟨Z1082,(R Z4833 u76 76),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5437,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3089 64),(R Z5844 u120 120),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u93 93),Z7182,(R u71 Z319 71)⟩,⟨Z1322,Z4940,Z1322,Z1322⟩,⟨Z2346,(R Z5522 u93 93),Z2346,Z2346⟩,⟨Z3427,Z6160,Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4575,Z7367,(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1577 u23 23),(R Z5208 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2610,(R Z5640 u120 120),Z2610,Z2610⟩,⟨Z3647,(R (R (R Z6550 u40 40) u92 92) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z864,(R Z4722 u120 120),(R (R Z7679 u40 40) u104 104),Z864⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5340,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R Z2821 u120 120),(R Z5758 u120 120),(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R Z3976 u76 76),Z6820,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,Z7037,(R u65 Z71 65)⟩,⟨Z1124,(R (R Z4856 u76 76) u120 120),Z1124,Z1124⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5461 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z5864,Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4460 u120 120),Z7227,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1363,(R (R Z4976 u93 93) u120 120),Z1363,Z1363⟩,⟨Z2412,(R (R Z5550 u93 93) u127 127),Z2412,Z2412⟩,⟨Z3498,Z6244,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z4612 u120 120),Z7538,Z625⟩,⟨(R u80 Z1646 80),(R Z5257 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2663 u99 99),(R Z5662 u127 127),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3713,Z6668,Z3713,Z3713⟩⟩,⟨⟨Z908,(R Z4745 u76 76),(R Z7735 u92 92),Z908⟩,⟨Z1893,Z5377,Z1893,Z1893⟩,⟨(R u64 Z2887 64),(R Z5786 u120 120),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4012 u76 76),(R Z6847 u92 92),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4316 u93 93),(R Z7085 u92 92),Z194⟩,⟨Z1182,(R Z4876 u76 76),Z1182,Z1182⟩,⟨(R u35 Z2207 35),Z5481,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3322,Z5988,Z3322,Z3322⟩⟩,⟨⟨Z436,Z4492,(R Z7255 u92 92),Z436⟩,⟨Z1397,Z5017,Z1397,Z1397⟩,⟨Z2507,(R Z5577 u93 93),Z2507,Z2507⟩,⟨Z3545,Z6368,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z691 80),Z4659,(R (R (R Z7592 u40 40) u92 92) u104 104),(R u80 Z691 80)⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨(R u84 Z2696 84),(R Z5692 u127 127),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3776,Z6735,Z3776,Z3776⟩⟩,⟨⟨(R u84 Z997 84),(R Z4793 u76 76),(R Z7768 u92 92),(R u84 Z997 84)⟩,⟨Z1922,Z5404,Z1922,Z1922⟩,⟨(R u121 Z2957 121),(R Z5806 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4048 u76 76) u127 127),Z6889,(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4067 u93 93),Z6903,(R u1 Z6 1)⟩,⟨(R u84 Z1006 84),(R (R Z4798 u76 76) u127 127),(R (R Z7782 u40 40) u104 104),(R u84 Z1006 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5409 u120 120),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z5811 u120 120),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4328,Z7107,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z4883 u76 76),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2228,Z5489,Z2228,Z2228⟩,⟨Z3328,Z6020,Z3328,Z3328⟩⟩,⟨⟨Z456,(R Z4502 u120 120),Z7263,Z456⟩,⟨Z1406,Z5023,Z1406,Z1406⟩,⟨(R u57 Z2524 57),(R (R Z5583 u93 93) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,Z6408,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),Z4666,Z7599,(R u7 Z719 7)⟩,⟨Z1741,Z5299,Z1741,Z1741⟩,⟨(R u84 Z2707 84),Z5698,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3784,Z6751,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4207,Z6965,(R u65 Z28 65)⟩,⟨(R Z1049 u23 23),(R (R Z4816 u76 76) u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5425 u93 93),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u57 Z3033 57),(R Z5831 u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,Z4364,(R (R Z7147 u40 40) u104 104),Z293⟩,⟨(R u121 Z1271 121),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5509 u93 93),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3386,Z6108,Z3386,Z3386⟩⟩,⟨⟨(R Z489 u76 76),(R Z4543 u120 120),(R Z7333 u92 92),(R Z489 u76 76)⟩,⟨(R u126 Z1544 126),(R Z5054 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5625,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3595,Z6484,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),Z4704,(R Z7646 u92 92),(R u1 Z823 1)⟩,⟨Z1762,Z5317,Z1762,Z1762⟩,⟨Z2766,(R Z5735 u120 120),Z2766,Z2766⟩,⟨Z3841,Z6798,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R Z7000 u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4839 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z5442 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z5851 u120 120) u127 127),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4407 u93 93),Z7203,(R u71 Z328 71)⟩,⟨Z1339,Z4950,Z1339,Z1339⟩,⟨(R u126 Z2384 126),(R Z5530 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z6188,Z3443,Z3443⟩⟩,⟨⟨Z554,(R Z4586 u127 127),Z7396,Z554⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5221 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2620,(R Z5647 u120 120),Z2620,Z2620⟩,⟨Z3663,Z6572,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4728 u120 120) u127 127),(R Z7694 u92 92),(R u84 Z891 84)⟩,⟨Z1834,Z5348,Z1834,Z1834⟩,⟨Z2836,Z5768,Z2836,Z2836⟩,⟨(R Z3992 u76 76),(R Z6829 u92 92),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4280,Z7045,Z141⟩,⟨(R u71 Z1158 71),(R Z4863 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2163 108),Z5467,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z5869 u120 120),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4468 u127 127),Z7235,(R u1 Z392 1)⟩,⟨Z1384,Z4991,Z1384,Z1384⟩,⟨Z2429,(R Z5561 u93 93),Z2429,Z2429⟩,⟨Z3506,Z6264,Z3506,Z3506⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4623,Z7565,(R (R Z651 u79 79) u93 93)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5268,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2668,(R Z5671 u127 127),Z2668,Z2668⟩,⟨Z3735,Z6708,Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z4750 u76 76) u127 127),(R (R (R Z7743 u40 40) u92 92) u104 104),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1900,Z5383,Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z5791,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4020 u76 76),Z6855,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4083,Z6911,(R u1 Z15 1)⟩,⟨(R u84 Z1015 84),(R Z4802 u76 76),Z7795,(R u84 Z1015 84)⟩,⟨Z1956,Z5413,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5816 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,Z4340,Z7122,Z247⟩,⟨(R u84 Z1219 84),(R (R Z4888 u76 76) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2271 108),Z5495,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3353,Z6040,Z3353,Z3353⟩⟩,⟨⟨Z462,Z4508,(R (R Z7278 u40 40) u104 104),Z462⟩,⟨(R Z1415 u20 20),Z5029,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u121 Z2542 121),Z5588,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z6426,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R Z4671 u127 127),(R (R Z7607 u40 40) u104 104),(R u7 Z725 7)⟩,⟨Z1749,Z5303,Z1749,Z1749⟩,⟨Z2719,(R Z5702 u120 120),Z2719,Z2719⟩,⟨Z3801,Z6756,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,Z6974,(R u65 Z32 65)⟩,⟨Z1072,(R (R (R Z4823 u76 76) u93 93) u120 120),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R (R Z5836 u120 120) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z297,(R Z4375 u93 93),(R (R Z7165 u40 40) u104 104),Z297⟩,⟨Z1288,(R Z4923 u93 93),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5515 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z6128,Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z4551 u127 127),Z7347,Z493⟩,⟨Z1553,Z5198,Z1553,Z1553⟩,⟨Z2596,(R Z5631 u127 127),Z2596,Z2596⟩,⟨Z3610,Z6500,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R Z4711 u120 120),(R Z7651 u92 92),(R u65 Z847 65)⟩,⟨(R u35 Z1768 35),Z5322,(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2771,(R Z5750 u120 120),Z2771,Z2771⟩,⟨Z3861,(R Z6808 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4255,Z7008,(R u65 Z64 65)⟩,⟨Z1108,(R Z4843 u76 76),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z5449,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),(R Z5856 u127 127),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,(R Z4416 u93 93),(R (R Z7210 u40 40) u104 104),Z334⟩,⟨Z1346,Z4954,Z1346,Z1346⟩,⟨(R u126 Z2391 126),(R Z5536 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z6204,Z3451,Z3451⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),Z4592,(R Z7502 u92 92),(R (R Z572 u16 16) u44 44)⟩,⟨Z1606,(R Z5233 u93 93),Z1606,Z1606⟩,⟨Z2635,(R (R Z5651 u120 120) u127 127),Z2635,Z2635⟩,⟨Z3675,Z6596,Z3675,Z3675⟩⟩,⟨⟨Z899,(R Z4734 u76 76),Z7699,Z899⟩,⟨Z1860,Z5357,Z1860,Z1860⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z5776 u120 120),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨(R Z4000 u76 76),Z6836,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4291,Z7052,(R Z163 u3 3)⟩,⟨(R u71 Z1167 71),(R (R Z4867 u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2173 108),(R Z5472 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z5956,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4476,Z7242,(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),(R Z5001 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3522,Z6284,Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4636,(R (R Z7573 u40 40) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5276 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z5677 u120 120),Z2674,Z2674⟩,⟨Z3741,Z6719,Z3741,Z3741⟩⟩,⟨⟨(R u84 Z944 84),(R Z4777 u76 76),(R Z7756 u92 92),(R u84 Z944 84)⟩,⟨Z1908,Z5393,Z1908,Z1908⟩,⟨(R u121 Z2949 121),Z5796,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4030 u76 76),(R (R Z6869 u40 40) u104 104),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,Z6920,(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4806 u76 76),(R (R Z7834 u40 40) u104 104),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1969,(R Z5417 u127 127),Z1969,Z1969⟩,⟨(R u57 Z3019 57),Z5821,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,Z4346,(R (R (R Z7132 u40 40) u92 92) u104 104),Z269⟩,⟨(R Z1232 u120 120),(R (R Z4893 u76 76) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2279 108),(R Z5500 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,Z6060,Z3372,Z3372⟩⟩,⟨⟨Z473,Z4520,(R (R Z7286 u40 40) u104 104),Z473⟩,⟨Z1461,Z5042,Z1461,Z1461⟩,⟨(R u121 Z2550 121),(R Z5597 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3581,Z6444,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z804 80),Z4688,Z7622,(R u80 Z804 80)⟩,⟨Z1754,(R Z5307 u120 120),Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5707 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3808,Z6766,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,Z6983,(R u1 Z36 1)⟩,⟨Z1076,(R Z4828 u76 76),Z1076,Z1076⟩,⟨(R (R Z2024 u99 99) u104 104),Z5433,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z3069 u127 127),(R Z5840 u120 120),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4387 u93 93),Z7176,(R u7 Z315 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4932,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2342,(R Z5519 u93 93),Z2342,Z2342⟩,⟨Z3422,Z6148,Z3422,Z3422⟩⟩,⟨⟨(R Z519 u3 3),Z4560,(R Z7360 u92 92),(R Z519 u3 3)⟩,⟨Z1566,(R Z5205 u120 120),Z1566,Z1566⟩,⟨Z2605,Z5636,Z2605,Z2605⟩,⟨Z3635,Z6528,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),(R Z4718 u127 127),Z7659,(R u65 Z854 65)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5330 u93 93),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u126 Z2815 126),Z5755,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,Z6817,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4267,(R (R Z7022 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1119,(R (R Z4848 u76 76) u127 127),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z5453 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z5861 u120 120) u127 127),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4456,Z7224,(R u71 Z361 71)⟩,⟨Z1352,(R Z4965 u127 127),Z1352,Z1352⟩,⟨Z2402,(R Z5544 u93 93),Z2402,Z2402⟩,⟨Z3491,Z6228,Z3491,Z3491⟩⟩,⟨⟨Z620,Z4603,(R (R (R Z7526 u40 40) u92 92) u104 104),Z620⟩,⟨Z1634,(R Z5246 u127 127),Z1634,Z1634⟩,⟨(R Z2660 u99 99),Z5655,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3708,(R (R Z6656 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z904 84),(R Z4739 u76 76),(R (R Z7724 u40 40) u104 104),(R u84 Z904 84)⟩,⟨Z1879,Z5371,Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z5782 u127 127),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4008 u76 76),(R (R (R Z6843 u40 40) u92 92) u104 104),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4308,Z7067,(R u84 Z183 84)⟩,⟨(R u71 Z1174 71),(R (R Z4873 u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z5478 u120 120),Z2187,Z2187⟩,⟨Z3319,Z5976,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),Z4486,(R Z7251 u92 92),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),Z5013,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46),(R Z5573 u93 93),(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3531,Z6356,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z682 80),Z4650,(R Z7588 u92 92),(R u80 Z682 80)⟩,⟨Z1717,(R Z5284 u127 127),Z1717,Z1717⟩,⟨Z2683,Z5682,Z2683,Z2683⟩,⟨Z3761,(R (R Z6726 u40 40) u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4785 u76 76) u93 93),(R (R (R Z7762 u40 40) u92 92) u104 104),(R u84 Z950 84)⟩,⟨Z1919,(R Z5400 u120 120),Z1919,Z1919⟩,⟨(R u121 Z2954 121),(R Z5801 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4042 u76 76),Z6882,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4119 u127 127),Z6926,(R u65 Z23 65)⟩,⟨Z1032,(R (R Z4810 u76 76) u120 120),(R (R Z7846 u40 40) u104 104),Z1032⟩,⟨(R Z1974 u104 104),(R Z5421 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3029 57),(R Z5825 u120 120),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z288,Z4356,Z7139,Z288⟩,⟨(R u57 Z1248 57),(R (R Z4898 u76 76) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5505 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3378,Z6080,Z3378,Z3378⟩⟩,⟨⟨Z485,Z4528,Z7314,Z485⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5048 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2563,(R Z5616 u127 127),Z2563,Z2563⟩,⟨Z3589,Z6460,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z4696,Z7634,(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1758,(R (R Z5311 u120 120) u127 127),Z1758,Z1758⟩,⟨Z2748,Z5717,Z2748,Z2748⟩,⟨Z3833,Z6776,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R Z6995 u92 92),(R u1 Z40 1)⟩,⟨Z1088,(R Z4834 u76 76),Z1088,Z1088⟩,⟨(R u57 Z2091 57),Z5438,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z5846 u127 127),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4396 u93 93),(R (R Z7183 u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1331,Z4943,Z1331,Z1331⟩,⟨Z2347,(R Z5525 u93 93),Z2347,Z2347⟩,⟨Z3428,Z6168,Z3428,Z3428⟩⟩,⟨⟨(R Z543 u76 76),Z4576,Z7374,(R Z543 u76 76)⟩,⟨(R Z1578 u23 23),Z5209,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2611,(R Z5642 u127 127),Z2611,Z2611⟩,⟨Z3649,(R (R (R Z6552 u40 40) u92 92) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z882,(R Z4723 u120 120),Z7685,Z882⟩,⟨Z1818,Z5343,Z1818,Z1818⟩,⟨Z2825,(R Z5760 u127 127),Z2825,Z2825⟩,⟨(R Z3983 u76 76),Z6821,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z87,Z4275,Z7040,Z87⟩,⟨Z1125,(R (R Z4858 u76 76) u127 127),Z1125,Z1125⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5462,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z5865 u127 127),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4462,(R Z7228 u92 92),(R u71 Z366 71)⟩,⟨Z1364,(R (R Z4978 u93 93) u127 127),Z1364,Z1364⟩,⟨Z2413,(R Z5551 u93 93),Z2413,Z2413⟩,⟨Z3500,Z6248,Z3500,Z3500⟩⟩,⟨⟨Z632,(R Z4618 u127 127),(R (R Z7541 u40 40) u104 104),Z632⟩,⟨(R (R Z1654 u92 92) u128 128),Z5258,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R Z2664 u99 99),Z5663,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3715,Z6672,Z3715,Z3715⟩⟩,⟨⟨Z909,(R Z4746 u76 76),(R (R (R Z7736 u40 40) u92 92) u104 104),Z909⟩,⟨Z1894,(R Z5379 u120 120),Z1894,Z1894⟩,⟨(R u64 Z2896 64),(R (R Z5787 u120 120) u127 127),(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨(R Z4014 u76 76),Z6850,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4318,Z7086,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z4877 u76 76),Z1197,Z1197⟩,⟨(R Z2212 u44 44),Z5482,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,(R Z5992 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z440,Z4494,(R Z7256 u92 92),Z440⟩,⟨Z1398,(R Z5018 u120 120),Z1398,Z1398⟩,⟨(R u57 Z2509 57),(R (R Z5578 u93 93) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6380,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z692 80),Z4660,(R Z7594 u92 92),(R u80 Z692 80)⟩,⟨Z1729,Z5293,Z1729,Z1729⟩,⟨Z2700,Z5693,Z2700,Z2700⟩,⟨Z3778,Z6739,Z3778,Z3778⟩⟩,⟨⟨(R u84 Z999 84),(R Z4794 u76 76),Z7770,(R u84 Z999 84)⟩,⟨Z1923,(R Z5405 u120 120),Z1923,Z1923⟩,⟨(R u121 Z2958 121),Z5807,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4056,Z6890,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4068 u93 93),Z6905,(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R (R Z4799 u76 76) u93 93),(R (R Z7789 u40 40) u104 104),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5410,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z5813 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4330,(R Z7108 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1209 84),(R Z4884 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2241 u99 99),(R Z5491 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,Z6024,Z3337,Z3337⟩⟩,⟨⟨Z459,(R Z4503 u120 120),Z7264,Z459⟩,⟨Z1407,Z5024,Z1407,Z1407⟩,⟨(R u121 Z2535 121),(R (R Z5584 u93 93) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z6412 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),Z4667,Z7602,(R u7 Z720 7)⟩,⟨Z1743,(R Z5300 u120 120),Z1743,Z1743⟩,⟨(R u84 Z2708 84),(R Z5699 u120 120),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3793,Z6752,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,Z6968,(R u65 Z29 65)⟩,⟨Z1056,(R (R Z4817 u76 76) u93 93),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R Z5426 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z5832 u120 120),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,(R Z4366 u127 127),Z7149,Z294⟩,⟨(R u121 Z1276 121),(R (R Z4903 u76 76) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5511 u93 93),Z2295,Z2295⟩,⟨Z3388,Z6116,Z3388,Z3388⟩⟩,⟨⟨(R Z490 u76 76),(R Z4544 u120 120),Z7337,(R Z490 u76 76)⟩,⟨(R u126 Z1545 126),(R (R Z5055 u120 120) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5628,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3596,Z6488,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4706 u127 127),(R (R (R Z7647 u40 40) u92 92) u104 104),(R u65 Z840 65)⟩,⟨Z1763,Z5318,Z1763,Z1763⟩,⟨Z2767,(R Z5737 u127 127),Z2767,Z2767⟩,⟨Z3854,(R (R Z6801 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4251 u127 127),Z7001,(R u1 Z45 1)⟩,⟨Z1103,(R Z4840 u76 76),Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z5443,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z5852 u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4408 u93 93),Z7204,(R u71 Z329 71)⟩,⟨(R Z1340 u92 92),(R Z4951 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u126 Z2386 126),(R (R Z5531 u93 93) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z6192,Z3445,Z3445⟩⟩,⟨⟨Z560,(R Z4587 u127 127),(R Z7491 u92 92),Z560⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5222 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u35 Z2623 35),Z5648,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3665,Z6580,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z892 84),(R Z4730 u127 127),(R Z7695 u92 92),(R u84 Z892 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5349 u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2839,Z5769,Z2839,Z2839⟩,⟨(R (R Z3995 u76 76) u93 93),Z6830,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z156,Z4283,Z7047,Z156⟩,⟨(R u71 Z1161 71),(R Z4864 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2164 108),Z5468,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z5870 u120 120) u127 127),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4471,Z7237,(R u1 Z398 1)⟩,⟨Z1385,Z4992,Z1385,Z1385⟩,⟨Z2432,(R Z5562 u93 93),Z2432,Z2432⟩,⟨Z3517,Z6270,Z3517,Z3517⟩⟩,⟨⟨Z652,Z4624,(R Z7568 u92 92),Z652⟩,⟨(R u65 Z1692 65),Z5270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z5672,Z2669,Z2669⟩,⟨Z3737,Z6712,Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4768 u76 76),(R Z7746 u92 92),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1902,(R Z5387 u120 120),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z5793 u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4022 u76 76),Z6857,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R (R Z6912 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4803 u76 76),Z7796,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1957,(R Z5414 u127 127),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5817,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z263,Z4342,(R Z7128 u92 92),Z263⟩,⟨(R u84 Z1220 84),(R Z4889 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2273 108),(R Z5496 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3355,Z6048,Z3355,Z3355⟩⟩,⟨⟨Z464,(R Z4510 u127 127),Z7281,Z464⟩,⟨(R Z1416 u20 20),(R Z5033 u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u121 Z2544 121),Z5592,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z6428,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z798 80),(R Z4672 u127 127),(R (R Z7618 u40 40) u104 104),(R u80 Z798 80)⟩,⟨Z1750,(R Z5304 u120 120),Z1750,Z1750⟩,⟨Z2735,(R Z5704 u127 127),Z2735,Z2735⟩,⟨Z3803,Z6758,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4216,Z6976,(R u65 Z33 65)⟩,⟨(R Z1073 u93 93),(R (R Z4824 u76 76) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2018 71),(R (R Z5430 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),(R Z5837 u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z298,(R Z4376 u93 93),(R (R Z7166 u40 40) u104 104),Z298⟩,⟨Z1302,Z4924,Z1302,Z1302⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5516 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,(R Z6132 u92 92),Z3415,Z3415⟩⟩,⟨⟨Z503,(R Z4552 u127 127),(R Z7356 u92 92),Z503⟩,⟨Z1554,Z5200,Z1554,Z1554⟩,⟨Z2598,Z5632,Z2598,Z2598⟩,⟨Z3611,Z6512,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),(R Z4712 u120 120),Z7652,(R u65 Z849 65)⟩,⟨(R u35 Z1773 35),Z5323,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u126 Z2803 126),(R (R Z5751 u120 120) u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3864,Z6809,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4260 u93 93),Z7010,(R u65 Z65 65)⟩,⟨Z1114,(R Z4845 u76 76),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),(R Z5857 u120 120),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4420 u93 93) u127 127),(R Z7217 u92 92),(R u7 Z335 7)⟩,⟨Z1347,Z4957,Z1347,Z1347⟩,⟨(R u126 Z2393 126),(R Z5537 u93 93),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z6212,Z3454,Z3454⟩⟩,⟨⟨Z599,Z4594,Z7503,Z599⟩,⟨Z1611,(R (R Z5234 u93 93) u127 127),Z1611,Z1611⟩,⟨Z2640,(R Z5652 u127 127),Z2640,Z2640⟩,⟨Z3677,(R (R Z6612 u40 40) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u84 Z901 84),(R Z4736 u76 76),Z7703,(R u84 Z901 84)⟩,⟨(R u108 Z1864 108),(R Z5360 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z5778 u127 127),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨(R Z4002 u76 76),(R Z6839 u92 92),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4294,Z7054,(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1169 71),(R Z4868 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2175 108),Z5473,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z5960,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,Z7245,(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z5006,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5566 u93 93),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3524,Z6288,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4640 u120 120),Z7577,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5277,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R Z5679 u127 127),Z2677,Z2677⟩,⟨Z3754,Z6720,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z945 84),(R Z4780 u76 76),(R Z7758 u92 92),(R u84 Z945 84)⟩,⟨Z1909,(R Z5394 u120 120),Z1909,Z1909⟩,⟨(R u121 Z2950 121),Z5797,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4036 u76 76),(R (R Z6875 u40 40) u104 104),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R Z6922 u92 92),(R u65 Z20 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4807 u76 76),(R (R Z7835 u40 40) u104 104),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1971 u104 104),(R Z5418 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3020 57),(R Z5822 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4348,(R Z7134 u92 92),Z270⟩,⟨Z1235,(R Z4894 u76 76),Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R Z5502 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R Z6064 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z476,Z4523,Z7290,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5044 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z5598,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3582,Z6448,Z3582,Z3582⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4690 u127 127),(R (R Z7624 u40 40) u104 104),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1755,Z5308,Z1755,Z1755⟩,⟨(R (R Z2744 u54 54) u61 61),Z5711,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3809,Z6770,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z6986,(R u1 Z37 1)⟩,⟨Z1077,(R Z4830 u76 76),Z1077,Z1077⟩,⟨Z2083,Z5434,Z2083,Z2083⟩,⟨Z3071,Z5841,Z3071,Z3071⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4388 u93 93),(R Z7178 u92 92),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4934 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2344,(R (R Z5520 u93 93) u127 127),Z2344,Z2344⟩,⟨Z3424,(R (R Z6150 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z535,Z4562,(R Z7361 u92 92),Z535⟩,⟨Z1569,Z5206,Z1569,Z1569⟩,⟨Z2607,(R Z5637 u127 127),Z2607,Z2607⟩,⟨Z3642,(R Z6536 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z4719 u127 127),(R (R Z7662 u40 40) u104 104),(R u65 Z856 65)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5332 u93 93),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u126 Z2816 126),Z5756,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,Z6818,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4268,Z7024,(R u65 Z69 65)⟩,⟨Z1121,(R Z4849 u76 76),Z1121,Z1121⟩,⟨Z2131,Z5454,Z2131,Z2131⟩,⟨(R u64 Z3220 64),(R Z5862 u127 127),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4458 u120 120),Z7225,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,(R Z4969 u93 93),Z1358,Z1358⟩,⟨Z2404,(R Z5546 u93 93),Z2404,Z2404⟩,⟨Z3493,Z6232,Z3493,Z3493⟩⟩,⟨⟨Z621,Z4608,(R Z7528 u92 92),Z621⟩,⟨(R u80 Z1635 80),Z5248,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2661,Z5656,Z2661,Z2661⟩,⟨Z3710,Z6664,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z905 84),(R Z4742 u76 76),Z7731,(R u84 Z905 84)⟩,⟨Z1885,(R Z5372 u127 127),Z1885,Z1885⟩,⟨(R Z2877 u127 127),(R Z5783 u120 120),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4010 u76 76),(R Z6845 u92 92),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4311 u127 127),Z7083,(R u84 Z186 84)⟩,⟨(R u71 Z1175 71),(R Z4874 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z5479,Z2189,Z2189⟩,⟨Z3320,Z5980,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),Z4488,(R (R (R Z7252 u40 40) u92 92) u104 104),(R u65 Z430 65)⟩,⟨Z1393,Z5015,Z1393,Z1393⟩,⟨(R u108 (R u80 Z2487 80) 108),(R (R Z5574 u93 93) u120 120),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3533,Z6360,Z3533,Z3533⟩⟩,⟨⟨Z683,Z4651,(R Z7589 u92 92),Z683⟩,⟨Z1723,Z5290,Z1723,Z1723⟩,⟨(R Z2690 u20 20),(R Z5686 u127 127),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3763,Z6728,Z3763,Z3763⟩⟩,⟨⟨(R u84 Z952 84),(R Z4787 u76 76),(R Z7766 u92 92),(R u84 Z952 84)⟩,⟨Z1920,(R Z5402 u127 127),Z1920,Z1920⟩,⟨(R u121 Z2955 121),Z5802,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4044 u76 76),Z6884,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4196,(R Z6949 u92 92),(R u65 Z25 65)⟩,⟨(R Z1044 u23 23),(R Z4811 u76 76),(R (R Z7848 u40 40) u104 104),(R Z1044 u23 23)⟩,⟨Z1975,(R Z5422 u93 93),Z1975,Z1975⟩,⟨(R u57 Z3030 57),(R Z5827 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z289,(R Z4358 u120 120),Z7143,Z289⟩,⟨(R u57 Z1254 57),(R Z4899 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5506 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3382,(R (R Z6084 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z486,Z4536,Z7323,Z486⟩,⟨(R u126 Z1539 126),(R Z5050 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2576,Z5620,Z2576,Z2576⟩,⟨Z3591,Z6464,Z3591,Z3591⟩⟩,⟨⟨Z811,(R Z4698 u120 120),Z7637,Z811⟩,⟨Z1759,(R Z5312 u127 127),Z1759,Z1759⟩,⟨Z2751,Z5723,Z2751,Z2751⟩,⟨Z3835,Z6794,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4243 u120 120),(R (R (R Z6996 u40 40) u92 92) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4835 u76 76) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5439,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3105 108),(R Z5847 u120 120),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4400 u93 93),Z7185,(R u71 Z322 71)⟩,⟨(R Z1336 u92 92),Z4946,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u126 Z2377 126),(R Z5526 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z6172,Z3433,Z3433⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4579 u120 120),(R (R Z7383 u40 40) u104 104),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1579 u23 23),Z5217,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2612,Z5643,Z2612,Z2612⟩,⟨Z3651,(R Z6560 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R Z885 u20 20),(R Z4724 u120 120),(R Z7688 u92 92),(R Z885 u20 20)⟩,⟨(R u35 Z1821 35),Z5344,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2826,Z5764,Z2826,Z2826⟩,⟨(R Z3984 u76 76),Z6823,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4276,Z7041,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R Z4859 u76 76),Z1126,Z1126⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5463 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z5866 u120 120),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4464,Z7229,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1365,Z4981,Z1365,Z1365⟩,⟨Z2415,(R (R Z5556 u93 93) u120 120),Z2415,Z2415⟩,⟨Z3501,Z6252,Z3501,Z3501⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4619 u127 127),(R (R Z7552 u40 40) u104 104),(R (R Z646 u79 79) u93 93)⟩,⟨Z1659,Z5261,Z1659,Z1659⟩,⟨(R Z2665 u99 99),Z5666,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,(R (R Z6680 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z910,(R Z4747 u76 76),(R Z7738 u92 92),Z910⟩,⟨Z1897,Z5380,Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z5788 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4015 u76 76),(R (R Z6851 u40 40) u104 104),(R Z4015 u76 76),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4320,Z7087,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,(R (R Z4880 u76 76) u120 120),Z1198,Z1198⟩,⟨(R u108 Z2219 108),Z5483,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3324,Z5996,Z3324,Z3324⟩⟩,⟨⟨Z441,Z4496,Z7259,Z441⟩,⟨Z1400,Z5019,Z1400,Z1400⟩,⟨(R u57 Z2512 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R (R Z6384 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z693 80),(R Z4662 u120 120),(R Z7595 u92 92),(R u80 Z693 80)⟩,⟨Z1735,Z5294,Z1735,Z1735⟩,⟨(R u84 Z2701 84),(R Z5695 u120 120),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3780,Z6742,Z3780,Z3780⟩⟩,⟨⟨(R u84 Z1000 84),(R Z4795 u76 76),(R (R Z7771 u40 40) u104 104),(R u84 Z1000 84)⟩,⟨Z1924,Z5406,Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R Z5808 u120 120),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4059,Z6895,Z4059,Z4059⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4074,Z6906,(R u1 Z13 1)⟩,⟨(R u84 Z1009 84),(R Z4800 u76 76),(R (R Z7790 u40 40) u104 104),(R u84 Z1009 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5411 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z5814 u120 120),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,Z7110,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z4885 u76 76),Z1210,Z1210⟩,⟨(R u108 Z2269 108),(R Z5493 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3351,Z6028,Z3351,Z3351⟩⟩,⟨⟨Z460,(R Z4504 u120 120),(R (R Z7267 u40 40) u104 104),Z460⟩,⟨Z1410,(R Z5026 u120 120),Z1410,Z1410⟩,⟨(R u121 Z2538 121),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z6416,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),Z4668,Z7603,(R u7 Z722 7)⟩,⟨Z1744,Z5301,Z1744,Z1744⟩,⟨(R u84 Z2712 84),Z5700,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3794,(R Z6754 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4211,(R Z6972 u92 92),(R u65 Z30 65)⟩,⟨Z1062,(R (R Z4818 u76 76) u93 93),Z1062,Z1062⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5427 u93 93),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z3046 121),(R Z5834 u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R Z4368 u127 127),(R (R Z7158 u40 40) u104 104),Z295⟩,⟨(R u121 Z1277 121),Z4921,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5512 u93 93),Z2310,Z2310⟩,⟨Z3390,Z6120,Z3390,Z3390⟩⟩,⟨⟨Z491,Z4547,Z7342,Z491⟩,⟨(R u126 Z1546 126),(R Z5056 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2589,(R Z5629 u120 120),Z2589,Z2589⟩,⟨Z3608,Z6492,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),(R Z4707 u127 127),(R Z7649 u92 92),(R u65 Z843 65)⟩,⟨Z1764,Z5320,Z1764,Z1764⟩,⟨Z2769,(R Z5740 u120 120),Z2769,Z2769⟩,⟨Z3858,Z6803,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4252 u127 127),Z7003,(R u65 Z62 65)⟩,⟨Z1105,(R Z4841 u76 76),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z5444,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z5854 u120 120),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4411 u93 93) u120 120),(R Z7205 u92 92),(R u71 Z332 71)⟩,⟨Z1341,(R Z4952 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z5532 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R Z6196 u92 92),Z3446,Z3446⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4588 u127 127),Z7492,(R (R Z569 u16 16) u44 44)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5231 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u35 Z2629 35),(R Z5649 u127 127),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3668,(R (R Z6584 u40 40) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z894 84),(R Z4731 u127 127),(R Z7696 u92 92),(R u84 Z894 84)⟩,⟨(R u108 Z1858 108),(R Z5351 u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2863,(R Z5771 u120 120),Z2863,Z2863⟩,⟨(R (R Z3996 u76 76) u93 93),Z6833,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z159,Z4286,(R (R Z7048 u40 40) u104 104),Z159⟩,⟨(R u71 Z1163 71),(R (R Z4865 u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2166 108),(R Z5470 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z5871 u127 127),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4472,(R Z7238 u92 92),(R u65 Z415 65)⟩,⟨Z1386,Z4997,Z1386,Z1386⟩,⟨Z2438,(R (R Z5563 u93 93) u120 120),Z2438,Z2438⟩,⟨Z3519,Z6272,Z3519,Z3519⟩⟩,⟨⟨Z657,Z4627,Z7569,Z657⟩,⟨(R u65 Z1694 65),(R Z5274 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z5673,Z2671,Z2671⟩,⟨Z3738,Z6717,Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4774 u76 76),(R Z7747 u92 92),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1903,(R Z5389 u127 127),Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z5794,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4023 u76 76),(R (R Z6858 u40 40) u104 104),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4088,Z6914,(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4804 u76 76),(R (R Z7809 u40 40) u104 104),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1960,(R Z5415 u120 120),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5818,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z267,Z4343,(R Z7129 u92 92),Z267⟩,⟨Z1222,(R Z4890 u76 76),Z1222,Z1222⟩,⟨(R u108 Z2274 108),(R Z5498 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3357,Z6052,Z3357,Z3357⟩⟩,⟨⟨Z465,Z4515,(R (R Z7284 u40 40) u104 104),Z465⟩,⟨(R Z1419 u20 20),(R Z5039 u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u121 Z2547 121),Z5594,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R (R Z6432 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z799 80),(R Z4683 u120 120),Z7620,(R u80 Z799 80)⟩,⟨Z1752,Z5305,Z1752,Z1752⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5705 u120 120),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R (R Z6759 u40 40) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4219,(R (R Z6977 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2019 71),Z5431,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z5838,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4383 u93 93),Z7170,(R u7 Z302 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z4927,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5517 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z6136,Z3417,Z3417⟩⟩,⟨⟨(R Z514 u3 3),Z4556,(R (R (R Z7357 u40 40) u92 92) u104 104),(R Z514 u3 3)⟩,⟨Z1557,Z5203,Z1557,Z1557⟩,⟨Z2599,Z5634,Z2599,Z2599⟩,⟨Z3613,(R (R Z6516 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),Z4715,Z7654,(R u65 Z851 65)⟩,⟨(R u35 Z1777 35),(R Z5324 u120 120),(R u35 Z1777 35),(R u35 Z1777 35)⟩,⟨(R u126 Z2806 126),(R Z5752 u127 127),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3866,Z6812,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4264,(R (R Z7011 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1116,(R (R Z4846 u76 76) u120 120),Z1116,Z1116⟩,⟨(R u121 Z2125 121),(R Z5451 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),(R Z5859 u127 127),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4424,Z7221,(R u7 Z337 7)⟩,⟨Z1349,Z4960,Z1349,Z1349⟩,⟨(R u126 Z2394 126),(R Z5540 u93 93),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R (R Z6216 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z609,Z4595,Z7511,Z609⟩,⟨(R u64 Z1613 64),Z5239,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2644,Z5653,Z2644,Z2644⟩,⟨Z3679,Z6628,Z3679,Z3679⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4737 u76 76) u93 93),(R (R Z7707 u40 40) u104 104),(R u84 Z902 84)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5362 u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2874 u120 120),Z5779,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4004 u76 76),(R Z6840 u92 92),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4303 u120 120),(R Z7058 u92 92),(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1171 71),(R Z4869 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),Z5475,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,Z5964,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4480,(R Z7248 u92 92),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),(R Z5009 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5569 u93 93) u120 120),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3527,Z6292,Z3527,Z3527⟩⟩,⟨⟨(R u80 Z679 80),Z4644,(R Z7578 u92 92),(R u80 Z679 80)⟩,⟨(R Z1706 u99 99),(R Z5282 u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2678,Z5680,Z2678,Z2678⟩,⟨Z3756,Z6722,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4781 u76 76) u120 120),(R (R (R Z7760 u40 40) u92 92) u104 104),(R u84 Z947 84)⟩,⟨Z1911,(R Z5396 u127 127),Z1911,Z1911⟩,⟨(R u121 Z2951 121),(R Z5799 u120 120),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4038 u76 76) u120 120),(R (R Z6876 u40 40) u104 104),(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,Z6923,(R u65 Z21 65)⟩,⟨Z1023,(R Z4808 u76 76),Z7840,Z1023⟩,⟨(R Z1972 u104 104),(R Z5419 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3021 57),Z5823,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z271,Z4350,(R Z7135 u92 92),Z271⟩,⟨(R u57 Z1239 57),(R (R Z4895 u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2282 108),(R Z5503 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3375,Z6068,Z3375,Z3375⟩⟩,⟨⟨Z483,Z4524,Z7291,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5046 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2556,Z5613,Z2556,Z2556⟩,⟨Z3583,Z6452,Z3583,Z3583⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4691 u127 127),Z7630,(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1756,(R Z5309 u127 127),Z1756,Z1756⟩,⟨(R Z2745 u61 61),(R Z5714 u120 120),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3823,Z6773,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R (R Z6987 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1079,(R Z4832 u76 76),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5435,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3076 64),(R Z5842 u127 127),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4391 u93 93),Z7179,(R u71 Z318 71)⟩,⟨Z1319,(R Z4936 u127 127),Z1319,Z1319⟩,⟨Z2345,(R Z5521 u93 93),Z2345,Z2345⟩,⟨Z3425,(R (R Z6152 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4564,Z7364,(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1574 u23 23),(R Z5207 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2608,Z5639,Z2608,Z2608⟩,⟨Z3645,(R Z6548 u92 92),Z3645,Z3645⟩⟩,⟨⟨Z859,(R Z4720 u127 127),(R (R Z7673 u40 40) u104 104),Z859⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5336 u93 93),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u126 Z2818 126),Z5757,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3975 u76 76),(R Z6819 u92 92),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4271,(R (R Z7028 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1123,(R Z4853 u76 76),Z1123,Z1123⟩,⟨Z2136,Z5459,Z2136,Z2136⟩,⟨(R u64 Z3221 64),(R Z5863 u120 120),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4459 u120 120),Z7226,(R u71 Z363 71)⟩,⟨Z1359,(R Z4970 u93 93),Z1359,Z1359⟩,⟨Z2407,(R Z5549 u93 93),Z2407,Z2407⟩,⟨Z3495,Z6240,Z3495,Z3495⟩⟩,⟨⟨Z623,(R Z4610 u120 120),Z7531,Z623⟩,⟨(R u80 Z1640 80),(R Z5255 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2662 u99 99),(R Z5660 u120 120),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3712,Z6666,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z906 84),(R Z4743 u76 76),(R Z7733 u92 92),(R u84 Z906 84)⟩,⟨Z1888,Z5376,Z1888,Z1888⟩,⟨Z2885,(R Z5785 u127 127),Z2885,Z2885⟩,⟨(R Z4011 u76 76),(R Z6846 u92 92),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4312 u127 127),Z7084,(R Z189 u76 76)⟩,⟨Z1177,(R (R Z4875 u76 76) u127 127),Z1177,Z1177⟩,⟨(R u35 Z2200 35),(R Z5480 u127 127),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3321,Z5984,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R Z7254 u92 92),(R u65 Z431 65)⟩,⟨Z1395,Z5016,Z1395,Z1395⟩,⟨(R u108 (R u80 Z2493 80) 108),(R (R Z5576 u93 93) u127 127),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3534,(R Z6364 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z689 80),Z4654,(R Z7591 u92 92),(R u80 Z689 80)⟩,⟨Z1724,(R Z5291 u127 127),Z1724,Z1724⟩,⟨Z2694,(R Z5690 u120 120),Z2694,Z2694⟩,⟨Z3775,Z6732,Z3775,Z3775⟩⟩,⟨⟨Z969,(R Z4790 u76 76),(R Z7767 u92 92),Z969⟩,⟨Z1921,Z5403,Z1921,Z1921⟩,⟨(R u121 Z2956 121),(R Z5804 u120 120),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4046 u76 76) u127 127),Z6887,(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4200 u93 93),Z6953,(R u65 Z26 65)⟩,⟨(R Z1046 u23 23),(R (R Z4812 u76 76) u127 127),Z7852,(R Z1046 u23 23)⟩,⟨(R Z1976 u104 104),(R Z5423 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3031 57),Z5828,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z290,(R Z4360 u120 120),Z7144,Z290⟩,⟨(R u121 Z1265 121),(R (R Z4900 u76 76) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z5507 u120 120) u127 127),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3384,Z6100,Z3384,Z3384⟩⟩,⟨⟨(R Z487 u76 76),Z4539,Z7326,(R Z487 u76 76)⟩,⟨(R u126 Z1541 126),(R Z5051 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5622 u120 120),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3593,Z6472,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z4699 u120 120),Z7642,(R u1 Z814 1)⟩,⟨Z1760,(R Z5313 u93 93),Z1760,Z1760⟩,⟨Z2755,Z5726,Z2755,Z2755⟩,⟨Z3837,Z6795,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4244 u120 120),(R Z6998 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4837 u76 76) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),(R Z5440 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z5849 u127 127),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),Z7187,(R u71 Z325 71)⟩,⟨(R Z1337 u92 92),Z4947,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u126 Z2380 126),(R Z5528 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,Z6180,Z3437,Z3437⟩⟩,⟨⟨Z548,(R Z4580 u120 120),(R (R Z7389 u40 40) u104 104),Z548⟩,⟨Z1584,Z5218,Z1584,Z1584⟩,⟨Z2613,(R Z5644 u120 120),Z2613,Z2613⟩,⟨Z3653,(R Z6564 u92 92),Z3653,Z3653⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4726 u120 120) u127 127),(R Z7689 u92 92),(R Z887 u20 20)⟩,⟨(R u35 Z1822 35),Z5346,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2827,(R Z5765 u120 120),Z2827,Z2827⟩,⟨(R Z3988 u76 76),(R (R Z6824 u40 40) u104 104),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4278,(R Z7043 u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R Z4860 u76 76),Z1127,Z1127⟩,⟨(R (R Z2161 u46 46) u58 58),Z5464,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z5867 u120 120) u127 127),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z387,(R Z4466 u127 127),Z7232,Z387⟩,⟨Z1378,Z4987,Z1378,Z1378⟩,⟨Z2425,(R Z5557 u93 93),Z2425,Z2425⟩,⟨Z3503,(R Z6256 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4620 u127 127),(R (R Z7558 u40 40) u104 104),(R (R Z649 u79 79) u93 93)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5265 u120 120),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2666,Z5668,Z2666,Z2666⟩,⟨Z3719,(R (R Z6684 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z915,(R (R Z4748 u76 76) u120 120),(R Z7739 u92 92),Z915⟩,⟨Z1898,(R Z5381 u127 127),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z5789,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4016 u76 76),Z6853,(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4322,(R Z7097 u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z4881 u76 76),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 Z2221 108),(R Z5485 u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3325,Z6008,Z3325,Z3325⟩⟩,⟨⟨Z452,Z4499,(R (R Z7260 u40 40) u104 104),Z452⟩,⟨Z1401,(R Z5020 u127 127),Z1401,Z1401⟩,⟨(R u57 Z2515 57),(R (R Z5581 u93 93) u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z6400,Z3550,Z3550⟩⟩,⟨⟨Z703,(R Z4663 u120 120),(R Z7596 u92 92),Z703⟩,⟨Z1739,(R Z5295 u120 120),Z1739,Z1739⟩,⟨(R u84 Z2702 84),Z5696,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3782,(R (R Z6743 u40 40) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z4796 u76 76) u120 120),Z7774,(R u84 Z1002 84)⟩,⟨Z1931,(R Z5407 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z5809,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4060,(R (R Z6896 u40 40) u104 104),Z4060,Z4060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33586 ok33586)
