import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260783) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 954848889352650780) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 9150639028225121796196) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999717) (lf 7453277327278972731424) (lf 16711999717) (lf 16711999717))) (node (node (lf 95117487743109) (lf 981879286095626284) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 1035930175722176564) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 5534689831825006821388) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 8781559997477323096102) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 981896878281670732) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869908) (lf 9150639002936354357302) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804116066455) (lf 6125012668180596998164) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 120409073868947) (lf 1116992771199516696) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 125358687682646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070935) (lf 6789149499130388987926) (lf 14967070935) (lf 14967070935)) (lf 3359035))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 6778363941) (lf 981879282806980652) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 1103489670777962516) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 7305658340891777351716) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647199) (lf 119856096297012) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 116554675683380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 5682272791614206427148) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 936845484885524528) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747780) (lf 1117010364392734806) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669463) (lf 1026922976333529146) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 7969732111551181389844) (lf 66526426865689) (lf 66526426865689)) (lf 3162391)) (node (node (lf 88521223397517) (lf 1026932871938015256) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 128658296356966) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7969876227838769135638) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 116557561364504) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 864785692898099244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510062301325) (lf 1103492970118201376) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833871) (lf 7969822192339821985828) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7600842271574581133446) (lf 1053942377691824182) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 7453223273088327909388) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264353848) (lf 972888576092618814) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 7896026205551422750854) (lf 1117018060974129252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 8634031095177303195712) (lf 3825655833) (lf 3825655833)) (node (lf 1558297154224209946) (lf 972858889278570516) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785)) (node (node (lf 6375612447) (lf 94568469331996) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 9150548947436481200212) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848542244) (lf 6789149501329412243482) (lf 195719848542244) (lf 195719848542244)) (lf 3375445))) (node (node (node (lf 1138699) (lf 918820095219302428) (lf 1138699) (lf 1138699)) (node (lf 32438613270563) (lf 1026915279752134700) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 1103512761730449446) (lf 6375989323) (lf 6375989323)) (node (lf 1958125) (lf 7231952430489609371686) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 14228217940) (lf 14027071633) (lf 14027071633)) (node (lf 12953460909) (lf 918834385984782390) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 7969876222341210996748) (lf 47834326425623) (lf 47834326425623)) (lf 211114286383168)) (node (node (lf 1269787) (lf 11543085080) (lf 1269787) (lf 1269787)) (node (lf 16644513974) (lf 117661435084876) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 6272613643467817746454) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 53328528777233) (lf 864776896805077020) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026937276964839556) (lf 9150611998930776129622) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563297027211302) (lf 6493992592248802672672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8043744272225569259548) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1103472078054785036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7969876233336327274528) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 1035922481624170540) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1116998268757737524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060496) (lf 6124985642184786214924) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2023651) (lf 7969786166841337839658) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1117004866834595916) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638441930791) (lf 117660227125306) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 7969687075554907602964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326221)) (node (node (lf 8043618171440365453450) (lf 12885426200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356228145) (lf 14630518874) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967038159) (lf 8191102048734865047574) (lf 14967038159) (lf 14967038159)) (lf 3277119))) (node (node (node (lf 1335435) (lf 3178881) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 1103473178237517846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 765702100767555620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 128652189450292) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 117654187327540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7969903263730184568880) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 1035947770391609434) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107986675685277862) (lf 112163071557696) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136903762043093) (lf 7305658332095684329492) (lf 136903762043093) (lf 136903762043093)) (lf 3293463)) (node (node (lf 121506840682645) (lf 1035944469373550616) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 9150539935839179931724) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 8781559988681230073878) (lf 15504023779) (lf 15504023779)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 9060483096) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 117659287601196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 1103478676735262756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493358686254) (lf 7453367401470543560740) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 954865384912748602) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 7822284278442500816950) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 7969741114352389636108) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 7969903275824812474438) (lf 2007261) (lf 2007261))) (node (node (lf 2214797335) (lf 1117021359777448042) (lf 2214797335) (lf 2214797335)) (node (lf 35737953542169) (lf 9150548936441364922432) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610379350171) (lf 7969903248337021779988) (lf 122610379350171) (lf 122610379350171)) (lf 3326241)) (node (node (lf 4228112407) (lf 8633850931400998748188) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1035944469373648980) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 6789167515727921758234) (lf 15369789637) (lf 15369789637)) (lf 3490133))) (node (node (node (lf 614411) (lf 85771235885084) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 9150611975841031946284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 134702522941496) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 7969822193439333613606) (lf 16040730801) (lf 16040730801))) (node (node (lf 1543675923) (lf 14630871130) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 9150539923744552026166) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 5682272796012252938260) (lf 119311441748119) (lf 119311441748119)) (lf 3227907)) (node (node (lf 50031738740763) (lf 105557411659800) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 7453205264187376533526) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468220762757849154) (lf 1053962166686449754) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16577847527) (lf 7674584212968361459744) (lf 16577847527) (lf 16577847527)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1116978477548699676) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 1103489670241091596) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545428901930) (lf 8191264183819008819232) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 100064886702132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 14630469684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 666609714825691148) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7453367404769078444074) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 116557561462868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 720657308400746516) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 18143888236557) (lf 13690830872) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 136354072559706) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 8191147084731138834454) (lf 53332690018337) (lf 53332690018337)) (lf 3178821))) (node (node (node (lf 1597603) (lf 9328558104) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 102266124582956) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 1103490770423824406) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 792723698531827748) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 837769595577647158) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1117012562409111604) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 6789095450437302304780) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 909828284765159480) (lf 2023655) (lf 2023655))) (node (node (lf 10256777044239291973655) (lf 125353386082400) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1107986125593821334) (lf 12885688384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354006221012) (lf 8191102047635353419796) (lf 136354006221012) (lf 136354006221012)) (lf 3195163)) (node (node (lf 990879889489084564) (lf 1117012562409111576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 6125039693076896153626) (lf 15772475619) (lf 15772475619)) (lf 3440973))) (node (node (node (lf 13221798021) (lf 126453166161944) (lf 13221798021) (lf 13221798021)) (node (lf 401447) (lf 136350985551916) (lf 401447) (lf 401447)) (node (lf 8707854107422429315212) (lf 1103490771363348516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 7231889380094826070054) (lf 16040943823) (lf 16040943823))) (node (node (lf 663569) (lf 1053944576715079738) (lf 663569) (lf 663569)) (node (lf 4362477615) (lf 116560447045686) (lf 4362477615) (lf 4362477615)) (node (lf 9002984002601856041108) (lf 7969759128750899150860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16510730462) (lf 8191291228506517274698) (lf 16510730462) (lf 16510730462))) (node (node (lf 2214797333) (lf 10469212184) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 1035933474257371200) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 6051225692985136201750) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 10805829783) (lf 1026906483658752028) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 9150621005030519259220) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 8191183115727181119514) (lf 15906676901) (lf 15906676901)) (lf 3277145))) (node (node (node (lf 1663115) (lf 1116978478823964700) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 12214255668) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 1103496270263746616) (lf 16040730831) (lf 16040730831)) (node (lf 1712305) (lf 999890383050096678) (lf 1712305) (lf 1712305))) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 981884780768084022) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 6272568606372032331796) (lf 119311441649815) (lf 119311441649815)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 6442876952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550815914) (lf 119860995244116) (lf 12550815914) (lf 12550815914)) (node (lf 53332690034767) (lf 6272631657866327261206) (lf 53332690034767) (lf 53332690034767)) (lf 3391797)) (node (node (lf 106113677893777) (lf 125354795368476) (lf 106113677893777) (lf 106113677893777)) (node (lf 963883583311200390) (lf 9150639022727563657306) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 7231871362397781671968) (lf 15503777959) (lf 15503777959)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 11543150636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 1103503963892465676) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 6494001601647080685604) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 112159514787892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 15704342580) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 7674512144379207122956) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 7969822198936891752496) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 9150503897146556252218) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 6272631656766815633428) (lf 53332287348761) (lf 53332287348761)) (lf 3195157)) (node (node (lf 1279039888305635340) (lf 15301640216) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115221553312) (lf 16643981408) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 909809593067487254) (lf 53332287299617) (lf 53332287299617)) (lf 3162439))) (node (node (node (lf 172037) (lf 105562176487448) (lf 172037) (lf 172037)) (node (lf 3691372583) (lf 8633913990591875072044) (lf 3691372583) (lf 3691372583)) (node (lf 121509793849485) (lf 1103492969715548186) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 7231952429390097743908) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 954863185889493046) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 136347495694388) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 6272613637970259607564) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 8781532985775163473976) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 128652189450336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813337) (lf 136352327729216) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909840411) (lf 7969786154746709934100) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 1302559) (lf 136347495694360) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 1117004865827766348) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 6125057707475405668378) (lf 15772442787) (lf 15772442787)) (lf 3244369))) (node (node (node (lf 139269) (lf 774704907143184412) (lf 139269) (lf 139269)) (node (lf 466993) (lf 963864884700430380) (lf 466993) (lf 466993)) (node (lf 5436465223) (lf 1103503965503078436) (lf 5436465223) (lf 5436465223)) (node (lf 1958063) (lf 7305703377987562766374) (lf 1958063) (lf 1958063))) (node (node (lf 10805715085) (lf 1116998270033264704) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 125356540198966) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106587207) (lf 7453313345080875483148) (lf 48934106587207) (lf 48934106587207)) (lf 16510730462)) (node (node (lf 3825475609) (lf 1035913683047514136) (lf 3825475609) (lf 3825475609)) (node (lf 136902151184567) (lf 9150611986836148224064) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 7453178242589612261398) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331)) (node (node (lf 14966579351) (lf 819740900531290140) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 1026938369496318038) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 7969903251635556663322) (lf 61029808136231) (lf 61029808136231)) (lf 3162463))) (node (node (node (lf 42334217805837) (lf 11543863340) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 12482723892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 1103496271069052996) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 8191246172719034187814) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 15704612970) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1053942375477149750) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 7453160227091591118868) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 102814874558611) (lf 864791188308672536) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 128657088397396) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 7305649325995941199894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522869)) (node (node (lf 864779649745649808) (lf 8412634117704157593628) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466157489704943750) (lf 1053968763756265568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7969741125347505913888) (lf 131407143297191) (lf 131407143297191)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 8412670146501176623132) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1103463281961631756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040039) (lf 7453313356075991760928) (lf 2040039) (lf 2040039))) (node (node (lf 112709673787525) (lf 94567060471852) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 12885426228) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252525584) (lf 5682263784414951669772) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007267) (lf 7969930279830390702118) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 112159514951756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 105565599039546) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 6272586620770541846548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 6862900449933387776138) (lf 963872580610506776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 126458199326806) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245099679) (lf 7231871356900223533078) (lf 122610245099679) (lf 122610245099679)) (lf 3162431))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 6778429477) (lf 94564442865708) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921869) (lf 1103492969312894996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 7453232293481722200100) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647215) (lf 9060483124) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 1026937269984591924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 5903633720499123699724) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 999895880608235568) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 119855827910746) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1053944574500405306) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 6494001592850987663380) (lf 66526963769369) (lf 66526963769369)) (lf 3211543)) (node (node (lf 121506840682651) (lf 1117004865827602456) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 136354877866086) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7674755344256643710998) (lf 7181492323) (lf 7181492323)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 117656804573208) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 9150449846254446313516) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 1103496268653133856) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076833839) (lf 8191183121224739258404) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 1116992772206690358) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 837769592691966006) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 7969732107153134878732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711884985) (lf 999910174259494974) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619768341) (lf 1117018061242564708) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120639543) (lf 9150539929242110165056) (lf 8120639543) (lf 8120639543)) (node (lf 1558295504352788506) (lf 7453367392674450538516) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211553)) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 981901273442500692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603336999258325028) (lf 7453232287984164061210) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391829))) (node (node (node (lf 106507) (lf 954848892238331932) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 1035922479141093420) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1103492970789290026) (lf 7449731147) (lf 7449731147)) (node (lf 16040960177) (lf 7305739406784581795878) (lf 16040960177) (lf 16040960177))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 9150503894947532996662) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 7674755338759085572108) (lf 52232641372183) (lf 52232641372183)) (lf 3162371)) (node (node (lf 32437673631771) (lf 954857684640038936) (lf 32437673631771) (lf 32437673631771)) (node (lf 136352328261814) (lf 119860458373196) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 6493974572352735019030) (lf 14832853149) (lf 14832853149)) (lf 3440941)) (node (node (lf 53330676293661) (lf 8412580074508629049372) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 9150639020528540401750) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 6789140497428692369440) (lf 16040911075) (lf 16040911075)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1026906483659112476) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 1103473177566429196) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 7453376406470775062560) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 1053936880133685292) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 13690830900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448525) (lf 6272559594774731063308) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 7453313361573549899818) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 1117004867103031372) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930775) (lf 119859250413626) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 6125039689778361270292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383)) (node (node (lf 8043618172539877081226) (lf 105559559241752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356228129) (lf 125358956118106) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967038111) (lf 7453250300183650320406) (lf 14967038111) (lf 14967038111)) (lf 3309887))) (node (node (node (lf 1597579) (lf 85771235328024) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 819749696624312364) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920055308) (lf 1103478675795738646) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941739) (lf 7453250307880231714852) (lf 1941739) (lf 1941739))) (node (node (lf 1302673) (lf 136348502523956) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1035945568885194804) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 6051225687487578062860) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 8191264192615101841456) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856673923090) (lf 1053962168901124186) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1107986675685277846) (lf 116561118134336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136354006221012) (lf 7453232284685629177876) (lf 136354006221012) (lf 136354006221012)) (lf 3326231)) (node (node (lf 121506840682637) (lf 1117009263874179096) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 963882476886474828) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7969930271034297679894) (lf 15772459235) (lf 15772459235)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 9328918552) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 11543511084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 1103483074781839396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 7674755351953225105444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 864791190456238134) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 6789167508031340363788) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 8191264204709729747014) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233367) (lf 774704900767711256) (lf 48930482233367) (lf 48930482233367)) (node (lf 66524816023605) (lf 981890278326222912) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 8191264177221939052564) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 6375596055) (lf 864776894657495068) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1053958868151566420) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789605) (lf 7453250302382673575962) (lf 15369789605) (lf 15369789605)) (lf 3539285))) (node (node (node (lf 1155211) (lf 1026906486276390940) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 8634112148975479734316) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 1103489673193881656) (lf 14027448523) (lf 14027448523)) (node (lf 1941713) (lf 8191183122324250886182) (lf 1941713) (lf 1941713))) (node (node (lf 1812111379) (lf 1106016) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 963870382258569270) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 5903633724897170210836) (lf 122610110881991) (lf 122610110881991)) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 426008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 128656551526476) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 995415378645057692) (lf 7969714098252183502870) (lf 995415378645057692) (lf 995415378645057692)) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 117658213859356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1468229558850871362) (lf 1117012562409160794) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16040911047) (lf 7969732118148251156512) (lf 16040911047) (lf 16040911047)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 1103490769752735756) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 8781559994178788212768) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 102263909990452) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 786484) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7674755355251759988778) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1035944471856726100) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161703) (lf 128655343566906) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 7453205263087864905748) (lf 66526426882133) (lf 66526426882133)) (lf 3293455)) (node (node (lf 15944730714125) (lf 14227767320) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953518256) (lf 15301640288) (lf 12953518256) (lf 12953518256)) (node (lf 6510338129) (lf 7453313350578433622038) (lf 6510338129) (lf 6510338129)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 100064618266648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 7527109346167288709164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 1103496267982045206) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941733) (lf 7305703376888051138596) (lf 1941733) (lf 1941733))) (node (node (lf 1433739) (lf 12214919222) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 125351037239348) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 7453178237092054122508) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 999900278654746680) (lf 2023639) (lf 2023639))) (node (node (lf 10256777044239291965458) (lf 125353654517856) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1515577) (lf 125357211287616) (lf 1515577) (lf 1515577)) (node (lf 16644776150) (lf 6494019607249497178132) (lf 16644776150) (lf 16644776150)) (lf 3244315)) (node (node (lf 990879889489084556) (lf 125351037239320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1026932871938179148) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6272613645666841002010) (lf 15504007363) (lf 15504007363)) (lf 3490125))) (node (node (node (lf 1237127) (lf 128652189450264) (lf 1237127) (lf 1237127)) (node (lf 466983) (lf 918828888426643500) (lf 466983) (lf 466983)) (node (lf 8707854109071898083468) (lf 1103492970386636836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 7453250308979743342630) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 117659958689846) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 7453277316283856453644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2015470) (lf 8191327257303536304202) (lf 2015470) (lf 2015470))) (node (node (lf 48930482233365) (lf 954848888546885656) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543129) (lf 1053947873035288640) (lf 4362543129) (lf 4362543129)) (node (lf 120410684874907) (lf 6125012669280108625942) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 14966595743) (lf 1035913683047710748) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 9150639019429028773972) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 909811792090742810) (lf 15369543845) (lf 15369543845)) (lf 3359067))) (node (node (node (lf 1155085) (lf 94567328546860) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 100062001020980) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1103500668310323256) (lf 13893198023) (lf 13893198023)) (node (lf 130857723101360) (lf 7453367402570055188518) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 9150566945342316298294) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 6493929535256949604372) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 87421711769747) (lf 125351036878872) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550815898) (lf 14227865684) (lf 12550815898) (lf 12550815898)) (node (lf 53332690001999) (lf 6493992586751244533782) (lf 53332690001999) (lf 53332690001999)) (lf 3424565)) (node (node (lf 864779649745649808) (lf 126454307012636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 1035953265466703968) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 7305658338692754096160) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 918828887084269612) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 1103512759985618956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 6789149506826970382372) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 116557561364532) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 16643981364) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 7969660049559096819724) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 882802288551772208) (lf 2007253) (lf 2007253))) (node (node (lf 116558702747794) (lf 981902375839809622) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957911) (lf 8043744288718243676218) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 6493992585651732906004) (lf 66526426882073) (lf 66526426882073)) (lf 3227925)) (node (node (lf 1279038238836817932) (lf 15704342552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 999881586957074454) (lf 6510223393) (lf 6510223393)) (lf 3211591))) (node (node (node (lf 303109) (lf 1105944) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 9150422824656682041388) (lf 6912598055) (lf 6912598055)) (node (lf 130305886871693) (lf 1103472079396962336) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 7305739405685070168100) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 981884783653765174) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1117018059967332404) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 7453205258689818394636) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7674755362948341383224) (lf 16577650871) (lf 16577650871))) (node (node (lf 963857191810515078) (lf 136348502524000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 918839883542921280) (lf 66524279136309) (lf 66524279136309)) (node (lf 50033349713947) (lf 7453313349478921994260) (lf 50033349713947) (lf 50033349713947)) (lf 3375389)) (node (node (lf 2214846491) (lf 1117018059967332376) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 9150611993433217990732) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 6272631660065350516762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260753))) (node (node (node (lf 204805) (lf 85771235524636) (lf 204805) (lf 204805)) (node (lf 1333096279248781348) (lf 9150548925446248644652) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 6376005711) (lf 1103512761596231716) (lf 6376005711) (lf 6376005711)) (node (lf 16040943847) (lf 7453277330577507614758) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456909) (lf 13691347020) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 7674674273965792755724) (lf 52232775721031) (lf 52232775721031)) (lf 991329)) (node (node (lf 5972959257) (lf 1053928081825431576) (lf 5972959257) (lf 5972959257)) (node (lf 12886417590) (lf 9150620994035402981440) (lf 12886417590) (lf 12886417590)) (node (lf 990912328639266970) (lf 8191048005539336503318) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260715)) (node (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1035945568885276758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219142) (lf 8191264180520473935898) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277151))) (node (node (node (lf 80999653353768227677749252) (lf 918828891312324652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 918836583665713204) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 1103512763743715396) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7674755353052736733222) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1116992771199860790) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 7969669061156398088212) (lf 135804653068487) (lf 135804653068487)) (lf 3260681)) (node (node (lf 120407060603027) (lf 12214255640) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 136353669906516) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 7453223278585886048278) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359031)) (node (node (lf 105563922088080) (lf 9150503880653881835548) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663051) (lf 1117019159478976608) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 8191102054232423186464) (lf 135805189808295) (lf 135805189808295)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 8486457122796149047324) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1103466580496564236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040037) (lf 7969822190140798730272) (lf 2040037) (lf 2040037))) (node (node (lf 95118293082253) (lf 94567328907308) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 954868679756480564) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 5903624713299868942348) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 8191327237512327004198) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1035940073810214988) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 112162668904506) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8191327264458147414166) (lf 6789095454835348815892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685)) (node (node (lf 8043492070650799079562) (lf 102261024309272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 128657222615126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070927) (lf 7453232285785140805654) (lf 14967070927) (lf 14967070927)) (lf 3211583))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1103496267847827476) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 7969741127546529169444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9961593105864873607178) (lf 9328918580) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1062946280693907596) (lf 1035944469373550644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 7231799293808627335180) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7453376415266868084784) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836387863) (lf 119856096346202) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 9150611983537613340730) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565912) (lf 6789149498030877360148) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227927)) (node (node (lf 86322065875085) (lf 116554675683352) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 136355146301546) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 7969903249436533407766) (lf 6913024067) (lf 6913024067)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 117657073008664) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 112161729380396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 1103473179177041956) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 8781478931584518651940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139277) (lf 12483387450) (lf 139277) (lf 139277)) (node (lf 16040468655) (lf 9150422830154240180278) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 6789149493632830849036) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121531563521802424) (lf 1071967769371164734) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1677910037) (lf 1117019160485757030) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 963875879816708160) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350227) (lf 7674728321559367811092) (lf 122610379350227) (lf 122610379350227)) (lf 3244321)) (node (node (lf 4228112411) (lf 774704904257503260) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512599404548) (lf 9150566961834990714964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603336999258325028) (lf 7969741122048971030554) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597))) (node (node (node (lf 221195) (lf 963856091493089308) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1053936877919010860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1103500667370799146) (lf 6375989319) (lf 6375989319)) (node (lf 1958097) (lf 7453313359374526644262) (lf 1958097) (lf 1958097))) (node (node (lf 936845490254913676) (lf 14362435670) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12953460881) (lf 7896161326730020814902) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 7969903243938975268876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075)) (node (node (lf 32437539397651) (lf 94564442800152) (lf 32437539397651) (lf 32437539397651)) (node (lf 16644571321) (lf 13690994764) (lf 16644571321) (lf 16644571321)) (node (lf 14832804045) (lf 6789122477532624715798) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 53330676293657) (lf 9150449837458353291292) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151012419) (lf 1026940568519573594) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007367) (lf 738678303980027936) (lf 15504007367) (lf 15504007367)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1035913683048071196) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 1103475376589717516) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098570) (lf 7674755349754201849888) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 1116987274916986924) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 14227767348) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432081) (lf 6493920523659648335884) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 8191183124523274141738) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 981901276328181844) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 12483035194) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 6272613642368306118676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 1286173) (lf 1026926274868150296) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 126458467762266) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 7453277321781414592534) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3350935))) (node (node (node (lf 1335443) (lf 94567328481304) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 8412535047308448284716) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082885) (lf 1103483073842315286) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726117) (lf 7969759141945038684196) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 136347495333899) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1117010363385823284) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 6125012663782550487052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 7969930285327948841008) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777031044749778962) (lf 1117012563415990362) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 9076626847213796245654) (lf 117660629778496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564376788) (lf 7674593213570546450452) (lf 14564376788) (lf 14564376788)) (lf 3408153)) (node (node (lf 121506572181645) (lf 1117010363385823256) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 9150548943038434689100) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 8191291199919214952470) (lf 15369789635) (lf 15369789635)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 125353386082328) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 125355869110316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 134701180764196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943847) (lf 7969930278730879074340) (lf 16040943847) (lf 16040943847))) (node (node (lf 270353) (lf 102263910301754) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 7231889365801174908940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16376496348) (lf 8191291226307494019142) (lf 16376496348) (lf 16376496348))) (node (node (lf 3825410071) (lf 85765396856856) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 9150566950839874437184) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 8781559987581718446100) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 6375858207) (lf 10469408796) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1117009263874277460) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 7453277323980437848090) (lf 125909316706469) (lf 125909316706469)) (lf 3424599))) (node (node (node (lf 1269899) (lf 1053928084040663068) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 9150638997438796218412) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 1103490772705525816) (lf 14027448519) (lf 14027448519)) (node (lf 1941681) (lf 8781478932684030279718) (lf 1941681) (lf 1941681))) (node (node (lf 1812127763) (lf 786443) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 8486466144289054965814) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 6051207677487115059220) (lf 122610110881943) (lf 122610110881943)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 116553870114840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 136353133035596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 8191075027137100775446) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 87046201075363972919787536) (lf 119857237147676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468229559387799623) (lf 9150612001129799385178) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040911015) (lf 6494001599448057430048) (lf 16040911015) (lf 16040911015)) (lf 3539301)))) (node (node (node (node (lf 9518817198302440800260) (lf 3252619) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12013887651) (lf 819749693805723692) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1103492968776024076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245323) (lf 7969930276531855818784) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 15301640244) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 7305577262904345001996) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 7969903260431649685546) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525670533) (lf 1053958870366240852) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 136351925076026) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 7969714097152671875092) (lf 48934106603545) (lf 48934106603545)) (lf 3326223)) (node (node (lf 18143888187405) (lf 14362001432) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953518240) (lf 15435874400) (lf 12953518240) (lf 12953518240)) (node (lf 53332689952801) (lf 7969822184643240591382) (lf 53332689952801) (lf 53332689952801)) (lf 3227973))) (node (node (node (lf 1089541) (lf 100064886702104) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 8043618180232095678508) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871749) (lf 1103472078994309146) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941709) (lf 7453277329477995986980) (lf 1941709) (lf 1941709))) (node (node (lf 1695883) (lf 12214951990) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 126450683084852) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 6051252709085342334988) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023607) (lf 7453367412465659838520) (lf 2023607) (lf 2023607))) (node (node (lf 118209782145171) (lf 126452897726560) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 126456722931776) (lf 35737953558581) (lf 35737953558581)) (node (lf 16644776148) (lf 7453250299084138692628) (lf 16644776148) (lf 16644776148)) (lf 3277083)) (node (node (lf 990878240020267148) (lf 126450683084824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1035940071327137868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 6789122479731647971354) (lf 15504007331) (lf 15504007331)) (lf 3178833))) (node (node (node (lf 1368199) (lf 136348502523928) (lf 1368199) (lf 1368199)) (node (lf 401445) (lf 954857685445673004) (lf 401445) (lf 401445)) (node (lf 1695823) (lf 1103496268921569316) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 6789194543922755797030) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 12886007872) (lf 5436088337) (lf 5436088337)) (node (lf 3288702993) (lf 119858981978166) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834291348) (lf 7969786150348663422988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2015454) (lf 8191327260602071187536) (lf 2015454) (lf 2015454))) (node (node (lf 3825410069) (lf 85768349646872) (lf 3825410069) (lf 3825410069)) (node (lf 8120705081) (lf 1116998268757999680) (lf 8120705081) (lf 8120705081)) (node (lf 999920078253867210) (lf 6272586621870053474326) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411)) (node (node (lf 10671579287) (lf 1116978477548339228) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 981902372954128470) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 7453376403172240179226) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987))) (node (node (node (lf 24740957921293) (lf 819749699509993516) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167022243) (lf 1026920777309929524) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 1103512762938409016) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1026920777310273590) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 6789077440436839301140) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 102815008792731) (lf 126450682724376) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550750362) (lf 125358553464916) (lf 12550750362) (lf 12550750362)) (node (lf 53332690001951) (lf 6789140491931134230550) (lf 53332690001951) (lf 53332690001951)) (lf 3473717)) (node (node (lf 88521290514576) (lf 128653330300956) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035945575395639430) (lf 1053967664244621408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 7453232291282698944544) (lf 127008828350631) (lf 127008828350631)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 3557072931) (lf 954857684640104492) (lf 3557072931) (lf 3557072931)) (node (lf 8634058124478159274122) (lf 1103472078591655956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 747687702258040868) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 117656804573236) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 112156629106740) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 891809487940730928) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 117657073090646) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 963872581281824826) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 738671706910261268) (lf 66526963769429) (lf 66526963769429)) (lf 3277077)) (node (node (lf 1279039888305586188) (lf 16643981336) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 128658162139236) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7453367393773962166294) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 565253) (lf 1138712) (lf 565253) (lf 565253)) (node (lf 6912663591) (lf 105564659515436) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301381) (lf 1103483074513403936) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 7453313358275015016484) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 100064618610742) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1053968763756265524) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237843) (lf 6125057699778824273932) (lf 121510599237843) (lf 121510599237843)) (node (lf 2039929) (lf 909834881834975294) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 136348770959456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558553) (lf 9150503900445091135552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558297154224275530) (lf 7969822183543728963604) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440925)) (node (node (lf 2214846487) (lf 1117021358502264856) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 963886874932985940) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 6493992588950267789338) (lf 1876069) (lf 1876069)) (lf 3293521))) (node (node (node (lf 204817) (lf 819740903416971292) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 981879283209945132) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103483074916057126) (lf 7449747535) (lf 7449747535)) (node (lf 16040943823) (lf 7969786164642314584102) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940557) (lf 14228185172) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 128655075131446) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 8191183108030599725068) (lf 52232775720983) (lf 52232775720983)) (lf 991297)) (node (node (lf 5973155865) (lf 1116978477548142616) (lf 5973155865) (lf 5973155865)) (node (lf 136352328261814) (lf 9150639008433912496192) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 6051252714582900473878) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 35736342732825) (lf 102265050841116) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 1053959967663194198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219110) (lf 8781559990880253329434) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163))) (node (node (node (lf 81000833945388945089052676) (lf 954857688331354156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 981886979388424244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 1103512763877933126) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7969903258232626429990) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 8486529194683838267446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122609976533143) (lf 5903651739295679725588) (lf 122609976533143) (lf 122609976533143)) (lf 3326217)) (node (node (lf 120409073885339) (lf 954863182198259736) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 119861129461846) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393488019486) (lf 7969732112650693017622) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408183)) (node (node (lf 105563922071696) (lf 7896161312436369653788) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033081294923) (lf 1117021358502264928) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870067985174806694) (lf 7453250305681208459296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1103469879031496716) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16644882660) (lf 909815090625626144) (lf 16644882660) (lf 16644882660))) (node (node (lf 112710479126669) (lf 1026915282369413164) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 105559559241780) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791076880) (lf 6051198665889813790732) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007219) (lf 7453277332776530870314) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 1053954472319729740) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7453178241490100633620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293453)) (node (node (lf 8043618172539944263818) (lf 1035930175722176536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 7969741119849947774998) (lf 14967070879) (lf 14967070879)) (lf 3244351))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 1116987273641361452) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1103500665894404116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 6789167521225479897124) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 125353654517812) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1117009263874179124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 7453160222693544607756) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 8191246178216592326704) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 1026940571136852058) (lf 47832447000599) (lf 47832447000599)) (node (lf 828762948696850582) (lf 9150639005135377612858) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900403601495457816) (lf 7231871355800711905300) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277079)) (node (node (lf 88521223348365) (lf 1026937269984591896) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 954875277631717452) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 8191264178321450680342) (lf 6913024035) (lf 6913024035)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 119856096296984) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 116559775957036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 1103475378200330276) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627121710) (lf 909817289648881700) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 2214731789) (lf 918836587893719098) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 7453232280287582666764) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007277) (lf 7674755370644922777670) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346069) (lf 1117021359509012586) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 8486466149786613104704) (lf 4362543157) (lf 4362543157)) (node (lf 122610379350219) (lf 7674755343157132083220) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565911115702276) (lf 1026937269984690260) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 195719848296484) (lf 8191102050933888303130) (lf 195719848296484) (lf 195719848296484)) (lf 3473749))) (node (node (node (lf 352267) (lf 981870490002604060) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1116987273641721900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1103492971191943216) (lf 7449731143) (lf 7449731143)) (node (lf 1958065) (lf 7674674288259443916838) (lf 1958065) (lf 1958065))) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 954863183003811894) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748167) (lf 8781559983183671934988) (lf 119311441748167) (lf 119311441748167)) (lf 3195139)) (node (node (lf 50031738724379) (lf 100059182432280) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 7305631311597431685142) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 87045020344130017658339344) (lf 112160655638556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687883331) (lf 1035947767908532314) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007335) (lf 7453223284083444187168) (lf 15504007335) (lf 15504007335)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1053928081825988636) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 1103483073171226636) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098538) (lf 7969903254934091546656) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552966797) (lf 100064618266676) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 14362001460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912791199888) (lf 6789068428839538032652) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 909820588183765034) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 116557293027412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 125356808634426) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 6789122476433113088020) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 18143888236565) (lf 1116998268757737496) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 128657491050586) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 7969786155846221561878) (lf 53332690018385) (lf 53332690018385)) (lf 3547567))) (node (node (node (lf 1597587) (lf 9060122648) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 9150404810258172526636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 1103489670912180246) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726093) (lf 6789194542823244169252) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695889) (lf 136348770959412) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 119853210615860) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 6272586616372495335436) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8191327243009885143088) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238889312274) (lf 1117012563684425818) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1107986675685179542) (lf 119859653066816) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136354006221012) (lf 7969741118750436147220) (lf 136354006221012) (lf 136354006221012)) (lf 3162395)) (node (node (lf 720662262378037388) (lf 119853210615832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 981896875395989580) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 6051252716781923729434) (lf 15369789603) (lf 15369789603)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 126452897726488) (lf 13221666949) (lf 13221666949)) (node (lf 319525) (lf 128654404042796) (lf 319525) (lf 319525)) (node (lf 8707854109071898132620) (lf 1103489671851704356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958123) (lf 6789167522324991524902) (lf 1958123) (lf 1958123))) (node (node (lf 401425) (lf 1026922978950807610) (lf 401425) (lf 401425)) (node (lf 3288719405) (lf 112162400469046) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406036) (lf 7453250294686092181516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577847519) (lf 7969930299621600002122) (lf 16577847519) (lf 16577847519))) (node (node (lf 5972893719) (lf 819740897712504856) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 1026926274868412480) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066907) (lf 5903651740395191353366) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 10805829787) (lf 85768349843484) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 9150611997831264501844) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 7453313352777456877594) (lf 15906676933) (lf 15906676933)) (lf 3178841))) (node (node (node (lf 1400971) (lf 1116978478555529244) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 864791188308672564) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 1103492971728814136) (lf 14966989007) (lf 14966989007)) (node (lf 15906513073) (lf 909818389160509478) (lf 15906513073) (lf 15906513073))) (node (node (lf 5570224147) (lf 1138784) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 6124994653782087483412) (lf 135804250415303) (lf 135804250415303)) (lf 3326211)) (node (node (lf 85232590957989897477251082) (lf 117653515960344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 117661971955796) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 6125057705276382412822) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 106113677910173) (lf 10469769244) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736550504854511682) (lf 9150621008329054142554) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 6789149504627947126816) (lf 16577781959) (lf 16577781959)) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 837764092583641132) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 1103496267310956556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900137643) (lf 6272640672762163413028) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7527046286980976582794) (lf 1138740) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 15435874356) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 7453151215494289850380) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 8191264189316566958122) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 1117009264881107028) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104703966975552176150) (lf 918836585008037946) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769431) (lf 6125057704176870785044) (lf 66526963769431) (lf 66526963769431)) (lf 3178773)) (node (node (lf 1279039888305635348) (lf 786456) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953452704) (lf 15704342624) (lf 12953452704) (lf 12953452704)) (node (lf 6510338081) (lf 8191183113528157863958) (lf 6510338081) (lf 6510338081)) (lf 3342661))) (node (node (node (lf 106501) (lf 102263909990424) (lf 106501) (lf 106501)) (node (lf 6912532515) (lf 837764095133827116) (lf 6912532515) (lf 6912532515)) (node (lf 112713566560397) (lf 1103483074110750746) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 7969786163542802956324) (lf 1941677) (lf 1941677))) (node (node (lf 1302663) (lf 918834388870463542) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 128649974775860) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 6125039685380314759180) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 128651921014880) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 128655746220096) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 7453277320681902964756) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 990879889489035404) (lf 128649974775832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 1053954470105055308) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7453205266386399789082) (lf 15772442819) (lf 15772442819)) (lf 3211601))) (node (node (node (lf 1630343) (lf 136348770959384) (lf 1630343) (lf 1630343)) (node (lf 466981) (lf 8634031084182186917932) (lf 466981) (lf 466981)) (node (lf 5436465227) (lf 1103500666968145956) (lf 5436465227) (lf 5436465227)) (node (lf 1958095) (lf 792724798043455526) (lf 1958095) (lf 1958095))) (node (node (lf 5436219409) (lf 105562445185088) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 12214599734) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (lf 1949918)) (node (node (lf 5972893717) (lf 1026906483658555416) (lf 5972893717) (lf 5972893717)) (node (lf 8120639513) (lf 8486529200181396406336) (lf 8120639513) (lf 8120639513)) (node (lf 999920078253867162) (lf 6789095455934860443670) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179)) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 9150566962934502342742) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 7674755346455666966554) (lf 1892455) (lf 1892455)) (lf 3473755))) (node (node (node (lf 24740957888517) (lf 837764098019508268) (lf 24740957888517) (lf 24740957888517)) (node (lf 6862972516324592599178) (lf 1116992771199516724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 134703730999358) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7453376409769309945894) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1035927976699232310) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 675621312126959636) (lf 122609976631447) (lf 122609976631447)) (lf 3211529)) (node (node (lf 120407194837147) (lf 136347495333912) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816283967642) (lf 126458065109076) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909938767) (lf 7231862349700968775702) (lf 52232909938767) (lf 52232909938767)) (lf 3506485)) (node (node (lf 105563922088092) (lf 136349911810076) (lf 105563922088092) (lf 105563922088092)) (node (lf 1035945575865442438) (lf 1117018059967332448) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941383) (lf 7674593220167616217120) (lf 135805726941383) (lf 135805726941383)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 3557138469) (lf 963864884029063212) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1103483073708097556) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 7231871364596804927524) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 117657073008692) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1117004865827602484) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 909823886718648368) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1026938371845161046) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 981886979791339578) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 7453223277486374420500) (lf 53332287332377) (lf 53332287332377)) (lf 3326229)) (node (node (lf 88521223397525) (lf 112156629106712) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7674728322658879438870) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 112159514787864) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 7822284272944942678060) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1103489671583268896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674674287159932289060) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 100064887046198) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1117021358502264884) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 7231862344203410636812) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147481) (lf 936859778536783934) (lf 8121147481) (lf 8121147481))) (node (node (lf 963870386419851398) (lf 1035953267949748324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524816023607) (lf 954868680561950784) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275482) (lf 909808493555859476) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490077)) (node (node (lf 4228128799) (lf 774704901304713244) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 8412679184486756958292) (lf 55530505150469) (lf 55530505150469)) (node (lf 195719848542276) (lf 7453223280784909303834) (lf 195719848542276) (lf 195719848542276)) (lf 3342673))) (node (node (node (lf 145137145610244) (lf 10470121500) (lf 145137145610244) (lf 145137145610244)) (node (lf 32438747504683) (lf 9150566939844758159404) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1103492970520854566) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 828753595062485030) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 14227767307) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 136351656640566) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 909804095509348364) (lf 48934106488855) (lf 48934106488855)) (lf 794689)) (node (node (lf 84628054252200188107210772) (lf 94561490010136) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136352328261814) (lf 116561923440716) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 6125039690877872898070) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 53328528777241) (lf 105563585773596) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 1117010363385905238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 6125057710773940551712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342687))) (node (node (node (lf 81000834017446539126980612) (lf 963864887586111532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 102261024309300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1103496271471706186) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 8191264187117543702566) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 954875280517398604) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869924) (lf 9150611981338590085174) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068439) (lf 6051225691885624573972) (lf 135804653068439) (lf 135804653068439)) (lf 3178765)) (node (node (lf 120409073901723) (lf 100062001020952) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148527) (lf 14362083414) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099727) (lf 6494001593950499291158) (lf 122610245099727) (lf 122610245099727)) (lf 3424567)) (node (node (lf 1335331) (lf 8043735265026314502172) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 9150621013826612281444) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892581) (lf 7674611234566125731872) (lf 1892581) (lf 1892581)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p31895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6340c88df50e9a0ac416b4d8d85620e0c3a6c38703ed0f96827905500ca07141f28e5b1ca6331c1588369050a418c13343e5838a019415d82511d0e36346698369040a03b4062803704d21d643ab881510461ba4392874d0e1a00540998241014a0e6c1f284d70bae115475283f980ae0fe2832c369040a09a4831c75710461e141c25061898e048282fc17120bb3f64134505b8d8614ca82cc64f0dad3f667ec8734a0af0c441288d8c8f171f743c550559cde094474f50538d161b52185d0511b0a0c2c732505186220c246c9504f9b8641361288dcc8f5f1e343d7472f90421cba825c06d03ae4102824c207208f0b2c81dc05520753ef60e880c09dcf3ef41344a3580de3b9a388c711014928ce51a8401146541160c6816aa087038c23680c0a083038c81fc46f018140267d3807e8e3b200c38e470f814a1c3c40a8725201204aa81ec38d03cd40ee2f68246a073019c7d8470b8f321bd2372c0a50dca1c2a81bc0690de24042807c055201d40d640687f0a0170e848055033872207ea818c79b0f4f208c3d3502f80de0b04060441980e21062816c0db018140ae17180c0a053037c0fa5027872207ca812c16710553e5e0528f9702591e76052870b0e1e208440a86f50f3a408e02f800707d11076038841ca043015416180c0a03f3edc0f6501d838a019407683111f61406e134800f02d540662ec8712a02f107c2415015806e01fa389c0a50e26404e3ee88050c91404622b83a107d5403e2f883f68e2b1c54052500d829204b2805c60b081140261838244a00f1be43dc4fdb82923f6a802c70b01493fee7fd80a4901b2094406867ea007013408b500185c20e5a7ffc36907013ff62ca84869ff71c443c4c8030f113e1e0528f8703d93fe67cc87329f1b00540528f8d0dcd3fde3ee875c9feb06fc77bc5951ded3fce02981d909da04ea7f7c1c500ca3fba3cac8150f293fc610482a48f471e343d14fef870205ac3c587dd0e6d3d9e7b38fc29f4f3e9c0524fed841208aa7f5c70d01493e3e1b480a51f1e05aa77bc45b014a121c77b870a9fd300e4066818f00be1c640874fe781b60b9a7f2c6bd06c13f8e062807b00be3f8637c87029fbf03b40954fdd892e15bc29f4f7780aa3dda3b8c8250ee13f6e06681bd03ce04ac7cc87449fb3200c3ad4fd78d860d927eac7bf0f1a1c227e9c07b1fa31d743ee87069f9f036c14c82e69f9b01ac06d82991f553f2e16182449f931dd43a9c8090ea53dde1618f769f8f1c4c05247c3904a1f0a7e2c2ed06013f0e17682fe9ef303647bc47198e32208c37b4fc188e203027afc2ed1ebd3efe1328fbd814a3e343ab475590421d527ddc2050bb209027dcc8150e993ede3a286f9902a1be27dac18f03cd3ece0a481e69f6302947cb81329ebf0bfc7af836a8f03209c3c04faf81c207ea3b8c77105fd1c0641187009f5b17047bec67f1efa1f8a7d5c04901213ea641187569f4f1c2c41086fe8de31e8c05286f10e293e9638780a49f4720543ce4fa18742138c1f74f9f80e23e7623580c09f373e5c052476d8eda02927ccc8150e493e5e39288150e1d1db63888f1302551bb6376876c9ef301ac0d38f788e4320843904f7b814a3dec37a4f9590061cd27c9c1c302553e4641187308dcb1b943da84828f3320843cc4f8f8e623e36411870c9f171d040f44f8983ce02947c3cf7b0e81061e03681869f0b03c409c474f8e4e200c3a74f838e42208437a4f818e863dfe41187189efb209c4054f0580e23c123a8c6ed0ea108d63a880a50dda1c4a116c22d003a08d20c5c06d01f2062a7bdc8210e153de602380909eef081c1224f75803e00c41154f7380da062a7b8c6550da53d7e7af87809edf1a6c29486c49edb084410986949ed7021c2294f6982ce065a7b3c8191ecb20943b84f638d5e1a5c1ac86c49ec33c24019477b904e1dea7afc8270edd3d7624a84b69eb71584366480f901e19fa7acc73d0f8b206c3e247d38fa6209c39d4f578d561b4a7aac6ab1ea7195c3694f518cce0e4a379c6f30fa614f27a7c8270fa53d3634086cc9e9714fc7a4c67f0faa206c4074f4786e60dd417c82789e8b3cdc34a4f4386023d0639e877390361dca79fc3971e7b0b9416e80c09e7719843664f398cce0e5a79bc02d005e16ea79ac217059209e2799c6a90a32049c2724f31858e09e2797c5650c720f3c2244f2d892612d2795c4fd09ea040a794c39303ed3c9e07a81168a170eac2854f2580e211cc1d5841c9e4703c408b4f21822e00b41184f1f8d66142278ec47903b213f42c6476985620b5c1c187690f0720843c14f1b815e02f40fa4f199dfa3c342844f1780ae0fcc35b83f09e2b1e7c789c8030e4d3c461f98f0f8bca17bc34a4f0d8d663bf2785c0b5017200ca784c20b041a1a52783c05708e60fc2782c47508393c0e36185349e031a2434785069dff11bc77ec1d30b19121622b84848fb307440fa41fd90421f620fbc1fd015607da77dc63d0d993be634b86ab0d893bde41087b48a1701c423984148a0b142c34585049deb074c0fa4eef80e20e947774ef388da3bc602b83a307e53bbe216846b08293bb623683f09dd71a14774c5690d993b9e164827a9dcb083c13b47e5904a1f92771c4010a853b8608081849dbf127c25080329dbb083c163824c9db715bc76cc4970a793b5e569851715ad) (ReplayFast.packedGroup 6 0x373274fc1491db937361838e9f1b9a07147438369056e1cde10287369e4309443924e5b84d23ea43c24d8d8d760ca239bd06304d10cbe0758828864f0c9c346832e8e4b02941838dc31cde394c72d8369056e07143928cc7050a418c13347259b8639bc0e28e53056e0da472d80a5060e01ac06787251b0a014c39b8df5071a0e0479087851a563ea402380f104d2099c0ff800f04060a040198fef1c4606347d5809901ba363239bcdc30e4a36140e881c506d23cc439b81a71a551cde6e18369038a1c946c281d10e6e3cc606c82b703e63eac1c3875b0f120e0239bcdc301d6071415b8369031a05ac7fd87368e1f01543874f27839a413a790c1bb2035363600f8d8c9e23018c8044f0780ae3c42776c0d709053b9622f903690530adc82e482781a21202412c45b1ff9208e034900a90430aec80e481b88c23e8240ac0eb1fd1204e0318fe290230134790480f80ae410a404c1bd2019201e22c83ea900b018c80a4803809a08aa0b5c06502d501fe031807e84cb019c132416d80ca05b20b8c06502e101ee031807a880b01a4202416f80ca05ba201c0690805101e034840680fb018c03e426980ce09a2204c0690811099e03382668ffb206c40747f390361fca3e6c81b0f991dfe40d877e8fcf206c3f34761904a1d82374c8150dd11c6e40a871a8fc3208480246e390421b8a3d2c8210ff91e3e41087a48ef31e3c3bc47678f1e1d9a3e4c7e10f911ece3f087b28e7f1f8439f47fb90121fea3fac8090fe91fa640487e88ddf209c37747f7904e1fda3f7c8270fdd1e363c688068fbf1e343ef47bf8f1a1efa3cbc78d0f2d1f763ee88048fb7200c3ed47d190061f423a3c8030e8d1b9e41186e68f27208c3c946e190521b8233fc8130cfd202e408867e8ddf202c33f40158dde0052375c6eb00291ba637480148dcf1b9c00a46e38dc60052770c369038a0adc1c04edd81da3e4a755c1bb20f53aa6236900e9c0301547e54d378d5a3dba669c06f1e69319e0378f308ebb0134793475780ae3bb220ac071082902660358098812b01ac04a424580aa091220bc071082d106e038841a849b0154126424980aa0922123c055048d092e02a824a84ff01bc13f427780de09da13cc06f04f109ee037827a8e6301bc772427d80de09f2267c69b099d0fce02b83f28273014c09c413f80a604fa0a0c0530281024e0358092812301ac048409780d6025a09ec053027904ee029813a8bab1a642ea44d58d361352268c69b09a1133634d84cc89a71a6c26946c58d2e1b12386c06d1dc106160368184830701b40c1418980da06221fac05707e90fde02b83f687e3015c1f8457187563c1a1f2c0551db9029682a83e500a61cc47e98dcd18ce396c7438cd300ca071415d8369040a031413487570eba208c3ee870d0e861cdc052906d20de38040c8907b20ce05bc69b8281050e38d409c81d920ee3aac75485711fb3056c0f44fd39fb241141288fd2a0ef01340788053027204f405884f109d213cc08e8f09099208cc01985ad07693f4e03282b11ca637d46638369019e064401b82851fa53f6683b8fd9208b09446e14fd99f0a0ac40e2836904a2019c6638d2b050a03ac0c982671fb205aa7c2c1d11d4b014c7c2473187ca1cc46e68e5b1d0e01940e283690576081413487570eba208c3ee870d0e861cdc83c8e01019a029483d8d3701e203340328053027204f40ec90451d560634232816f1d4a15c427881e902b63aa283dc06501d6063c0b5507980a6074409c80e720e11cc6398907784a2394a83ac5b70065415e14687658eea1cd640487648e630f9439a82510e61411602381168e63019c15880531b8637d406781c506d20e3480d8d2b01e204e4055905710461cc43ab82691f56003c822501b82a2063c80d81e68e6b094439a507181b241740c681f48e6b0f946e181d100a604e4073801b005a0da40e28c5f01b2019c158806b04aa388c838818d035605ac39a88030eb6099c1408095045e41ce31c86cca0e303640fa506f80a6074409c506d80ca039c078816b032634da835c0e701e24174834d0690322063c64b50699976064c689506780ce0da4134875d0fba1c1c82e800300f5417603381c506d241740b5501b80ce1d1c3a1880310461d6c398901a9fa73f4c133505f8c7a11227efc1c506223f7a1f2c3e520a941362e983da9b1b00c401782331e5e047a3c3c021005e0fca3a6c06520bd0f961f2874d1cb6394c6e18d850562019c1b481c501da1e1c0b58d8d1bea0e340c78d2b209a41963ab882320af1e141c1504d808e019c158826904ce07fc10182810456388a6c6c18d056203646c68faa9fff3bd473f4d8d8eae208c3c28d8c9f57019c035826904ce080c1408fab1c451e1e1b4806705621cd4401875b04d2099c0ff82030502388c024822a8e4b03b40e280cf06d2019c158904d02e205ac0c6904f1cfe1c940a48df50e4f036477a4725838a0da403382b11fbe1c9c3928803102a1d6c3c3826705a63ffa827c57702661ca47fdc78b070915de2bb8ffb0709413603387330e6a205440187250eb63f7c1338149028a0a046fa8f791a551d3682b874c8ed701940c681a702d603ac67c474da09a0aec03281c520ca094474343e5a0aa0f9482b8e5b1ca6370c66382b100ce0da40678037050a099c3ab875d10461f743b5870700f6)) (q (ReplayFast.packedGroup 6 0x39bc773c067056e256c38a80130f460fa2401c0a5216602941338dc319c634ac7738cc7006e3b9c663839101be317c7378f8f1c4601341ad83650d5e3cd40c690b90dfe01ec03e8281084e200c739802d1e12130c08e4f8f838a0adc1018ffb12b6063422d81f303a639fa773c391034e07da671c0df02aa05147328ebd1b0931fe03382b71f1d256e03382b706d23b9a220c4410356024a133c95b018a034405282670ce2338a620c253204d099e4ad80d1019a099c052824f18fe31047ff8de698ff19c463f500f88da0fca7efc49b09993a5e14e900e9d1f1ff43ea853c9847195c368495b9846099c4ad8dcb84a63a2a4adcc231b963a3c1338c63014a093c7158fff199e256c02690df1fbe362c0788725023a159c0d98e938e4a0134078811d0ace07447c2813b0642126c3668f090536200a4adcc631c563ffc6678dcb038a34d40c990df1fbe362c4ad80df01c637f474990d51d2201442e988130502438411781e9005a16642ca8e951fe63a5a409c0371025256e6e58c631c563ffc6678d3503263af40d7895aa1c300dc8684ebd87223af286fc037216f3c4c37d805e9fff036c7ff47658eca0a2a725c47907f131fe7258c7f216d339e338866719c6117467350dd88b61f8286cc0270271435e2b486350d9a1a641164c2384ce02946118dd321ae06e40df8db701be094c8198dcea1af308c052826721ae436286dc02d022d256e333866d0c4a256a86cccb3006e0ad4033805f0dea1f8433886671bae11746ee50d781b630e41278fff1b7d41a61298dce9d7b07440fd4c2384ce029461180db01be038c8348cdf1c0e3afc0c890d51d7a081415a8fd105023fec72385d30459435601b842721a7017c865cfe100f941a615a820506d209a43ac875b0df23e647ca824f1fbe432a660d0691982329c0c88d689847099c0528253184606e40e290a120663ac2762c05f1af71bf43df84869847099c129824f056a02946118d7b1d8a337a868d08f0e89433e33686cc9d8b00dc03386670ce23b1475f845d211e3e926bdc0a504ce093c1298c23056a08141b482690eb21d6c37c8f991f2a3f7c6bd90cba1a2433c8658cc1831a1c9466081911bcd434683490ca9af7099c15a820506d209a43ac8f991fbe1d6c3c486f9014a093c1298c231af6433c856d0ad1f09433e65390c7806e017a6bdcd7b03a240cc813d0c719b135ee653832f19f1308e6118c771ffe391a611c2b5040a019c1b482690eb21d6c7d486f91f323e547f58fdf1af6308c81390caa19b076409c5027831a3f346f38c53031e347c07880470122024c08c829d2085308e029845500d6074406082c5204e06340d590a901d6069c6118d4d08ba42046a3502783a23f348138e3c9af735ec7e6818d219742a4864c00300bd431e1978d3aa18b109c24150c388d2116c6ee86691bad430631586cca17742ec7f5509b8c56426a705ce0b1c1942fe31590bd8c9e189285dc2e71f520a0413250ad860e0e127dec0531f7942860e281bb1c0d19be33786cc9f7f037c0fd4f0d85723e92133cfbf198e031401b8e531b8639bc13390a09d0302fc24742679b86394c7df8cc7018a00dc052805f032237d406f81931a5639bc0e28369056e031403286f50e5e1d543c187e104d2099c007828102e214dc74082e706170e1c1c88ee1060e3e141854e8188aa0b1474084691cfe3c343694fff9f9a01248564fbf9f7e394c6e18e6f2176370c7298fff1bea39bc7df80cd214342e437a805e9fff3efc0528e531b863ffc0d38d2b214239ba7dfc0a501b6370c0328e53031a3f3471182031ffe37d40dd80cd031e34ac02380910502199c3388e811cf60ae422e8fbe9fff02947298dc30ce239ec0688e6f1f9a388c1018065056e0da40e282691f52036c7f586711cf6116c7ff50bb8006001441450b986d20adc39787552152003c13450b781b63f3402482990356428c04a50a181d620a40ff82031c46012485050a986d207140b5507f9a563de4023907f215142d61798376a16719c473d50b185ce42be31b82a6a15b0a6404a90ab8c6a3ba2854c29d0d99429e1ce83e8a14b194406050a38c6a1b32850c2990455427e3c68644a13b07a403e87010e85426e2d58626a1331c6c3814fb79f6e07a284bc3a309d6425623c83f0a1271cbc0b64ffb850e3fea848c5cb0d29423e37c805e9fa300dc0628fd0a11b109c03e508b8dbe079a844c565099d421e2cc81e8a10b06ac840508388da123a840c66b0d9941fe06e81ad0882024a83ec605045941ee01883daa0f31b0c29850778d2e1b32836c4e302653e2e3f08f8aa0cf12cc0884ff9825a3fe40b650638fba191a82ec4d70b191bae38e86eaa0ab06340fb504f805a006c115504586ce05aa821c5650d9940de78482329f57033c7d5501d81b207ea80dc6ef0edd382e22c8e0aa02b0e741f5500f88860252806c6b30da1402e22086cca013037421f8094a00b174c7fec3a307b93fee02082031fa301ec7e882649fdf18c41524fe981c207d27f1c1ab0d990e9e1d483a70d290a7e024829f088e02527e9c1c70fc13f2e22386cc9f5711742414fa18ef61dba7c9c29f0d991cde15b8369038a1cda7b7c5d104593cd6026875d1e460cc2197c193065d3cc608e856703653c866c6813a9dbb03842474dcd89ae14ca392c0f12005029639280a51e42) (ReplayFast.packedGroup 6 0xb1c10782469f073e0c09550bb8586428285cc04b012942ce10a82170d2942b603382ad1f8d42861038246a0ff17641f65075882e10742b08e76a0e301a423087e0a0d7053c09850698b1e15f2833c0db05260252832c0df20a3074c060503f88f60fda81ac62b0c4140b616082912057082413b4dd589463752813c5a10b893ffe211842119253fee1ad86c498c7318c1f44fd19936053c6404f9b8c5218bc20a4f93828a055c6c74f8f88f61b427b7c0e101b2326279ac037084601f2793c53908053536026811c880f1bfc03d416988c6182c15c80cb084601f437f87550f1e101420380131a9a05a41344ed3808a419a768c60b0c8d1c66259871900bd3b3e07480ed19051c6638c81108887110c31b80949d9701440194ec98d721a52763c2ad04060a0c132414183aa03e40a04ec389d63b0623c83f69cb711cc72d4ebf837a3e6c098429d853a036c04a4ebd872a06a43664eb185460a940d58f929d2b0bcc1b84e938b3e170273fc4930a2212da73ec7ef0fc539ee3f285c09cef128c2ab412181e6060a08dc1210036046a737c49d0999396e1d583f29ca716fc3f387f887c318c436643d787ae007c1f04e478ef20bfa711c55f093a133a709c49d09a538460be81b49c1b1aec2864e0b89361342703c7fb0c2537f624d84ce9bbb0f3c2ea4ddb84e20dda6ecc5ab0c41375e2b18dd582fa155a6e9c7930f6d373e2d785ad0065372e24e85549b870b6c8154dbf8cb203026dbc2710c4536a613883709b4f0b843394d998c9e1b4a6c9c20904f1362e2d086129ab318dc3664543892a150a6a6c06908c61f826a5c06b01b203026a4c5610ab534fe1d183f09a7740d42ee4d358096024a1c2c3690709344e02682309a0f1c043cd4cf983a6038481f481b89c6206c78a813299cf065403d4ce385620e341c04cc78d3208c2660c5b10c4132ee158838d1f8e1e2c1c04cb3807a0fac631c70b00bd15fe2bf8c5f8946155261cc1d501f2060a401c63d08a11cde2a7870c8e4b1acc36945f783aa04e2197c1c9062204aa184c0f3039e067c0c1429b874613f484a42678196010c213807e814b0294133829b1ca6318c1848dfd02a2052469a8d8b01e2093c715804d0e4a3ffc79843099b96318c1c88309049e38ac74983651b161b0c0a78e94861334d40a28d8b01be3af214dc26700ba200c15a806704ce029414d8309187236dc0ac815102b605246e78d071bb235640788ff31ba6376c0df832f1bae17dc6ea84651f8e1f743348ddd0bb2192a2fbc4f1027a331c3ab432f82a2341c0a48d591ba606fc0ad8dd901e23fcc6ed82b500ce3bda184c29b014a099c401867106110c2e2dc907486130c2415a806721420c2c19780f103b23304102895b0e6e32ec183815b027a17dc2788c5f08b611947634c5f9da2116476545f79d9e116c769432fa1420814197895b18be05243338ce28be717cc2fb86948617428415a820500ce0c2c078813902760c1c659873719833afc7038ef71d8532ce8508ff309fa32cc4ad8e0702b63b02659ce0b02b63b3c22c8ec886170cbc850830b071e317e10282b506d209a43ad878918be35a2197ce0702923662185c2b5040a0da48328268861319c410282b506124284185895b065e076465981511977383422d8e10865f11541848053198205441978e0d1976117403580db1c260b140604cc188aa0c240298d131a8e32cc0ad845d1a9235347f982c5004e40b48354cb39b86351a185cd3f02a2381a184c3091ad2054467c4309828a0524689429b90060ad413380a506120c2c6838cc10536037c05d81d103a6374c6ac8ddb218632ca660c39120d132ce15a820500ce072485d429b9872037c0f9818d034e06a414d8cb31ff636fa185c0df02aa05146e78ebd1ab10c260528671014a099c401830b061131de2dd86949053198c366430b8616037c15a820500ce20a405d81b903a2074c63b8ebf19823b0a63bc2b5040a0da44ad82690eb61e246d38c5f86220e12414c0df056a07cc0c681a7035220a463b829b18bd20a606f82b5040a0da40e2895b105209a4076875b0f1234ec16282e705023f446734d3b856a42b4671cda308ba36a2185c2b5040a0e4418582531d61310606f8f79034e011c14e809302421dae2b2874d8d361b32184c74d1b26074471180df056a08147238369038a256c13484550eb63e541848ce30ed63102184c205056a0da4134875b0f1207141c38d3b07020c24813474d8722037c0fd8205037207440e9874d01d605146cc905510511d3615a820500ce34fc67c874d1a95364e7118d9302aa33e269dc205056a0da4134875b0f1207141c383810612414469d81d101d641c2723ceb102aa34fa711c14d028a34ea6e1c45b1a95369e6d1845b1b4d1dae03581f30182014c3b54ce381be02ec0fd4cdf8ace1b323a6c36901da0c44793874c85371b3414d8f6e86170da472d830a9983116c85d4c5f99be3fec723480384ce029462f8dc3100637d40ac80cd02a2056c0a48e651a5639f46c280f11fe639bc73f8cc108aa119473b84f1027a0fc4663c31b06420eb61d783ad0d2933066fa81bb12b6003c1018c7f1c4606347e68cc09007317c13380a5100603440628e7b198e338c83f480384ce200c732815d1cfa05346c280a519c634ac0788ff31cfe074409d84f11cee11946e181c709ae))) (q (q (ReplayFast.packedGroup 6 0x37446ad830d1b8d225e0598029048921f644d889710f2238443e889980e201ac01580190c0a0f74225866b08a1225e2b0889b10f2238443ec8db00d600ac00c802907b2217c03c860511e608bc1de8221197d214633086d08c231b6c45f90d906d6439c36d889710fa21a444d869b10fa1844366856510a1184644d862b0c6a184244bc36b21ce1b6c43e807100da225c4348911116224e4131889902ce24942ad86850d9a01ac015801900de18cc31a893307be240c1de807919992146458861190a222dc3088263114d2146037806d10a20d0c48382631b9122de059806b005201b403c8245114122c631590bc912f0dac87386db10fa225a453c06b00de01e41a18cca914332c4650830d1959225e365836b10d2225c2b0892502ce226485e8938913301bc03682630686372244bc36b068621a44818079122201c4035802b003201bc665826321d2426c49983df077a335a43ec8bf10fa244445f82ef0d4601c4037884b068a148444886cb0ad2158c4818925092a225c49c826308023a2a44bc07100de426c31389330b3a0ef4449c80b0f9212d2448c06b004e00640368887823a06d2442c6330d9921f6038806f0d36226c2b3892510960d1443e909b1272098c745840120e6240a43ec8a5003201bc01489330466089471382630d9a18ac49c487b90b220b405880a700da22140fa81df1b6921de2e088758fd21dd2436c06b00de0b8487c486b85d6041c180486385d60c02430c7dd1f8d216e038806f00da216c84d886d04c6355468181431b65216e42d8281003200a4036823310d6089467f8daf0286354242ec1951a9d214643081671201210610f8221114d20fe11090f0906f219c495826310610dae1b58360906301bc87988310322064c6864831a1e601ac0378c8b031e32e2308d0ef10d90dae19990d9016601c4035801900de00a434b824506d63cc41c888310c22224c41b822b10e620fc11088a7213622a413186330d9a15a42b188991142100466782891d0d20fe037883e906f0e4403788411d61184679883910d2e0ccc035806d0c22159c44d86cd036a041441b884110ee22047e287750ff618cc31a862b1eae221c43d88511115210600c8029220218ec118483785d60064014828104560c043ba87fb106e210431986350c563d5c46788c711a2214631f85a108021832420c06f043e20fe655883f06d238741288e30907f38a46b883111c2d20de46586330c563d5c493892b0c7e1684131860e8c2301ac013801900de00a4036811d036a1b2c2b48563054a08ac308890d108e2204085821f19da345c1888d1c8c230bac308883711924424466461185d620fc3bb86110f92212c48888850216125410f84b7029e33b241fcfc505fe20fc085821f105920fe10f887c8c231dd43fd8851107e042c47f887d217a3d5c3088914907f1dbc7a78841107e125485e86ab0daa214c2b684010a7921463bb87c900e201ac4288841107e20b424a821f0972347c2128c8690a31ddc3e488e1106b147c7ae483180d6009c00c806d116220d444888bf05da20c418087750eee1fec3e48851023a22e40da851f0ac612dc24a88ba90a31a5c2b3889b0d9a22ec31a862b0c6e3d5c45b88c110ea184631f840104c61842418c06b00da041408581b50ace22e21b5c0b30052091486c885d06d6217c4188835020e2242418c89b004e006408b80a7066602c44318831106e211c0b38851112e07d487d4851803200a40368d53047a093c4288d510c0208c244bc311049e3d7a431c107112d0dae42f885d1136009c00c8117016600a4122833321b222d4431836b106d226e038806d0abe440a431c8b5004e006408b80b30052091486c88630162029c46681f503be3442431c8b5004e006408b80b30052091405390d9016201bc036889b03ea0524688485d804e006408b886319fa20d442e88b919e2444445f4cf18162029c0fa489b99e233da431c863113620c4086884091370424083889a90c720ac42d810b10c533f667e80270032045c0598029048a436405880a710c607d44208d1103be244267eccfd10bd34466858ceb0622344267ec8c5004e006408b80b300520914053833321b202c4035806d22260dac0fa911711d2059c0a48cfca22f33a4640819119d533c6678836919d10dae177806d1062211c18081670ede33a4680878106220daa889c2ef004e006408b83330162029c0fa91131096229418087770f9243b448e91158926145425b511385de0ccc88983010eee1f2473f911121da2112889c8312223147c0ef86c31a29443e10f82631c5710047154e91877a098c2008e90a21b1684131910b8802184a884c4950a3e042c883c4b7060244163bc87ca9e6301ac013801900da3cc40d74cab80d601bc0368cab1b760a146de5103893a156a880c06b00de01b415082a707221b2c0d950ff892e3b8a86cc0b121b143f62b686d48bc7178c34a50fb80d601b46d88d01032a32b2663ccc7054d43e631b82a4a1ef1fa42df50f584423a4a879c06b00de01b46578db3032a340a878c5a10b8143be0b3892aa1db01c403690eb894616042ae50bd80e201bc85e50e98db624e2873c6db11093416035806d1b6a32c40ca8d0491af1b6c46b4fe1806e017c7f08804a1cb236436f893ca1c71ab436250e18c9e19ca378c6f107d1437e35986d4a187) (ReplayFast.packedGroup 6 0x5c01182310042332c686891f023a213c42185191146088c4984ccb80aa014c417cd87029237e2300c6ab199633dc02a8053002e008c3008d111b0e1814118882f1c4a05246fc884d8722095472e482f905e015400b8023046221341118e249a23008400b8cfd109e047441d8d0d80aa014c0a7815719dd247e02a80531a19227617582230b3e3a4c3538f7c9087005c011823100aa014c421889d123e088c686c14f1add180667b86ab0c0220ce4198d05909e33f641d88e30a3223aa427c05700a6126c2844833907619ae46e851f11d518066658cf70cd6014c6d58359002e008c128824f1d5a39341c882311c2a18040a488328cd7332c4278cf70d2e02e405b866b19fa0d6402b80530042005c35685090936047467d8d050c0620ca682c05302a235ac1c882511f2519ae1ac80b9016e02a402b80530042005c247866b0c0620cc0a281491a0a1ab4284849b1dd604740fa8d149a0b1a5c05c80b719fb33f42c6484f99ee213c76a80551d0a09443388eae909f014c6828dad00a601546c482510ce23642419c84f1065341602b8d0509be3b3402a80571cf209443388ea69a0b014c67b80570a0a01546868e851a0a3622686c6ab0da209443338cf700a6015c2828eaf1b2234160a788429a07340c0ac814902a233d2681cd031a1e05346754d03828a05546b24cff84821d3c0994cfd817202a4247856121012126475883b03ca235241cc839109133de3618cca909f08f44274cf185220b9a676c5630d9933a60858fc50eee1f2488a4ce3a20a3f12666c05500a60bcc19848398dbe20e2665c88f00aa005c01186050462332c733824f1c7d332e00b80230c0a08c43388cbf9972015472a82551c3532e6128824f1c5d223e656888f06820cdc417488f90660d344474cb18c0a08c2656c05500a60c9a655c6fb0f3e408a654c1bf19c5329634786930431328e13f8ca185e60dca551c1d509e204ea501c0c508c214e41cf842508061ea43d787950e120f14110807e927f047408b892b8ace1332494c01f004a00ac0188edf09a1249e78583f2924b11ec1f9491d8b6218a248dc5f12141245605e80af03f5244e21b890d874a1052483c1bf07163e22482c0eb032605b2481c6b50da5240615980c91f4923fe2a78f7291e73db412248e58a7205c2467c1c301da04ca465c1cb1f8d23261d986949183154428548bb856a090245cc1a5024122de0e48132916b070c076818f02863fe2454c265213e1d7a430c8610c89229e1ea804d0ba9228634a889f88ee18641d9841691331fec3eb48978fee1dba445c13b0661207e3bc881f0d812226444888b12ae042c501488b820e04344d3488992e627440848aa2910f014c09d80270181220602a82470052030243fc2ef02ce3d2a3e9c53f0fa6066243ec6611ead21ee32a88798d621b42434c49b10cf1aec34a48658b4216fa42fc6770cf2441a42ec6b50da9216e25185551cb6143242cc6cb10a706cc0d880470129214635d8502908f1684729860c908b16843f187f70c1920de31e808f0549026602580989063393c732860b1cd920b62d086118b8215ce72387ec861b21b4030425f818a3e5a030c061118902962b2869b214501d63588f7080c3184447e836b21b222d444b8061014a01d4470836b21b222d444b8061014a15cc03a802b0032097c1ec887911b6181418683bd11e50c3600c80290c0a08bc4208e391aee0c3470f482b8442171a03ac0b5016201bc036889b1a6e16344538845113e0ce4746836900e915ce052806106d6225c45a90d90ae6226c69b882b10c915ce42f806106d6225c45a90d90162029c01380190ae607d408c884702ce22c441b482b816a02c4036891b0b1a22da052c061014a15ce87688e4814b018445a836b21b215cc41688e9112e01c4036806f014a02c40538027003214e441881f50232211c42c885b1055211e036806b114243ec682830d10ba33a2418c0b1014e01b469b891d10ca21140fa81df117636d41868db0905b1aac05880a700de01b43048837105a34dc43f891d10ca21140fa826302ce077c6d9482d912e02c40538027003201b4418885902ce07d408c882d10f622ec18690fa9063098c2b680b1014e009c00c806f03ea046441888690da219942c985971bfd20de05880a7004e0064440891b1a6e07d408c88368ae722c42b985690ace0dac35586c50ada225c45a90d9016a01c4015801900de00a403686050c0608bc1f986d10c7e199c1cc81a90a5a1434248884711162454429892b014a22a44208539021633fa423c02b00320f7c177885110ce211c489486780e201bc4238889120a3a4449f484785de1a9c2d1884690a3249c49485a10d4e211e11e8d3a8ae71aac2b6869710a21b32130c07100da158c2ac407780ee32a42108ca480ef108c2128d9e80c3018426b836b016a02c435586c500ee163436882610d2e159c79d426189ae14b212fc569113101de0358027003201b444d8563110d01d67598d9b061a39c2030c4d7016a02c443e858d116a0dac86c80a7005601b444b83f103ea22e4423812711760184434856f10cd01860e3807100d60184037816702ca2204492857303be35846518d691ace097c130807500ee0e847c648bb9aae05646a74847908e15bc42548b980da229c45c9025108d22e60938d9702b235b245bc167114f)) (q (ReplayFast.packedGroup 6 0xfec8a2887b0daa1a7435986b516921b6c36e8acb168a2d4c5a882eb0926168c8b24b49a3362d2436f8beb17f62bec24a85a305d645925a4cb4d16b62d545a48acd092a45e28cdcb5d0dbe2ff28ccd145232f465c36d86dd150d465e55c86df1511465600f811ca327007c118519186ca312a8c7c3b30839463634086d0a3171ab428151898d6a1b628c3c7c90fd5461636b918188ee0b248c051838d6217f28c0c27f006210728bfc51d172d45f60ea917b81f206128bccedb05d6168c7a4517790323d943e1830122eb19f425b4db5868e36d425b51738b42445a8a0c51f228145c62cf8bf8a2d7035c3724e079c0e1f5a8b4c2e122d21074017916b22df0dcc34686d4a2db1b343438372a2d706140e78396a2d3122c8b3c4770ce545963fe87f90c25458e10485d4a2c31a14366515f866a218a8aec33b10c5456e3bc8862a2b308a42ea5157839e03028aacbcd0dba2cfa8a9cb990dba2cc28a8c6dd16a5453e085810d12a926360ef898c96871b7c36d8b42a29b1444596514b83ca25328a4c20f058e09fa8a3c3610729451635586d4a28714742888b86a28314444ca513f8db625da89ec1cf03f144ee1048230a273158489bc6cd0d021b5289ac51d0a222ab2899c51d0a3e25da898c1cf03e9280e01d8a02a09b01448264c7f838a31fa4adc1c512b5385e0689098998f031c70b46c78d8e331a655c0d11955240603189009fb303347ec506988b641a240dc1cb10350e1615b83849dcb03447724e1d8d220dca6e3c0eb1c3920ce2878832808301046e34cb984a632e2447c333111d23960e388e490d31a6c434444381ba110a83fc46720fd4236065908c99cf00fc67350d581964352412c0d51049208e22f88229f770ae47dd481582a2205288ec55f223943ee10890faa04b01448124e2788ae389a897c1d71cb1387e01f8e1e9adb15a46b6512d83a204ea551c0f9154537562b18dd48bef03e42fb4e9781ba3a5a220c0d90881201606288049bb318b46ec48ff83ae23fa759c5e71d65210e29488428e6f075c39b4cd38c36334a398c2c70e6144a68929129012944ae20c8417093a0e942695129803a007c13c80bf082d449e23b86d68b2f165c0f45125815a02bc13c8031082d448e23e82c9018144863468370a23f0894146511d82fa3f2a88dc207048944661798328a22b042c88a511784461702428c8511f09444e31f8902a2230b0c1255107805a006c118479d8f3a00040068c62a20703c400d802f22030f746c883daa1f70c6412450f9840e0922879c7e1001a0fa27cdcf9b0c4543be349832ca1d30e447df50e781ba025a45dc2051175436635984a30b02140a85ec5811ced427e026811ea13b0ef481348ff820223fa84cc599090d409614890238ba63fe6104822e9f9712742ab4f9383ae04827c4c695074e3dc62da80329e770e8c3ab4e27873e10842014c678bd624924e8c20f18cd213e42782511c4d271e4e889bf0446271a4e8c21f04422742785c63705cd3b5600f83a5127d3b36078831b02713ace34486830d1e3db4758c2c3048d3abe02580909d5b053467d4dd3884e010c0658459073a374c853879b1f461e4c3dc83c30a3e12026e9c4270086032c28a85190786374c2404ea780ca03b40e18f8c9d23145428c851b17993a361ce8459084e010c1338f110e060494745cfa307d13a1e2b481b69d0b15942694e79892a12d270bc03f1c2d39c629b858c9cb315440c24e53837a034c7cb4e4d84561752723c68b0d260cc271fc4330d9938e60e584e3025938ce2e982309c63005c011822a9c5315842274e27849e38ca70fc1951c3d388603382050dcd387e063807c9c3b00fc0c981109c2f065484e4d57807e031c6ab4dff8d1e134a6e8c5350a6637262b2849b09a5371e144807e9b8b11147e54db58f961de41824cc99b8a06446644ccd8d6a33326d9c6990c723ba26d6c6c10dde205a6cfc79f1f463c4c7d280090259366e34786890a11365e3d3874a9b2315946fe4d89885e42026abc1951aad360e34c88849aef10343104d718db621526b6c63d011e114a6aac0b9004a35526b4c3a10805359e2af86cc9ac3088c7e14d5b844a171a6abc07d213204426aac6350c56105a6a8c41f07bd353e01e805f078a1e4c37b4d1d8b3e16fa426c2e10731180641d884d0d8632b442686010a521b0c34b80b9016e014c00b80231166238c09386051a9e365c2c6855f0d9a19b41188cbe8c031804459823d0c0623d2300c84d0d86180434b805500a6009401080171a3a135c6aa8d5702aa05346778d8302320f646a88ee89aaf015401280171cc218141ee4d5581a202dc054805700aa014c01e88b3068236047318149028a11641ce8def1a4a0fa40fa81a70f36063466287012119354e683807c9aa3009400b85cf07b9353e1a088b29a3b14b44264d0d8f7e120a658c63b0d99213641d86051962347402a801700463be41188d0d199621347124d0d849e094468683911c6d32c668e883b016e02a40fd80170046332c1278cb11a19347e3338f569a3b1aac4194d1189be35ba659c39d196533de37d87d10a4d213e71082551cb1210e356884e8cd7406c17f45738ae63a4a300c6011072181430080b7015207ec3558cf7002e008c11888430cd6093c686c0531a0b35f40a48dea923f09440ab8d1a8cd719ac3558d049087) (q (ReplayFast.packedGroup 6 0x4844267804f07b6044c1d1918b219a142276dcf491db54a562b392109b1f05146c75293876e1712948c5a10c1d4a3e34b90aaa51b0894416528b8a3e26225abc60f0b42168c5ab472d9eca1cb2944c23d0bb94a1e09386a9092e480e2b78fdd09cb480c272528588ea16322a1c543250722643065269806212b2903c2eb067244228cad26924c9375e3558ffa836b05f42b192071bae156c1b985850b0e0bec20b919503691f3624b856f0f9a3f72940c3ad07f1461e1de8e79230e171a5d4c6051751469e8d386dd167549fe023811ca4fb2dbc28c89928a2b2dfc28a8996a4f702f424752798c7e15b48e05277817e0b2493ac7250b1a1b5a939c0fd027949c631f8f56a4df11d420c526d894a1a52935cf4f0a7d49a63ea87c51cf1499e175821f2379481e0be9206a4c315b4306863f2381481e349837299a70bcc9128e9510ba3d5c9038cd309ee45e25d4cba9245b158c6c151b588ea105a375c56d23690bc617886eb021d20d6085883497a71b8c3c883c497532ea454986db15352f462b690de975349846d98ba917a21b6c5c886db17a62b7c17584950db62e9403a8ba30d4e168c9244bd38db62db25e8cba91b6649845e88b98885310a4143861297a32e245b28ad705d61a8c24a8b97249217fc2d18b94975336cc930921711ba360c93386db168624645748bc517a62ea4175807517a21a9c2d19249092e2f0435987250daa48b423e858b03463cfa924c4010ffa1f549245267a42e2dca924d2491dc5499624a853ea4c7007401883d8a4c31a6465092251d2a05d4764c6b505e62174481865719a6163427b86949bab1a642d48ec894df16046ea4345a4c2267219fca6f067e0d12537c35514dd498628f8b98a4bf0bac3518314a4bb2fac24a8bcca4b72a4c8998a8ca4b30d2c4b38969067e25da905c0b12415483e9079232a4af48d41b85143a4ae450c4ca89ab1d222f0292bcb731732144c5bf497980da0dca1a5c351069625e274cce6904a23a6292ac13b064d494e36d88aaa4a31aac36a8f5708fa16340589230a49f106423a84772381492629e8161249149364b58519151d25be4b789710a362aa24b7c5230a2e25ba925c37306ea01bc91a52498ada45ba923c06d00de0dd2922c47d1df9265629185171329490e24d9178a483029c05881fb1e6148fe91a803302f305e41b9523b994205e491d523d932e146c5bf523b994248940ba813aa47302bc2c6523794be3f7452d523585f20bec01951298b5e086280ecf4706ea02b489481fb03652d461ba837300de1a349164acd9e4a10645a8850c86970d2c19a8349130125e619b8acc836b06c480e81b486a30cec1a8834b12f144e689c8450a4672bec19a8b54a463075c905522f892e2baa916cf4706ea48ae16486d2a4531a843518aeaa44f0ed4019522585e61ad48fd8330a447163423e86d2a44302fc2c6518985e6462435a921f86e2334c34a521d82223e040f4521b874a105a90cc33b06a225fa90bc5671b0548560f8839691170bcc4455213843e0bfa908c49b0a521332907c33b06962b2a906c47b07e1482e05d8f46a4133c2411552078d5e0bcc1b8837313a205d40bc888a9f13097474a4f3380660be47c447cd8faa1f347995205874a106a8c5c49b2315480e3e687d4a3f31d8440c51e78c6a41da8c5c5292315152e2a591f923cd471e8e38b54a40319ec18151ff97d61b7c5a651fd805e007c08b45b58d7216d434a51fb93a20dc28fcc0a51691410e31a9042a3e31a441b84f438ee61f9c18191f10b89066e175810706723d0c0cd51f78abe12742668e23074a47d602783daa3e71adc34a51f1876e041426951ef90ee0c123a6c55f0e9947b62af849d23d701448f4c04d09a539363198e4ca3b71a5c17986af0d29458e8b182789b4f18dc6d351d1a3a243c28cec2eb0cd5445e3f3911696b32fdc36f8b58969347a42a58b490dae467423b865923b610727b5c5691ed52d2631a8b48a3d3152c8f3d1270831479636d86dd169d478e12285fca3c3042c25b51638b5e458a8efc05107b947761de91b7a36e1f1c25a51db806209e28ecc0af017e0b9a8cdc2232335475e0168278a3ab036404851d3912e0bfa6aacc9509c632722a5c54b0d96414c6aa51d190ea46ea6aac6351aaa18dc03886d7233a11dc32c91250181466e086919b204d414e0bf90530aad473e3ba87e91d254736517822521e1472e3fc87e721e90d161a28968a3930bac17f51c795f646e453351c5821625428bad1750605470e0f181dd12e1470635586d0a37f08948d8c2eb23621dd48dec33705fd46ee175833505fd46c62d091b0a3730bac19a822505fd46de3f48864a36b1b4431f860ca3670bac19d82fe91930ec446451b18fd217028d7c603173546b6289851d17b13936018801f07660e9472651ab87b217528d4c0490125278636d86dd13c1466e3f587ed0ef21f2418184b98cfa12e28a8d19b0db645428d3cb3d0dbe2ee28b3c46b22cd152e89b86d50a961a341b951a588d6105a8adc10d22b5468e1de8f2ca3430eac239841696932d248ce519f8ac24614366519da2421b528ccc51317b94616343837090a3214428251798d661a528b4c1e303ba26ca89cc41d08d6114a4c6c98d13c52d2689c8b490ad244da5a4d185169245a48a28b5b968645525a8c0bd02712d268b4919904ba) (ReplayFast.packedGroup 6 0x26b4309833923a51f367ee87d50fae1fec45e8b010f9a26f245ec4970b424a64052837115c60974885483594ee2ab43e689768ecb06d48cb414182521a6c0a0817989361acc90f872482831d940da812916762fc42d08bd7125a297c2b38979106a08941b9923b02ea05041b88af304ba274493b82eb1e8609e40bc87f9041207c430789b1018218fc09386d70da635bc23c86b11af217645f748ad824e359241ac1b516762ac23e2c34b24b20d4c5444765836a2cec8ff466b8ace489491d849b1bfa13b48c445438cfe1de48de417984ba0e541cb8333059a1d9417f4129975204a40bc866b17ea2f1c55987c516a205840be8be5106a150c57a4835892a1a8c175807517e6168c3fe92490faa2ecc29f85690c6a15b489b47c582522ea48f281788cd71b6c0bc4543915a48ea1e0c6570f6505e609481b517522fdc5e78abb16a205840be8bed02f21f543e28835137505e67ee926517a22f82094c1290d6629bc2a1866b078205e45a886d50e4a01b40b081750ada162445688bd14ca288c52e8a2b0b421254351890e917b22f449b87b2917b16843d980751146248c45e8935044a125435182eb1efa3a4a487c2eb1e9505e63358543121e150c1e0866b025229bc0da91510dba465c2d08b4b044a125448882f31942489474a885d02f2262c0ba8ec909da042c2908c571a9a309a488cacb241e1a8c8ce490f8dba290246ccfd509010f0609485430d66243c48883c10a8606d48aa466b825229bc2a186b3036a24f45338beb24ba19ac5a886d50e4a05842b68589157222b429f822515f61f54175877305fe0ccc19c8b3c8cd706d45fe85a1127a2ae436986d50c7e19642b68f4702c214fc3ea87d70ee61fec8e38f890c1d150e36d81290cd606d42a18a2714da16845378a5f0d662d4436a81610ada499488b87d48a8704a433588d90dbe150a46cc66b02522afc24a81b50d662d4436a88ad0e4a01b40b081750ada162429f87d50ee61f1446c8225106a2cf419982ff05d6230c3d94b3d87260e54162885520c9236645587b28a872afc24a81b514de1acc5d488d916ba1b4c36a80750cb218fc2b68f4702c214fc2a187d70d0e1fec1b8825d16ad2afe0da8a6f23fe29bc497892d0d660f02542cf4f24c928fe3c786fe8a8716845a690ab0da62cf431f8542922f1624368466b8db619aa456c6b30daa16243698b5102ea01b466687b28cd704a435981b51232245c5a183c196a21b541ddc1750da616243d9412996a205f491d812907760f0491488ad17ba29645548aeb17aa168411282eb0676125433548ada47604a41e092290776144c2498a93115a2be4272807522e122b609483bb07822a4c2498513247648a42d08ad709cb0bac19d8dac87830eec5a8817d025248ec0da8bfd17be497457d85a10d522ae4175880b0f9244544dc43bb96a205f4094923b036a2f2c5e68a55177a2f0c57385a12452125c550822505e30bac19d866a825348ec5a8817d02c206d40c686db05e204a41dd8bd715de481c4d643bb96a205f40b083bb17e22c0490389bc8777124c2d083bb1fba1f543f3929923990eee2498a5f15e61aa417580750dde2fbc3f190f485e31b6c51f8ae882532ab455888ad157e29dc89a84930ade3f742d086a9150a465427287d507760f0409487c50ffa0bc473f4bc1a5321f525dbcafb253e471a5d7c6a911252e9e35a8ca110ba2d4e36981750cae163259dc17d06e52a163548127240528fe5e08bc513563a449434429a4d61dba0dac4290d5a06d45a886d500da05d47ab8f550ada18043d9c6591e7a1b1690a80c088532d440be9250836b06d42148ba9172510a65d481b50dbe2cca0dac1b514de4a3c51f86971752334c927929708524a5c3628a851446297452a83d704461eca542d2970d8a2a1411283d717122cec3f687790f664a7259dd09d16e52a1694b86c5155e2a841eb82210f670ef4200822d1c911b165298b3b174e2a741128775167e1fa481341b5947e2e5c51f8a4b147e1a5c6698ad7147e4a3c34b8cd30b421b143d981b51752159c3668b31249e2a125a0c875204d2a161168221150a100411082d30cda38d2542d1d1155d1ece5298b3b17562b845d792a115391b160da928f168106d69478a3f0d2e334c0da842994ca2d4c5e58bb7156e2be41de822523761dd43f48d5a836b06d45d48a3f251e1a5c669924f0b421b14951822d07ae38bc2148a2314b228ac1118a8488532cfc2d088650fc61fac3fb87b3171210042148e489c5f2b8454e822323a12cfe1de8b648d8b29045438b45167e2b2c1128a8489cb139429f46118d561b141998610950b0bac2d084930d524a9a51fca3f150a1a5c6698ba9252e38bc92092309db71aa424b8edaa03b11bc2c64e2f947e2a145a0c56702fa127488e889b0ab6161c80e4ac99c5e094470d4a85947e159c8f346f38de61f8a51fc1b5147e4a3c36f8b370dbe4a2c5978495150906d694781b4950b1b7c8ee8b28947f1b7c34b8b41147e334c56491bf150948c69529231228946e60be8b508a8710042a14b3b953a2cec8dc8ae0a53b4a7455052a98e221f6c2bc52a78dde1f8c87852a5a28a3d542c652a397862a845de8ae7253a4a8624b929f8d520bac80d529d94aa2cfc8dc8ae6a537042c1804f4385d64a642488f42a5330bac35487fca52f1ab42b3849b0a52))))) (q (q (q (ReplayFast.packedGroup 6 0x31ca32fc6b10cbe1b4a70ac10d1f89381e2108e149b7f3da47a08fc49b5b1b4c164817906ea03fc0c24d8b8cae36fa6bcc495021212dc7ac8f689adf0e541c98d5b858a419268ad17f16f133565df8d3d028a3652398c6230e6217f2669c06b00e21142668c06d00e2156a666c1350a12330e59e8506997304d419641038d161a34081457f8ac615fa5ffc6dd11f52ff64778523107924b67c886f68aff24b42ad857f03ae03025fdc04f02392d662d78b58876b12941da4bf78d7649b24b4c2a705520b6c13f47cd8f9a0d561aa89688517098c145489784c629b444b860e97e30f3424f84d297db19343114b598c662d625dbc071176d0a0e1418e8919aa0a1c71b428397da0a0c1448cd097db330c1428e2c917b274443340b3814e02cc173417b82f622f25f5c2c104f5219e251886697d3393420e4be39c9a105a5efc2c104ed2f5e055927a97a3075409d4bcd808642325e2c20904f92f0e1a0834d14ed2f066508360977f05547564bbd815a02fc2478672977718cc2d58bb98cce188a5dbc3a500652eb690c8b4497532c3428e8b06974f106c2d683a50ba92d6600e803123552d365a68d15029233ea5abc0e902592d4e17082a8969b05140a88d6a969748bc5784b4586ae25c25a1c60b04c92d061d8841492d30d3c1ab8968967b11e41f9417382e606c40e88102959b102c2244ac99e420c9a55fc1770aad2ae65688ad70a3a2b7a55bc6b913a21a52558c03900bd24ee49d8ac8932b265491e4a89843e096a536c21f1f85299e07e869493a30bd44e84a5f8096402252dc31b0d29294e05e83f2948713cc27486949483128c496493b84aa24ea4e8c2f7006526ee237848e93730b2c12349ad935a264c2918b72935b148428e899692b739a41278e40868b0d145bd494782f6156a25ac8190f8612d473c849317a9250e35d84a705ee1a524a0c693065124f68a0927c927732e472a493985fa1a523e6c7cd068e0d344c74937826e3832357c6af126124d607a80f70d2924c617b8328900715a4401492d8ac61552491c2ed05d62b0a488c0fb0a11243e102895a921308f45fd48bd8956155a3e2c33f0f89228e11e8e6686a3193c311433f86a20cfa44cc69919d9220e523852112c11fee28490cd0a051f5e0be855a8f9b2a241a989768ecb0e8c1fa476380620fd2306c5a10c1913962d084e48dd70ef45b6417582ea482a1e0c7a70f6d0eee24991dc86bf05d41b9434b8cb21b4a0dac497203505e691583708283159c267412982822ea40bc8bf5126224cc0da8bf702521a6c8f28b5121560d2c03a816102fa2ecc34686b317e62f94200837117b2168c12e84970dd505e65d481b5028205e436d8c0082f31b6c0bc42f98a2e2efa0bcc141036a2ea4094894312821a6c55d8b5916a205f4855834b00ea2fb45dd86b30d6a2ffc2008be115fe168c1758eda828306d40a0868d02f20be449b89390ec90d2e5a886d302ea0f0217cc2f90252159c0bc814105e61a341748693036a46e41af83bb16a21b541a5872500da05d42c487632432134c1db87cd044a220c3d947cd96820bfa1ddc179036a454a1afd1b902f2050434681b5114a228c1dd919685f305040da81791572299c11282f315f624ec49e868d05d246e417c8b510daa0d2c39281750b12451c4dc81f1067203042b9865f17f50be60bc81b523722fac0a08ab914ce0894094856705e60bec17c868d0d0e1a4c5d49233238e1fec3ba90ab0fd22ee4335835f204e100471e83b723d208ca0bcc6db02f206d44a3814112921a343b2d1b922a20eee5a886d507760d2a3b1c2f316a2067c8a3466ba4de2b322a1cf3d073105e636d85a102821a340da81290a8605e43358b510daa1c94036816102ea15b42c4863f0ec61d942a0c60d113215023b2c68d0daa16243928401014a24243d94763925a1eca335ca6f0a8705048dc868d06972d445a986d482f306d43b286df14860504174822505e606d41a5882c828304a434d81790fae05042a18a65044a2cec5f481b517fa2f7424b86a1247601d457c8bf90b3e0bc22a1c1290d3605e42a185a1028204a459d87d7247648a43358a5914ba28ac24b82eb014a492452946eb9c0e3b8a335c7d70a86050490c87d7044a04a43358b3b0ace25e40da837306e205d412e927704f2008c37587cd0ec60a2c166883586c20e4a375c68b07821b4a2a1c1290d3605e43eb8141036a299c1128b3b17d616845ef849724762bec35482eb0a8519ae0da915102522cec3eb81410ace1a6c0da85a1106a1b745208b4b215608948d38401117a126c359866b06e6483c37548bd8dba2d2c5d38b45092e244241ac5a102522cec3eb81410ace1a6c0da8a67044a2fac8558bb908021fec24d86b30cd60dcc91986eb82c21baa3fdcbeb0b422f7c5d38497176d16ce35b86950b663dc2272c6a309c91f5e0a08ab702521a6c0a08a2306e642ac1b8807502fa2a7412e8ab5155e10048e58d8a8fab0f2426941418db6050229fc67d0a7d19ae66688690936159c34d86bb12f23a54912866b2312085c2768115099a0e9c91f414182521a6c0bc81408dd71f343ea87f90dd615023e6c7e70ee60c1417f81050cf64a4c2694141a476050429b8129036a0dcc0b088350f9a29b45178a5b246e168424b8bc08f9b058411287cd17c62bbc2d082eb014a0dc45d6825d0802) (ReplayFast.packedGroup 6 0x124c28984b6995f18e493648d78dba235a468c26300e201ac037806d00f2333c657840102ce2342936c565079e334a857c06b00de42ba935c019005208c27f7c06b00de3fba29ec401250614f2932c2b70ed93e3614382851a35247631e8ee8885701c4037891c854301e4215416580d601bc152806b003201bc014863b04620a820b1c16302ca3e3292ec06f00da42d292cc19103d1494e26483dca4a3491c1865249806200bc17e523f8c6e41da6ffc565079e37fc064509b80de01c484d51598c760f548ac523d854e036c049523b8b5e089c06451338b024032565c6db1595312634d896712fb25f4086894e98671b6c5394c3180a208c2096c0e9039604b2617c18d1aa526d64da8c31185e03446594c2b8aa23bf24dacc330ce230aa4d9cc550ce231224d2cab30442288a4b6c223043e29823bec67b05fd1dc63b8877c8d8b1e643e740ef81de1b1429085230d362dca362c6970d360d12077c0ef0d2e26722e1cda7025112c601883dc81df1a5c34d80ef12da44cc4b840ef81de12c216cc2d90d8912c634d86db134903be28e84b1096626cc1118075136a1a7c2cf85c30dba1f8c07786ef05da26124d9c6990d36269e4d3851d13651c2e3858eda8b7f3df42df5237a29e2dca293c5250db6149a3c8c7990f2145ee21b83de9f9310fc69a4d5381963b6c2118d52940f1c0403e49d583922d5a4bfc0d110111dfe08689f68dc3152c2aa460f8b12308a2f0ca07021627522a0c4010a810db6176826306d909d61388275045d0c56353928883333f2454440ef92e2262c8bd88eb109635bc1ac897f05d601d44da823d06663d5c31f8f55228a1a5c35e864f0dc226dc39085a301de1cf43fc860f04ba0dc41ba82fb02c2075c3d98f3d12aa06141cb854903b635648f3819912ca01e44cf40ef8d4e1dfc3f987fd062a0c5c2f080ef03921384096517ba2f61b4c36b89030d1a1a041b98a8106c20e541c982e50cda07d40d186cca2f701d442588eb0c9e195c91b866707260d845e086b505e63a5442e81cf21861ecc1988bd10b0245ea91bc395072e40041b08f3d16a2075c42e523383a6073c8b74d6f9eaa45146b78f56a4630dbc39b921ea45f0bac353823d066e484c2ee87ef0edd48ae04282a899bf1a6c66f51b1844646c2912c4eb0ae148761d8854d083941ee00e907aa4371b744c552198aca0f3c2664d5b88fa356a55ec6b30b161b52540c1d706e528965128a8104c62af20f5c59503d5483e06782ad0e21482e35b84e911e5480e1038d12a3ff03a40de921ca3ef1b2c1524f9d8ace3e728f4c49b1bfa13348e9c04f1e451bce24a85a1077a16fc20086f2a3a3013c26651cd809e045a5f6c5b117d9472e2b384d2a38f193466041b18d9206c24a0c68b128146fe0df80d50e292aee164827e94eb087c1108aba945b46fc53a821f145946fe1118221142923e630588f8a37b00ec02f4d9582b605640a48d9490df056c43751bb8496091c18f8f6ca37303b409651a781da05b28ced0b304ed465623a85511219462623a890ca303083c81d4f8785623e1a8bfc5e70d2945c68fb855aa2cf0e8422f83eaa2ab11ac90d515383b204fa8a8c031005e0bf41d351478f2e1c22843c0d5210d44de4ec823d141944d610782c704892f4607c8bd0a23b11cc1d583f8a22f126c283510b874a46d2656c62d19594346234864aa15718dc151509d81e204f2846c2cb049541b60868862a04f157c85e500988ae120a7eec56320ed3f2e35986d10b023f0e23a84149f3b3b7c2664651a2ce19443104f8980a22eda7b8c58114813d6e029924b01f200ca7acccf908da140a6eec1cf00da03847ce46638c3a152c6ee86630d0a1b242ab46638cc60b2430e84771bba09fc0188f5b082d3d2e7b682489e8717c4778492d807203ac0c780cd02da24b402f4f21a1f60fe49408031063e0922773c45909be429a76dc45f07420fa210bc27b04ee085c3104ed58b2207047ec4d7d81f244ba38cc0390e3135c60e5906c995b16ac31148e38abe3f2a42ac88f10aa238a437c1491af921564558ed511d62154656886f024e35c242ac5170a322152437c86f195a0c1c02983611b2921be43788ab1dab43f43004e919f8a35d68828e7e90df23ac6b888eb24a632b42978127060e3a44437805500a60d841278d8090df049c43785670d361b341838053002e008c1b08d750ba208c2656ccad0ada1804756c8eb0db623ea656c85d11652cee3468b3a847f08fc2ee48ab91d61b6c45549458c3a105a461cd59025122ae46186ab1155248606690d103cd230e3558ead0d66015402989211d9225146c086b51186049c42a49459d92251465688c2928b08f435889449d931ad41b0486f90aa23ac05b80a900a6008400b886f022e07d40ef810719d53ab635586b5066e230a748c6db11d53a2673184e31cd539be17686ee9c9339f42ef4e418c9e376271ec691066136de3188db6937317e44dc4cab88b232aa1c2c1c50709318e0a18c6297db18ac5f64803811e200a3ebc5630fad377630e9180819318e46ee404181920102673c0c719cd05ee2b1817a9c6b157c7374e2f81e244b2716c3b11da9051e0a3908e99770714773491f837e32ea226c24f123d112e22686cb0895318e0de8b56901300f402f42df829232ac78988090022000c63142d985be0b6406045318a62)) (q (ReplayFast.packedGroup 6 0x252c086895e8d07158c55f45319ffe35121efc3df1a8e109464c43df884e108464b42db829204c20f9c459218906c623d89b90bf200c41fc415588b24262012c69705c20d9401240ef80ce4992012c02503621a5c34d82e102aa49fc60f80ef0a6a31ca0aac69705c21f32012c2e10d06009417182e10502204c0c686970d360d943e6811b02aa307a012c2db01a218dc012803b0d2e1a6c17182e105020d943e6868303e601ec3818fa3049e317433392810be231d42eb8c6d08ba31841f684d70a3614c20f9c6970f9a0d9434d818d03e6046c60f8195028a30f40e88c2c85b71a5c17083650f9a19c4638429988d21f820aac195032630f489e8c36804b0094170868302aa009414c82910d8e1a64935891503620b8c16d82e105020f7c5a484270d2e26d25a4c0d10d2e1a6c7f088050e120d943e68d4d16910f7e06886990d2e1a6c02883df083e3f84402870906ca1f345fd8b49983e1efc0a28483185a11547de4155804a0a64148863723be05524d9c0c51fc1055601281550ce2305a0aac2e10362245414c89b3050203140aa8fe093671a5c34d83650f9a353460f8c71028a30a46164155804a0b840aa86838d2e0d943e68c0e82ab107c012829905221b1c48a81b10d2e0b84140868302aa26cc21289b586ca1f3463549b38d2e0d943e68c6e82ab1b2434b869b0d0a46d420d91a513662d242ab818d0612204c612815506ca31c2341c2910d0618dc5dc49b3882e46d420d80bd1692060c2ab429985c21a5c1b287cd1895009601289b3136a0a6414986990d3618dc603808b011e199c7fe8c09189d301e01289b3136a0a641498637180e02340258c4f0cce302662386830c46316c8d0845d18a630161cf8c04980f009402b89b308fe26d414c8293188e019c48a86c90d321a6c17182db0c6e024c20f86671ffa316c224845d057211cc37281b91a95009633380248173011c08f402593660a646288459136a0a4c6238c5b004a02e4629860b0742301c20f87a78f4e120a603c6990d360f5a05cc04b0d321a6c61a402585320a4c6238c5b0c6e1a0c31189b318a2116423f89b500d6245434b82e305b60b84627839d180a314c603802500aa02dc05c8c45082e17646b681f31965301e8c6847520c9301621090090c161e9e3db87a7080926ce14c82cd136526d614c82cd01a226ca48ac2db05c2245406680c518763f3c6034915982a19c40d886990d360b6c1708281122a315463c8c431f9e0a440288c7b182e1b1c6a88fe0922b305433881b10d360b841408915181226d461f8c1118f6204c0c68195213e30824dac2910d8e1b2434c86970d360b8431b805107be113c624869900a208c410381ff00461a6c14886c707be107c0d882e1050231ec609909f1fc230346058c03056a00e402f86f50dfa1d543df8265104a120c4da8609183202846028f050a6e24b2609c6990d361b1c1ef841f0d921a5c1708281031a06cc4098c0d181626d43dc8fb904a6303c3338ffd06ba306c6098c1d860e3eea4dac8250906306422a81d71369302634d8c3b189e30248c88813031a065460e804f023d245660a86990d360a64627804b122a30d61d2917a922b305414c8c4f05c230ec8c881b10d36314c61a805f0072245261ac4570d321a6c37e87bf0906107c1eb4c158ce20b841db803d18d2305414c8c552322017c37c86fd0f7230d48048c52986b0b8414c919100be1bd43978c550526311c0d8869b0c6e1efc4128c5908ea31f48f18d6d011a047c8978c1d186a3aac1b48c4ca3c71a0c5dc841898fb14dc2a88c7d1869464634b919098fb06ec34d892d24fe307260ac2e10ce231a401e83b703621b2434d863708a631f460b8c09052231ec363805f0dfa1efc4128c1923c611f48048c15082a14dc2a88c05036606ec496909f180540262109008a3c71a0c60d862308ba46d42418421182931f60d882e1050200f434b8c7d18aa099c38186f900be46460ac919098fb00f434d8c7b00be204c37b818d032a1c0484f8267184931ee34d81511a9a307a634c69718930d943e68c3c936b1a6417186371b8640bc4a6c06b24d60a9a48acbfb183906c634b82e106ca1a5c17087cd036203c434c9107189600b416d86810d0e0cac122824f18b906c60108027005a1b2434086870d2e1a1417182db05c20d943e68c1f122a06c4616894d018205cc1958c69048a31241888c5c929b06c448a82e10d2e1f341b28699220e312c3388c7101a2039c017801b005a1a6c16d83dd136906c648a869705c20d9434c91070f9a312c60f80f90362074463d41b1986e1a6434d8c3d0362063c4448223129931ee17082e303f5245617086970f9a0d9460f802705c60b6c0a28151185a30f448a8fbc985307447d749b588aa1a6434b82cd0cce181c4da8c290dea46f2614c6970d32181c22a86810e421e941278c2918f611e46114c7b8bae1a0c34091e3060e04ac04f864898c31a6434b8b9f04462a6a614c5d718f6318465985f118f926d62eb89b50be2093c6144c1f8d2e0d943e68c1e9d8b034476252839faa120a8efc6990d360a9c36391dea503430c85d82a68d8f00c400f86c683e71a6c08d81f306ca1f3461e8151183d3b4615c8ed0940b3e5c6cf89d380220fa24acc959140a042c4e9527d81fe060a93dc4330a8e4622936c49b23e50bc635182f0999f) (ReplayFast.packedGroup 6 0x4fc17b80fd181a37548838c868c9b0ae45a144899b3e0fa2197c5f11911052e3a888ba801f003c648413198e2326461f8457192e116c64e8821192a04c49128c9a826304c46448c71193230fc22d8c9d1922076464081d3190a075c7678821192a115c64b83ab08ba327c068859902960cbc39587bf0912107c8d0850b0c9a160c6284c498f7e209261fcc7d190a31c464c80d10262322461f80650002002464181d5190232440a490b7065d30fe6248c9f026232241288c3e989331c464c80d1104232540988c89037202f462482bd1f4a1be4127880900be321c649803500060e8c2e983f11ffa0f6c26b8d911f2e33ae2788c8098fb31c464c80d1026232240dc81d1039e32046418ecf1922019415d83110eda09446248c8d18f7199c64f482198e232640988c890372208464081d503b207446488c83193a321415d806501aa3bda410cc71193211640988c890372208464280d518f6138c64e81d71922320c76782bb062201940a4876c98f731c464c8821190a31e622c80d505bd20866388c9908b204c464481cf03a6320c64e8c9101a2138c4104c7584a23232639c251191131c60988c6999120944610c671191926e6859827e8e2717c4123413182621c4c64081d1190a02ec6248159193e323c634831d22351c4e05d8713060e04c46248149193e321463481cf03a6081c8508ecf193a26e42eb8c951ae2138c232872b0f460fb2389c0bb048a081c0988c4918d2327a387c467193d04c60dc80bb0262428412390c30496321c6348c8b060e09546068c9f00ce0ae46468c810ce21c3c64c8c85184203440e78ecf0ed904c60dc85d70bda17c464f8c9508ce04c464081d503a232446418c85057e01940668712826317b464f85f1192a119c6398131193a074c6384c73815602ec1229135040e321c12a8c8d2162095c6478255191a0e44638c70f190904c664a84e30bae06e418381310e561e8c6354c6f857e3242634cc8704aa30fa624cc4919363f440ad81d1190931266248c691909312605d8c03029205646408c8f18de322418e824b24163122637cc6f029232040ac8c8f0d8631c464a80cd0372324415f81d5190601947d28fa31b9a41fa638c4f10a6531a663781d1039e074c6408c83193a32446348c8918da0afc03281b9017a1c54410878d09ae138c3248c950bae0fda637c46918de32740ec8fd098df119c2348463192a32749128c9698d305246428c6918db033c0688c4d191931ae27183ec98d3324415f81d3193a11a40e78c8300ca06e405d87110e2a1e243c686490bae092c8618307070a322a387c0cd192206e405d870f060e446c89a824b190e322c2f885ed192a327c2338c6198261be48de470f819a324405e80bb18061c3c643825504ae32346478667193e0afc6308c950be2091c8618f211916135c4df8067193a11a475f4c6183720afc2338c6109c632740eb8c831d9e01943b64c619b3e3afc0338c5b801a322c1f785d721851c3e0668c910176081c88d891b2142325435c85ed193e0afc233870f1906075c36c470f81da01940dc80bb0e1d3166183824498ab32640718c5384aa32322a6c54d1f364872628c47b07f1313e15882bf191a327c0718471204131363388c989897034422c8bd11906019462385d70bda0fac64f8fa319220afc0e28fa498930914016813c988f0b0c85d824b188b30346434c4381be3ef2202c457073e101261fc667191930ee2eb82c719160b0c64682cb193e0aac61d4c3d86d205c261dd0132159003e0e4831100163e947d88fb9001e0902005c009001633fa61bc2ab0586322464882050622233e120874f119d30d664f846708d2118c64a8c9d192e2fb42c08f24985b0e343f087411f8e1e2c183831d19523b846408367190605243b6894b01ce305a614c1bf1921299e07d8a66984b038c64c845708b2116c22e8c97192a327464f83ab09fa4832610cc0308ae116422d8c97192a32744df911c983f052460dc139190130661b38c17831a060a60ac1bf05621f82483c38b037e019c15b8711120e1e240c68ee10702320c1b381829827019c15b8fa4982317ac88e4c0f87561d5a606c257049e323c18e8c88981709647598c8c8fff0e9c76546e5991e0c7464045e983b204ea157c2ab055a0abc1598c8b1912460464f457584a2322410380d70f4a1ed43ff8fa30fba119c24385750bae430c64590ad19220724640825904920c74647457588ce201c80883ed0dca325c2ba85e919391d7e3058ec70ebe1e3476848a9857222a2604c42d22a9301e2a88f24935b07340e28c9d0aa2320a2f4c459135a1ffc3d28fa30f6a0fac776839d083e17a464949ad8566116432445e9a31215442f446e5801a0acc06b84590e2a1b943df878d090e26b43234bb9a186322a5a4c255190d26b620f83a1192e0e6c30491b50b2632723d0c0f90bd1016623385d900ce0af41f5879b0f423e8c3a88fbb060e01644aa8fa480b3033402c8c851c42039c83749558bee17a664181c51921178e2f485e290b318d442c4345935a0d124a9c95312aa14744ae4abf8a42148c5e34a1d8db6486a4e1c4ef09ce1a524dfc4f509f63db24dac9b51c0a05346b549b5829e05746b249638b3e177a4afc14f02ae056c675494b819a3eca48ac5010d291b1e36389151386042c4df4915820e042450e46c792c6))) (q (q (ReplayFast.packedGroup 6 0x32343948f1306f21d4437d8c8900be001412043f9805e0fc42808c9d09d601740978f131fa21bec1fc8c728a03034401783f30bae0fc425384d700ba320463780e71806072c22d8fb100ca002c6418c8901fe17d21fcc0cf10123d0c6494379805a04c41c482c306f104be02e8c8101ce135c2758fd1025d0e2602e8c8101ce00bc1c482c3058232246488c8b07e20fcc26b85d7116e0e3e3a788ba871301746408c6f01ce00bc01080270262300c06080c301be32140a481bd0eda019464180ff02023c1a1bccc6b193e17e41234325858600b462c43219f620676183824880bb067402e8c9f059632241628c74862707ec642405d8f4203e4641806501fa03ec6378c0306263234190805d064a3c3c64a432588ce3fac0688c4c80bb0c840ce8313191a0b0c64480f9190632441608c8b06d203ec1bc87a100ca31bc6058feb064a32542ec805d130d0c960ce80bf0f0d0c8607c8c83033a0c4c6468c910582322c1b482c3191208143d080bf18de039c0178fa91f2209a40b886090c1614dc20e8c968627067405f80fd01f600bc0168c0304a232241898c950bea0fe409a8248862703e4641819d04a2322464882c719160da43d080cf00ca31bc23387110f120c4c647838907050c4e07d80fd005a0c746b68248833b0674648430f88ea325a0f0c6090c89067607c8c8300ca03ec63780e7005a07140f082750af63e540ce845508f611f423b8715192a327464b87af0a7223941d08369064210220cec1e101fa03ec60185e3004e008409880c10af63e540f0827501f2320c0e28325191203f407d80e7005e00b42f98501033a325c40085fb1e0a322c29b8c3c833b00bc0f0850104ea03e46418c6f038a0c9464480fb01fa009c0108131018217cc2bd87891f2a039c0168c030c3617ec64586cf06d231fc1c2869502e20e0c189830f0b3a14ec3fe873d071e067230dcc030c121b3c34a861b0f5514060f0827501f2320c0328c6f038a0c94644802f01f603f40138021026203042f987150f5e15ec7ca80e7005a300c64e890f192e14e44728369191617ec30d86090d2a10241d08c950a023142487cc831002107420b85610aad2006304861d0f57243c64545f3980617cc64e846508c2325464b8c51138624522f9c5f3192a116464c87ab08be325a3d5c48d0c9e46d22f9c4fd18a115ee0f0827501f2320c0e2806501fa03ec637802f18061c442bd8c9d0f56116422b8c95192e13f42f9911c8f5700bc07d80fd03c203e464181c500ca31bc1928c8904ea1c440138021026215ec64e8c99208231d23adc6cf0d2915ee6018465192a17cc49242758042009c09880c301a203042388c9883c303e464181c5064a322407d8c6f01ce0084013802d0262327c13a80c301a2030464c846d08de11ac64a8c9d192e176429c81e110021eac8688823064318242fd8c8a83c3034464c846f193a11ac64b8539013a3e543ed816d0af606340f08f1b190909d664f80f9190607141928c8900ca31bc3ad8c0b0e223e943ed8fa304ea135c190907f19290c8626b80f91906071401784fd09e2327464d9069201e326213ac0f91906019463781c5064a32246058fc70fba1d440178275193a0c842ec83f519290c861928c8901f603e4637802d0262434430485fb191622ec183813e84eb0c946448c0b005e392c64a827504a6323a13ad153064a32242ec80f91906019463781c51f8e1d4407e80fb003600b46018307064222ec1208695191608041288ca3190e32342d582752059302e07d80f908d2119c2318c9d192a325c795911c8eb704c43ad86b70d7204fa3adcc9f01f2320c0e283251912019407e80fb18de039c017802d18061a542d885fb191608141b4875b04d2182c64b8c0b0e223e540b885371e0a1b62605c0fb01f200bc234845d08ce327464c8c951e561d5a3adc06518de039c3ad8fa91f2a3fac0b8846708c614dc64a8f25192d17ee1b9827e864b03f407d8c031aa20c9418e86951816323a2fac5f50bf61a526b6cc03026204fc35b917e9acb00b41234d51805a0912637cd5118de327a6a8cd47055600b481d4d4799120aec6484d458da21a2431049c388ee186483a49bf8b1e116c7624763826204ea108c763180626fc64e82110426270c64d820f00620fcc64f8c8b08e6325c314860b19ff163c5cb4c7d83823bda467c2bd09c617644674c6b88ba119c2318c99192a325c038880e9773323416585ed100f42845a442db8bda430a0d8c1c901a205246358c710dea1be43cc872105b604ac26b8009002231a464f81b1192a11644038c130bae2ee2638c0d100bd31ae0e480d10002001c001803b0256321c3958f9921761e8c2eb8807192a17e464f8c6988ba0afc7d24c4b992206fc64280df192206fc64281312065311e1ce845901a232cc1f581490f4632042768c4b17a2322464182bd192201948df4c3f858a3f024aacc69007a0e7423385d707d61e8c37e8fa30a1e30fc64680cf00be3f4418e8c91226a25546098c8a987f00f460e8c85026243a260ec0cd02b6017a410c82116870734648482181a2119c15c80670e221c5478987a310422d0c2ec8c8922220c1c6238c8109c6274c6b84b4380ce0ae4233882101a23f1c3a887150f4604c463583ed1902135c6238c89183a04fa410c0d10e2a1e8c09885d718d60fb464084d70276) (ReplayFast.packedGroup 6 0x4c422a8c6b2042002c64f4275856e019c0ac8c29019a0c1c09882cd04aa09d4643831d185a081c64082df00be115402a8005006a00f46498bb71e86325c22f8c9485bf0e3437a82df0f060c861b38ca885bf001409886f50df61e0c3a38ee11296305c6414275991a093612c8c8e82b305240ac86e48483444485d8c8701be32140718c99046b078412b8c8e83c30c1c18e8c81036232420b8c03b183a321412a80df191904ce23382b3019e04cc645806718e6052e64d90f919220c746408fd109be07245024133a18631ca097c5ab0ba9040e09d813909d213cc52d41018746319a02ec2cb0bda220202dc1c120e1003e0718c3e801700140148019005601c464b845f192a17ac4934005980600bc0028c950206320c07f810100161154233846508be327c64e8c970aa2107430c875a8017040c641805d190231bc0738021004e04c40058c9d00b604cc0078c9f02e211f4060812f19323dbc8258c85191a0524729412f801e327c1208c89001632740108027025e32146ad8c74825f04cc0058c9d025e016c0028c9500ba0b7c640400f8266002c64e805b00ba32041208c89025e31bc002800f192904ce02d82411912001464a805d190231bc09981e1193e003e2ec800e826702fc02d82411912001464a805d1902039c04d80d1019e32646468389058a0b040998c9f19161ca42ec814a83c3016c1208c8900ba320463780e70592324464581c9062240e202dc2411912002c64e8005192a04c426b805b01a2033c0978c99191a02fc1c482c50582163464f8c8b0bb222ec6cb824c80b70174640805b0392324202dcc91000a325402e8c810482322463780e7062208d413a8c9f02e23fac3b681e107ce090464480e7046e016c37341e198de3e947dc8fa30482322400281e1192909d61208c89000a325463785d904ea3e947d18fb903c109d60028c95048232242ec863f001632740818c83005e019c03488f71916325c23a8551083a187c8c14235846a32341208c72846b09046448005192a31bc16282c1193e322c2ec8067046a22ea120c27500ba320412082c3191a033c64881c9187509d60058c9d04820b1c64582cb193e019c63782c3191a033c02e8c811922072438a87af049a02fc073802d02624174190424d8206320c0028c950a6e15444118c968483040c6418101005e006c0108027005a300c12282470bce2ada0cec475185504be01080270262030c06880c108de3262005c00b191200b40978241019e3234161819d0bae091a120cc910482001464a80e700ba32040978d710e561e8c7cc800b1912072c2718103190603fc637802d1f62304c0068c8b07de0b1c2eb824d0d6a0caa120c005192a039c02e8c81025e35c439587a31f32002c64481cb09c631bc1208fb11826316a120c1031906040460180cf191a0b0c8dd85d7033904be0058c89064a3234067830700ba32040e5802d049230ec122400b80ba32040978251191a001464a8241193e176413a805d1902072c2718c6f01ce06740058fb084eb001464a805d1902039c1608c8b19220c441c78d7084830944646805d1902072c0028c9509c631bc07382c504ea09040b8c103190600bc016806700d2322c0b88c96848304bc7d841818c3a2aea0b8c4770c3a09fc0c0841c820709040b88c9f0206322402e8c81038601940028c9518de039c010802702620b1413a83790182037c0718c851932052422c812f0ed90de60b88c9f00ba32040e18065000a3254637845508ee11f438a8c97193a1e8c1d084e307d10906646810318e505c60818c8918ea090405f8005192a040c64485d900ba32040e180e702620b046458c91040a30dc1b48311119e135c7dd8c9d0e963e4473881708483001464a81031912176402e8c81048204bc0ce424180ba32040818c89000a325423381c318de019480c41e18482004c1f5419d800a325402e8c8101ce00840138131018603440608c9908de11ac64e881b192d040e0168103033a033c7588c8c833b040c0f0802d06f20b1c1618c8b192232340ce83f886f3040c6b241e1800a325401080270262119c2328459193e327464c82cb20822ee2081cc6d0bae32442f385ed06f2001464a8c9f08ce01740b081031902070c0328c6f01ce00bc00d8021004e00b46018fb109ae137c64d81e1191a380417b8ab706563b7c83c41e180ba32042eb8c910bda327c2f38379000a325423381c318de01947e387dd07f2322c280836703c24522280c05d190201940e180e718de3f1c3c58feb1f22247c1c0816b190a0e1c82a43f980ba320403281c301ce31bc7e3878b1fd63e4485483691dc2063448f838703ee32121bcc005192a327c233805d1902070c0328c6f01ce00bc0168307064a32340678245226a3fac7e380bf19163e443ee836902e214dc7cd841d192e182c325432f88da3262002c05d1902001419785f106f10e2602e8c81004e04c41c44379805e0de41f9438981c63244810831119110de6002830700ba320401680bf049a0cbe644812f86223242002c00508f2327402e8c8108aa072c2368c9901a2039c6378473192e01a47d884dd1936135c3b6814d20b6323a002c005191a00bc1f98251065d00160028c99005e0fcc1f88021004e04c41c480e3187e40bc61a4005805e0fcc2eb83f100ba31bc0688501193a13ac1fc812f1fa2)) (q (ReplayFast.packedGroup 6 0x2e02c80c3000a04c419284d70266037c64281550f3207fc0058c1f02b6056464d8c8909e2324464a81bf057643ca005c00b191207fc0aa80590266037c64280c3192206fc15d87e100ce052c64541ff80b23094099414b801632241278c8700b204cc06f8c8501c6326406180ad0262409464988090cce1bf464f87bf18d6052c70b8c9a82e316542be400b82e20c1c0aa878300b204cc06f8c8504820c746148c91191e0e2c005836707020afc2f68c9e8017016409980df190a05c4648800b191640b4622417182660c9402c81ff1912090435b817083ff016409980df190a0c940ff8c9509fa32740e080e31932116c2788c9b0b3205540618ad711da08e43f041ff82aa1e64099832509ae41fc63d417182aa1e6402c8133064a135c0568c030482175c47984f9192a30941f6415580b204cc1928c0302aa322412086b702e2326c2748f6d1c02016409980e31932037c642832502e2326c2768c9d0b2a0554644874101860c740ac8c291922323c1c581ec82e30c9402c813302aa322412086b70dea037c64280c30152029c0028c0302b605c44048c8719263ddc10383230ffd05563e787b50dea016409980df190a038c64c832509ae030c1278253190e323c0a58c9b02b6166460e88090a4a00d464984af204a174c6458ffd056a325422c8c4b0f39052e02c813301be32140718c99064a13b44128c9c826732346398c8d000a04c409c831d0499040e20f908280bb17ac81f405980b231cc02c805d05560b2c64f8103193211740998c9504aa321c2ba814b0bae19220a5c059019e017415582cb193e0b1c6458103193204cc64a8255190e0b3422e806704b2323c0a586c30c0e18cc33941338206326402e82c719160b2c64f80bf00b2033c7a185f11926396c1978c96820701646018103192a17c4754900f075e2d2487c8bf721f60932081c05d058e322c0338c910596327c1558059019e119c0818133192e30241d2842d1dde182465683db135a01447e38c871fee3b1a099c05d058e322c1658c9f0206119c02c81330ebe321a099c20702a9040e081805d0596327c05f805904aa09646438c8f02661b0c6e8848e820701741658c9f058e322c0338c91055601642f3824303fe325c1028c93073a040a102cbed181107fe64f8c8b00ce0e84081c5d708ce033c00281311806095412c8c87191e0554649895507d6326c7d181031f4a0724640415580a238ca02ec05500b2033c098805d19323e7c64b806902aa325422f83a104aa09643328c87191e327c850911b063a0acc2eb8c91190207247d28fa307d5055602e8c9900aa04c423680c1005617c4807405d80b2017464a845902aa175c2f68c9f0566095464385750c910556403805880bb17c410885f1026211ec4404059991a01646108c9900ba322416185f104e901766108c99191a016402b813102aa017422e8457193e325c16280710181017664681ff00ba322c15a8c211932034410280671f4a3ee445d8307000a04c46488311183508161298c8f189632320aac05d19160ad46108c9901a2323402c81ff08aa11e4239847b193a325c64f8b430c16019c430405d84a6323c1278c87184232640688c8d00b2015c098902f040a11e4239847b0722327464b8c9f190a324403482bd1fe901663388155192a07fc0988c9901a2116402c8c9720223e8c3dc805d191601bc8108c8909063ffc812838880bb097402c8c97192a32640aa813105723224759805d204218a447c8c9e857307fc15a8ee504a6312c647405982aa04c40389021191232541278c8700b20b847188f3c80b3199c64f8c990cda300c366824f190e08146458821193a116406881ff026249ec649839d196601647e88c47062508161608cf082ab32540ff845505721b2c18783830cce19c464f8c99040a322494085ff02aa325c23a887882ab034409890111f461ee480484831926107c1eb84c50ace326c0fc8155190908161408455049e321c1488c8b10420814173438385c20c3e0ff8667193e19c464c80d123b211540028131070632241878c8704ae323c1c88c85192207840df9135183e3184645438388aa0af41298c8f0722321464881bf1dca325c23a8c9d104a404c3de430fa17617fc11642e791523274305830e8573300c86741ff989a0ae40ff8c8907060b0417382910713093c643438381a20ae43338c9f03fe32242ec8c950bae396c64b846300d20af464582050c160cbc64983a31de20fd459e80bf23b2327478582810c4a193467f8ff71936232c675432f88c6301215cc1ff1912175c333867105ba0b8464f8c99057a176464a80d1026231ac1c382b91cb611e464b8c9d00d232440e687110e2a1e243c683830c8e3b441b3860917d6322a15cc057018200ac1f941ff989a175c8618c8b0262199c64f82b9058622041978c9508aa03444108c9d08ea325c1d090bb190e00ec161824703fe44448618c031d2a303412b8c81191e3a9c8dd88ff19050cbe1618275065d0de67b6824686430c840c14325800a1d8a16fc459202909d613a847b042308443894275848204c4440400b82b203341838005026209d464682c30016323c4838c6b193e03be12b8c870bda42ea005c275191a0b0c15b806702b230a4066830700aa04c418e81e1190232640058ebf01de3b3c036904b101e3552005c0e30586) (q (ReplayFast.packedGroup 6 0xf2466149b583ae061a4d6ca930dbe2a0a4d5c6df171126a61ad8d368b131acc1d1858907e511460398450930f277c08389888a7f032c29f49758b460c524aec47708292566017801f023d255659e8d9a8eb7059c70a8f410eb51cf62858b410a111cee02890048a7f108c22b8f10832f065c39e873b0ee63d3c29f83009297338c7ae45e1929617840848107154d252e4d5895d021a25da49ed27d1e8a060a121c2ed048524b61118750924f0c6c284491f8946160485e86b31872141a48dc6ad23d2142215bc2bb056e393a48ac95113be07944f744bb897644143724303a20a0c0a487c85b09da30e473b49078c9e44ca47fc68d0d0e1a4c4dc45898b123e3a0c4c1890ab520269238f468f1b06ec404462f8c5e1e32157c2f7055d15ee0dd857a91f31a6c93648f780ce483a479c1d303f51946315865091db02ec93b48e588be35a2467c4210809230e22c90a68fab15943ea48bb818a431a45bc2e121550d463158350915318dc5a948818abe372a188c1a706210c4e0cf83128c1f1acc30748758c56471a0c5c1d50315218e06e8fc88aff128c2bf48618c6e25a242cc6332355208e2b08acc8a2b450428a48218676497a40dc58720a516d617a85b4901f036469a42118aa20842406c04d1ec120260639258900f070c8dc480180960e9421b83da8fff154478247dd859218746c947cf8d1643ba3b6c59f0a261db23d7c5810abe43648d08dca8f57158c46147a18c6e337a3c6c91d02511e2e2cf85a717a51e2632a89028f0f161461145f98c6e0b842fc8b528edb1db479647838b3e0c523bec3bd23461db687b87c68ec712748f69036841b08342e58d128ebf043425d475b821a065a3a8c5c110ea1b923a7cac902711b6606085850cba1b643658d448db3155434586d88b07160c341474b8d6a0ca239cc93d0a2a2dca396c56509991ca602792528e3316a48f94713a4920eb2387c50901e21fea0afc12702bd1b9617683028d8b088c8e783048d6f0fe47ab467f9bde05246c046539c9e0da472f464d947a1b7c52543a9893637f4266804f07b600bc1d483a30a0614240ec81391d9a21a2317c62f1dd10fbe1f786d4825f18b4097464b85de2032324c4590905191602183c3228e01f2314d2010b81186e11287e51eca1df42e046198a22468a2fcc22d046218dc7f845f589da2f422f9c1150992489a2f8c1bd03d117b60a990868afb054c769457b82a224b22bac4ed22a5154e8fe85bb1e6e007408b453b8b3e1a9433f4501957a362a1fcc5ed21190fbe1ca83931ab61b4a0c4c1830312075c2aa43e780ee36721e8c3ad07e10e3e54a8a8b077a2a321c5c959071604240868974871726a40838aa48713036404b438388a6158420e844a8703193c481436d88ca164426d83e90d8a149204ec79b0dee0fa404e805e865f11ac20a432582a6421c7c08ed2864703ac38c432188c23c9a0fcc0a7016207e218fc6370e990c4e07981cf03090c4606c830f808e024a0afc1070672057c396886285cf088c8f742cb8c9e1c92163c62f1aed0af615e8255049e37b215ecde104a2377a15cc63710b10ad62b291e6855f328474a80f921860cc213ac653214909361e88e848487088c41642418c7a0aa211cc46b0862106211ac07108ea4142108c1d72509083e0eb8f7281df3354077814f02ae33d2102c699196107fe170839283c336544da41b185da08941b68263223e064c1814159821a338c25d41558c761752088c71b0221052e28991a2826718c413886268263037404840ef82ba2efa051c45b039a1f8202cc45b0196108c29c816d0e723e543d787050806001c03e400b81aa4372004c62f198100160028d470012321400280a300b2029c0988c910562313c15f8c8d1932327c09981e101de323a004c00500b2037c1578c8c800b002c64682511912002c646800500122d22005c00500b202b40988c6b18f500261038059015a091c48d85ed0e1e3252002c00b190201640618c910392002464680df190a05240028c890622093c0a58c86800b00246468005192204ce7bb8c87007601640058c8101be32140a480e31932072406191351916304c37c8c708013001412a82510012321c1038c88801301640568251048a3222002cc9100b202a400281331912055403380691916325c107800919263e246438c55000a019c645820f00d2325c02c80a91f12321c629805901be08d4642400982aa00240008307001632040e480590186056464680df190a05247c1805e82b305540328c8300d2325c0338c8b00120c1c0058c8103920164002813102b23dbc6428149071a04ac7ed8729031a1e2c190415982b21e641078059015a430c38981fe82b301640578c030f6a09648618c8f0bce1ae418c86951dda154c20f8b4082ab0c1c0058c810392016406180ad0fc23e943a08fa31f3206c40aa8159191a324c12a8c87123642840ffcc950bae0b7a0d8c00b1902072402c80c3000a04c464c8f6f01c632146468e9f071a247c6418c191295056602c80a9014e00146018155191a09646478319063e2d2410387fe82ab01640058c81060e037c0d88c8482670c1c0058c811922072402c80c30266093c1288c87191a052e0a587e10eda1bd4864414b80b2002c64080c300ce0024645812b204a3c4c64986fb101104ce0058c8100b2052464280df18e9) (ReplayFast.packedGroup 6 0x8f443f92791a750fbe19d8697002a247424c860d07de14ee4d58b2e87df26b432682250c060fba28fc2ed172a14ec5bf43ef85da150436f89890a3e0fba2a0cb95132e167c43c453b954a1de429d4499960610be36f8b0c87df1254085830323c10cee100801711f6005431a833b228610bc28e88fd07dd10be00b91430c6a23bc1f7c501091a0b943988672867722ac19d842f11ea150421788f506760fbc41d86db149612645494541973e294454d86d9044a18a21f7ca9511120d3c4a5433b802a23ec31a85690d9a10bc47a833b173e294454d82250a6a08b462b433b8c6a15a43668681112a1b6c00b88ef14962a4c11282ed067613942b9833307dd0cee351833b177d13965ca878915ad1266112810d0a823d72217c201002a23ec24c824111ea10bc4554499802e21b48a18501091a1ff2217c42f13ee2a6c086894b066607fa217c8a3092a10bc41d86db172e2a4c272810d15ae252c35a8333093110be17086350c9e1b9433986cd085e2584310483b8db627ba3fecda70e6319543034241923a1a040128241106e0824398875b95761b4a398c91d0dcb1a046cc467790ea181a314c9c30dc915063e387cb0fd21de43144499802e23bc1f744918ae21cc21a4c34903ba1d6a145c28b21e1005600b8a670d561ff43f3801516d62d8c46d8b0516be2d9c248860b159d124624a88df0a82168435392710931005653387fd0fce12445b88b0716ea2de42d0883b10ba240c301856d0c7e2ddc29e8677002920ee56887f3a3622a32248c01714ce1ff43f3924f0d560f5c41d87f3108e23a4248860b86b20fba248c0170fe6211c5c785a10d5623a41de869715aa180c5c685bf047a347424884930fc63d2c5be87ef1ce6140418a80ad0c1626e47284847877a1bcc4238add06b23d8c28781ff230e08845274847892a16fc423483b97162c3c5ce8495080220ec2b691af0b461fe429e911315b120ee43d885d17362b643fcc5a30ff11ff63fe883a91c343d411082d305170a2c3f648df8c062da241dcb290dbe2d923fec83b10c91fe617786a70ffa3a3c3fc926090cb2cac36f8b729077299c30687e70fe620ec5978b8f077a21943f68779154a2a4241dc3bd0de62cdc41d88478c062e8241dc99b06a634743f587ed0f921de41808a988fe72c2c3798b128fcf1aac6cc460d96661b7c5c945dba17e20ec1a8454185da2a2a24cc7fd0dde1fe43f1929121e20974131821b116e29121dfc6db16c90ee636d8b8884032d045bd4015802e2de42d0840111c2237c31f8657108e18341dc83bf0ff21f9c3f98e930bb6177410088e7092e12645b780150a021e8c05583e908ca15040b387b313d1239e473853c96831b6c5b945bf8b3e0bbc35385be94cf01d430348478802211a47dc8fb16721b6c59849618d12366247dc6df0dba2e6247ac88f162923ae00b83ee91cf1ff42b682ef10ba2b42379c3bd08021bcc93c884691bb0ccc6748a94916700b493448ab97121b6c5c848a3973e225636d8b92911f1b6c586487982161d42099c27123e204ca375cb7b0dd62e7a42ac5c90d29212651e8961145207744e0477f8d2a0c2e00b830a8db31dfc5bd441188221b62421c2110c4120ee2db8fc290732d245a04601802e3cf4327862b1b320e5c3398689058e3b722c9c65b10f11436078813a80af299c09d4055873a0f0a029c2ed0ae5008e86081288043348c1278d1a802f223c7568055002e215447586010ada164c011887b2382199445988a311e9005e421801706b2015c02988eb0c022154455856d0a1a237445988951076128c90388e6802f005c7eb80209067157c70940b79b1e34e2054c157029e33ca010c839016e02a402981fb109220cc5a68ccb0042093c6f5483391d620e4419852319fa1ab447d4c35849e35fa010c01700423534421836497ff0cc4349850891e314dc0b648d58c76337a25cc1271ad50c0608584b90601090604782408f9f026c02f402380ae015402987cf1c19005e46a8bff11aa22541a3889500aa015c00b80230c06181447a823111e232fc111866718691e2e3c58e3a9087210c42a4c359c76386c3c5c5d91c8916962d2878a985b1f8c3f687810ece1de40d84c2b8d2a0dbc8ce4c29a48e0fba612c2ef05da29ca611c575228930862b384d498331ad460c4c1f9f420c5a60dc5890a1114062808724983336640944c1788462012606cbf504c62c824d2c96d1349302e036915685171d9c1454be7835e04a47b94bc997ce39e45e44a058ebe04341814489940a0034244478588ae108c2408fd500fd0e1676f84d282df07141c283690f0a3e440b744ab8d2a0f9e25584a9006501de03b83e7194e109c6d14c0988ba121a602c14f1bf1251623b89449807230c683826697db01bc8914bd380ca3f4a5dfcf670d8129262f483309103152c440495592aa3c02514ca4912c228a450c815f13812ee622e916a976f3e340024b538da6356c36a4b4989ae26545cc851913392d0e47290311db52d064ca8b86889f113c7578448959b16ac3034ab788ee24322fec3d10bf92a9e90c868f01912a961a38d6093bb25444ee82ed06924422496c59f12592a16111861094b7059c3ad8e150b222a143b749c3a20a3d7248dc1df0a3e35e21e4c96b07922a4a1d4c60507510f2628f8a8c87531ab424d85292422246c69b91e90752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc73c8b370f8e20ec3f4882b1479021e00a88fb0d2e021c2878ef90c060ccc100862f0dbe2e4c5ca89ef15260434362420191f6021c2878ef90666180c36f8b93167e0e143f587ed0f921de45498301132d021e47d8697002a021c31786df17262a4c91b88470dc22a4c35582010f8e1fa46cc9173172d211e5bf8493044636d2370c5810ac2241c25186e084032a4c5c492371eb9021e47d80150dbe2e4c5498b65167e08040438a6f0b0227bc91b885d0ebe2b5c3e5877922bd021e5b28b93010e2e2441d89a5230d08065bf91a30f8e1fa468e82009077193c13885db23811eae31587aa870b2cfc68e8b94810f021c5b24017802e0e12406c01717d91ff600b8c0a8957005c25543e7802e0f9a3f9c01718511f0600b880c8f67005c5a94781802e35ba2f9c0170be508d600b82348b67005c2d9476d802e3cfa13ac01704e9140600b85008ecf005c7cf4731802e3e22007c017001d0b6600b82d88dd7005c6e746e5802e3e7236cc01724ad1aa600b8ddc8c27005c7ac4611802e362a300c0171ab515fe00b857e8b7f005c45e4543802e27422a0c0170f6514ee00b85428a23005c91a44e5802e492a25dc0171e65114600b902e87df005c83243bb802e370a1c7c0171a950dde00b8cf88693005c79e40c1802e0302019c0170065090600b8ede8363193c13881b0844b18fc392420180ea2e520dbc64f1b6e09c43488689217e0ddc10886d08363176c368417b821a04244b54087972e1bcc5c44015802a021c0db817b16ea0d24546860316ee167c11182ed0a5a18420bdc087044a005410081b10ac21f9c2728201002a06c42b08349010e05ec3f38603044a124c1dd851109760e3c12041b18402021c0bd822506920fbc30184510676147c25d81b115a62e148d88a8e836314ec4f98a9715b604340d8453b8d4a167c249853b05da088c7d6453b8b3e286453890f505de3df228fc9ef172e2e545258a93185a43d2228c087044a180c1f7820108a213964f58b8516c20ef48cd8a8e88a3124c1f7808702f608041a483bb0a2212ec2288ba116d22b6c2d083bd05de2eba25dc52d1ec511461c7820087772e5c5b283bb1ec6143c8ee43ef810e1a5c8604241952e27cc1208b68871f124c1a4859f0d4a0e3c176889d11260ef4567438f86920e3c2df8a7087772dfc59f8ad7172a124c2df42018402021a0d8c3371d2105ee4328015010e06dc3068349010e05ec25d80150692021c30681b10ac21f9c1f7817a8363089400a86010c1a0d2400a8087077605ec0d886030976144424986350d2e1b7c59b8b350b4246dc1db8541147a098c11090f50fc61fb43fb87670c260a341fd845083630d24043860d077606c40bd43ef8a22124c36f83ef165105ee301817a877718341a48225002a021c272860302f60eec25dc6df16590eee28886df1652277c5418241877a043411184ba82f705ec5984225810e00542b1887d20ed080629d8348836f16048a241b18dbe2ca45968b37229a0eea0bdcb7f1526124c28f4087840200540bd8561010e180400a817b010e139447d8349114606dc5c38b99174a27dc54d810d1d2239fc19987c70f821f2c39a87810ef206c40ff8a50836f1b6c5bf8b971526124c35085a105da48dc40587c9199d021e00b88fb02f618d400a85611dd6334411285811ee2140443d840b1cb612340f880871ed6436439481b6844b00540bd85610c6a1b3430c82410692450c29588a30d521b6c5d28a9b044a2942354cb9714962a4c112c263044a31945e28c568c03160443d85c689cb193c4b082c682f7080400a817b08231acc2c086d482f705ec1a49143114610445b68b8707762e92208c6db16ca2cfc5bf8b970eda124c0a586a10b4213943e082ef0ddd05ee0bd88fb07ae0054327862b1162241c20891430a56228c300860b0db21b6c5b686eb14a21aa44fb46d996ca2cfc4f78a4b0d5301e4670460ba1ce025c06d86728c0322c43278da717ae18020bdc0150ac6182c25186b30b0221ec42e817b0d0604e442d460b802e005447d86190ac60d248a188a30c161ad442e89030f0e161c44887b28c171b645c38ba50c162b7c24985a10f920bbc354880a8db31b6c59f8b7f172e2b5c91484930b420bbc44946198ac61b948604411802e02fc05780bd0821182e5b68b870c322e622e3c6b3121e247a2a0c5611df514ee5c0852d1332237477c43efa3ba2cda1a4c01511ea0d242b091e6869323d400a8b07161e2c1453c8223161a0ef42e387e30fd61fbc3e486191612160442e8ac1238221ec31f878316210cee31e9076802b005c00a863506760d24947864d061a180c1f7853b16e22dd44f48ad116ee150424b8b6f0a02123417286730c9e1fcc5bc453b87de005419d83490c9a14ec30543ef87de2c1a326c3591ea2240a29dd28f0c0614ec4f68a91171a088c086859f0ea114ee947853b092a19342a08a97172a0cdc0868a5b129514ee9478ad70a76275a326c9cd113a27ca305d28f17162a544f888890c160d344cc460b9296296c5c9453b923625ea1f7c01706761aac1a488c5161e2c2c3018495162229e444e860b15810d2619d86ab06922c1c5ba8b2b151a0bb41118347105a36645bc434987de126429d864d0db21b7c5498349132d1b664e689dd13dd193659889df12362622314c6df13dd15062cf82ef0d4e) (ReplayFast.packedGroup 6 0xa8a251c6990b56250a245c6bb199910be8d482a488530f5437543a98b5a25521a5c48d09160302117c031003e08ba1a0c8e308ea0cb20bbc1ef0ac605dc429433d8946160a10bc2170c490cb624e855f031203cc2ad4303994205fc44542fb8d361a5217cc2f9178d0b6602382a882930a8c0a482a4856b4744267424390ba11f448141e388523f120d9c2f319422f44198419b88fa0b620cbc2b10145050e078832c824f124c0868303096d04262a18694811f050c8ff4023811e15a40d9401594ce008c326801514ce008c08481271eae065c330874c832f1aac6cc8f5706961b547aa869b02be14a455e887d0cce0e5c1c7819705f620220cbc2a90bf220440288e0a82bf366436a83bd1dfa075c8008b50824f005453382b5002a299c01186ab0212057c186878711460d2424e8629024e08b434d81970c0617f47a583411275065e35588a30abe127434d86030d8624f48b8415f8c52049c53386ab004608b41868109002a1a6c0af8d370c06126c1d4850106663d2c0f18565015617f40c38549032e10bc455887f067a090c0b386f300f236ec6dc819b047a2892217cb0f149a2e2c4f88a9500f2059c0cd4197802a299c301852910ea2b620afc629024e0424533860d0c0621e428f81970bfa0cf40af842e832f065c4eb415fa362057c5c246298fce299a25ec4971d1d049e011830d14ce1aac00a869b0c6e0b843f381270936140405689b9116e0a947848149809208c2093ca67002a008c18f82b502121f9c927869b1ab20b843558127115222dc476827f13720074016907b097a024c09e80d901ba0522093c01514ce0424301831f0c1a21e43f382b50c52493c10d90f9220e04f4093819705de10bc19b82ff0eee1cfc2fe815f03be041c7b48b7c885f2a3c548896b249a20aa0cbca7115aa25ec3d5810702ce0d040ef819683c742cc13e4109802a299c43e8cde8047299c35580150d3604241a5802305e621747ab80751b32078c1ad842f0936487a217c2f30d561a6c952849d23b63cdc09d833123760caa1adc2f31501078e17986370f420dc41b9874d218606c68be83308047299c35580151ff614a453386ab002a06c434d81090abe35643b1802310363fec09f860d0a1e078a19ec9d7139a46c44fa41b194ce00544d481b10212299c3558015045a3fec2878c23004618340f1c849085e07dc1ad833d0442378c48a81e30f01183656c899913e22e4c54a815f170106c65338015135206c224cc3ad1e0d06c653386ab02120d2c00a860304961a6c6ac85650362493c3d081f7228a3fec1ad9153098e049c681889d1311049e09389ec885f2b1c44989de8213299c30684990fce180c2178b031506042459b898905da0d34416442f885e1b7c5258b9511c22e5a121ca190486293a314cb65172a2e2456b8b7f172e100424b87f88933005453387a10c1a180c24c8629112a1b7c5ca89970ea22a4a455ca79158246c458948a38b0e451244ecc23067a1b7c3c047518446167c3a8489595062cd44c3892c91272cb45418b3102be262243cc879158118a631489de90ff2a441218b8e90f32c245858a791622125c44e487595822b6c538859f05da2a12437c6b510ba21bc48148438c9e18ac1658d9920b21a34344884306e521be9188e94824f279c4f989d713ea27ac4a88401024e08f46c248658db6265a42dc6db16fd1246315864f0d6216c42488874908f098c8b2483b85d615ca011c7a10d36159c011415f83be14640af482b82ce4a1a3a8c1070ea110a60b384288fdb1f8c3fb92908f8f27dc4a8852313dd0cf61a38a71067a25aa3d5cad30ade2b523c0c99716fe2b5c0ee88ac8b8f16042e3437b962a2ce41bd8ade8ef3074409f47698ace07c40f78769033e45bc1b983750d1a203436947699bfa133c34583bc8ebf07c40f78efd101a05f41ba473790de37ac0a78d5c8de7087c1108a948a2b14e45a141498bfa152428a814f029238247038e0e8a932d9c5678a8b23622daa28ac5490a2917f64cc896b12f646c44cd454982b6358c12a8d5c8a2b36ac6d084211b490f261e485150846108466b45159d6a109c66c43c999b63aec2128eb686830d341a08a7086b31b5492286d28507134c610849b0a6504261118a82810f1a3c34985fc802b0054043924714ce1aac3c083591b3204245ba8a8d15a246c45bc4109810e00549238a671eae45147aa86ab1b3205d43c0835900ea42341a5869702121b841e4822d16a2075c918834905f60e5c2c081db071e1454296828314510f269238f57228a1e047aa86ab1b3205d408d834b06b21a5c1c38367050218dc6ac82e120023bd40e98377071e030c45485f90d86441c00f805120de0e0c2b585810a9214546a08d391a1233ec0e187688213046c1e489cd12d629c454b8109047a1b0c6974175a48e15040f7900102e91b860bd91c48d8b161436b45c3a48e48542809247072e48542e181ef1676171630886d28b87491c1cb921503de18441de92750dae1a2423786510b850ef691186d4870b1b6c5494301a2421b4a17dc737030a0bec90f4087810e2192100c0db012d021e00a808716662cc447d869725162a0c1008b290c5e180c4ef8b35021a088c74987eb0fda1f243bc917484030ef410089df0ebe1f1c3f482230b8a19ec50242018d2e18bc10087ab1fb9080659483bd165e)) (q (ReplayFast.packedGroup 6 0x24b2146c849051a0b3419c82f10db617fc17284d90d7e0a3c52546bf8db63b5c45f8500851f087c93387750ea61cd4544828f047a44dc03c8bb489b31b6c4b788a50a010bc63d88385051a0b3410f82d50db62b844ec85ff00f21dcc4b2828e85ab1a8c40f92668543193c656428d90921b6c525828d0bfe0e1435f86db0a1e087c5b28b9515ae27bc150823d24ce0bac5cb87750ee2168c3a987f510420c5c91782f104b608fc2ef814f0392190426c82d50f390a3614687b18db6292a3b0c6db14450a362ff8385043e1b6c3b98bbf0d8220643b08f6524ce484c57089d915860ba403c828d06e11dce34f86a315ed0a860978949076e11fc4f282a11c461ec4082877322b927d62d1901a92cf0d5c1a7896693e718ec1544121a3fa04824f8c4a71161177632785dd074a3762458c6b31161177632785dd1bb1279e32789e6861f103c18780ad04fd06c60d8837293db30e419849eba1860dc24f3cdd90c5a279433991d9121927963328eef1bb1278e5ef8bba93c332b46ec8277017e2432425c6db109512ae37584aa93bf235c872498f931e0cc24e2c5cb10d1086634a82190481270e2b58d82936f02ac91c49b1936210044d145078e1a45f428349af88e211bc36b46c5869220a4362499f8cce1b5a4c2c56120e51b764c486dd13391fb63f690f093071b6c4e24965a3f21b024a9cf0918ed246e88883968f0718dc48d4225844a1e0a4a4c62b21c12446353823d1c9243d243ed0b30eb5148e4a9852310f921e648889fd092e27fa28bc51710f1244624a84931411145e29185171305005e4888016921746645e548498db62eb23fbc6c110321f9411090f521e22122109c249226a084c1a8451b921643c43f187f70a3626144b2899f221a26ba28dc9c30a36296458e910d17a9242e5ee851b136d234677e86d4911b252443888d3111a242c468892e93bb433436a49d1946a1b4a4e7c5331c45263e27b86d48d07161c3414131a272011c0988091089202bc8c7498d976e3462492c6cf1f86188232ec415231219722eecfc30dad171e2cf85dc83cb157c2e341dd83ca07745084557931e24944f243df974a2db42008b9080ef0f7c0a28076895313244ac897a8827143c7ef883884c309841f3855682fb05f42b184a90826156a48bce7d0b81103e91e82a2831317cc2af89170312103c895492583be07745aa421787e6249472d80bf042d245e017855f0826062232ec65d0dad15fe359865d122d0cf619e898d0afd270e28d85231755123624680d9089526b62e98606935726ac283482f80622f7a335c6db14c9106e335802f083514c6682824f105d0f7e1ef85311a8523e62d888f8935702f475243dd805e0f724d4c6330ba9269e2658d82933318cc2d785d4931b103c060415d8cda1d320a6c14d1cd2053c6c0414d82ba05346c34987930e093c1288e36930f397412a8e2492f7013c1ee40b792f6094405b497b9a5e05146c342879c3633141438e4e8913072424443d18bde0f424b0c0ad017607d212bc25904ae094c70c4845908a43c24abc039006e00120f6c0cd03d91dae31c876a929b1bac2a18868802f37fc65783cf0aca18e45f891390092005c91d8091015e037420e8f2e929710842138ce4927b168c737492d8baa1a3c268491f80de01ac153491d8c6e01bc4a648998c76226248dd0af077648ac06049158d1a1d6a488c3cf10650ce650e86dd0672148c59848238c720f2c41148758446472219cc33910e90cfe17f86790d810ce619f86bd0686465c35186c110323d944f083391439243e888908d0ce523d608a81130dd523ce888824b211a2ef219fc6dd0d7a23d419f92170d461b0440c8f6511e5192e2d1864a91eb0cfc35186c110323d9435e919723ca088c8d948f38db62d6c8cb88f313151b860bd86e11399023e06a808e91e70bac94d486b8db62aca196d1c3065908fe2d18643047d05ce09e813f01f605ca146c25d05190d061a09169131a2d3a309c0bf0c250ea62d483a881af035c60445898b121d920b8c45b02e10ec623a83b083d703540f5451f8986147a19cc33910d523a62b18e108fab038447945f3893e1f520d4c1a9098e046a260c4c10be5058e032816291cf00bc71648e185662ee2309c0b50c25237e05d8dac91bb032c74641478072051a191c157064515360698c14801707040054171838205c21d8c3b10a9901660e3805883d707040f548c5a48e3d6a36cd2470db10d064f1895703ca282a196d14b139d021e345808682430cb420b80bd02420d020bbc0ab02ed22f609f81d1072922c64888694914722c44518ae69163147428b8ae4915b162c80648ab8d461a7c57e48a38a262baa2acc17f113a15643498a80913b05fc2ad442f8c6e10bc45b4895820e36fa29dc60f0a0202ac0f8853a91272af40c242f9a35a0be2429c69f10a5222e55f89a690ff00bc25287fa90fb14845004879963a146c4c248758dba2b2a423c2ef108d214e35086a315d9212636d8bf890570b842e1481b885e0a8a408c6db15691fe606c82a48f570d843f947818c7a1daa3b1c0dd05491d4607885e88e7f02ec91046f38d421a7c55546c38d421a7c36e8b468cc3314472586d08587430c1614629926a0462312c6b514922172306c0330dd62fda2fec4a70915160e32c89028a93160462f451f81ee2fea161c2470586) (ReplayFast.packedGroup 6 0xe040ba863f0f1228d40bb8419044a09742a081ef1e71097612e822305f21b6c1a882ed119909764398a9910820972112c155051505de0bb85630a82226c44841b58d7a06d4110c2e1106906d60a581b50c9e1954131822505b604a416a822085b7193c1784263836a193c0aa814b0252196413d865705de08963278129061a195c35e8177044a18420dac1550296098c0da42d58252088c36d892305b620b457c851b05a90bc609480610d7a0d8429d42ef88320a2e36d89a514c22ecc5f28bf5181a38aa112c34903e20e62110c85318661d8436d8a7f156a309411241b58252018435e883500ea1b4c39286d7059a1a0434e856d05e206d411082230db6248c1a882da84432a642d08221142e285450d8a1f14420bbc25e422184420a2c28942f182ee158c362426382961af43158619106a1b4c82c88430d12249441785da8297052c454826310ba090c2c185dd2001098e35e82f10295084e135900124660e3c32b89af1b4d052e109814b06060e043c4885d0ada240c31f826304461b6c18a83510cf619f41768b1716460c5c29e8b1e86a34a342b98bf8862f12ac3c48381163a1a8428b87f6862b28dc0298a6284c72a643b082210fda1b6c1318a7e86071e241c0885d12061ad492e8e9505e632841ad82af13d618449189125030a0c0c364854885f30be4416884505da28ca17cca3900a629aa12ec7ed108a098c53d840114f9052e109814b05f2088c36d8923105a15cc17f87750fd21cd42e0859d062a01d42488bb5141a0d4403c825d223d0c5616d831514c50be6109814b0ec21b6c53f8a73184a1a8c1128075156908962cf90f5047a24443f1877b0fde1bbc18b822509c22aa20a5c14b10862d440b080750d7a1dc442982230db60b6c30d88190d820be43b9849121e246c43f18b4b15e23d3c7718ae089232be441d8bf885f3242c8d888a285b728ac8d88a648297210c35e8a9916a205843b8814b0ee61d8441f87e30db63d3c54e8aa921fe2aba0a5c761107e1fac36d87c9153a2aa40a58aa08427055410982db070221ac36d8a61134a2ecc5058b21092229b216dc85d12061ad435e8e9505e63284918869b1116046c4448c270a5e13b416d83308427055417c815504261b6c53089a51766282c3358491981a1b0a109c1550c9e18ac30586db14c226945d98a0b00f2084c18ac2cb0921084e57a8213062a2fca17cc6bd108601d45a888ab0ee206d43b982f8836b22ac43586db17ea2bd45f98be517b219ac17585a303691dce34d924702fe157c362883485f30be436088191eca1b6c33547718d661eaa361c07920ad1afe35e86068cd7269455991c915e919763368cde8c97492446446418d861b0226cc0cb0f0912f620084bc82ab055435e88fa861f011c18741e583ca160444044a3a13604bc251862c882714cc71a428f892639ba146c68f11ea472a11fc1d9110d055611f86bd09b2143c0aa834517fa26542b384131bfa044c3164155847e240c26c850f051a0554333864082ab17fc31988b7200222a414781548c8317fc11f84d90a1e0a3434c86bd068a2ff44ca83430f5e122c1c98e0b072e0ccc08281db0f8e1b6c5c48b0d1b7e2a4a245c49b079a122c316c3d5079a253226cc23f0bbe1362193c1d1064d177e333890289b317fc26c4121824220ca2eec1d3071d13661c9823f09b2090c42e86b50b0618cc34c874d072e234424d91bb130e17742768e3d135109fe24d8dfd056a09fa2eec4c51b050d0e4378ca084ff47f4245811682ab09fc1a1868902aa203c80045c3926217a4193427f96b240044b0827e89b31af411f853516b2160c12389868957160442e43439d2a09bc31d82af24ba0bcc34c82c303620cc425580810fb24002146c381047d09f635a88ea847f08fc4b38343047f08fc90b823f051a0ce434c863316b233b413e82e10b8622da13ec28d09b21a6411f863319da2e9c5ac812904fa1b6c5398af915c22bc4515910f15850a362ee823f0ac60814146823e8bbb1774097452191da09ea26cc23f242e08fc5ac84d90a420ce417088b71132170e47685c304fd148609788990bb9136634c823f051a0ce43198ced02520c342ff83850a42136435e91430a020b9490a44d98d461b0416a88190db629545318a5d09b228da290c23f051a0e143358d1505a90a363198699025e0a3467689e689b31254325428d8b5604bc316869919da193c4f286211b4e393432e423f851a259c11f428d868608fe146823f16810c5611e8cbc847f0c54146823f0d7a2ae2244c10d09110c5618a823f091204344eb448990be45dc3604315986608fe146823f0d46136436088190f860c5409783b71e5a39e436d8aa9120e2aba18ac28d0bfe08fc26c86331532204435186c1103a1fd440c87c30b460c5431f8489076e175428ec6890da5144e36d8a7e891318fc392848889b31af492d44899e5a2a3a11fc5ff051a2d64124863306721af411f812f0b56193c31083a51f96450c244423f851a17fc5ac8249067208fc244c48905c224ec781898689130b5435186c110323d948368982847f0bac35185ff051a1af428e85210a2634548a189ef172a23bc836823d0b4614043ba876f01861fd43bd823f12ea177c41083170c821222146c84905190e661b08398851b1af419c828d05e322dc89a82e106c224ea147c80f0622))) (q (q (ReplayFast.packedGroup 6 0x109420190130f590fb60f38e69045e038c72a863f01ba33140708def015611a40e089011f461be46f788bb0cfe0544692850d09ae13c41f68e6283cf038c72a82b301ba331401b806301c237bc0618c1d0dea079c735846903821f820f3c0c301c6037466280e11bde00dc60e86fb0e8e056c72a84291b8206440dd81e70bcb0e3472f44298dea038c72a80dd198a018c0708def0e52038c06e8cc501c237bc12b86f70e0202bc0538c5d08ce118c7318e65075623042a8841f1c3e26dc72d8f171a4a13d42f289350f8108be0718e5501ba331401b806301c237bc2148e6308ce08bc7348c1d0dea1ca62a68e5e845f10a4731846701c6395415980dd198a018c0708def01861ca47f58701045e095a283c50d1a4908be02880370ba6141c117828100fe339c20f8d2509921dea394c0e11bde07040dd81bd1cd61ae66e085f51b0116462768d808a0f0f6c394841f1c3e3492214c0e31caa0acc06e8cc500c603846f780af014e31741d18f3b1e2e135c283909709e2139c7358d810cfe11a4729825701ce3c2421445079e76135c05783a31e2e3bcc0718e5505660374662806301c237bc62e8e6902b6141c14d8d810b22118c732842d1dde1db429b8dc1116a17fc8fa8d248b23135c1d180a71ca6095c07386b90851141e0708def1cd2056c26b80e31caa0acc06e8cc500c6030c0558e6b0b2211a40e08f8b255206340c885370a0e37023d7cdef0cfe05447528d248f0f1ed470b4683869638a22a0c7870da61a0c2a043e787ce251c01947ab86c216823cec5431b190976156825c8f2303643ec4785a292160c178824310ba1d6c4e8833103b20824800838f1151068e094900103463562370c4ab030905ee2818505094e41ba083c107139a05ec54641078dc227a408389928ef7174c1eb477393b6043457446558caa261a3b6c5511f85165e063859686430e7c2128321147e01f2398c4c917f515262a4898c8c1b007486d45d980ce3c322dfc535068a34f21f6d0a707da3ae42ec8e608a8f1db40f880c08827104c53a8223144d104e53a8a6887cb09bc09443358d321832169c2eb047a307c9334199866a499c16981988767041c0ef8dbe86f70c0c5c0860510b62e1a12cc2f313d606ca113c229044e00ca129c95700bd08ee09d85bf0271078634a8f0901fe1cc20b1c163054207842e98d990d56416423a86b50d1a08ec4a4825306ba155c76e8843200240aa129c9491b321aac15080750d6a0f9482c82cb04a60e4c3e2425397ae1634209852b22863a6211dc291205a413c2b1912f06e507860b185ab1b321aac15086b520b211d416580710c6617540aa890d0b0e08ec1a4845106ba037c299813f03c2267211dcd990d5601d435a83e5046f095c41a835c82c71dcc1d283b302c649bc2a38d8282c718cc2ea877b044e1dcc42e86d70daa152c33284771576199c34e86b3083222643198605046e0ce42a5837b02c508de305900082c718cc2ea85ff21f2152c10d860507361d8412c816304a2094c5d18a9716222e0c74e8ea309b62efa0b1c21b04b208ec1288237047a094c74d8ea11d3a29c44eb8ac1007a116406881631ebd096672b825906c2397a3b9c773082d1dee7ba8be30ee746d4893477181b246a23b0c5ff1cb51d7e034845f1f491cd635d8bfe8ddf03c41d387c08dbf13c409e425784ae24ea364c051009625a2362c7a1045918ae935840084f704a413d45fd97de08f457945638d86193c2fe85631b0617f486b86c30c5608247fc804d009223a413b902d177917f636190d7045a37642fe86d68d8704a45e2466f8cde0aa235cc4fb09ea3c221e0c6a10782389a357c60500291a8622b8421104d1a3e3c78e2688cb1c843cc84e308ca274c71c467d807a017c4bf80cd1bed19ee4598f088cab1954427825504a23442226c157089a053c677466b92be2d3232ac84f09be30d46b943dd80360f722abc0ad1d01090612084d0828747f408b8543028507762ab81dd1339170e35a85c310b919366ff81548c37398c2328e6a8b4316841ca46198c7616bc11385d48c2347f4494460b8ff2206a19dc561067514f635d853c82131ad434c85c9021117f67268fc28bbb0d3c5a245c18d421a7c5ed442980a200ca163c5ab058d0a36214828c864f0c9c1ca447b848e22cc1bc435587960f4c2a1410987aa12fc1e6810886a71ae4194434d86a60d5423d88af069a215a2d0d029072515ce54d834d133911ee23d834686a719341a3c3470dbe15ca1a3c5a106a60d1c4b845a1950e0d344c5457395060d344c44549800a2edc1448d32864f0c9c289453d85ee32e228dd1fd0be5145e121858d10b9144e357925489c31f9474944c1a1120f6c26844bd871e0a92248c5b712a90d5e859840e86ab0d5c1aa847b866609f21abc35710950d7e3c8805483370d7c0bc86d503361b4a217c47908f61b5a200c7c1076300c48c94351845a052a109c8b7042622a219ec9c90912295a099c40d02650c5e0178184861f0c3c4b4431582aa00520bac65702e90c0e2de801485f300ac19e42618ac60982178c21512290bbe19b887485b700bc2fe42d58d36490a145c68f0761098e23e875e8227044c26041758c9e05d212ec0d518f9089632b8540836b0b842174177893621420a5c14b036a090c2c18177200207bc3c1417782aa052c0da82431206) (ReplayFast.packedGroup 6 0x37bc0ad80dd1cce166406d8e550cfa0c2e37d86fd0e8e1efc3e380a10bca07b211dc0871cd2002c06e8e6701560c2c730823b029a055c6e98d251cc613f4286423b8616398411d80a7015e002c05683d11bde0fbc72a80dd1cce22ec4d986f50dfa0a0414482850f1e1efc70d8e4f1f56364c73686090c3a233c732430b8476029c057800b015a0f446f783ef1caa0c2c20b89b28617029c057800b015a0f446f783ef010e39a40558c5d029a055c692850d01e213fc27b83a70f82095a11dc0a7015e002c05683d11bde0fbc72a80dd1cce107c21184271cca39841d2910b231218242338e6d08ba0acc11d88bb0dea1e94323423b810e39a40538c5d029a055c692804f047603c41854467883e002c06e8e67084639942138e61221649ec30a8428847702ac053804f01e208ea214cc5d0d990f4601b80871cd2002c06e8e670b3230740ad86f70df61bf438087470f7e1e346e083d11cc210a420f84230a0d10a606e8e67018602ac70f807d0902349422b842887a3021c7348037183a1bf43df86f70e0203747338599001602ac2138bcd0d42387c23340e381c6349216fc3030789021e1e88cc5010e398c00580af015a029c0f98def07de139c12b82df0b36398216fc21b014e02bc0568def07de395406e8e67006e0e743d387030e123e8c3ca87bf11860b7c1e28fab0d4a171c73e8e928f4f029c05780ad07de00dc061807d031a3ca2394cd0d0df9166e2e9801489cf107c00583d1198a037473384231cca109c730910b014e02bc05680871cc607cc6f783ef129107ce66280dd1cce116406181db0f6a08bc3a287b903e6398427384810f1a107c2118dc10a0f465473244e781ba166c73343d18016021c06c822f07a2126473044d989ae13b463c8d808933036c201c0150ba6095a1e8ce63018600f402f86f50dfa1efc06e8e670f32230c26b80d91bde036c72a84590186402473282111b820194394422f845e37ba043c00b015e317427583d11d81002e06e8e67015e3174735800b0b1e39a41568e63080601741fb80871e1d100e27784e709310ab605580ad015e03747338e6b0b2a37bc1c78cc501be0ab47328403083e109c73083a5209a095a20bc28105120a1470d8e4f00a2408a201c2ad1cca02ac05680af01ba399c2ca8def071e331406f8e5508b6100c1408289050a386c72787dd1b2639b430482b31f56418c3de4403815602b405780dd1cce16546f7838f198a116c061928310090ab606e8e670b2a37bc06f8e55015602b4057838f198a116c1d08423055a305c38186ff1f461e3c76d856f08050ab606e8e670846030c056828105120a1470d8e4f1b2618243d3400b81ba399c73587e31cc6002c66287e51bde037c72a803701c239943d882cf09b1038606f8e550a0e0374733845b01860ab424087b704ae1c044028281050a0382156c0df1caa018c06e8e6708b6030c05780ab014e317420f84270fde227c7308e4f074a243415684170c121fdc7d48ff71fd6232c12b81c71b0201446e080f904751fde1d28ec7209a386a3f7c41f084e25141d28e608fcb0374733845b01861ed43dc84868f6b00dc0ed80dd1cce02ac7d186f91176307433f81511cd23494078850d09ae230c3d6c7311cc1141e73687ad1caa037c0b8cdef01ba399c05588250f721ed437c81fd117605c433f815109ae141a3d6c06301ba399c06182b30f5a035a005c7e31cc6002c735400d852e408a005c0dd1cce116c061848701b237bc06e8e6708b6030c3dc87b51f461f9400587df17a6003433f8dc107d21fb626b8bd08fcb036c3f58e548fc739ac3f287e31cca0eac3f68cc501b6395415982ad1cda393c4a280890fba095a3f6ce6b01ba399c22d87ed0e121efc3e347ed9cd61f943f18e65013e030c3f78e5501be37bc3f68d2502a206547db88ba8fdf0eac15982ad1cda393c4a2841f059e20123f6c0dd1cce116c0618d7b1bde00dc05587ed11751f8e06e8e6708b602ac3f187b90f6e1be438087eb1caa036c06f8cc51bde108c70f8037117634943f6cc1d0cfe39a4278850c8fd70ac472f47e381ba399c0618481084610846628e6101b6395415987e28fcb03747338e6b08b60fb466280d90f8e37bc06e8e6708b6030c3da87df17a6056c33f8dc1154639a23efc7b90f6a1be4005800100bd1f1e06e8e670186121a1f6c0dd1cce39ac22d80c3015e018c1f68d8103961f8438a87b50fbe120420f842708463984732850b0a6e15e426b8d3e87db018c06e8e671cd6116c06180af015a029c1f68def188639543bd87c68fc7040473647c781ba399c06187b50902035c2138e6d0f8b040473047b180c60374733845b0186108c24087ad8f6a1dee0518e5e87db018c06e8e671cd6116c1f684d70016037473380c30f6a120421185d78ae239921f6ce6b0382018c06e8e6708b6030c3f092a90f6a14dc240841f08460fb2233cd250853038c73243ed8a1639920f3c1011cc5038e0c681911b8203cc72c40e18fba393a06ec0dd0cca39b206ec0dd198a00dc0708def0186079c73483ed1cd6038c02f822f8cfe054427687511a49038e1178e6308ce0fb473580e31caa0acc06e8cc500c603846f780c30dea10a43f081bb1b8108be0f38e6907da39ac1178e6101c6395415980dd198a02bc05584eb1d860fc480e85710bae0e6c29b8e6508c6)) (q (ReplayFast.packedGroup 6 0x3e8c37c88bb028a055c6c08e6901f644b40be84d71cc60ab476d80e0813f02ac05680af071e331401b80030d1a1a4c06e8e67014e317407a809f0172082c3e0839b046208ac2de85d3050239842138267228e0f1205cc0df04ad027e06f80e2810f14dc043809f1b8202e46628191032637bc69280df01ae038e026825681af000c29b8087013e370405c8cc50326349400088e3031a1a443468c5d0c5102e600080030a6e027c4718dc1010e063406c8def031e349407a80b8813f021c0c680dd1cce0004735845b000602ac07f81831cbe0dbc17981cd1c9e027c66280db01b239546f788f70b2a0e343a387af03d9027e0018087031a397c07f80ab03060dbc15b8e4f000239ac0e680dd1cce116c061809f1caa037c6f7859507da304c3da8e62813f000c043818d01fe02ac0c1836f1c9e397c15b80011cd60734166828501ba399c0008e6b08b6000c348868d0d26030c62e80370a7e3c4412b8e65084e0784730408781ba399c0008e6b08b6000c0618087198a018c06b8def01be395401b809f0b1e0ab47348e6301c605f46c081f3234e3704003807b1cbe065c37f41f3806e018c7ca87050e220b3c03d417d81f613c489640e3800239ac0e68e5e813f035c6f78087198a000473580e3013e1ec4070c0e11cc9038e06180dd1cce0004735845b010e331406b8def03e6038c73080030af2135c0be8d8101f644b20f9c7db0f76121a0bec0011cd602bc26b84e30615038e21388d91799035e0008e6b03820374733859503b6021c6628003018602ac06b81e90cfe3b5407d813b1cd213c43f28e6281af000473580dd1cce31243a4408781ba399c0008e6b08b6030c06d80d91caa37bc2ca81c10016397c1c682b103d61d040fe8bd30af21fb46e0400b81ba399c0008e6b01b237bc2ca80db1caa030c0578d810cfe17c43a287410e921be423287bf0cfa398c06b8e611de217ac736400181ba399c0438def03ce0004730817d0cfa00f437b870100162f340f9400b81c633140438def001637040c78d25008e000c07a823b022d002e0008e6101ba021c0be867d0dea1e3c11d80031cce02ac07f8185225e002a071c0011cc20374043817d0cfa1bd43c7823b1bde000c73380ab0322038c6e08e6501fe061429b8e26847706340008e61010e37bc0f380dd1cce05f401e90d503e7248466280db0bca39520f3c1bf1cbd00060438def0002037473380af03ce36040f98e6904760c2e69f8e6281c70654071423b89be31e20f9c0871bde425c731849903e5079e000800301f617a20bec0870002000c348868d0156317402b867e810f000400186910d1a02ac62e80871cc205f402b8d81029a051469284c90a5905f60438e61014e02bc05683ef1caa02ac1c78cc500061a3434980dd1cce317445d86f50eaa05f420f84231cca0e943b691b51b8218240f388130326349407a804f00661f0410a8e1b1d8e393a0f3c003015a029c1408289050a386c727820b00a2144413b417d91761bdc380803700061a3434980c3015a029c62e89b3008201f41408285000e386c0c68e4f1b82082c028903704ee064c28883cd12b23492043c0a7015e02b41f78e5501560e3c66280030d1a1a4c06e8e670186317421380871b8205f486a89b303260a041448d251c3603d402687c1206e0e6c2de8d4e82fb021c6e080ab015a02bc1c78cc5014e0fbc72a800100061a44346869318ba015c6c08145038634944db80f51cbe0ac40f3828105120a1470d8e4f04161f043ae827702fa1b0a0f3c0dd1cce109c03188e11cda000c34680ab0d22317402b8d81006e237429f8e6318223992043c0ab015a02bc1c78cc501ba399c21380a707de39540008007100a1bfc3c789b70422002e29b81e6800f000c348868d0d2602b462e8281050a002a000c00301ba399c26b80071cc200044bf86f50df61bf43cc87210f1e1d1c3df88c31cc613ac27e8e691b02201c72f8dc113aa072407f8d25010e37bc18985370aa2079e7138e64810f16647ec86a1031a44bc7324001800e398406e8e67010e398c22c81e709da39a46e98e5f000233120f3c4d7000e398406e8e67010e398c461879b0e0202bc05580ad0cfe0e3c66284270f4d021e27584fd0299001e06e8e67000e117422c81e71cd9002e6158e4e800f02bc05680a7000e37bc1f78402800f397c0df8001198a018c26b800301ba399c0618037001639a42cc815b000e307437a86fb0e421f843a382b706fa1e347ec906b1b8206346c0836f1871000606e8e670186036c06c8e551bde0e340df800b1cd2001c0008466801713ac26c8e62800f16640ad901f1839000e06e8e67001608ec66283d11cc20c2c0018c5d08ba116422b8e6d1cc6399427a84fb086e2282001c23b198a021c73480d91bde056c06e8e670b323b1418584d707a2398411d8cc501b237bc00580dd1cce029c62e80390076349470d80031cda001c7318c791b0213fc27b86ee800f0f443e240038006001c000830b09ae021c734823b198a03646f7815b01ba399c2cc80db1caa002c15980d71ca61ee46c08fa309fa0fa4731430b81ba399c20b8e6308b208ec66280871cd203646f780db1caa0c2c60e80011cbe119e2a6878686170374733823b198a021c73480d91bde056c2cc80db0616395220bc3d11cc202bc69f43d1810e39a411d8cc501b2) (q (ReplayFast.packedGroup 6 0x3a94692809f09e2055c734409f998a000c6f781d101723a94692803f0bee37040c980570272009c00584d70196398c04f8d531cc9027e0018def03a23a94692803f0bee37040c9813901ce00bc00d802d1cbe071463f8e4f0582139404f40b9998a010473080570172030c0c68d25007e135c065806302ae39a427884e909da398c735861b1aa6399403883a501ae397c3ce81cd056e01443f08287080d035e0c68cc51a4a00fc35d8c5d058242cc72f9119039a027a061c0031bde074481440b98a7a135c0208e61198a013c05c808700da01bc0388dc11c9e3994061818d022d030e01b80cb1e6a05a43818e6d1f46040476d8e62817300dc02784d7074a0e8c7328e63185e3c8a043c04f0f3901fe26b88e7074639946a98e6280cf0e8c0be84f107ea04fc4a08f0e80af095c02b80411cc2019c73283a500a2174c11683db227620da033c057031a331401b805d8846115c02a40578082398402b8e69029a055c8e98d2480af00040208e61000637bc12b85d3095234940a287d91b010156065928300f901066628427076e11fc0208055000637bc00584270196015c0c692831799015e0018def0016109c06584830f7e000c6f78e5f00c640a40dc8715057e199c73640559cbe01b40378071248e3704727844b06d2231a020ccc51caa01043ca8e55198a010421383b708fe0154038844b11b5010621387030f521ee440280411f560a041428e1b1cda393c10487dd059209e473286090809015672a842700860edc03180031bde3e8c12b825500ae3494026806700aa398c02e8e2f09f213c449f405d98ba36040a6807f11c239b4633805d0736129427783c50b7a100203fc1cb024a39ac275837a80ab34940018def073a11641f5805511860f1435284af09ae167c08c8e2f1cf6067c6c087f11b82070c47085c680cf349401780e701e203cc6c08dc1038623847368c671cc60e7422c83eb11860f1435285a5122e171a02bc0031bde31740ab81451cd2360402b8e6302fa13c4896802f01fa3c3c1fa4057873a230c1e284d70b7a441c896400da25a3602005c45d08b639b43008e6a800f109c322400383b605440ad867f1a4a39a40788003000e13c436f813b06a602f41fb40078006076c0ad8e69045e39ac0a88d250cfe03c40668e6300ae37040058007023612bc26488e31cc200f41ce811723fa011c6628191064219142138e65083e0cbc7334007831a02ec0588e6b038203c40668731000e1d2c09e40079cc2397c6e0861b1cc603c462e84d709d213cc0038cc5008e00343bf90b30bf5002e02b81db02b639a4117800302a2349433f80f118ba04ec2748a430016331403580470b661bac93f918b0c0d002e6e0861b1cc639ac0e080cd032200dc078813b09ae019400087311cc2429c190879b1f46002c732405783b6000c0a88d250cfe03c40ea874e80171c047d28bcd05561d9c733400383b6056c734822f1cd607040a88d250cfe03c4066800118ba1a4c346869100063314031803700fe0c1c17982f51cbe1cc473080871cc6186c02b800b1b8201b40c58c3903aa2f44520818d05f21d9c26b809f0f82399c1438c02801700dc73581c1019a0644190800b1cc9015e05d82ab00ae3e9426b8fa3214d002e0b08e5f006e39ac033809f1c9e0adc005409f80c609dc0c082811cda01ec15f8fa6810f13c45e88dc103220c842eb407f800633140ed815b1cd208bc73581c102a2349433f80f1019a17dc84e86df1b82135c731861b0322019e3d680079b82397c01b80631cd60c848538e651f46304c7d28e4f05620afc72a86631cd9000e348868d03b6056c734822f1cd607040a88d250cfe03c4066800118ba011c00181d51b82001c84e86df00ce024c3ae862901920052033c61b1cc6135c0328e5f008e01ac62e818d035a003410a803307360fa47d18fa505620afc72a88291cd900367318e4f18fe304c0088e8a800f07546e080651cbe02ec023806b1cd60704078830705e60bd42a18137022e0e6c0c68261000e393c15b836900162c6c29c8e650756398c30d86f080170da4032857702dd001e13b8293010d000e023806b0d221a34117867f01e231743d7805705e60bd43ce84d709e2397c45c8117023a0e6c731861b1b82044c03283e91f46304c7d28e4f057e06047364001814e02ac001868d000e37bc03f8cc50016063400081510f5e34940238142800301fc66280db1caa000473580071bde037473380671c9e0034043c29704ad019e033825c801b01fc66280db1caa000473580071bde070406e8e670b2a116c00186910d1a1a4c06180ad18ba30ac6e08e5f00ca0e347c3400b80fe331406d8e55000239ac0038def03820374733845b0186021c3a287470df223dc727800b0cfa46f402f8e611c3600d4006400b800601fc66280db1caa037473380011cd6116c0038def0382021c3a388f71c9e085400580fb015602b40a887af1a4a0bcc0238277010a045a043c07f198a036c72a80011cd6001c6f780dd1cce17940f5407f800239ac0b88007800239ac00180af015602b41c780df198a395404f8d2501721ccc03f8281050a001c7278dc1038e085413b819301d6411203fc0b90e0602ac05680af071e331401b808701ba399c0618267182e01fc7308e65083e243205cc09f1a4a02ac05680af071e33140008e6b0006) (ReplayFast.packedGroup 6 0x51420f8e1f198e1c143a3908a828b36040a281478002420c4dd8e88828b06f40058d25032a000c0008c630e463e6438087451c3e107c4dd85971cd5044e0058d250862051466287030e0a1c0403180c71f321d1c0a38dc102262a8c6078d8109ae318a0a3c0c7001634940ca80030376422c3c641138016349408981d70aa2407426b84ed18c63602089ce630016349400180011cd6186c0e081131fd62d5c1558d8103aa1d9a092c00b1a4a063c0928e68828b002c692841f0862050e70f8cc4827b0004235800b1a4a1ccc755813d1caa1144329413d8376000c09e413f80060b1472a813d81a6397a092c00b1a4a06ec2f68e67019a0c8c7308eef0a6e15ea08ec1bb001634940758d81019a051c19187331cc205b408cc5371ddd034e069903c8227135c2718bd11b0103f620f842307b2012c66240f78016349400181d903a6075c6c08def1b82063c2f840f592fe401c350403d807a3072043c6711ca9019e73682b31ca9010e45d80c5219500de0e080d500061ee43dd87df0df21d1c45d91bd03da33141688e1b1f9a3952005c037000600040218e6100ce03d46f7852d09ae002c733897f0dea1e6439088c31cc613c46c088071b82067c898400b806e019c07a8def0a5a135c0218e61000200f40438c5d01ee398c00586f50f32429c76d84551cca3624247400b8006002a07bc6030c0a19c412b83b1201d03d607a8037023503d604380431cc2000c0c680f51cce03dc86a8cc481ef076c00081a5035a03da07ac0cd01ea06b404f40f7857241da07ac0431cc200f40c68003198a038c86940ed8df222ea071c001083e10945eb85570ece3992043c067006e14d2033ce69006e0d148718e69006e1ce2021c04300ce00dc62e80f701e20f7404380e3075222c2071c087006e0f7429a8c5d0d5a03762e48934810f00dc0788d8100ce398c043852d1cd1021e26f837a80cf019c021407f9062266a033c037009e3ff42e480f701ea0e8c62e89350bde45e41fa404397f600de0018037132d010626b84dd07e211e47354037806e398c03383a30986010473380dd1cd2010c6c08003000231742cc858f1bde39ac23c81d3167a0fc478b84d700fe37044038f130df622ec66281a703e901fe027806d033e03cc25d8f9280cf010473380dd1cd200dc73180431b0212bc0018e611c6a25fc37a872100ce16640768def09ae044a033c00312fe1bf43df86fb0fa2149435084d70bad010e06e8e690082399c01b8e63008639ac2c780fc80870a6c71a8f1c806f037473480411cce12bc001800101c6135c08c80fd0b32163c6f78e6b03a6019c7c28cc5107a07d40218037031a398403f80868233038c24d80dd07c63c7a089c8070626370207ec003132d038e06e8e6901c60dea076c5990b1e37bc73584791df9010e4618043084e0d7a071c4db09be39ac3a88d8081bb010473380ed083e037429480e281db010473384c91cc212bc001803d12fe1bdc3c98303078d038e2648e61000600042138cc50622011c04a884d0db903762648e61098e01047338003000226442998427198a011c91f80948083000402080dd1cc2038c732839f2106123c4dd847101da183c8e0853281db39ac73184af000639a426d836d06f605dc6f740e380820386000846b091d0376265809e81af19c412b407b8e1622ea020c565013d002e45d805f198a033c6208e54800700040018def0016399c0208e69029a055c0e88d251c5e3e1435d81fb1ec60d1424d8613014a3b72020c0031bde00040058e67008207d462e81d11b02051469281a921462f5a020c18d0082331401b80c500c6002c73380031bde19943388e6d1caa0acc06b807b0dfe1c1c37682d7070e3ebc3ea81b9053239aa06bc281050a0a2472785631c35030e29a8567050502e608d811701ee1332020c0031bde01040d5800b1cce027e62e90808083000c6f7800103ea000c6f781d11b02027c0fb400b800637bc000804103ea07446c081f70016027e0a28d2503fe3de2020c0411cc6116400580031bde00040c681a7034206ac6928dc101d603440a281571b0239a40e881fb00b2015c730839d013e39ac72f80b907d2135c09f8941064e134c29740b980ca1e6c7d18f911f4a31a40b682ab1cda14e41c784771cc9027e27685c30ae901660e28e5e80af3174366804b00020a7c223829d04ad0106005847f000637bc62e804100ae34941888f790c7a019c0a6805908721b32033c047034e3c8a02ccf79008e069c188906120bd015e0018def028a055c6c08e6903a213c40be912d005e04fc4a083f51baa0052020c00b000637bc62e80411a4a05140ab8d811cd2074403340419b8a0c42005cc5d0082398404f8d8100b202f40a681451a4a132400583a312f63c5c1f985a9126a1cc2005c0411cc2027c6c080031bde01640e78dc11cbe074c73580570162002c05e8cc50196398c27180b91cca0e941bd90750c1232ec727861d201902e6211851480b3027c0a68057000637bc7df8057000637bc04f8d8118ba00040208e61028a349472f81c9198a032c0fa818d033e3af46e080ed017239ac22d805918fe3994727861705820a5413d40b98196018c00090971cc6116463f8e4f0582203411a8e6d1cca0afc7d38f34813f000c6f7809f1c5e34940ab8e690a660744289813e813f000c6f781d10172))))) (q (q (q (ReplayFast.packedGroup 6 0x33140068def001634940ca80070026044c070403780aa0384733800d1bde00fc73080130016349401b804309ae13ac2768e631b02116485380599e2a318a021c09101c2399c22c803f1cc20e7401b856d001a37bc06a800b1a4a01141fd800312fe32cc37a87990e5e230c35282111b82019407581bb031e20540b68eab0dc63b6424b82ed0b4e3d2201bc00d1bde038473380d5000639ac0e08595008607a40c680371049010e001803f1cc21d1437c897e801b010c662800d08d610c476e400d9cce018c0488003007e39844bf86fd0f7e1be40688063008633140068d81225a01740e8801b1b82019402c845900e200047d282ab018211dc73685d90566393c3248e5500e7107c833400d88b2018c0068003007e39844bf86f50e421be406880011c7239ac10882351b820aac03281c31f4900360058d2501ce03a40064063807e398400180630dea25fa031c4d7007e398400987990e42230c73184eb025a39aa021c08f09ae01cc0318013001634940018001018a010c0c98dc1012611cc1d584eb09e21ff47358d81055603a40e58f9708d2319c736409389ae00fc7308013001634940018e6304a61bd43cc8721214e028430d8b570b21010e0058d25007e39840228003000e038c021408f801600fc692808f1b82064c73080450006010c20f8150811f018c0058d25000601746c080e9033a39ac0e5808f0d520aac2b88e630c36138c12f408f80ba36040ce8e6b00163494074803f1cc2000c733808f012315c4731408f88b201f671c84e30e561e8c853403f8026002c6928003007e331403e85711cc6028c7338007019606540c98def1b82094c37a805d1b0211940ce8e6a80bb03e4896403f8096000421b809321720e941ec88d51001004e0928013007e331402ac43b087210a2009c475001634940098dc101d600fc6628e690006000402e8e6100aa025c04a818d003e3b4c19184150e2e026c29b909280ab002c692805d1cc2011423a80131b8203ac032803f198a000c0008281011e007c0248415236a386c29b86090af637bc11a82ab04da393c10182650eb21be4374897f073a399c02a8e62811f01747308475001634940098dc101d600fc6628e6900060004049818d1da61c5c39780911bde06ac04784190a6e055a048c00b1a4a39a40098dc101d6000c769871b03760c94733811103b20472047cc5d07c1017601f8cc50002317485c927b07c2442a009c03f198a000402e8e6b0aa2075c009818d225e061c00d802f01fe02446d487fe802704647338e69007e331402e8e6b08ea15444898e6100163494259804503ae000403880c1000604f46c080e91da61c5c38f87550f321e5c7738e630a16301c20f83c3002605144da81a11bde166404741458c120aac1b3827304d2393a09ec05d1cd6075c2a880f9031643341798ac88233000401f8cc50232049602e8e6a823310c4038855103ae1db411c802f003e16dc7b9809504ea36da01fce6900163494001800100e600fc6f7819500ba001c735846b023237042a881d71dde1d9c73084b3024a36040748d57083e0844359873c824b154423581450316106413985da823300fc6f7805d1cd6002c6928195000e39a407581bb023a0764088871b0afa049473087431dde3e4447841118e8a04f201fce690016349400180c5117600fc6e08193064605a400381191cc100fe0018e6911761bec3e883fb007e39ac0058d250aa204447778eff1cc2135c259852682230fec01f8e6b0aa204440e98475000e06343868d7d1e3104461fd803f1cd600040888dc1180e074c038821104ea1c92088c3ab001634940c9817080bb0fec01f4055800210c4239848e807f39a4732800b1a4a00e4001803f137e399a01fc00108d6123c62e8d88802312cc4c940079cce032c0058d25007e000c0b58e6900aa39842598bcd000e1c0c008811080ab399c0058d25007e015402e8e6480ab05ac7348e670016349401f800300aa26fc735405580aa0e8c0b8c00b1a4a00fc00188bb0086107c285876d02e101560b58e670196002c692803f00e6000c731845900aa107c2118e65074a05f43b691891b8214dc0b4825282fb399c73184591cd2000c735858f1d8905de03a8ec282d7399c0058d25007e000c86a8e611176010c37a86fd083e108c3df8e6500fa15c4731816b1cd608448c481719b8214dc0b4416b800620942328def029a3602096c00b1a4a000c26b84f1025a360203ec4d700163494001807d244a13c47358d8103962d5c78986fb117501f603e8e67014710b4070407d8196398c22c800b1a4a00fc1d284d7000632ac02f871d1f2a1bd437b86fd0f321c043df83e9002205c46c084ed1cd6028c6e081c70326371c482807d102605ac2578537083e0a041b3920524c60f5c55b89e08147135c1d28e630196000c0058d25007e017c37e87bf08b21bd43cc83e9002205c46c081d509da39ac03180710002028c23b80c105561dea051c0030016349401f80cb00be1bd40318e6d1cbe0afc0514171800632ac7898459100e38e46e08e6b202e1db20b7c06300163494001800101d2072c7cb8b5705561c8c3fe87011c3e37ba0b4c00b1a4a064c07586f50e5e055e02c816c82a3002c6928dc10326000c73090d51cce11ac76e414d8b861de20a2ce8722f9031e0058d25032a031c0018d81037a) (ReplayFast.packedGroup 6 0x36f2000c0071cd600040048e61001634940078003001a04b478986fb12fe2ac40098e66801b00040048e61001634940018e691c160042003c00100123984007800b1a4a000c27584f51cd213440084001807a399c007803707e2007c0038def0006317400088bb198a11048404001801a399400080091cc20e7c0058d2500721bdc3c982de800300f4733800f0002040a01ec00d1cca00240218e60806f0024730800f001a3994001846d08f2399c735897f01ea0dec37a856f0d1d002600783a30012135c1f88765001e11e443d4009801e00347328069020239b401b8e6701a20dec01e80371cce000c73480091cd6163c4cb4009806e399c004837b001e0e8c0038def001a399400580030002074c27a899103ea050407e400986f600dc73380d1001a399400781011cda118c1d1800b1a4a00e40038def0006000420f803f1cd2017c37e87bf1f56120472a858f1cd6074c23c8b3d08a2002403f403f9cce03440068e65001e01a401ed09709e239ac6c0812d03963e646348e5e806f003c0009083001e3cec23680071bde002c20f80371b0200fc01e873b01ad00de000800f00aa3314236800d1cca04047368463006e03140058d250072000c0e5816f16ae37043918193140d00f66c88edc8027033c043400f8016349401c803d001e0634009800d1cca398c1d080071bde01a40018c5d00f63b6c04e8cc50f463dfc0d086fd1b822ac407580cf0dce043c72a821d1fc6386c0248e96807b399c068800d1cca004c7318edb0f461bf402c400f800e37bc00781d1000207d2009c4d7000e37bc0a6800f9b02398c0068e65001634940018039001e00f476d400f8082003c6c08e6309ae138c735800b1a4a00e40068e651cc6117c00180131cce0344394805e8027398c0038def001a39940018eff002614dc21f88e5198a03b43d440418016349401c800f1b0203a40068e651cc60e8422f80071bde000c730807d008239ac26b80451cce3bfc29b88e50f521e5416f4045801a3994021c00312fe034437e87bf2011004e00089ba801f002c6928d8101d200347328e6308be000c000841f001e399c0098e6100fa26ec7354041808a429c01ec79f0f463c4c37e87cf16ad004e6c0800f1cce107c7318013198a03140058d2501d20034732845f00d2000c00089bb028e39ac0e580411f2d004e0078e67000e37bc62e908510c5003e20f800d1cca001c6f7842308423314730880f0356015a003c0030002003c0e080131cce001c06a8595198a00f47308043083e34d40c681e900b61d12021c04300b71be40098e6701aa01660058d2500062ac2021c013001e399c2ca80d5001a39943dc8484807b004c0078e670b2a0034732800301e9004e0098e61001a39940058d25007a33142128e1f0e02010a01ec03d00b6398a01ec03d00820034732800f08c20704034800118ba01640968f13019a1c4202dc041001634940098e61008a003c0e0800d1cca000c066908f0ebd01663ab801f0886402c841404380820034732800f08c2070403480cd1fd500f6020800d1cca004c730800f08c20704034803d1cd10106338866500cd00fe2788f3a8027004c0208dc100da00fc0ea800d1cca003c23081c10016349400180010072033402f86f50df61e643c7805b0e8e0aac0f480c108e211b47368e6307423b6c8b3856f0c86102201fc00f001634940018d810072033402f86f50e42119401f4041801e0034732800b1a4a14e42bd403f98c6398c26b8f3a8027002c692818d032a218c662400f801a39940058d251cd6004c734803f08be398c01c8c1d0dea1c840078e6105360e8c6c0804118c5003e7358013001a399401f84571cce118c7368e690016349401c8c1d0df61d1c37b87930dea1d540508455000212cc1cf83c3083e10941ff83fd198a15ec0358dc103ae2034060800f1c9e04fc72a818d1d8e46a470d403f808639b472f81bf002639a4735800d1cca01a40058d25000200e40668c1d007e1bec15882b70e8e3954406805901ee075c66285991b820a4c733818f0646297c7304059837e002c6928003032a001c06986691ca9015621f90828087397c15f81bf002639a40068e6500d2002c6928039019a00fe7bd8c1c807b03347bd803c806f39ac2378001091e10f404f40139cd6002c69280030002004c01c80cd00be1bdc380803708de123c20f843f028500de001800b1a4a39ac01c80cd00be1bf43df86f50e5e1c8437c8013001a39940bb8e6308be01a47338007198a012c01f8d8101d206f409587e1006e075c6e08e5f06fe3aaa01fce6b0026001c662804b1cce05dc73180030016349401c80cd00be1bd437e87bf0df207640f3803780d60034732845f00d200043f082ab0fd6030472a847d1cda176472780730905001e0058d25032a001a009c0cd008611bc0068e6502ee398c22f83a10026398401b87430e46002c69280690006000401f8feb055608fc6c080e90256015403580c103ae397c6e0837d1f6901560008013008611bc730800d1cca05dc731845f074200dc034803f1fd60aac11f80c71989010e0068e6502ee398c1d08e61006e1edc73380d5201100fe0dd81bd0d7100de3c9800b1a4a01140068e65000200dc733846f091e107c16f40378f26108416f401382ee398c0068e650016349426b84ed1db601646c0400d806e)) (q (ReplayFast.packedGroup 6 0x1aac04840078006135c77c8f63228a454c04f805b0142001c335802d20ee18e411686b7001900b62b48561136e3bd2003c0070ad2159408d40078006027c02d8a9309ae3d8c8a280a1000e26dc016928f045a135c8a98ef5015100b66d9805d0235001e0168697013218bc0034099814208b400184d71ec645148a9809f1526016c8fe860d013202a2003c09f1df22a4c00184d71ec645148a986ab06d60284116805b0a321a5c676800722a2013c28f84350ab60f9c1848f6d0a6102a628c8737138e28b40ef84b8813f0284947809f014a000c26b873920fa347c05481071a4102a610f86c704aa34e2051c0b70125028619d928f0006135c8a289b71dea400204fc0a5251e046a04cc00309ae3be47b1839112c23c6c12283f10ca9019e301824880772fac1cb402d8c7241da010c49b0ff6008428440038c06000a006c66b0722034a002c4af0d7a00340168005049e00ec6f88cb71b6237d404f8a0309fa37ea01dc15b199100b602d822313410036127803b001a00b40ad8cf7183900b66f88cb7084a37d2006ce7512963a0a002c9cd044627e2001c0cd06f600140828003005a00342e980510bf208b2016c003020a012401685d307624402016c105001b382c083400380060b84006402181f602a2006c00d005a1e441cb400d80061ab401680c7020a0084069838b00b600343f88067111218ec1d482050baa0e5c222880e801b1ab4082802107163d8c06380d300b625f4353823d072e1ab4016810500420e2c06c860501ba028c44440039df200b406381051ec602844c380990d8e000c069800c80070ccc05e8003057902667058d910131000e1c580030d8d02f68ea801b20dd000e2fb812302a6016c10f8003031e253c35382d2814304141008d91020d00b677c802d1ec60282016c8a9018e04143568f63005a008406986c7001b016c006877524ce25f2016cf6301923d8c356802d0bee03ec1b9402d820a00b44ee81070153129c017801b01aa382a016c69301f6492406b87fa801b1fa400640218936306c705400d871643d400640059ec61adc1bd80cd000a00b47b18ef90042028606880ce80433d8c35680a10d2e008405480dd0196141428186930179032e3568f6301420384071904f219a032a071c6ad0b963d8c43f869702ca27c411340e1a00208b206ec6ad1ec63bd40bd40cb8cd6024a05ec6970d5a3d8c05e84a7019341bc1cb40bd817a1fea054c0a1004202ac0548139094e03ec05ed091220d02a60548092805b0dec35680cd1ec600b48fe811b07e62cf424d89aa805b0dec35680c909f23d8c01680bd005e032a05ecf6320de4002016c0dd0bee396c34b802d027241bc05d80bd07e60ebc38983971012199c81a402d8d2e00b4017904f01f6008434a86050cda231410b85ba81bb006c00f80d794a604e2064c0051df2024c335839101530944054400586f61ab40668697000a03741d180d70192473206bcef91ec6035a06ecef90d5a3d8c05080d79a5e024c0ad814f1a1633bc1c8906f0042174c881400586f61ab40668f6301ae024c0508d2f000a056c0a78d0b19de07447f440a18142046a002c6ad1ec6349c6978d2d1a52056c6e98d0b000a1c9c0bd40d79cb6024c06b900f07e62cf405e80dd02363a9488b40dd9a4e34bc6968d2b1a62053c2c78cef078217dc29c8d0081af00bc8fe8d2f02b6053c685906f19dd035617d85c90981034e226898681a3491c1b540cd819a0dea067c2e50a0103367b18ef9019a0dac68f839703e21402066c82b011d032e633900f1b4d032607889551269031e7b186b6818b08f419b8000818744441c940b993462a7c5d88895163102c628d8130815302a405b4021804209541288d1681470f8c4b140a189361c3a04fcc051abd027601480190455026e3078abd0b06030204ac59f05de088c43b4093802a1814432899c8123013c8fe811701ba47d2031c78900c5023e4218128811316c42484087893a00bc0c44083821a125487e81e280ff28c44e08a5111060564523407d869e18142b9407b92122bea039c605044101be32788431bb2058c34c864f0542360c6ec8d8908662524816812e80d3030c0fb406784461382032c0b10a2e0c32031c6b504b2002202fc0c902a9017655386391b660f3c2e584d5114e02e202dc05b12e2181489f405b860625ca02cc9b11379015e4a88993091225aa02ac2f3036101161a6884880871dcc53b4039962a2e945288a9b0b46225a01bc039006d010634c8718804b15846c18635004a467a01fc3650651009601f840d008200945a840418aa2152a01fc6350ac21b3403786350ac21a143438681113a00fc0208e28807f1a142b0889d0d021a1c037803f008305e41a5403f8d0a1f5c01285610d2e18d42278449015a020c33b869b096209e2012c6350ac200fc02085591b061b3448e802500860aa4151808904d620341a586728087010431a85610d9a360c48e8559230a09ac14b8682808300fc31a85610aa245b201fc03f0ac218d48b08554807f04cc2a5403da13a49cc0b94039869a21245e14037869a21244bb83371301004e6d981548023011c07981a5022d003e3328902801b1814444400b805201bc00c8071046618c4313400985c218dc121885d0d6a160c1c0900103a61e1425e40078c6a3bac2b48cd31e9a1502001cdb904a2) (q (ReplayFast.packedGroup 6 0x7c17b82f505e6001424d8529006a24fc7054011800e1e840114007803e0bdc17a82f3000a0044003402385ea001424d8023046249ac8f586cb05ea0bcc35d809b0eb60b8c0a4403da0020d92011c34d05e6001400f8121062a01fa008c5650c7a334c01e8dc90066045c1d58802800f007c00382f705ea0bcc34880050936159431e8cd3007a37240198117076a008c2058010803f0bdc00f806b0c5a005200fc00505e60bd443085d305ea0014179886104620bd4179800500a2012c4304007800a0bcc17a8007007a00d4294869122b218dc364803f10c2013403482e1003d00fe0238081011601a44b088ff036900f624d863d011a09340268968806b126c15a86cb0ace1b24705875d061d001e31b800719be07da003c78105ea0bcc00280070c6e337c4b088ff0462103a00fc2f505e6001435d849b0d36337c0a489611371001e003878105ee0bcc34880050c76235431685d50ee207fc1c889610079001e436924103f1001600f800505ee18c40038cdf022d007e00386310d36013c0268047003e15943378452803f001c002804d0c621a44023805b0552007c2948d3706360c6439a850b0cce188200fc007009a045418a834d000a0bcc02d807e800f18c43a680350c620014348849b000e09342858621003e319a01ac005000e1a448ac849b049a007c318803500b6017401f82910cee194420a405d8c462574313403f8936001c1268005007e0c5402d803505e60d3403f405b8c621d3201fc63119bd001e3188cdf000d004617b82f3041e24dc7b94007800a0bd417b8631000e247c0198011074600d42f982f3069a0c54043807e806b1aec24d8529124e34da008c00505ea18c4003891f094609042948a66801702e44fd4007800a1a44003909b0015001e0028011000e0bd41184011800a0bd417b862d0461001600285290021001600288690b6e16ac2dc86311c1600d409a81371862247c019804b055215fc1dd4035811221a2008c8f9159a21a2002c86911f200142948acc800b01dc35d88690b7216dc02e803f002204142d5859d11f218c41a6849b05021a6c31582c3123e1dfc01a804f008e045439682a703ee27b430f80850ce200141a082e71526016c19681df139500160498005049e37da002c49b0e5a135c1278df1196e00146018df2812736bc6f28cb51bce377c6f481c5057614fa042c31503ee0d940ee8001049e378a01fc49b0d363fbc3bf8115007d01de02e86bb10d216ac03b407f9722024c54d8b1517320ecc4fb40778c62126c34d862b123e1dfc02388a880bb21a42d585b911f218c435d81350662480c16140118c62126c34d89791bb609c407980110f820a9a01fc6311fde47f43e082d9022d00b62f08d0e801b12ac35a800d001f1994369400d800e017401685ff157a160c30785d3001a08143c1856b0212122a006c699000e003c2e4894300ba00342c1802d0ba618b45ac82791d2a18cc339863f0c0a05541a685ff0071003e02e802d000e003404d8abd0d6a1a643d980db0b92250c31689c317f62f9a006c60f120e243472040078702003402e8163010a21742c089030c7e00b42c185ff001e181403f803f0c662af434c85cb1286001c0c28227009201348b190b513860d347058ff3012600e403b83be80ff1814016860f0b062af403f802d04fa23ea042c5ad076901fe2a38364807f160c2ff803100ba18cc2ea860500fe1ad409786330baa1a4430281550b0617fc018834d120600fc31f8009007101fe34886b509560cc401f8e1d22fa084c60c4031848e42844cc402fa2c61ad44f9861904521d6c179885d19420cd419885f505b50036016809b0bfe18cc30786b50d3216241f987610062007c2d683ad0baa0bcc115802f0cca003431082f0805f00b42ff860f07e600c400f86330b1216b42ea822b040a1ad434c83ad05e62af41dd802f00ba1d8404d867312922aec8fb8085030643ac2b586d507e63b0c308405d957a00b404d805d01b6183c2c1838f072e019e30288fa80bb36cc302802d0b062af41a5809b0bfe18cc30786b50d320d3403380df1b3219cc02e863f076e0f4c1e785d30b920d544f9894310ce047c0c28ca1146a00e41c2834d00fe041c2a4403980722e8a033c02d0b062af41a5809b0bbe039202ec6330b061ad434c83830896232472682f3007b23fc152402d807a029c02e890310ba36cc333802c80bb00f4876925d0d6a0d3446b8605195e22bc49788d31232020c6d98870807b18144ef860510da02740aa88fc807701c403583c911b500363388762800f1a644a186b50a8600cc34a8207131d000e00184d7001a001c71a803b03de4a9201dc603001a159c34b90c100ba0034003892b1842045479886e51ec6246c65283e500ba0034003892b1842045479886e51ec6246c6528cdf093e1a2c00184d70ace00f401d82950cc21952003c00d000e173c66f40079ec60264003907b00cd0266301805d001a3d8c00184d70ace00f43b2865d0ca9017602e800d0123174466f405d8d8a00360069144805b3bd41cb400d801a000c26b855f136e3bd468f8396801b1a5c867800309ae003424e873f093e3d8c016911b00b900b6006849f0942024491f802c8123000c26b90951ec6454c32a405d8006135c7b19153212a1adc32a402d845a400c2e984d4801b133c26680070d2e) (ReplayFast.packedGroup 6 0x4ec1b280ee80471f341b28022800f006c30291430f9a1a6419c800710323d94017806905e6217434a854f216900be33c82ff0de50076056801b0c0a17fc5ac8247228614ac3e6898712b6199c481835c803700140334001814a18cc35880050d6a0ce435588f306ba1f345d18001047a2b7a002c005079e0f543198cdf00c61a642ff86050b9226b402f801b003a1a2c349849b093a12fc01780550a42223410c824b10ba090c28b8efd03b20172010c06b0da5007600d86050bfe18cc66f8063003a07944e7401d8c0a00142e485ff135a017c4ce801b0b120f341ea863319be1a646c184c5003a1ad400683430d2a01942a1401d86c203bc45e86b30041006e4d380058c66337c03185ff000a079471a86050a650016319806300aa458c00d8657008a00745f48077001a018428080ab00f2001424d80630c7e17fc34c8605009a055401a8038809b0134904400580aa018c00d865717d218cc8b1804500ee00340308501015601e424d801d19be1a64705852900f6076c1c48edd006e0d841e480050b963c2482782fd05a901ee03b8e0b0a5218cc02a80630036195c8b18045001a018428082e5073101e61a58f2e80ef006c00e806b86b23ce200ec63300c601548b1801b0cae011431f85ff0d121a7435586b3135200d410d801d0071011600f83710d1a057a00dc0630c6601548b18301003500764ca801c803718cc28e89a90c0a006c02286d30d16337c827811700d5011600d890300c2181402a85ff006218cc34c86b30c1e22b424d8349241217542e582368037147400d401d808a01a200dc633114e240c302801d00360bf416a86d30d1601ae29984d080d30e145df888e80c716ac1508063108601a44d48fed205647b4476406980c639041e7816280c7390432782a10b56210c03189a9205623b4163816280c718147208843054217fc3198699135a018c4a489e31c7e2d62031c42d0aae498c13b4055817602fc32c927480173dd482784ac801347ec0d9400780c61b6c1a68789000e26542e086c0800f240c42e86db0b1600340048225000d00261818932800f003403480090f1201a444786db10ba2a4c176858100aa1ad435e834d06a225b417f87770f9201ac2b28007177e002c34f8bf280d72a4c35e8b73092a453c0418523096d01a617986b510ba1b4c031837306b601d40ba82af0dc20962031c34d00ea018c006830323c9018e4ca8640803f1acc86f8b51082204a446f858b030a475c00f405d8cd6267202cc3b900b2005202dcce9133901663028b9080230044004405586062f92029d1070309014635a82f30335013e60c834280971acc01f4041821a3a4473f8ac522b61f2a01fc6b50d560d84016c6b524a21a0434583950726037c01d802d05ba01042b08163007e1b5c2ae86570ff900b601d80350d621ad406180010d561a04016804b0d9a15840ff822d029608f45d1404b8cda0e4a020c2dd10521b5c01fc58507dd00f65d18aff14ee2b141118052805b00ec01a86b10d6a030c00083930d5600f403d8aff14ee2bbc111815d005900f635a86b106061b6c5f9823d15e900ee01d83930ada267a01dc6b10d6a1aac01a80c3000200fc03d839503fe00ec01e823d14ee28bc10f802d008208b47218efd0d9e10bc3c5402d94ee2ba401680479aea0c12020c6ab007e1ad41ca83930d62030c0ff8a2f006a076c01d80010bfa125c06f876b15c6485c4ed809700f233743e98efd0d9e11d40b081671bb22d44562403f8db600d435886b5018600f4000823d15ad00f635886ab17461b6c5ca403b818600f401d8ba2807b000401e823d0db62baa01ecaef018a2ab201dc6db17b500d601b834d06663d5c1fc86050cce0d1c0ff822d04ad00be36a8a81077900b6085899c803f061c0c2801b003d008e08d81f703ba00b2008c69919420e040d186331d2a0b841359001039e3c6c7f4838f0ce622a42ff90490ba600bc031400b869a1b0419f867510ed001e287827f1071001618a800a80070b2c00280070a52000c6eb4007800a126c359800706721e043d0869b06c20042003c7a1000a0d84003401f8db20c5c1ba4007800e1e04359849b0d3600463f9887d0c6e0042003c6b3000a126c1b181f7003e17dc052863700461d34079841b1a06001a011c6370e9a224a00fc69b0936409c00286b3208607740fb83630f9a106c1ef8e0280230b84305884c800f0d8c3e681f7067201640ee8e02800b0014003849b0d36178c35d86d2800b00140088606800b001c00286bb0d3618ec43485af0b5a007c011891f006a04d418e894d051a00ec02389691ace015201dc00710d2008c31d891f006a04d431685ad129a0a3400f831d026e16bc00880050d7620cc02a8969010207d401e4035800e126c0208869004618ec2d786bb05860cc2011c0071389007e00388690b5a16bc24d80410c76004435d834d065604d410285650ace007c11382c303fe021200fc63b014e02d448f848f0b9a00ea008c01f0c7600442948007093621a402085cd123e122a00fd23f002214a400380050d76126c34d86cb0aca159c2af84cb10d20e9c01185b5003e1b2426040238b76254c00e8356803f1aec00f40118a52001c00286bb0936484494a872d1c1638d436588690c1a083418780110aa6007e2f3805480231aec02082c300a9001e0068011000e)))) (q (q (ReplayFast.packedGroup 5 0x14c6d9802900021a6400680391e5e274431c83b707960f4c00b8333005617fc48786d3007617242e9863f0d82206440e8f650f861fd401782e90db62a4c5e49213067a25d4515402f8d321a5489484a70065005e02280050026014c6d9802900021a6400680391e5e005a015cba90db601345b940178d7a00bc01b811b0b7d0036307800b808a00a40028db300a6002c00689950055003631c805f0aca19341e780b08017014c02280051b66413c0059003002d002e04e8013008a000434c8029001a172c005400d801a0112029c063008900ee351869f15b50016022803b00521a64002856b110901365498059010627ba002c005008900ee0228155013a003402281550b9600ea005d04f001500ee022815501221af41b08029008a0554009904f013a000434c853b001719ec0058938802700043f980450d32013c7f24001808a018c35886b30d3a0114014899500021b6c549803b161a17745df804d0436004a026cb73132a1b04244881710f2283449e8a0e8077011400086db16e600a402a86330d66265434e868d00760dc419991630d820edc25a402d8d660e44016403b80761fca024c0531781011603a86be8073192c20e402980520052018c58702fe45ba004c3811d2a0bcc0d9800904de411a015c6db15262dcc2ee848913dd00a634c802b005217446764029805200bc01486bd068a00ac10d86db15262dcc1a7830510be207a017c6db246e2a4a015c699130a0552014c55f040a0012013c6a5051d0076302801991f600464368073001b0044003c605005e00340038019209e17fc2c190a10c49006600685830036450c2ff8007003200e403186b5008a274434c801d10ba145c01385c90d2a15146c140278062261a00ec63300ae02bc2c1800d0d6a018c34c86670ce20d247f386d1003a16344118e2907060a2c42a40198052009c1238624800f1a6400685ff0d6a160c34983790d2200e4022801b2286018c319801900ae02bc01585d31eea4824024804d0cce19c41a486d10706001c2c6404d8d6a00342ff802b0d321a4c02680390036450c35a85830d260de417b813b014500ae01c800d0036450c02286930d221a642ff86b50b060de400c805713520d5400e82e5130d006600d806d003200ac038809d10b235244c380650165015e2c18243018100e602286b5001a17fc00d91430b060d34031869912062174333858703a6075c0ec847b1c8e261c904804d0072012433581af00ad0116031869902520d0a017c01b001a14ba003c0070b8a161c36a400780361044302852b0bfe018c05680ab003a086c2e5904f1b26001c01740398c7e00e2017c99d1a9a) (ReplayFast.packedGroup 4 0x1a74004806f003a002c1bd82eb0926003451d8b2713ea499a006ca51092608f401a821f14da06643ba876f0ea639bc12d85a3059a20d45ae400b95de2b1401a8b01003a168c51780270ede29b2004c005003a018c09486b3007e1aac01140058d5600140048bcf0d56002c3598be109261ad457f82eb0d622e8c34e800d036e30042d1880b0f9244544ce400d8d561ad457f82eb0d662f842098127011e284a005c6ab006a1acc5f0805b1649002600486ab0d6202545d140098d561ac45d1859f000a1ad4359868115d22bec577803504461df457180090c5e00f2004cae90086011a002c6ab0d66450a001c6af000a0024001800b001a1b5413186d28017001400480030d3648cc35785a100160ef418f804f06c1002e76485a08007000c00f40098d5e48cc00280090d66007c20887f3001615ac10280490425002e0048005248e1acc3d9801f0d5e014441a40098d5e002442e800f0da9002600586b50012240a005c6af0016098c369800f805a20d2005d2330f55001600286b10cb610ac3d985930cbe002a006cb3b0a661da2002c7e7000a181a005c377129100160088062800300040088044800301140038001001e00a400080450d32004c029800d0072001400b800b00c21af428086d30cce12341cc4017808a0014005801300c2)) (q (ReplayFast.packedGroup 2 0x168c3538083092a211c4fb8db307bd000e54d8015245a23f4004802511f6000c018839700963d4c1a44009801227dc00a8b9900fa002c00d8b7b082201041bd400980120052005c01d0029002600e8006800b001435a800180020ce2002c0050d562a6a002c0050d562dea002c0050d561ac45d186b50d66) (q (ReplayFast.packedGroup 1 0x24001801b003e001401040098012294400c801480130a0400480070029002654d8573162a0a040018b9115be00542ff806f00362e8c5d2800516f6) (ReplayFast.packedGroup 0 0xd5e002c00a80070002005400e88fb00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31895 : (runProg 6 (evenMask 217) (s31895,get4 s31895 0) p31895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h20 h36 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5014 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5858,Z1879,Z1879⟩,⟨(R u116 Z2694 116),Z7438,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z285,Z4224,Z285,Z285⟩,⟨Z1076,(R Z5335 u90 90),Z1076,Z1076⟩,⟨(R Z2052 u36 36),Z6884,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),Z7622,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4524,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5504,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2235,Z7055,Z2235,Z2235⟩,Z3373⟩,⟨⟨Z644,(R Z4811 u76 76),Z644,Z644⟩,⟨Z1574,(R (R Z5674 u36 36) u100 100),Z1574,Z1574⟩,⟨(R u127 Z2439 127),Z7217,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z877 20),(R Z5200 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,Z6138,Z1925,Z1925⟩,⟨(R Z2766 u125 125),Z7494,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4284 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R (R Z5375 u90 90) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z6901,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R Z7700 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4614,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1377,(R Z5566 u112 112),Z1377,Z1377⟩,⟨Z2258,Z7091,Z2258,Z2258⟩,Z3422⟩,⟨⟨Z680,(R Z4853 u76 76),Z680,Z680⟩,⟨(R u1 Z1672 1),(R (R Z5698 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z7268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z943 u3 3),(R Z5240 u112 112),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1965,Z6326,Z1965,Z1965⟩,⟨Z2837,Z7527,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z333 71),Z4356,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5419 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z6953,Z2166,Z2166⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7783 u95 95),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z545,Z4686,Z545,Z545⟩,⟨(R u20 Z1402 20),Z5613,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7141 u95 95),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R Z4925 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,Z5759,Z1732,Z1732⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7322,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨Z194,Z4080,Z194,Z194⟩,⟨Z1028,(R Z5292 u112 112),Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z6446,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7589,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4476 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1223 120),(R Z5457 u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2204,Z7012,Z2204,Z2204⟩,(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩,⟨⟨Z599,(R (R (R Z4772 u36 36) u76 76) u100 100),Z599,Z599⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5654 u36 36) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z7190,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3528⟩,⟨⟨Z773,(R Z4984 u112 112),Z773,Z773⟩,⟨(R Z1764 u100 100),Z5805,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2639,Z7400,Z2639,Z2639⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5021,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z6046,Z1897,Z1897⟩,⟨Z2719,Z7464,Z2719,Z2719⟩⟩,⟨⟨Z289,Z4236,Z289,Z289⟩,⟨Z1088,(R Z5350 u90 90),Z1088,Z1088⟩,⟨(R (R Z2056 u36 36) u56 56),Z6888,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 Z2955 121),Z7639,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,Z4546,Z453,Z453⟩,⟨Z1346,(R (R Z5523 u36 36) u100 100),Z1346,Z1346⟩,⟨Z2239,Z7064,Z2239,Z2239⟩,Z3380⟩,⟨⟨Z650,(R (R (R Z4826 u36 36) u76 76) u100 100),Z650,Z650⟩,⟨Z1611,(R (R (R Z5680 u36 36) u100 100) u112 112),Z1611,Z1611⟩,⟨(R u127 Z2444 127),Z7224,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3887,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R (R Z5210 u36 36) u100 100),Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z6182,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R Z7503 u95 95),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4300 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R (R Z5383 u90 90) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7719,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,Z4632,Z509,Z509⟩,⟨(R Z1389 u95 95),(R (R Z5587 u36 36) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2271,Z7100,Z2271,Z2271⟩,Z3428⟩,⟨⟨Z691,(R Z4863 u76 76),Z691,Z691⟩,⟨(R u65 Z1695 65),Z5715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7282,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u76 76) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z5249 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨(R (R Z2850 u56 56) u63 63),Z7540,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4384,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5433,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6967,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z7819,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u4 Z551 4),Z4716,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1406,Z5623,Z1406,Z1406⟩,⟨Z2325,Z7159,Z2325,Z2325⟩,Z3475⟩,⟨⟨(R u7 Z722 7),Z4933,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5769 u112 112),Z1743,Z1743⟩,⟨(R u116 Z2589 116),Z7333,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4096 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5301,Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z6534 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2914 120),Z7593,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4484 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5471,Z1235,Z1235⟩,⟨Z2219,Z7037,Z2219,Z2219⟩,Z3321⟩,⟨⟨Z615,(R (R Z4786 u76 76) u90 90),Z615,Z615⟩,⟨Z1461,(R (R Z5658 u36 36) u100 100),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z7196,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨Z780,(R (R Z4992 u36 36) u100 100),Z780,Z780⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5819 u112 112),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u116 Z2644 116),Z7406,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5040 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨(R (R Z2743 u54 54) u61 61),Z7476,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4256 u90 90),Z294,Z294⟩,⟨Z1103,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1103,Z1103⟩,⟨Z2083,(R Z6892 u95 95),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7661,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,(R Z4564 u112 112),Z462,Z462⟩,⟨Z1358,(R (R Z5527 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2243,(R Z7073 u95 95),Z2243,Z2243⟩,Z3386⟩,⟨⟨Z654,(R (R (R Z4838 u36 36) u76 76) u100 100),Z654,Z654⟩,⟨Z1649,(R (R Z5685 u36 36) u100 100),Z1649,Z1649⟩,⟨Z2461,Z7245,Z2461,Z2461⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3988 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5223 u36 36) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,Z6206,Z1954,Z1954⟩,⟨(R u126 Z2807 126),(R Z7513 u95 95),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4316,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5395 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z6922,Z2140,Z2140⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7735 u95 95),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4650 u112 112),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1393 u95 95),(R (R (R Z5591 u36 36) u100 100) u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7104,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3443⟩,⟨⟨(R Z701 u94 94),(R Z4881 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z7294,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z5256 u36 36) u100 100),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1975,Z6374,Z1975,Z1975⟩,⟨(R u120 Z2854 120),Z7570,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4408,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5444 u36 36) u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2186,Z6978,Z2186,Z2186⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7834,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4739 u36 36) u76 76) u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,(R Z5633 u112 112),Z1410,Z1410⟩,⟨Z2336,Z7174,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u71 Z736 71),(R Z4946 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z5781,Z1756,Z1756⟩,⟨(R u116 Z2599 116),Z7359,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z6550,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7602 u95 95),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4490 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5481 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,Z7041,Z2224,Z2224⟩,Z3328⟩,⟨⟨Z625,(R (R (R Z4792 u76 76) u90 90) u112 112),Z625,Z625⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5664 u36 36) u100 100),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2403,Z7203,Z2403,Z2403⟩,Z3564⟩,⟨⟨Z798,(R (R Z4996 u36 36) u100 100),Z798,Z798⟩,⟨(R Z1813 u100 100),Z5833,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2649 116),Z7415,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R (R Z5196 u36 36) u90 90) u100 100),Z859,Z859⟩,⟨Z1921,Z6090,Z1921,Z1921⟩,⟨Z2757,Z7490,Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4272 u90 90),Z298,Z298⟩,⟨Z1114,(R (R (R Z5359 u36 36) u90 90) u100 100),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6896,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7693,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4584,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1369,Z5540,Z1369,Z1369⟩,⟨Z2249,Z7083,Z2249,Z2249⟩,Z3413⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4843 u36 36) u76 76) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5691 u36 36) u100 100) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,(R Z7259 u95 95),Z2472,Z2472⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3998 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z922 20),Z5231,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1959,Z6270,Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z7523,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5401 u90 90) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6934,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7747,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4660 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1397,(R (R Z5596 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2310,Z7124,Z2310,Z2310⟩,Z3449⟩,⟨⟨Z705,(R (R Z4887 u76 76) u112 112),Z705,Z705⟩,⟨Z1718,(R Z5736 u112 112),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z7307,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u20 (R u4 Z153 4) 20),Z4056,(R u20 (R u4 Z153 4) 20),(R u20 (R u4 Z153 4) 20)⟩,⟨(R u20 (R u4 Z987 4) 20),(R Z5278 u112 112),(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨(R u7 Z1984 7),Z6390,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7581,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4464,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R (R Z5448 u36 36) u100 100),Z1210,Z1210⟩,⟨Z2191,Z6995,Z2191,Z2191⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u4 Z563 4),(R Z4746 u76 76),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1427,Z5641,Z1427,Z1427⟩,⟨(R Z2345 u125 125),Z7182,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R Z4959 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R Z5796 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,Z7384,Z2632,Z2632⟩,Z3750⟩⟩,⟨⟨⟨Z267,(R (R Z4208 u36 36) u100 100),Z267,Z267⟩,⟨Z1072,(R (R (R Z5328 u36 36) u90 90) u100 100),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z6610,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7615,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4500 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5490 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z7047,Z2230,Z2230⟩,Z3353⟩,⟨⟨Z631,(R Z4800 u76 76),Z631,Z631⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5668 u36 36) u100 100),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2423,Z7208,Z2423,Z2423⟩,Z3570⟩,⟨⟨(R Z808 u112 112),Z5006,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1817,(R Z5843 u112 112),Z1817,Z1817⟩,⟨Z2658,Z7419,Z2658,Z2658⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5015,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z6030,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7447,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z286,(R Z4226 u112 112),Z286,Z286⟩,⟨Z1077,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1077,Z1077⟩,⟨(R (R Z2053 u36 36) u56 56),Z6885,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2951 121),Z7623,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4528 u112 112),Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5509 u36 36) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z7056,Z2236,Z2236⟩,Z3375⟩,⟨⟨Z646,(R Z4817 u76 76),Z646,Z646⟩,⟨(R Z1577 u63 63),(R (R Z5675 u36 36) u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2440,Z7219,Z2440,Z2440⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z879 20),(R (R Z5201 u90 90) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1928,Z6146,Z1928,Z1928⟩,⟨(R Z2767 u125 125),Z7495,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4286 u90 90) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R Z5376 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z6902,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z7702 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4622 u112 112),Z493,Z493⟩,⟨Z1381,(R Z5568 u112 112),Z1381,Z1381⟩,⟨Z2261,Z7096,Z2261,Z2261⟩,Z3424⟩,⟨⟨Z682,(R Z4857 u76 76),Z682,Z682⟩,⟨(R u65 Z1689 65),(R (R Z5700 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z7278,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4014 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,Z5245,Z956,Z956⟩,⟨Z1966,Z6330,Z1966,Z1966⟩,⟨Z2838,Z7528,Z2838,Z2838⟩⟩,⟨⟨Z334,Z4362,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5424 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z6955,Z2171,Z2171⟩,⟨(R u116 Z3117 116),(R Z7784 u95 95),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z547,Z4688,Z547,Z547⟩,⟨(R u20 Z1403 20),Z5615,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7146,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),(R Z5761 u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7326,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4084,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5293 u112 112),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6470,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2908 120),Z7590,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4478 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),Z5462,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2207,Z7022,Z2207,Z2207⟩,Z3317⟩,⟨⟨Z602,(R Z4774 u76 76),Z602,Z602⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5655 u36 36) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z7191,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3530⟩,⟨⟨Z774,Z4985,Z774,Z774⟩,⟨Z1765,Z5812,Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z7401,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5036 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6050,Z1902,Z1902⟩,⟨Z2735,Z7468,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4240,Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5352 u36 36) u90 90) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 Z2059 120),Z6889,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2956 121),Z7646,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,Z4548,Z456,Z456⟩,⟨Z1347,(R (R Z5524 u36 36) u100 100),Z1347,Z1347⟩,⟨Z2240,Z7069,Z2240,Z2240⟩,Z3382⟩,⟨⟨Z651,(R (R Z4831 u76 76) u112 112),Z651,Z651⟩,⟨Z1612,(R (R Z5681 u36 36) u100 100),Z1612,Z1612⟩,⟨(R u127 Z2446 127),Z7232,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5215 u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6190,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7506,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4306 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5385 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6918,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7720,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z514 u3 3),Z4636,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1390 u95 95),(R (R Z5588 u36 36) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7101,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3430⟩,⟨⟨Z693,(R Z4866 u76 76),Z693,Z693⟩,⟨(R u65 Z1698 65),(R Z5718 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z7283,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4024 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5251 u36 36) u100 100) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,Z6362,Z1972,Z1972⟩,⟨(R Z2851 u63 63),Z7552,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5436 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6972,Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z7820,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z553,(R Z4734 u76 76),Z553,Z553⟩,⟨Z1407,(R Z5625 u112 112),Z1407,Z1407⟩,⟨Z2330,Z7160,Z2330,Z2330⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R Z4939 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5770 u112 112),Z1744,Z1744⟩,⟨(R u116 Z2590 116),Z7337,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5303,Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6538,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7594,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4486 u36 36) u100 100) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5474 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z7038,Z2220,Z2220⟩,Z3323⟩,⟨⟨Z620,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5659 u36 36) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u112 112),Z7198,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3546⟩,⟨⟨Z782,(R (R Z4993 u36 36) u100 100),Z782,Z782⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5821 u112 112),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u116 Z2645 116),Z7407,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5045,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z6074,Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),Z7478,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4260 u90 90),Z295,Z295⟩,⟨Z1105,(R (R (R (R Z5356 u36 36) u90 90) u100 100) u112 112),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6893,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7673,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4572,Z473,Z473⟩,⟨Z1359,(R (R Z5528 u36 36) u100 100),Z1359,Z1359⟩,⟨Z2245,Z7076,Z2245,Z2245⟩,Z3388⟩,⟨⟨Z657,(R (R (R Z4839 u36 36) u76 76) u100 100),Z657,Z657⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z5687 u36 36) u100 100) u112 112),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u64 Z2462 64),Z7251,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z5224,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1955,Z6214,Z1955,Z1955⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7515,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4322 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z5397 u90 90) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6926,Z2151,Z2151⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7738 u95 95),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4652 u112 112),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1394,(R (R Z5592 u36 36) u100 100),Z1394,Z1394⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7107,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3445⟩,⟨⟨(R Z702 u94 94),(R (R Z4883 u76 76) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5732 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7295,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4036 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 (R u4 Z978 4) 20),(R Z5261 u112 112),(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z1976,Z6378,Z1976,Z1976⟩,⟨(R u120 Z2855 120),Z7572,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4416,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1193 20),(R (R Z5445 u36 36) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2187,Z6986,Z2187,Z2187⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7837,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z559,(R Z4741 u76 76),Z559,Z559⟩,⟨(R u20 Z1411 20),(R Z5634 u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2339,Z7175,Z2339,Z2339⟩,Z3512⟩,⟨⟨(R u71 Z740 71),(R Z4947 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z5784,Z1757,Z1757⟩,⟨(R u116 Z2602 116),(R Z7364 u95 95),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3733⟩⟩,⟨⟨⟨Z247,(R Z4192 u90 90),Z247,Z247⟩,⟨Z1064,(R (R Z5320 u90 90) u112 112),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z6554,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7606,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4492 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z7042,Z2225,Z2225⟩,Z3341⟩,⟨⟨Z626,(R (R Z4793 u76 76) u90 90),Z626,Z626⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z5665 u36 36) u100 100) u112 112),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2406,Z7204,Z2406,Z2406⟩,Z3566⟩,⟨⟨(R Z805 u76 76),(R (R Z4997 u36 36) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1814 u100 100),(R Z5838 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2651,Z7416,Z2651,Z2651⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z5197 u90 90),Z864,Z864⟩,⟨Z1922,Z6098,Z1922,Z1922⟩,⟨Z2758,Z7491,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),(R Z4276 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1115,Z1115⟩,⟨(R u121 Z2112 121),Z6897,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7697 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4592,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1370,Z5551,Z1370,Z1370⟩,⟨Z2252,Z7084,Z2252,Z2252⟩,Z3415⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4845 u36 36) u76 76) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5693 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u64 Z2474 64),(R Z7262 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4002 u36 36) u76 76) u100 100),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z924 20),Z5233,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1960,Z6294,Z1960,Z1960⟩,⟨(R u126 Z2816 126),Z7524,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4340,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5406 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6940,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7754,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4666 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1398,(R Z5601 u112 112),Z1398,Z1398⟩,⟨Z2313,Z7131,Z2313,Z2313⟩,Z3451⟩,⟨⟨(R u7 Z707 7),(R Z4892 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z5741,Z1720,Z1720⟩,⟨Z2556,Z7308,Z2556,Z2556⟩,Z3692⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R Z4060 u90 90),(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R (R u20 Z992 20) u52 52),Z5283,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u7 Z1986 7),Z6398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2862 127),Z7582,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4472 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R (R Z5449 u36 36) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2194,Z6996,Z2194,Z2194⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u4 Z564 4),(R Z4747 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5645,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z7185,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3522⟩,⟨⟨Z758,Z4964,Z758,Z758⟩,⟨(R Z1761 u100 100),(R Z5797 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2634 u52 52),Z7385,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨Z268,Z4212,Z268,Z268⟩,⟨Z1073,(R Z5329 u90 90),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z6626,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7618,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4506 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5492 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z7049,Z2232,Z2232⟩,Z3355⟩,⟨⟨Z632,(R (R (R Z4801 u36 36) u76 76) u100 100),Z632,Z632⟩,⟨Z1554,(R (R Z5670 u36 36) u100 100),Z1554,Z1554⟩,⟨(R Z2425 u63 63),Z7209,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3572⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5010,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1871,(R Z5845 u112 112),Z1871,Z1871⟩,⟨Z2659,Z7420,Z2659,Z2659⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5016,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z6038,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7449,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z287,(R Z4228 u112 112),Z287,Z287⟩,⟨Z1079,(R Z5342 u90 90),Z1079,Z1079⟩,⟨(R Z2054 u56 56),Z6886,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2952 121),Z7627,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4536,Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5521 u36 36) u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2237,Z7058,Z2237,Z2237⟩,Z3376⟩,⟨⟨Z647,(R (R Z4819 u76 76) u112 112),Z647,Z647⟩,⟨(R Z1579 u63 63),(R (R Z5676 u36 36) u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2441 127),Z7221,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨Z1931,Z6150,Z1931,Z1931⟩,⟨(R Z2769 u125 125),Z7497,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4288 u90 90) u112 112),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1126 u94 94),(R Z5377 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6909,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7712,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z500,(R Z4624 u112 112),Z500,Z500⟩,⟨Z1387,Z5575,Z1387,Z1387⟩,⟨(R Z2264 u36 36),Z7097,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3425⟩,⟨⟨Z683,(R (R Z4861 u76 76) u112 112),Z683,Z683⟩,⟨(R u65 Z1692 65),(R (R Z5703 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z7279,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z5247 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨(R Z2848 u56 56),Z7530,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4376 u36 36) u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1165 71),Z5429,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z6961,Z2173,Z2173⟩,⟨(R Z3120 u128 128),(R Z7786 u95 95),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4702,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,(R Z5618 u112 112),Z1404,Z1404⟩,⟨Z2322,Z7147,Z2322,Z2322⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R Z4930 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u36 36),Z5766,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7328,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4088,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5294 u112 112),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6478,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7591,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4480 u36 36) u100 100),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u120 Z1228 120),Z5464,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2212,Z7023,Z2212,Z2212⟩,Z3318⟩,⟨⟨Z605,(R (R Z4777 u76 76) u112 112),Z605,Z605⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5656 u36 36) u100 100) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z7192,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨Z777,Z4989,Z777,Z777⟩,⟨Z1777,(R Z5817 u112 112),Z1777,Z1777⟩,⟨(R u116 Z2642 116),(R Z7402 u95 95),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5037 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z6054,Z1905,Z1905⟩,⟨(R (R Z2740 u54 54) u61 61),Z7474,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4248,Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5353 u36 36) u90 90) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2072 120),Z6890,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2957 121),Z7649,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4560,Z459,Z459⟩,⟨Z1349,(R (R (R Z5525 u36 36) u100 100) u112 112),Z1349,Z1349⟩,⟨Z2241,Z7070,Z2241,Z2241⟩,Z3384⟩,⟨⟨Z652,(R Z4832 u76 76),Z652,Z652⟩,⟨Z1614,(R (R Z5682 u36 36) u100 100),Z1614,Z1614⟩,⟨(R Z2449 u112 112),Z7242,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5216,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1951,Z6194,Z1951,Z1951⟩,⟨(R u126 Z2803 126),Z7508,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4307 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5388 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z6919,Z2131,Z2131⟩,⟨(R u121 Z3047 121),Z7723,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z515 u3 3),Z4642,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1391,(R (R Z5589 u36 36) u100 100),Z1391,Z1391⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7102,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3433⟩,⟨⟨Z696,(R Z4874 u76 76),Z696,Z696⟩,⟨(R u65 Z1700 65),Z5723,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z7284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4026 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5252 u36 36) u100 100),Z969,Z969⟩,⟨Z1973,(R Z6366 u95 95),Z1973,Z1973⟩,⟨(R u120 Z2852 120),Z7557,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4396 u112 112),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨Z2183,Z6974,Z2183,Z2183⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7824,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4735 u76 76) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u20 Z1408 20),Z5630,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2332,Z7162,Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5772 u112 112),Z1746,Z1746⟩,⟨Z2596,Z7347,Z2596,Z2596⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,Z5308,Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z6542,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7596,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4487 u36 36) u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z7039,Z2222,Z2222⟩,Z3326⟩,⟨⟨Z621,(R (R Z4789 u76 76) u90 90),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5661 u36 36) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z7199,Z2401,Z2401⟩,Z3550⟩,⟨⟨Z783,(R (R Z4994 u36 36) u100 100),Z783,Z783⟩,⟨(R (R Z1790 u3 3) u36 36),Z5826,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u116 Z2646 116),Z7412,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3854,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z854 65),(R Z5193 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z6078,Z1919,Z1919⟩,⟨Z2748,Z7479,Z2748,Z2748⟩⟩,⟨⟨Z296,(R (R (R Z4266 u36 36) u90 90) u100 100),Z296,Z296⟩,⟨Z1106,(R (R (R Z5357 u36 36) u90 90) u100 100),Z1106,Z1106⟩,⟨(R u57 Z2089 57),Z6894,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7674,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z484,Z4576,Z484,Z484⟩,⟨Z1363,(R (R Z5530 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2246,Z7078,Z2246,Z2246⟩,Z3390⟩,⟨⟨Z663,(R (R (R Z4840 u36 36) u76 76) u100 100),Z663,Z663⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z5688 u36 36) u100 100) u112 112),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2463,Z7253,Z2463,Z2463⟩,Z3635⟩⟩,⟨⟨⟨Z35,(R Z3992 u76 76),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z5227,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1956,Z6238,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7516,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4324 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5398 u90 90) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6932,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7742,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z535,(R Z4654 u112 112),Z535,Z535⟩,⟨Z1395,(R (R Z5593 u36 36) u100 100),Z1395,Z1395⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7112,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3446⟩,⟨⟨(R Z703 u94 94),(R (R Z4884 u76 76) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,(R Z5733 u112 112),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z7297,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5270 u112 112),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7578,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4422 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1194 20),(R (R Z5446 u36 36) u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2188,Z6988,Z2188,Z2188⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7843,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4744 u76 76) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u20 Z1412 20),(R Z5636 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2342 u125 125),Z7176,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩,⟨⟨(R u71 Z742 71),(R Z4950 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5789 u112 112),Z1758,Z1758⟩,⟨Z2611,Z7377,Z2611,Z2611⟩,Z3737⟩⟩,⟨⟨⟨Z261,Z4196,Z261,Z261⟩,⟨Z1067,(R Z5321 u90 90),Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z6566,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4494 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5488 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z7043,Z2226,Z2226⟩,Z3351⟩,⟨⟨Z628,(R (R Z4794 u76 76) u90 90),Z628,Z628⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5666 u36 36) u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2408,Z7205,Z2408,Z2408⟩,Z3568⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4998 u36 36) u100 100),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1815 u100 100),(R Z5839 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z7417,Z2655,Z2655⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z866 20),(R Z5198 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1923,Z6114,Z1923,Z1923⟩,⟨Z2761,(R Z7492 u95 95),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),(R Z4278 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,(R (R Z5366 u90 90) u112 112),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z6898,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z7698 u95 95),Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4596 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1375,(R Z5552 u112 112),Z1375,Z1375⟩,⟨Z2254,(R Z7086 u95 95),Z2254,Z2254⟩,Z3417⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4847 u36 36) u76 76) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5694 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7266,Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4004 u36 36) u76 76) u100 100),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z926 20),(R (R Z5235 u36 36) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1961,Z6310,Z1961,Z1961⟩,⟨(R u126 Z2818 126),Z7525,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4342 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5408 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2163,Z6946,Z2163,Z2163⟩,⟨Z3071,(R Z7770 u95 95),Z3071,Z3071⟩⟩,⟨⟨(R Z543 u76 76),(R Z4668 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1400,Z5606,Z1400,Z1400⟩,⟨(R (R Z2316 u46 46) u61 61),Z7133,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u7 Z710 7),(R Z4899 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5754 u112 112),Z1729,Z1729⟩,⟨Z2560,Z7309,Z2560,Z2560⟩,Z3694⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z4064,(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1023,(R Z5285 u112 112),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6410,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2865 127),Z7584,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4474 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1217 120),(R (R Z5450 u36 36) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2196,Z6998,Z2196,Z2196⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u4 Z566 4),(R Z4749 u76 76),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5648,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z7188,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨Z770,(R (R Z4967 u36 36) u100 100),Z770,Z770⟩,⟨(R Z1762 u100 100),(R Z5798 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2635 u52 52),Z7387,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨Z269,Z4216,Z269,Z269⟩,⟨Z1074,(R Z5332 u90 90),Z1074,Z1074⟩,⟨(R u71 Z2023 71),Z6650,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z7619,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4508 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),Z5494,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2233,Z7053,Z2233,Z2233⟩,Z3359⟩,⟨⟨Z635,(R Z4803 u76 76),Z635,Z635⟩,⟨Z1558,(R (R Z5672 u36 36) u100 100),Z1558,Z1558⟩,⟨(R Z2426 u63 63),Z7211,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3574⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5012,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1873,(R Z5848 u112 112),Z1873,Z1873⟩,⟨Z2665,Z7428,Z2665,Z2665⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,Z6042,Z1895,Z1895⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7455 u95 95),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z288,Z4232,Z288,Z288⟩,⟨Z1082,(R (R Z5345 u90 90) u112 112),Z1082,Z1082⟩,⟨(R (R Z2055 u36 36) u56 56),Z6887,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2953 121),Z7637,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,Z4540,Z452,Z452⟩,⟨Z1341,(R (R Z5522 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2238,Z7062,Z2238,Z2238⟩,Z3378⟩,⟨⟨Z649,(R Z4821 u76 76),Z649,Z649⟩,⟨Z1606,(R (R Z5678 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z7223,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R Z5206 u90 90),Z897,Z897⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨(R Z2770 u125 125),Z7502,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4292 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z5380 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6911,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z7715,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4628,Z503,Z503⟩,⟨(R Z1388 u95 95),Z5582,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2266 u36 36),Z7099,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3427⟩,⟨⟨Z689,(R Z4862 u76 76),Z689,Z689⟩,⟨(R u65 Z1694 65),(R Z5710 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z7280,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5248 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,Z6354,Z1969,Z1969⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7533 u95 95),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4380,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5431 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6965,Z2175,Z2175⟩,⟨(R u126 Z3204 126),Z7818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z550,Z4714,Z550,Z550⟩,⟨(R u20 Z1405 20),Z5620,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2323,Z7158,Z2323,Z2323⟩,Z3472⟩,⟨⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u36 36),(R Z5768 u112 112),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7329,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5296 u112 112),Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z6510,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7592,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z387,(R (R Z4482 u36 36) u100 100),Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z5466 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2217,Z7026,Z2217,Z2217⟩,Z3319⟩,⟨⟨Z609,(R (R Z4784 u76 76) u90 90),Z609,Z609⟩,⟨Z1447,(R (R Z5657 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z7195,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨Z779,(R (R Z4991 u36 36) u100 100),Z779,Z779⟩,⟨Z1779,(R Z5818 u112 112),Z1779,Z1779⟩,⟨(R u116 Z2643 116),Z7405,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5038 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z6062,Z1908,Z1908⟩,⟨(R (R Z2741 u54 54) u61 61),Z7475,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4254 u90 90),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5354 u36 36) u90 90) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6891,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2961 121),(R Z7654 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,(R Z4562 u112 112),Z461,Z461⟩,⟨Z1352,(R (R Z5526 u36 36) u100 100),Z1352,Z1352⟩,⟨Z2242,Z7072,Z2242,Z2242⟩,Z3385⟩,⟨⟨Z653,(R Z4836 u76 76),Z653,Z653⟩,⟨(R u64 Z1616 64),(R (R Z5683 u36 36) u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,Z7244,Z2459,Z2459⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),Z5220,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1952,Z6202,Z1952,Z1952⟩,⟨(R u126 Z2806 126),Z7512,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4308 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5390 u90 90) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6920,Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z7727,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z517 u3 3),Z4644,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1392 u95 95),(R (R Z5590 u36 36) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7103,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3441⟩,⟨⟨(R Z699 u94 94),(R (R Z4876 u76 76) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5725 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7293,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R Z5254 u36 36) u100 100),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7568,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4400,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u20 Z1183 20),(R (R Z5443 u36 36) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2185,Z6976,Z2185,Z2185⟩,⟨(R u127 Z3254 127),Z7833,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4736 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u20 Z1409 20),(R Z5632 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2334,Z7173,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u71 Z733 71),(R (R Z4945 u90 90) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨(R u116 Z2598 116),Z7356,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4114,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z5314 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6546,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2920 120),(R Z7599 u95 95),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4488 u36 36) u100 100) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),Z5479,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z7040,Z2223,Z2223⟩,Z3327⟩,⟨⟨Z623,(R (R Z4790 u76 76) u90 90),Z623,Z623⟩,⟨Z1490,(R (R Z5663 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2402,Z7202,Z2402,Z2402⟩,Z3563⟩,⟨⟨Z787,(R (R (R Z4995 u36 36) u100 100) u112 112),Z787,Z787⟩,⟨(R Z1791 u3 3),Z5830,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2647 116),Z7413,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5194 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z6082,Z1920,Z1920⟩,⟨Z2755,Z7489,Z2755,Z2755⟩⟩,⟨⟨Z297,(R (R (R Z4268 u36 36) u90 90) u100 100),Z297,Z297⟩,⟨Z1108,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7675,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4582,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1365,(R Z5535 u112 112),Z1365,Z1365⟩,⟨Z2248,Z7082,Z2248,Z2248⟩,Z3412⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z4842 u36 36) u76 76) u100 100) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z5689 u36 36) u100 100) u112 112),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u64 Z2464 64),Z7254,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3996 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 Z921 20),(R Z5228 u112 112),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1957,Z6254,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7518,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4328,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R Z5399 u90 90) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6933,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7743,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z538,(R Z4658 u112 112),Z538,Z538⟩,⟨(R u20 Z1396 20),(R (R Z5594 u36 36) u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2295,Z7122,Z2295,Z2295⟩,Z3447⟩,⟨⟨(R Z704 u94 94),(R (R Z4885 u76 76) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,(R Z5734 u112 112),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7301,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 (R u4 Z984 4) 20),Z5273,(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨(R u7 Z1981 7),Z6386,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7579 u95 95),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4444 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5447 u36 36) u100 100) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2189,Z6993,Z2189,Z2189⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z4745 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u20 Z1414 20),Z5638,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2344 u125 125),Z7178,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩,⟨⟨(R u71 Z746 71),(R (R Z4954 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),Z5794,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z7383,Z2613,Z2613⟩,Z3738⟩⟩,⟨⟨⟨Z264,Z4200,Z264,Z264⟩,⟨Z1070,(R Z5325 u90 90),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z6578 u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7612,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4495 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5489 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z7044 u95 95),Z2228,Z2228⟩,Z3352⟩,⟨⟨Z629,(R (R Z4797 u76 76) u90 90),Z629,Z629⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5667 u36 36) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2412,Z7207,Z2412,Z2412⟩,Z3569⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5000 u36 36) u100 100),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1816 u100 100),(R Z5841 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2656,Z7418,Z2656,Z2656⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z875 20),(R Z5199 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨Z2764,Z7493,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),(R Z4280 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5371 u90 90),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7699 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4598,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R Z5559 u112 112),Z1376,Z1376⟩,⟨Z2255,Z7089,Z2255,Z2255⟩,Z3420⟩,⟨⟨Z679,(R (R Z4852 u76 76) u112 112),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5696 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7267,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4008 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z5237,Z935,Z935⟩,⟨Z1963,Z6318,Z1963,Z1963⟩,⟨Z2825,Z7526,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4344 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5413 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z6951,Z2164,Z2164⟩,⟨(R u64 Z3077 64),(R Z7782 u95 95),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4676,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1401,(R Z5610 u112 112),Z1401,Z1401⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7139 u95 95),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3456⟩,⟨⟨(R u7 Z713 7),(R Z4921 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,Z5755,Z1731,Z1731⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7314,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R Z4076 u36 36) u100 100),(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨Z1025,Z5290,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2869 127),(R Z7588 u95 95),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4475 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R (R Z5452 u36 36) u100 100),Z1222,Z1222⟩,⟨Z2198,(R Z7003 u95 95),Z2198,Z2198⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z569,(R (R Z4768 u76 76) u90 90),Z569,Z569⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5653 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2380 126),Z7189,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩,⟨⟨Z771,(R (R Z4979 u36 36) u100 100),Z771,Z771⟩,⟨Z1763,(R Z5800 u112 112),Z1763,Z1763⟩,⟨(R Z2637 u52 52),Z7398,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨Z270,Z4220,Z270,Z270⟩,⟨Z1075,(R (R Z5333 u90 90) u112 112),Z1075,Z1075⟩,⟨Z2030,Z6654,Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7620,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4516,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5497,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2234,Z7054,Z2234,Z2234⟩,Z3372⟩,⟨⟨Z641,(R (R Z4806 u76 76) u112 112),Z641,Z641⟩,⟨Z1564,(R (R (R Z5673 u36 36) u100 100) u112 112),Z1564,Z1564⟩,⟨Z2438,Z7216,Z2438,Z2438⟩,Z3575⟩,⟨⟨Z811,Z5013,Z811,Z811⟩,⟨Z1874,Z5855,Z1874,Z1874⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7429,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31895 ok31895)
