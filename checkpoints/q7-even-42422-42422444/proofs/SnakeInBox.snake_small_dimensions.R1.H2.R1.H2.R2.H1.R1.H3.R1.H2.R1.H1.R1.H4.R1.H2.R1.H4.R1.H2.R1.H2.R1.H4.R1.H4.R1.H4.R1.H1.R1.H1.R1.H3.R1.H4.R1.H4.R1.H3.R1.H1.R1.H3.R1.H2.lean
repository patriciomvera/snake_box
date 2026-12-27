import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s33854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 117653515976728) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1080981565830070358) (lf 14161584323) (lf 14161584323)) (node (lf 1062978719843958954) (lf 6272586621870053474326) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9740205143287027277830) (lf 1080958476085461003) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8486466138791496826924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 5682272789415183171592) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8191120065332397817882) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 900822189384204346) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 8855464075059188760628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 7453277314084833198088) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 8781559996377811468324) (lf 3293453) (lf 3293453))) (node (node (lf 12550660251) (lf 1053962166686400523) (lf 12550660251) (lf 12550660251)) (node (lf 855787295844155546) (lf 1116994970223116346) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504023779) (lf 6272640659568023879692) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7674755366246876266558) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 109960223064075) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 109957605818392) (lf 15369281699) (lf 15369281699)) (node (lf 13490495621) (lf 8855473103149164445786) (lf 13490495621) (lf 13490495621)) (node (lf 13503521126143666798638) (lf 828752501456273430) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9887652990688889487364) (lf 963869285364187188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 9150620983040286703660) (lf 24741897609229) (lf 24741897609229)) (node (lf 129755929673868) (lf 6272586614173472079880) (lf 129755929673868) (lf 129755929673868)) (node (lf 2105533) (lf 6494001599448057430048) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1116998268757737526) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 7453367386077380771848) (lf 14967038103) (lf 14967038103)) (node (lf 3293463) (lf 936839987327451174) (lf 3293463) (lf 3293463))) (node (node (lf 12684796045) (lf 131950724382816) (lf 12684796045) (lf 12684796045)) (node (lf 35738356211743) (lf 8486466149786613104704) (lf 35738356211743) (lf 35738356211743)) (node (lf 129757741858980) (lf 7453367388276404027404) (lf 129757741858980) (lf 129757741858980)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 9060483096) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 1080989262411497496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 8855473108646722584676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211025) (lf 7453277321781414592534) (lf 7584211025) (lf 7584211025))) (node (node (lf 385055) (lf 1080962875944468532) (lf 385055) (lf 385055)) (node (lf 6936768500368374268044) (lf 8412580087702768582708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 7674566185375712411656) (lf 14966972619) (lf 14966972619)) (node (lf 140753462083774) (lf 855771894828744736) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12147925125) (lf 1116998270033264704) (lf 12147925125) (lf 12147925125)) (node (lf 101716973740197) (lf 1053962166686400566) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060489244826) (lf 6124985642184786214924) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 8191264189316566958122) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 1080990361923141643) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 9150666030031676768320) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255434215590) (lf 828750302298767380) (lf 135255434215590) (lf 135255434215590)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 837764092583575563) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 7379535393577343860780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 828739306377019400) (lf 14027399365) (lf 14027399365)) (node (lf 1153054011731607728) (lf 7674755344256643710998) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1695903) (lf 9328918582) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8634040095779488186420) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 747672309632122888) (lf 16174948553) (lf 16174948553)) (node (lf 3326211) (lf 765702101304426532) (lf 3326211) (lf 3326211))) (node (node (lf 117658348609670) (lf 1026938371845161046) (lf 117658348609670) (lf 117658348609670)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 675616914617319436) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 107764488126532) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 1053936877918584856) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 1117002666804510792) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361844068057160) (lf 855785094202769428) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3309929)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 981886979388424216) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064244931) (lf 8855473100950141190230) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1941739) (lf 6493974572352735019030) (lf 1941739) (lf 1941739))) (node (node (lf 1138699) (lf 98965106638900) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 8486484153190006341676) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906513099) (lf 6272568599774962565128) (lf 15906513099) (lf 15906513099)) (node (lf 2040055) (lf 855768596293861402) (lf 2040055) (lf 2040055))) (node (node (lf 14026940553) (lf 102263910301754) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 9150620987438333214772) (lf 16174686383) (lf 16174686383)) (node (lf 14094467220) (lf 855785093397463048) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 7453277330577507614758) (lf 3244303) (lf 3244303))) (node (node (lf 14698373275) (lf 1117012563415990362) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 9150620990736868098106) (lf 12685107381) (lf 12685107381)) (node (lf 15772475619) (lf 6494019602851450667020) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 936856480001867844) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 94567328481304) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1080973869248479256) (lf 15369347237) (lf 15369347237)) (node (lf 1876165) (lf 9150666044325327929434) (lf 1876165) (lf 1876165)) (node (lf 16175194343) (lf 828753600967917590) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187981) (lf 981883684142137396) (lf 1187981) (lf 1187981)) (node (lf 1351104630041640972) (lf 1026919677798301748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 7231817306008113594376) (lf 5436465223) (lf 5436465223)) (node (lf 17249001695) (lf 7453232291282698944544) (lf 17249001695) (lf 17249001695))) (node (node (lf 12013756563) (lf 963875882702389312) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1026930672914726966) (lf 12550840499) (lf 12550840499)) (node (lf 2040023) (lf 909801896486158344) (lf 2040023) (lf 2040023)) (node (lf 3195163) (lf 7010555475006696325162) (lf 3195163) (lf 3195163))) (node (node (lf 103364428988556) (lf 1035953267681312868) (lf 103364428988556) (lf 103364428988556)) (node (lf 11732417495893935505438) (lf 8855419045659984740416) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 7674755338759085572108) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 126452897726488) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1117021358502264856) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 9150666049822886068324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792661942320) (lf 909828289865531414) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187979) (lf 102263641554998) (lf 1187979) (lf 1187979)) (node (lf 8707709974640019669132) (lf 9150449850652492824628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 6493992579054663139336) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105537) (lf 909815090625691680) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 109960223260744) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 128649974775862) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 855780690921766960) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 8486466154184659615816) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016421) (lf 8191075026037589147668) (lf 8121016421) (lf 8121016421)) (lf 3318163))) (node (node (node (lf 319495) (lf 900814492534374444) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 8043645201829859950636) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362699776136) (lf 7674476113383164837896) (lf 114362699776136) (lf 114362699776136)) (node (lf 679987) (lf 7453205266386399789082) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 126452897726518) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8412697181293080428596) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8781397851398063046664) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 792723699068698660) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 1035945568885194763) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 8412616119798322495546) (lf 32439015923739) (lf 32439015923739)) (node (lf 1004422578034032798) (lf 6272586616372495335436) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326257) (lf 114361557975110) (lf 3326257) (lf 3326257))) (node (node (lf 10625756967207516225552) (lf 837768490630152216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595545776) (lf 9150611991234194735176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1630363545429098538) (lf 7674701299961603538964) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1080966172666970136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1026940568519573594) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177901) (lf 720658408449245206) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 837768490630152203) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 1026915279752134700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906463885) (lf 7231799291609604079624) (lf 15906463885) (lf 15906463885)) (node (lf 2023639) (lf 909811792090808346) (lf 2023639) (lf 2023639))) (node (node (lf 7674638256168252833928) (lf 1035930177937129530) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686381) (lf 900822184887795766) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907527) (lf 936849886690279432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178773) (lf 936849888703545382) (lf 3178773) (lf 3178773))) (node (node (lf 10805797005) (lf 125353386082400) (lf 10805797005) (lf 10805797005)) (node (lf 12953559213) (lf 8043681241621995257920) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 7010555458514021908492) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 936859778536783942) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 102263641554968) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 1080983764853276696) (lf 99517413499013) (lf 99517413499013)) (node (lf 56629748359235) (lf 1117018059967332448) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411994831) (lf 8191102048734865047574) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11610988677) (lf 1026919680415924276) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 7379535397975390371892) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 6125039683181291503624) (lf 6375989323) (lf 6375989323)) (node (lf 17248805055) (lf 792721500045443104) (lf 17248805055) (lf 17248805055))) (node (node (lf 29138736029715) (lf 1026926274868150283) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824083) (lf 117654187327542) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 909828291207708714) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 1080989262411497483) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 1080969471202164800) (lf 106115691405471) (lf 106115691405471)) (node (lf 6912794663) (lf 7453160227091591118868) (lf 6912794663) (lf 6912794663)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 8486313016404165951532) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363505) (lf 855766397270605846) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695889) (lf 105557411676171) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8412616116499787612212) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 7453223270889304653832) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 8191264183819008819232) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 1035937874518523976) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 1080989262411497526) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690001951) (lf 7674512144379207122956) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 936845484885590064) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 1117024657037197323) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 981894676372734024) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121016393) (lf 7674584206371291693076) (lf 8121016393) (lf 8121016393)) (lf 3514795))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 9150449846254446313516) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175328513094792527882) (lf 5682263782215928414216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 128652189450294) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9150566944242804670516) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 765686708141637640) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 855774093852000292) (lf 3227913) (lf 3227913))) (node (node (lf 1261025489527668744) (lf 1117010364661170262) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105016045559979) (lf 8486466146488078221370) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510223393) (lf 8781343810401557757964) (lf 6510223393) (lf 6510223393)) (node (lf 3473717) (lf 999910180299456586) (lf 3473717) (lf 3473717))) (node (node (lf 105563922088080) (lf 98962489376792) (lf 105563922088080) (lf 105563922088080)) (node (lf 4765294659) (lf 9150639012831959007304) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245291) (lf 909808493555925012) (lf 131407546245291) (lf 131407546245291)) (lf 3260783)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1053947873035026456) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 8634103167064992415834) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 8781370837496880168982) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 864790093830291508) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 8486529189186280128556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 8191029983444245594120) (lf 15906414733) (lf 15906414733)) (node (lf 16712130745) (lf 8191264180520473935898) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 1080966174210916410) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 900825483422728246) (lf 16174817457) (lf 16174817457)) (node (lf 12618104419007622332438) (lf 855758700689211400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 7453340380972290916390) (lf 3162391) (lf 3162391))) (node (node (lf 12684845197) (lf 126450683084811) (lf 12684845197) (lf 12684845197)) (node (lf 1548461) (lf 8633977051981774651456) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 909828289194442764) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 1071971067906097222) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 109960223064088) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 131948912312344) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834057990211) (lf 1080992560946430048) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040911055) (lf 7453250300183650320406) (lf 16040911055) (lf 16040911055))) (node (node (lf 385041) (lf 1053941277911760948) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 8855274923874838855732) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 7010483398720960593928) (lf 7449862223) (lf 7449862223)) (node (lf 16040845503) (lf 101165807747104) (lf 16040845503) (lf 16040845503))) (node (node (lf 1243022085866012676) (lf 1053947874981527616) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 169328347856932) (lf 1080981565829988406) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 5534689831825006821388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 909820588183830570) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 9150611986836148224064) (lf 12819325103) (lf 12819325103)) (node (lf 135805726941351) (lf 7453178241490100633620) (lf 135805726941351) (lf 135805726941351)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 94567060127788) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 981879282806997036) (lf 12416589989) (lf 12416589989)) (node (lf 5436416069) (lf 6051162634893771505672) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011731837136) (lf 909809593067552790) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1302663) (lf 117653515976715) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 9150485879449511854132) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 6494001586253917896712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 1117002667811340360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1080992560946430006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393488019486) (lf 6051207673089068548108) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440941) (lf 8781560002974881234992) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 981879282806915096) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 9150566955237920948296) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098313) (lf 7453250299084138692628) (lf 8121098313) (lf 8121098313)) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 1026915282369413164) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 8412616112101741101100) (lf 58827831861283) (lf 58827831861283)) (node (lf 15772278987) (lf 666607516339306504) (lf 15772278987) (lf 15772278987)) (node (lf 135255098540210) (lf 6494019610548032061466) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 136348502523958) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 1080962874132398132) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 828759097586614280) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 936838887815823396) (lf 3178765) (lf 3178765))) (node (node (lf 10404368998033136959498) (lf 1026940571136852058) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911211163) (lf 9150566947541339553850) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 828752500785184780) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7674728344649111994430) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 1080962874132037656) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 9150566962934502342742) (lf 5570617411) (lf 5570617411)) (node (lf 129207851638955) (lf 8191264177221939052564) (lf 129207851638955) (lf 129207851638955)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 125351036895256) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1117010363385905238) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 7453178242589612261398) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 13490004101) (lf 1116987274648551468) (lf 13490004101) (lf 13490004101)) (node (lf 102816082665643) (lf 8855401020266358947884) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 5903633718300100444168) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 7010555466210603302938) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 963872583899070522) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333661712) (lf 9150611980239078457396) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728709) (lf 7674638242969750470664) (lf 1728709) (lf 1728709)) (node (lf 3326221) (lf 6494019617145101828134) (lf 3326221) (lf 3326221))) (node (node (lf 14698143899) (lf 1080983766396960858) (lf 14698143899) (lf 14698143899)) (node (lf 846779546229620890) (lf 8486529196882861523002) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772459235) (lf 7010510422517748121612) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 8191264200311683235902) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 117656804573195) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1026930672914726936) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 9150621008329054142554) (lf 15369576645) (lf 15369576645)) (node (lf 13503516619794991923246) (lf 7231862349700968775702) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1206988890464952330) (lf 963869285632622644) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26941055082509) (lf 9150666019036560490540) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332327052) (lf 6493947543058389352456) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941693) (lf 828753601639006240) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 963880277192015926) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 7674728314962298044424) (lf 16577650839) (lf 16577650839)) (node (lf 3424537) (lf 7674755353052736733222) (lf 3424537) (lf 3424537))) (node (node (lf 87971266199692) (lf 136348502524000) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576148527) (lf 8855401031261475225664) (lf 34638576148527) (lf 34638576148527)) (node (lf 125909249589412) (lf 909804095509413900) (lf 125909249589412) (lf 125909249589412)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 9328918552) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1117018059967332376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210993) (lf 855785094336987158) (lf 7584210993) (lf 7584210993))) (node (node (lf 647199) (lf 1116991672695062580) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 8486367063997741006900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 8191075019440519381000) (lf 16040714443) (lf 16040714443)) (node (lf 135255903944894) (lf 7453340377673756033056) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1220741) (lf 963880280480464968) (lf 1220741) (lf 1220741)) (node (lf 101716973740181) (lf 1080983764853276726) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489179290) (lf 6272559594774731063308) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 8781559999676346351658) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 1080990363735162982) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 8043744296414825070664) (lf 175926223028272) (lf 175926223028272)) (node (lf 135255904018598) (lf 720657308937617428) (lf 135255904018598) (lf 135255904018598)) (lf 3490135))) (node (node (node (lf 1105927) (lf 837764098019508268) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 8412553061706957799468) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455598217) (lf 7010393326728413020168) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011597390000) (lf 8191264178321450680342) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1695919) (lf 125353386082358) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8855401024664405458996) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 7453232278088559411208) (lf 14027399313) (lf 14027399313)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 1026938369496236043) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261812) (lf 7896107285733515526202) (lf 136352328261812) (lf 136352328261812)) (node (lf 14967070879) (lf 7453160222693544607756) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 909834889216999492) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293649) (lf 1080958476085461016) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197695665) (lf 8486529204579442917448) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 101165002440724) (lf 1925227) (lf 1925227)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1026922976333217816) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 828750302432985110) (lf 15906726061) (lf 15906726061))) (node (node (lf 106507) (lf 98959670804491) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 8634058105779951190060) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027415693) (lf 6493929528659879837704) (lf 14027415693) (lf 14027415693)) (node (lf 16712130791) (lf 7453340374375221149722) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 1026922978682372154) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 8855491096656953032756) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 882806691161735176) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 855785095410728998) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 1117012562409111563) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 9150639005135377612858) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 7010528436916257636364) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 999906875724578884) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 98965106622488) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 1117002666804314136) (lf 12148056197) (lf 12148056197)) (node (lf 1613957) (lf 1035953265466703968) (lf 1613957) (lf 1613957)) (node (lf 16175194319) (lf 7010510428015306260502) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611021453) (lf 98965375418420) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510409228) (lf 1035926877187260468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 693629114103578632) (lf 6376005711) (lf 6376005711)) (node (lf 17249001663) (lf 7674593220167616217120) (lf 17249001663) (lf 17249001663))) (node (node (lf 14161240211) (lf 981890280943468608) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1080973869248479286) (lf 12148170915) (lf 12148170915)) (node (lf 16711868617) (lf 936823494653034504) (lf 16711868617) (lf 16711868617)) (node (lf 3244315) (lf 792726997603581994) (lf 3244315) (lf 3244315))) (node (node (lf 103364831641740) (lf 1035953265466703883) (lf 103364831641740) (lf 103364831641740)) (node (lf 11732417495893667069982) (lf 9150566950839874437184) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913024071) (lf 8191264172823892541452) (lf 6913024071) (lf 6913024071)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 126453166161944) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1117024657037197336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9150639029324633423974) (lf 1646665) (lf 1646665)) (node (lf 132507192107217) (lf 936849887629803542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187975) (lf 102258474139659) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 7896107282434980642868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 828752500516749320) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018097) (lf 936836688792567840) (lf 17249018097) (lf 17249018097))) (node (node (lf 47830433718291) (lf 1026930675263766600) (lf 47830433718291) (lf 47830433718291)) (node (lf 846777897163571364) (lf 131948912312374) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690034775) (lf 7231790286609372577804) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 7453340386469849055280) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 1117021359509012586) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 8634040106774604464200) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040457) (lf 6272631656766815633428) (lf 6913040457) (lf 6913040457)) (lf 3342687))) (node (node (node (lf 581639) (lf 900814488306286603) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 864785692898099244) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 8190984947447971807240) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 6272631660065350516762) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 126450682740747) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8486484157588052852788) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 6494019600652427411464) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 7453277329477995986980) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527685140) (lf 1035945571368353878) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414164371814629418) (lf 8633977048683239768122) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 6493947545257412608012) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 122058139484230) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 864790088797028376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545760) (lf 8855473093253559795784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1630363545428901930) (lf 882786895523250196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539307)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 1080983764853325914) (lf 13490495683) (lf 13490495683)) (node (lf 1941733) (lf 7453205264187376533526) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 837768496066019380) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1053936877919010860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513093) (lf 675614715594063880) (lf 15906513093) (lf 15906513093)) (node (lf 16577781975) (lf 936833390257684506) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1035930175722176523) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 102261024309302) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 999900283486847014) (lf 3195157) (lf 3195157))) (node (node (lf 12684894363) (lf 125351037239307) (lf 12684894363) (lf 12684894363)) (node (lf 1581245) (lf 900825485033406528) (lf 1581245) (lf 1581245)) (node (lf 8634112179769926238370) (lf 792710504929165324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408193) (lf 999910174259494982) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 102263909990424) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1117012562409111576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1053968763756265568) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411994799) (lf 8781397859094644441110) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1417357) (lf 1035926879402246196) (lf 1417357) (lf 1417357)) (node (lf 103915460059301) (lf 837768493180338228) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 6272613635771236352008) (lf 7449731147) (lf 7449731147)) (node (lf 16577847519) (lf 7453277327278972731424) (lf 16577847519) (lf 16577847519))) (node (node (lf 29138736029701) (lf 1035933476472012864) (lf 29138736029701) (lf 29138736029701)) (node (lf 837768498751226002) (lf 1026938369496236086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107521051) (lf 8191264170624869285896) (lf 6107521051) (lf 6107521051)) (node (lf 3178785) (lf 855777392386883626) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 1080989264223535204) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 1116998268757999680) (lf 12953575611) (lf 12953575611)) (node (lf 56631493189671) (lf 7674521155976508391444) (lf 56631493189671) (lf 56631493189671)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 136348770959384) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 8633886968994110799916) (lf 12416589991) (lf 12416589991)) (node (lf 5436416071) (lf 5534653800828964536328) (lf 5436416071) (lf 5436416071)) (node (lf 132507191877809) (lf 7453340372176197894166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302667) (lf 105562444922934) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 8486403092794760036404) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 8191093033839028895752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3187075) (lf 8781559994178788212768) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 1035937874786959432) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 1117018059967332406) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909938767) (lf 8191020978444014092300) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 1071953475719970864) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 1117024658312331376) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 8412697192288196706376) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121098341) (lf 7453232284685629177876) (lf 8121098341) (lf 8121098341)) (lf 3391845))) (node (node (node (lf 1122313) (lf 94564442800139) (lf 1122313) (lf 1122313)) (node (lf 58826892337187) (lf 7896107278036934131756) (lf 58826892337187) (lf 58826892337187)) (node (lf 12175328519692063694858) (lf 6124985639985762959368) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1859795) (lf 6272640667264605274138) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 131950455947318) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1026919677798645812) (lf 16040452263) (lf 16040452263)) (node (lf 1761491) (lf 7453250292487068925960) (lf 1761491) (lf 1761491)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1026940568519524359) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 8412697184591615311930) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457250336) (lf 6125039685380314759180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 1071967774337515594) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 1026919677798285336) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 9150666034429723279432) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 936830091722801172) (lf 131407411962059) (lf 131407411962059)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1080969471201902616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 8855464095949909688410) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929895) (lf 6125057705276382412822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 900818890580885556) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8855464070661142249516) (lf 1417261) (lf 1417261)) (node (lf 129756332376260) (lf 8781325793804024987656) (lf 129756332376260) (lf 129756332376260)) (node (lf 17249018041) (lf 8781559990880253329434) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659219) (lf 1080966172666970123) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 981890277923356726) (lf 16174686353) (lf 16174686353)) (node (lf 12618104422856248573974) (lf 7453340364479616499720) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 882796791127900198) (lf 3211543) (lf 3211543))) (node (node (lf 10805747853) (lf 128652189450336) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 8855337980866691924032) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 855760899712466956) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 1071978764487606342) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 109960491499544) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 136347495694360) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151012419) (lf 1117021358502264928) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911023) (lf 828759098526138390) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 1053941278180196404) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 9150422829054728552500) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 7231844327605877866504) (lf 14027448523) (lf 14027448523)) (node (lf 140753999085790) (lf 909828290536620064) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 12147925139) (lf 1080969472745799744) (lf 12147925139) (lf 12147925139)) (node (lf 169328347856916) (lf 1117010363385823286) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293473) (lf 936842186350706730) (lf 3293473) (lf 3293473))) (node (node (lf 6375596059) (lf 1053968763756265483) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 9150620994035402981440) (lf 12819325087) (lf 12819325087)) (node (lf 135255904018658) (lf 7674539170375017906196) (lf 135255904018658) (lf 135255904018658)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 94561624227851) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 94564442882092) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 6124949611188743929864) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837104) (lf 936831191234428950) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433735) (lf 119855827861558) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 963869282746941492) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078722576) (lf 828753600028393480) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619))) (node (node (lf 86871553228934) (lf 1117002668079775816) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512780695877238806) (lf 1117021358502264886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913148743045081579550) (lf 6272568601973985820684) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 104465953243198) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793625) (lf 94564442800152) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 1026930672914923592) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621361844068073572) (lf 7674611227969055965204) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3539301))) (node (node (node (lf 79791760533807327459983364) (lf 1035922479140667403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8855337969871575646252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 7453151213295266594824) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 7010528444612839030810) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 136347495350283) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1116991671688233012) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 7010555456314998652936) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 1071946878650204196) (lf 3195149) (lf 3195149))) (node (node (lf 10404369013426501148682) (lf 1035947770123173978) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 102816351084699) (lf 1026922976333529146) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 7010501415318493364236) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 909831583300108350) (lf 3424567) (lf 3424567))) (node (node (lf 3422871587) (lf 1116991671687872536) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 1026938369496318038) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690250) (lf 8781559987581718446100) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 900822184887795736) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 8486529212276024311894) (lf 14161633475) (lf 14161633475)) (node (lf 16175177963) (lf 6051252714582900473878) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490069641) (lf 1116987273641295883) (lf 13490069641) (lf 13490069641)) (node (lf 102815948431523) (lf 981879283209945132) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478159274122) (lf 6051207670890045292552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 7453277323980437848090) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 981886979388424203) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 8634112153373526245428) (lf 11879702701) (lf 11879702701)) (node (lf 1728661) (lf 8191147077034557440008) (lf 1728661) (lf 1728661)) (node (lf 3162383) (lf 7010528451209908797478) (lf 3162383) (lf 3162383))) (node (node (lf 12550627475) (lf 1080983766665396314) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 8855464078357723643962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 747674508655378444) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 8781560010671462629438) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 126452897726475) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 1035937872303685656) (lf 12148121765) (lf 12148121765)) (node (lf 13490495621) (lf 8855491117547673960538) (lf 13490495621) (lf 13490495621)) (node (lf 132507192090855) (lf 738672806958759958) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1206988890263601156) (lf 981883683873701940) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1351106279510458404) (lf 900818886352879668) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 828747002958528520) (lf 1695823) (lf 1695823)) (node (lf 17181802684) (lf 7231871362397781671968) (lf 17181802684) (lf 17181802684))) (node (node (lf 12013723795) (lf 900825487919087680) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 981894675969933366) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 8191237149027105013768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490073) (lf 8191264187117543702566) (lf 3490073) (lf 3490073))) (node (node (lf 103364831690900) (lf 136347495694347) (lf 103364831690900) (lf 103364831690900)) (node (lf 34638576148511) (lf 8412697187890150195264) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062975421309026468) (lf 936825693676290060) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 125353386082328) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1053968763756265496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855491123045232099428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856716849) (lf 882806692101259286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 1116991671687872523) (lf 647215) (lf 647215)) (node (lf 8707655931444491223180) (lf 8633941016587685855284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 6125057697579801018376) (lf 16040845519) (lf 16040845519)) (node (lf 2105593) (lf 882793492593016864) (lf 2105593) (lf 2105593))) (node (node (lf 1482901) (lf 963880280748900424) (lf 1482901) (lf 1482901)) (node (lf 103916265447589) (lf 1117012562409111606) (lf 103916265447589) (lf 103916265447589)) (node (lf 120410617757850) (lf 6493920523659648335884) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 101166881488944) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 963880277863219272) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846502) (lf 7453205263087864905748) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211615))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 8855274919476792344620) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490495625) (lf 630578719320277000) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 8781559988681230073878) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 125351036895243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 9150548929844295155764) (lf 11879702695) (lf 11879702695)) (node (lf 16174948497) (lf 7674593206973476683784) (lf 16174948497) (lf 16174948497)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 1026938372113596502) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 14967038159) (lf 6051225687487578062860) (lf 14967038159) (lf 14967038159)) (node (lf 3260721) (lf 936856486981271620) (lf 3260721) (lf 3260721))) (node (node (lf 10625612834976808763408) (lf 1116987273641295896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197695649) (lf 8634103157169387765832) (lf 141300197695649) (lf 141300197695649)) (node (lf 61030076604459) (lf 909828289731313684) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1035930175722176536) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 9150639020528540401750) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175177957) (lf 7010483406417541988374) (lf 16175177957) (lf 16175177957))) (node (node (lf 221195) (lf 98965375074356) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 8855419034664868462636) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906463941) (lf 828744803935240200) (lf 15906463941) (lf 15906463941)) (node (lf 16712130775) (lf 882790194058133530) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027071633) (lf 1026922976333217803) (lf 14027071633) (lf 14027071633)) (node (lf 12953460909) (lf 9150639001836842729524) (lf 12953460909) (lf 12953460909)) (node (lf 52232641470535) (lf 101164197134344) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 101166210400294) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 1117012563684425818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548475) (lf 9150666026733141884986) (lf 1548475) (lf 1548475)) (node (lf 15504007331) (lf 765688907164893196) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 1071964470836248644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 98965375057944) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 1035945568885194776) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 1053967664244621408) (lf 15369543813) (lf 15369543813)) (node (lf 16175194287) (lf 747680006213517334) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988677) (lf 1026919680147488820) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292645) (lf 1080962874132054068) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 7453178234893030866952) (lf 7449747535) (lf 7449747535)) (node (lf 17248936159) (lf 765699902281170976) (lf 17248936159) (lf 17248936159))) (node (node (lf 7748434236364146507923) (lf 105559559241739) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1117002666804314166) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 999873890375745544) (lf 2040009) (lf 2040009)) (node (lf 3277083) (lf 7453277332776530870314) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 1026926274868412480) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7449927751) (lf 6493929535256949604372) (lf 7449927751) (lf 7449927751)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 128651921014808) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 7379508371979579588652) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 9150666050922397696102) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192107185) (lf 999900282413105174) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302673) (lf 102263909990454) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8043681235024925491252) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 7010501413119470108680) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018049) (lf 1071944679626948640) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 1026930672914726923) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163571348) (lf 136347495694390) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332690034767) (lf 666609715362562060) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 7453367408067613327408) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 1117021358502264843) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 8855401035659521736776) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121098343) (lf 6493992585651732906004) (lf 8121098343) (lf 8121098343)) (lf 3440993))) (node (node (node (lf 1122439) (lf 963864887317676076) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 8781280757807751200776) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 6493992588950267789338) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 126453166161974) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8634058110177997701172) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 828755799051681800) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 101166076182564) (lf 3178761) (lf 3178761))) (node (node (lf 1261021641035644936) (lf 1080981567373705302) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1414164371814629402) (lf 8855337977568157040698) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338081) (lf 693631313126834188) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 130854232637510) (lf 3391797) (lf 3391797))) (node (node (lf 12953329823) (lf 900818886352863256) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933595480224) (lf 9150620998433449492552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630361895557480490) (lf 7453367392674450538516) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 900825483422728216) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495683) (lf 1117012562409160794) (lf 13490495683) (lf 13490495683)) (node (lf 15906676909) (lf 7674566193072293806102) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 864790093561856052) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 1080958476085887020) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027366541) (lf 7453160220494521352200) (lf 14027366541) (lf 14027366541)) (node (lf 2039929) (lf 1071941381092065306) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1035930178205564986) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1026922976333217846) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672326) (lf 1071957875511640072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227925) (lf 1071957877524906022) (lf 3227925) (lf 3227925))) (node (node (lf 10403094669) (lf 125353654517856) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 8412616123096857378880) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 7453277316283856453644) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 1071967769371164742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 105562176487448) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 125351037239320) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1080990361923141728) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943823) (lf 6494019608349008805910) (lf 16040943823) (lf 16040943823))) (node (node (lf 139275) (lf 1035926877187244043) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 8412553066105004310580) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 6493974564656153624584) (lf 6375989319) (lf 6375989319)) (node (lf 16577847487) (lf 855785095008075808) (lf 16577847487) (lf 16577847487))) (node (node (lf 10182836929063844724740) (lf 1035933474257109003) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1035945568885194806) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 8781559980984648679432) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 7453340383171314171946) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8486529200181396406336) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 8191029990041315360788) (lf 61029808136231) (lf 61029808136231)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 810742499986800684) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 9150395803058917769260) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 5682227753418909384712) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057660081) (lf 882787995034877974) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433739) (lf 109960223064118) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 8633977045384704884788) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 8781388844198808289288) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195139) (lf 6272640672762163413028) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 1080973870792310856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 1080990361923141686) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 8781316788803793485836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7674755358550294872112) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 810742494416699416) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 8486484168583169130568) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584129097) (lf 7674593213570546450452) (lf 7584129097) (lf 7584129097)) (lf 3424613))) (node (node (node (lf 40133852209157) (lf 94567328907308) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831877675) (lf 8043681230626878980140) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 6493920521460625080328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 7010510430214329516058) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 131948911968267) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1035926877187604532) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 7674611221371986198536) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 7453367401470543560740) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 1026940570868416602) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 8486484160886587736122) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 720652910891106316) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 882809985267433534) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 1035926877187244056) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 8412697199984778100822) (lf 5570601027) (lf 5570601027)) (node (lf 131407411962027) (lf 1071938082557181972) (lf 131407411962027) (lf 131407411962027)) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 1116998268757737496) (lf 11611185315) (lf 11611185315)) (node (lf 1646789) (lf 9150612001129799385178) (lf 1646789) (lf 1646789)) (node (lf 62129856897103) (lf 6272631657866327261206) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9887652990688889487364) (lf 900818886352863243) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362766885004) (lf 6051225685288554807304) (lf 114362766885004) (lf 114362766885004)) (node (lf 140754200477880) (lf 828752502127362080) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403094675) (lf 1080966174479351866) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 105559559241782) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134423) (lf 7674701293364533772296) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 7453367402570055188518) (lf 3227927) (lf 3227927))) (node (node (lf 12684894357) (lf 131950455947360) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244535) (lf 9150485886046581620800) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 7453340366678639755276) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 8191291228506517274698) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 117656804573208) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1035953265466703896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1117024657037197408) (lf 56630687883331) (lf 56630687883331)) (node (lf 8855513644349823500462) (lf 7010555464011580047382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 385035) (lf 1080962875676033076) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 7379562419573154644020) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 720650711867850760) (lf 14966989007) (lf 14966989007)) (node (lf 140753999085758) (lf 936849888300892192) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1220755) (lf 1116998269764829248) (lf 1220755) (lf 1220755)) (node (lf 1387137825643986964) (lf 1026940568519524406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 5903624713299868942348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 1071950177185087530) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1053968765970890854) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299262110) (lf 8855491103254022799424) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720846502) (lf 6125039689778361270292) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 94567328563244) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 1026915279751790636) (lf 12416491657) (lf 12416491657)) (node (lf 4899512329) (lf 6272523563778688778248) (lf 4899512329) (lf 4899512329)) (node (lf 1085498367919390896) (lf 999881586957139990) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695879) (lf 119856096297014) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8412679166894570913844) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 7010510420318724866056) (lf 14027448521) (lf 14027448521)) (node (lf 3260675) (lf 828755800930730020) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 981902375571374166) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 1117024657037197366) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099727) (lf 6493929530858903093260) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 909831590682116158) (lf 3522861) (lf 3522861))) (node (node (lf 35736342700049) (lf 1026915279751708696) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557171377) (lf 1035937872303882312) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621357445350457416) (lf 7453277320681902964756) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 1035922481624170540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 9150485875051465343020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246211) (lf 7674512142180183867400) (lf 15772246211) (lf 15772246211)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 136348770959414) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 8486529193584326639668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 7231916385199915925512) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 7674755351953225105444) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1035947767908483083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 1035930175722487866) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181459523) (lf 738667309400621068) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 936853181466984510) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 102258474139672) (lf 6644097059) (lf 6644097059)) (node (lf 6644392003) (lf 1035945568885276758) (lf 6644392003) (lf 6644392003)) (node (lf 1071986469458690218) (lf 8191291198819703324692) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 963872580610506776) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 9150611998930776129622) (lf 15235375299) (lf 15235375299)) (node (lf 15906726117) (lf 6125039690877872898070) (lf 15906726117) (lf 15906726117))) (node (node (lf 900799099506311300) (lf 1116987274916986924) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204227498147) (lf 8412697176895033917484) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027415749) (lf 6124994647185017716744) (lf 14027415749) (lf 14027415749)) (node (lf 7986667575) (lf 909828290133966874) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 981886982677020730) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 8855473082258443518004) (lf 12953460911) (lf 12953460911)) (node (lf 1613973) (lf 8781442887394336833544) (lf 1613973) (lf 1613973)) (node (lf 3211535) (lf 7453250308979743342630) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 1117012562409111559) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 9150611983537613340730) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 7453232280287582666764) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 909834881834991684) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335431) (lf 94567060045848) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1053952271081603096) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 9150639022727563657306) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194347) (lf 7453223278585886048278) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611021453) (lf 981883680853491723) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458380) (lf 98962489393204) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 7010456377123196321800) (lf 5436465227) (lf 5436465227)) (node (lf 17249001711) (lf 747685503771656224) (lf 17249001711) (lf 17249001711))) (node (node (lf 14161207443) (lf 963875882433953856) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 109957605818422) (lf 3959873587) (lf 3959873587)) (node (lf 1761481) (lf 8781532959386884407304) (lf 1761481) (lf 1761481)) (node (lf 3162395) (lf 8781559997477323096102) (lf 3162395) (lf 3162395))) (node (node (lf 103364831690892) (lf 136348770959456) (lf 103364831690892) (lf 103364831690892)) (node (lf 96111964126363120197550110) (lf 8486484164185122619456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757741613220) (lf 1071933684510670860) (lf 129757741613220) (lf 129757741613220)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 125353654517784) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 1080992560946429976) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 9150639028225121796196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7583965233) (lf 101165136658454) (lf 7583965233) (lf 7583965233))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 8855301945472603127860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 6272631650169745866760) (lf 1712209) (lf 1712209)) (node (lf 2105585) (lf 7453367399271520305184) (lf 2105585) (lf 2105585))) (node (node (lf 12147925125) (lf 981894678989979720) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 125351037239350) (lf 103916265447573) (lf 103916265447573)) (node (lf 794715) (lf 828743704692031500) (lf 794715) (lf 794715)) (node (lf 3260711) (lf 909828291610361904) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 8412679177889687191624) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584145509) (lf 7674566191972782178324) (lf 7584145509) (lf 7584145509)) (lf 3277151))) (node (node (node (lf 188423) (lf 864785695783780396) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 7379562415175108132908) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399305) (lf 7453115184498247565320) (lf 14027399305) (lf 14027399305)) (node (lf 811059) (lf 6272613645666841002010) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 125353654517814) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 981883681256456244) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360086160) (lf 8191102041038283653128) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 1035945571099918422) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 900822186498523194) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038111) (lf 6125012663782550487052) (lf 14967038111) (lf 14967038111)) (node (lf 3309873) (lf 111063023042630) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164884619280) (lf 98959670804504) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197630113) (lf 8855464086054305038408) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098570) (lf 7453340371076686266388) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441003)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1053944574500093976) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 9150666042126304673878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1974509) (lf 7231844335302459260950) (lf 1974509) (lf 1974509))) (node (node (lf 352267) (lf 837768495797583924) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 9150566939844758159404) (lf 129205167022243) (lf 129205167022243)) (node (lf 13624713357) (lf 7010438362724686807048) (lf 13624713357) (lf 13624713357)) (node (lf 2023655) (lf 7453367395972985421850) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 1026922978950807610) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 909828288926007304) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 10805797013) (lf 125351037239303) (lf 10805797013) (lf 10805797013)) (node (lf 12953559221) (lf 7896107289032050409536) (lf 12953559221) (lf 12953559221)) (node (lf 15772442819) (lf 7453250294686092181516) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 9060139032) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1026940568519524376) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 1080989262411497568) (lf 15369543813) (lf 15369543813)) (node (lf 16040943847) (lf 7453232285785140805654) (lf 16040943847) (lf 16040943847))) (node (node (lf 1155205) (lf 1026919677798285323) (lf 1155205) (lf 1155205)) (node (lf 103915728511147) (lf 1116991671687888948) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 7674539163777948139528) (lf 5302214727) (lf 5302214727)) (node (lf 17248936127) (lf 7453250305681208459296) (lf 17248936127) (lf 17248936127))) (node (node (lf 1220629) (lf 1026926277217255488) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 981902372551442486) (lf 12550824099) (lf 12550824099)) (node (lf 16644751560) (lf 1071931485487415304) (lf 16644751560) (lf 16644751560)) (node (lf 3293467) (lf 101166478835754) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 1053967666190827620) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 1053947873035288640) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449927719) (lf 828744804740546580) (lf 7449927719) (lf 7449927719)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 131950455947288) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 810742497369554988) (lf 12416508069) (lf 12416508069)) (node (lf 4899528773) (lf 9150666053121420951658) (lf 4899528773) (lf 4899528773)) (node (lf 141303419363537) (lf 1071957876451164182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1433745) (lf 105562176487478) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 900818887963639860) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 738665110377365512) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952513) (lf 7674755349754201849888) (lf 17248952513) (lf 17248952513))) (node (node (lf 47830836387863) (lf 1026930675532202056) (lf 47830836387863) (lf 47830836387863)) (node (lf 846776247694688404) (lf 1035953265466703926) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690001999) (lf 7453151215494289850380) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 909823886718713904) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 1117021359777448042) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 9150548940839411433544) (lf 106115691421857) (lf 106115691421857)) (node (lf 7584145481) (lf 7453223277486374420500) (lf 7584145481) (lf 7584145481)) (lf 3490145))) (node (node (node (lf 1237127) (lf 981879285827190828) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 8855301941074556616748) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 5534689829625983565832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023635) (lf 828752501724708890) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 128651921014838) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8855419039062914973748) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 7010528434717234380808) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 909828290805055524) (lf 3211529) (lf 3211529))) (node (node (lf 1261025489527685128) (lf 1117010364392734806) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1414162721943142426) (lf 9150485882748046737466) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 7453178237092054122508) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 936859785516154954) (lf 3424565) (lf 3424565))) (node (node (lf 12953329809) (lf 981883680853491736) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 8855491107652069310536) (lf 1597507) (lf 1597507)) (node (lf 131407546245323) (lf 7674728321559367811092) (lf 131407546245323) (lf 131407546245323)) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1026926274868150296) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571876035) (lf 8486529214475047567450) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941677) (lf 8191075027137100775446) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 864790088797028363) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1116987273641721900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906513037) (lf 7674521149379438624776) (lf 15906513037) (lf 15906513037)) (node (lf 25233924214) (lf 7674755346455666966554) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 1053944576446644282) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 1080966172666970166) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672278) (lf 7231979435594699227144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277077) (lf 855775193363628070) (lf 3277077) (lf 3277077))) (node (node (lf 12684845205) (lf 126452897726560) (lf 12684845205) (lf 12684845205)) (node (lf 1548469) (lf 8486403099391829803072) (lf 1548469) (lf 1548469)) (node (lf 6778806309) (lf 101164465569804) (lf 6778806309) (lf 6778806309)) (node (lf 3473729) (lf 999913472794427462) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 105562444922904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 128649974775832) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1117019159478976608) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943791) (lf 765694404723032086) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 1035926879670681652) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 8486340042399976734772) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 828750301493461000) (lf 7449731143) (lf 7449731143)) (node (lf 16577716415) (lf 882806692772347936) (lf 16577716415) (lf 16577716415))) (node (node (lf 1243006692703223812) (lf 1035933476740448320) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 29140480991253) (lf 1053959967663112246) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 8191291192222633558024) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7453367404769078444074) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 1117018059967332363) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 8855464081656258527296) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 693635711173345300) (lf 131407143526567) (lf 131407143526567)) (lf 3260747))) (node (node (node (lf 10000375941) (lf 810742494416699403) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 900814488306368556) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 5903588682303826657288) (lf 4899528713) (lf 4899528713)) (node (lf 141303419117745) (lf 7453367393773962166294) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695883) (lf 117656804573238) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8855337974269622157364) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 6272640657369000624136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3219847) (lf 7010510435711887654948) (lf 3219847) (lf 3219847))) (node (node (lf 84023517438318590189256710) (lf 1080973871060746312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 1117019159478976566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 5903633720499123699724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 8191264192615101841456) (lf 3391789) (lf 3391789))) (node (node (lf 8191210140627843104918) (lf 900814488306286616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 8855419050058031251528) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121000009) (lf 6494019607249497178132) (lf 8121000009) (lf 8121000009)) (lf 3457381))) (node (node (node (lf 40133852274697) (lf 1026915279751708683) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831894059) (lf 900814489917128748) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698537163) (lf 828743704423596040) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 7453232287984164061210) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 131950724382774) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1053941275965521972) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8191120055436793167880) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 909817289648947236) (lf 3326217) (lf 3326217))) (node (node (lf 10404224882845061103626) (lf 1026940568519524363) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911276699) (lf 8855419042361449857082) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 7453205258689818394636) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7453367415764194721854) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1053941275965161496) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8855419057754612645974) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 7674755343157132083220) (lf 131407411765419) (lf 131407411765419)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 9060139019) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 981894675969933336) (lf 12148056227) (lf 12148056227)) (node (lf 15369576645) (lf 8634112174264247173210) (lf 15369576645) (lf 15369576645)) (node (lf 110620845065368920025317422) (lf 6493992586751244533782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1206973497100812292) (lf 900818890849321012) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756332376204) (lf 6125012661583527231496) (lf 129756332376204) (lf 129756332376204)) (node (lf 2105581) (lf 7453223284083444187168) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 1116994970222805003) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1080969471201902646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577716439) (lf 882780298453483528) (lf 16577716439) (lf 16577716439)) (node (lf 3277079) (lf 909818389160575014) (lf 3277079) (lf 3277079))) (node (node (lf 12684894349) (lf 131948912312331) (lf 12684894349) (lf 12684894349)) (node (lf 35738356211759) (lf 8412679173491640680512) (lf 35738356211759) (lf 35738356211759)) (node (lf 129757741859012) (lf 882782497476739084) (lf 129757741859012) (lf 129757741859012)) (node (lf 3195205) (lf 8781650089261079969866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 119855827861528) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1053967664244621336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 8634112179761805312100) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974385) (lf 792716002487304214) (lf 1974385) (lf 1974385))) (node (node (lf 385031) (lf 1080962874132037643) (lf 385031) (lf 385031)) (node (lf 130303739076749) (lf 864790090944610356) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 7453205256490795139080) (lf 16040730831) (lf 16040730831)) (node (lf 140753998954686) (lf 999900283084193824) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12147925139) (lf 1116998268757737483) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 1035947767908483126) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 6051198665889813790732) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227941) (lf 7674755355251759988778) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 1080990363466727526) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 9150639008433912496192) (lf 1581121) (lf 1581121)) (node (lf 130857387704486) (lf 6493974571253223391252) (lf 130857387704486) (lf 130857387704486)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 837764097751072812) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 1080958476085542956) (lf 12416589961) (lf 12416589961)) (node (lf 5436416009) (lf 6493884492663606050824) (lf 5436416009) (lf 5436416009)) (node (lf 9445818464107209818288) (lf 1071939182068809750) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433759) (lf 9060483126) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 8486466143189543338036) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 7231871349203642138632) (lf 16174948559) (lf 16174948559)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163))) (node (node (lf 117657878806662) (lf 117656804655190) (lf 117657878806662) (lf 117657878806662)) (node (lf 16711622837) (lf 7379562422871689527354) (lf 16711622837) (lf 16711622837)) (node (lf 14967070935) (lf 828744804203675660) (lf 14967070935) (lf 14967070935)) (node (lf 3178801) (lf 1071961177267748926) (lf 3178801) (lf 3178801))) (node (node (lf 53328528744465) (lf 1035922479140667416) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115557171361) (lf 1080973869248675912) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361843396968520) (lf 7674638249566820237332) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3228009))) (node (node (node (lf 9740205143286557491204) (lf 1053936880133685292) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 963864884700430380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15772377291) (lf 8191020976244990836744) (lf 15772377291) (lf 15772377291)) (node (lf 8121147479) (lf 7674611231267590848538) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 900822189115768890) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8634103146174271488052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 792708305905909768) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 8191264186018032074788) (lf 3260685) (lf 3260685))) (node (node (lf 10671579283) (lf 1053962168632688730) (lf 10671579283) (lf 10671579283)) (node (lf 855787295844221082) (lf 1080966172667281466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181459491) (lf 7453223273088327909388) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 1071961172301365310) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 109955995058200) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1053959967663194198) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458493610) (lf 8781587009179482718228) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p33854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb741aa8e41192a38e46b180f306ce07e401d829f21220a02050c7c90e020282891c7c90f19428e80a817d21461d22890cf0f06aa39223dcc78f0f71447e40b8726a23b202440c873f0e8a1d8410d823f2237171c17f5119822a058c0aa5117812a073c88451158b624062889c1c501c9420684082809f63025c7d8446380aa118a888c7f30f8e155a887c2a301da404a886c069047d442e07d84ab018d1c2e38580c6a0af03ac82b50b180d242c2884c10f220f12f40725037a06e0282882c1f50479440e18380e4a2030c2407247178fe61c5a87fc355202943f63888136a1f7023c83750c9818e432438250f982ca01e287bc7a50dd943d681787a6a07b0fdc063903d0e0d43ce0498099093d43361fb90cca07740ec06350f185ae4052877c10f21d91ece40c87b2a1db025c17180e4a07b20643d9846e8f53031c81e81568e13031c3828709102e202437687a900f6001c22050e7818e1c14384881710121bb43d490e70881121604c8484a1d701c417280e4a1c706e404690e2a1d3191426a50e7800e01f2872c3552045438e08c835520dd4386140801102ed437e14f90dd8076028286dd0730ea1436607984af218d4356253806507ee435286bc06521ab115422150d381e612d42d890c68e1f1c3c06350d1818e1c1440b86ed00f9433e032816702ad43362f28474a1970e740f250c9902e1eec26a50c788ae1b6e03286daa18b1c1406350c388aa134a80cd019047d42ce85980c6a183051428448019036200433550bb80ca42ea85fd0730ec542f60328080a17700fc03c50b982ce03c41689022a16f0194020845d00f542d61e08300a09315bc26c502380ca41243e48749047a00440029022a093019437a8721209140ee81d8242a1671c2c3c5c7f30f1542c608c81b7011e0d9c1aa8177213642be81f872aa057005c063902b0da942b63e48754a157038c27350a980de074c290815ca14f080416350a58236420a3d7c78f0f5d428e3e4872ea06f40dc06350a18e0e031a84fc367205b031c81681769f77031c2698fbb0e09427684683c8a0eb41d40f2509b8232055213dc36704f54266047827aa12f031c2a681e88f03206c3c050958fe61d4a849c27d21230274847c7550f921c02846c80f0f29409e81381e8901f2044407508b8e1a031a7eac32506751d363a68fd505f942260fc905fa0be40523bfc3c30dd71bac3bf5007a00e0ce2843c3250671421625f80e4a10701bc0e8815aa0db0c948365081818e40ac3a7507f902e1d3283ec16700f141ee1df8300a0f307e42da8244a0ef20243a250758e6e41ce40486f0a0c701a4831507182ce0792837c067018e40f40ac506d86723fe41b6506b903a1dfa834c10d03e1419e04582a3014141963a7904505fd418e01e80788df7206437d5011a0220bfa0bac7050e9a031c0ba8280a0c3023c03481f9209a417e13e905d8e86416e40c874ea07740ec3a2505980d2413282bc1af20ab031c04f90378e0a205c37c46df81da0a8c17f46d38e821d2436986df0dda1eb481b50538e12031a36dc0c70e0a1c2436986db0dda1ea481bd03700f9414640487a8a09f1d243e487aca09b07e411f504b87ee144c224504980f2000c0aa5047813a0bf437d904590321d82821c099208312ec0725039a072031a81fc8090e3940f638e903b90121c2281cc70b1f9a05523b3c6df0ecd40de00384428837106c2cf4719902e1c6236bc0670dad40d6033803f01e2059c3fdc079018e1fec37650338fe61cb280fd01f0e8140c640b8740a05f206439447a5902e1e92816c72920572064383502983ca409e06387fb0e651b5e08c80c70e0a1c1c38486d30dae1b6c39987290e3a079c0bc854b02ad409608d815a8e3f1c7c3f98746a047055403c90218e32407e40b86eca03b20643895017812e405a7e5c0991f95406e36f87488fcb206c3f250198e92031c36f870ca02f0bb414a501583f208f2809c2fd2023031c3af87fb902e1c12372c6e50ff5403e214859e831b02540c6477d8d8e18a435e46e98dd21df27fccff90efd082e104820b0cf13fae1c98feaa01b02a42514ff19fe21dfa805c32520131a5c19d9007901a1db640d876ca00b0bdc1e15003872e1a9228ac683086e1452800c12f06753ffe365869c9ffb081401b46eb8dd61e427fdc1e107891dde3c8876f903a1dda371c76f078a1b8c3ca4ff9903a1daa7fbc32306753fd60a883589fe7151c5434803900619aa392c6890d791b9e37387249fe3207440547c1903a1f027f7c37f07020cbc149431d90221dba185c31d061603922c9c0310066164a7f6c20f05de0a4a7f5c1ef0152069a7f4c68702a2145a7f3c2ed05213f9617582929fc711fc24d4fe18d8a1a727efc20304020e0a7eec37f0706025c10082ed05250ace10082b305213f6e1d9837e9fb30bfc7ebc7411fab205c3af4fd387160e0a7e8c6c907221a927e7c7ab1f9b1fcc38f42058406081433c4fcb898212127e4c06d021a119c0434fc7898a03927e2c4bd1f8707242b44fc1820a01b423280869f7f12f42734fbd82160c7a7ddc8170f75118e036810908c6021a7dcc6171f6f0e643524fb587261a927d9c5f11f630bbc14a4faf840e0a423e9c81b0fa53eb630b86a49f5719fc34b4fa98d021a5a7d3c4f709f200da7d2c327073a0daa7d1c20705d6092a7d0c2fb0549) (ReplayFast.packedGroup 6 0x7c41f286a5092e3cfc32386090932183c3098f370b32311211fc06905fa404c3b188090db21d1400b823f08763ce282fc0690ea244743a74735a0be1cd2897c27d0e9e20643b09096a24703b414f90fea22b0a7c6cc510b82261cb2882c25d1afd43fe047836705021d543e487010e5a000c04e509785a6441239ac7351d0e07e404782d304ba39c414e90ff04f91cd60fc808f00d20b4c0dc836705021d3c3aa88190f921c1c39a872f0e5a05ec089909705a601bc75d80f7078207a40ad80c703a615347b850978e9e206439a870703f2023c03482d300de43fc0ad829d04ba074c74f8eff01ee0f0484b510581ee0f0417e50ff8e9e20643b0875110121d1403482d3047e43fc07b909aa1ff0b4c17e83c1213716c47645091853e0a746bf505f80de07140ad811303f20b4c39682d31d0e0974738829d20c241162d88e908e5b023c0dc8367225e05da050c2d31e0e39dc0dc836701423aa41e080f706ce0b4c3968f0ea02b15bc79247a1811e1ce439a87f310321d4c39490e08e5b023c12e8ed903ee0a743a6828084ff41143a740a1811e01bc0e2815b0062007408981250236374c0508d8701da0a7c021909104fd02860378105010e112c047819f02ee1cac39688090fe61e843a9828104fe005400281f705363b6412e834d0466165420f840f1e39020604080a11e321e367a58f351eba0b4412e8ef3053a41843a4c5b11ef502860508e851e123cb472084d7811a06e41b382dd03f20d5489b828081430b4c26b90150f1a39f471c8d8f011a0d540508ee304ba3cc2050c0ed00d207d41518045047a02843a4478d85a6023c0fc878d1c06358c1b382810ea21d3c40488190e7e1d143b08e49053e03b40fc806904ba389c022904d05fe171c10d478d86aa07e4047806905a61e346b7829f20bd1e361aa81f9011e01a416983670f1940561698f071cee38bc6c3808f03720d9c08c829f0e1b09fc3aa87c90e5e05da26bc2d300da03f402784d700d2405473e8e39011a06e41aa80870e1a3abc07b8f3104ba119c7718f3f1e7207d425491148e1b013c798870d01f63f2479f470d82320234034909b0e921f2438687210e5e031c0ac84a50a1605e429885531f863d0284dc06904ba4414771501585a6426c701835503f2023c03490150e8a20243a8827d053a39c412e8e86a13707e4047806905a60d9c140875110121d1487f81f900d20b4c11f905d8b6239627bbc1b900d20d5484d44d79cee38bc08c81b91e0e0d9c04782d302ee1cb43f98753050207dc1d5ced902eb097478740818756417478c8f4b1d163cd468d8e530102059c0b291231d85020626b81751bce01a40cd8ec301021d060db80f30de2202439b87278a8e079a040c0f300f201047bb8081092a3e0422a8f7a82eb046407981f9011a0b44034803d20c61bb440b86d10e8205d400b823f0e3b10ec7bd44d781e60b44393871d1d8507ae88584ab0ade1c1440b87330f7607ac17d84d68e3b059c08c81b7011a01a40bc872b0e52202440c86f10e3a1c1c04090cf018e10cc7bd47278e4e0594891c19b1bcd1c9e08c81b701e602340cd8de720c61bb440b872702f141f60469130a0bb0eac82e8f091e0e338c73b8e2f011e0d9c0dc811920fa05da87cc7510e9e202440c871d0e0e44cc0ab507d81e601941b3808f05a61cac39688090fe61bc43a98281000a43e483e8ea8a1f301940cd90f91ba542ce85981590e42448c1d650b38aa642cc1d651298336374a82ec3ab05ba41741aa8e031c8238e404681b906ce07e4140874f0eaa20643e487870e5e44a4709912b87820ea2894c1b9011a066c0bb81171b61417616e905d195a3a1470180f3037a42e48118e6902ca44960cd8db8a0bb0b74034808d225606e416e8f2d1c7233cc85c80f31d5e408c0b2819b1bb10eae89483ab20ba3c247838ce31cee361c169808f21130d9c079829f04fe1d543e4870121b941761aa91251c050eae89490892252417404681b907563c247838d8705a60d9c14f827f226f1d3c40c878707590eae0dc808d00d20b741d58d011e5a39046ca836703f20464074803b05021d443a7880910321b643a28707002e0914063912d88763d3a1d5c2dd00d202341d5912b86ce07e43c6c2810ea220243a2901487570b740dc808d0a6238e46798d8f217203cc75783ab0f1a072489681f10ad2043479c850b1e7e12a4871478d81e600ec7a0878d05ba01a40dc808d2256438c89ac4b51e7144ae2a9854b018e2d24382912b102e2d2c37c82fb01390eae08c82dd00d206e40468531077e1e347a081c9225a15a428583ab02b240fc3c4478d82320b7403481b9011a0eac3c4878d10121f2438e870d02b244ce2a980c6a2533c647a58e8b1e6a346c6ce82d1011a07e407991278076424e14f9092a0bb44a482e90899cee3a146b78e7d00d20b74045829f21114176894808d0372449c0dc808d05ba41747968e4106ce07e408c913182fa44be84a8280a25b01a425284c520763ce42da8f42a1470e2c1c0505d8372023482e8119214633cc6c780f3007605e439388170df2027a851c2dd00d206e404683672145417616e8069011a38e46b18367202a0a7c82e827ea257189c36386c0a25344a473b83551c0544a604681b9224a449e7848f071c5e361c169836702320a7c0be827f212b42543965125811a)) (q (ReplayFast.packedGroup 6 0x9f20bcc08d02f105f6046817c888b01ac222444380d6110a04ec08b013911c60488470888301ac220444980d61122223c06b088d05ee046817a848301a4120424580d20912121c06904850566033815882af019c0ab415580ce0552237c09108dd11ce0488472813f022c04f40a38116028a140c08f050111d604884748fdb2044401477b90221dea391c8110e451f5640887d48eaf206c3ab46d990121b623efc8090fbd1cfe404873e8e2b202438a47d1902e4312368c8170da11ec640b87ec8f3b205c3d8479b8f3a1e6a3bac79d0ee91d763ce875c8f9f1f443e747c38fa21f0a3f4c7fd0fd11f5e3fe87d68dc32074370478f8f1e1fda3f1c78f0fc51f2e3c787ca8f7f1e3c3df47a38f1e1e8a3e4c7c90fe91f863e487e08f8f1fcc3e347398fe61ce236ac8190da91e7e40c879e8e7b206439e466b900e19aa3ffc8050cd51b863ff866a802f1b8400b46dd8dba005a36cc6d9002d1b5636a80168da31b4400b4fed81e2019483a43a786ce06e416c83a69fcf01a48784fe5835e44ea7e0c0971fd93ece04b8fe49f5f025c7f342b3812e0aca7d1c10d1f7d092e038824a8533025c14c4291812e0a42149c09705250a5604b82949b57025c7d74297812e0a5a3c6c0971f65056e037815a82c301bc0b0408780da021a0afc06f02bd0576037815c8e9f01547e0474d80e23e8a11fc4970d49031e17a9084814301b425280e505ea3c9c25b8f1e810302040508f191e9608fc7618e8b035e3cd4046878d1a361d540638de68e0f1d3413e40c7823603dc037815b03a63e0c063829b053a3bcc86f8f5c818f07e4168806904fa1d3c40c8707018d1d5607b811702d200f483140c7818e1c3625a8f7a847f40946f38e8b0f1a346c7a581c51e6a01bc0b0823f037614847c1423f807a03cc08b81f9011a0b4403485211ef61c147c140a18102028411f870d1d0a34047848f2d1b2a02340dc82dd06ce07e407482810eaa1f243978f47227643fc6ee829b0542437c775470d85a61c346d58e771ade39f4734808b053e07e48974dab85a602340dc90891b5633cc6c78eaf01e600ec1e0910f208e376414d82a31dc63cc486fc34900ba046c037815b02be034c28e8523040a141c11980370b0a102283ad07500f136ae03481b9011a0b4c037836703f2442c140815b0e9e1d540e988190f921c1c380912301e6031c079808d21be36ac25a8da2a2470b4c8918c66a11302341698f0719c642246c3470d8e1a39f47838cf3037202340e282d300de05842908f3921a63d02382c4b5018e40643828707102e206437686d500fa10c400b509381e600f408b90628e1b4094169808f0e1a36e473b8cad1ade00f40fc80f321251c3681281c505a601bc0dc83670e1a056c16981f922151c360478d871ba60a7c08b870ca04b0714378c06f204908fe05080810de23a146808f091e5a02340dc836700ca0b740fc82810e9e1d5440c87c90e0e1cbc11f8eb301e2031c89d8ddd023601bc0ad81d31eae12d47a7513b811a045c0bb46f1814202043788e7d1e0e33cc04681b900d244f475783c1221e44ec6ec51438b1e00da89dc11b05a601bc0af913b2283010489fc5071e6d44f678381c500de056c08d8dd9007a058403481b9011a0b4c89dc0f30a423ce47a084b5018e1c1440b86ed00fa11542288f3f2273125479b512b81e6418e83187138dde20643898136a1c30aa43adc7710e531ff43ad46f181420204378806f0e5201a48708cad1cd244ac6dc811b02b6057c0e98e9901c203341e081b301e6023c1699139018e1c1440b87330ebe07a485a856f0c7e3a5c29384e6a27312d4748512b878206cc887c0f302d241d483150e183f201a404782d300de06e41b382810e9e20643838787221e438408d815b03a644ac07980c722720f0476884b51d9144e60dc82d3075144ae0e981b905a632fc69980f7018e447625a8d28a21f0b4c0fc81170e594386169808f03f20d9c140874f10321e1c0dc912b1b891ca604782d31cee3aa40dc83670782443c40c87290e9e4382887c78707511bc605080810de2443a826c0f320c51bc60fc81c505a601bc0ad8031003a044c08d872d1b723a1c0e2819f195a00f407981f901fe023c16986f104fa0a6c14e8e7103e21d161f286a50c260d7411946f183f201a4047875110121b643788745002e01f482684311d21443e050808119c639dc0e280ff00de056c08d8dd3221e071488e510f807a044c1b381b901e6019407f808f05a605dc39587291012206437887070ec201f406383010896129431f84cb09ce3c8a050c0a11d0a443c784513380de07140ad510f9e5a0b7404681f906ce0a043a888090e8a1cd6034904d087716c47a7423f80de0714885815a8143020416980a10e6a39f40dc823f1d5e0f0421d8f311b1e39f4046806900de44cc08d815b03a609747a08ee3226a443a899cd8f1bb2010c7578e7d01ee023482382a304ba3b8a21dceaf078239f40dc82d31e623abc07b8e7d011a01a4037825d1dc607d421d811b02b6074c7a09135203244c62d88f388877013c03780fd010e069435186a107260e5c1b1852b02c2074c2338f411d5e3cfc33186470ade2ec211fc1b9011a0b4c03781c502b6044c08d843b1b1e3cc46ec804301da041412e8ee303ea0a8c11f911d877e07c221dc19f038a3cc4082825d1dc6) (ReplayFast.packedGroup 6 0x1a8c232849a8e0f03dc0d78069059e023c3a8875320b641dc8198739214241643838c7b022e079c0bc854d1a661ae438ac5af1a691c1e167875120ee416412e90e3059e1d4483b90590ffe045c38a4705801207e4167909101e61c146d487071aed36a638290910012020476380cf021a03cc0fc82cf1b521c1c6cc4da99b52071c07982cf07a6429489386f922da071c0fc8d6322f706dc08c916fa1b242526d4c1f9059e36a46cc829f22de41fc13e4da9838e03cc16783d3224e1bb48b78d4f1b5200f48bcc45f00f945be37c80f322db0a7c3fa514f80f200ec6cc512783f241fc88cc28121b30d941de509381e607e416787f304fa41943a885cf22313b1e00481f921220204763870522463662763c0f3059e1c1e04791268e0b4244079800903f20b3c047808122da424c3828dc51d761c1c06780cd02063b3c8528e13036e07e403482cf011e3b1c1408365077a0efc8b7908b0ece191c1804ec7a0b645bc8504707a2da020404782cf001207e484880f321261c146e290a51c2606dc38381d51da202040d08ec71d9e125c352814507a93b1e07981f900d20b3c04784ab2116414c856907304fa0a7474f834907aa1a9424c8ec70082116c03e4707a14a384c08c81b7012603cc0d08707053a3a7c1a483d50d4a126424b8ec71d9e010422d807d0dda1bdc323911f0f7e136c2a381788e0f04640db81f900d20b3c04787f304fa1c1c832875320b60efc81990a102ee453c1b280db07791c160348117007a059470981d102c214847648ed103761c12849d16d2122020484990d91d7545de24a8ec6a1b3445474f8349034243648b9509582ee425414050d9a1b2125c3238ecea2eb0d940bb517387aa1a92849d16d212200248498dc4a2e33b3c8b7c4ad09563b4c35c8ed0a2db424404090d300e609a28b1c20504654536839807c9bdb03cc8268079008237b288ac0f3059e0a7486d509ba1360a748498dcea18b1b843b5509b81e607e416790db04fa373c3a890732099424600482cf0102426c8488d77197e0a7c076914ca123431407d80ed18ce36a42318da11b3207e4167825d212235fc13e804d0ea21cfc2cc821aa18b071c0fc808f218a319c14f870720ca0efc32390691a614316862911522d61fca862c25d0589426e00490c5213632fa866c5b120c6416284dcebb04ba3a7c14e909b0fe5431604090cd218a459a8aec2f50d75431607d80ff0102071c8ae819f218a458a8b5c5b11ecd45a62d88f90a19b02048669167a1a6343a8b2c2f501ca1294262908b037634ca866c0ff0102071c004915d033e4334862c4972189433612e82cf22c2066c0cf825d2199458e12e8f6ea2c307e40478f6f1c9206dc7b385b122bf12a480c515da1a6098a8adc5b107e2110a8acc6211a69455e07183bca2ab1a942d786af1ee5454e34886baa29b437c8a642c583f2424483282cf04fa1fcc87190df20be191c0268da908c63682160c2c50d460b024f0c29d13c2182435286af0bfd45462708662a0cb0b3c832827ca29f129430e80e505ea3b4a8a6ce9f04ba3aea8a5c3930349452625584ad2289451e30486a4a28b34cc35c8d34a27b198c523513b8c263ed211fc23f1cc144be17a80e4a247071c1e981f0a1c716c477b47158ea21c5402481368fff16c46f847c38f861ffa050c365077e0ef2004c0091d52020405090e319c5446683990bca21f41cc03c50f9835e00f47f650e3a1c6374c85290f91c5d43fe374866aa1f3059c07b874100f201042838f1c8e8304640b381af0dda447c3a08178a1e301e437686f3223e1ce4393817887ab0f543628362a1b707dc01f827d21b601e2871c0f702d2435e08b8713807a0eae38980788143002475480f7059e02040508d87053e437c1d550b58c160b1a050c0a11d5105d638a8136814303dc0d781751ba63c3c07e8093059e023c12e90a51db238bc14e81f700ce09f482d90a1014207547928f1f896a3c7a0bac0f702ea3c3a3b0c55302ad05d6167825d1db20a740fb804904fa1d4482d873f0ec2086c17f85992169002604090d71b0e03b414f81c7059e023c8718ed921e2374c021809d0dfa1be4839907f04fa00240ba8ce300f2059471781610a423c9478f81bb096a1f42878d0f11e1d42d632390b4a1e3071c1e981f1021a141c24e50e381da0a7c16790df808a07dc201c27d215a1c0404e44018806100433c50dd857e436430489e105f6286286cc60f0c12291a86bcf0f0102434e1e980ff219f071c0f850cd809e03fc0e39133006204941a690cd057e4312866c0ff038e08cc30990c58d4a0f6c0f850b98e7e1d4285acf1d08c63c8a859c6ef0df6027a844c6fd013d10ce034823d0e8e406c7e686f52116056403e84331e711e1e140905b0f0d41e608b872ca0eb090c831d04f088507ae07d81eaa0c30704859504b837e43e236bc1bb0dad1c1e1678706a08f022c8235037811640da80cc069203140ee034903aa093024486c503585a2434a369c06b0da520760d890348e5b0b64396427b811e09ea40dc4ab2091206616990b4902f0244866481185ba438a404c06b20f1201e258904a900b06c488c48038362433a3fec1b121711fde25490d68feb022c86e47f385ae418203ec06500f901e6032807880ff019403f407b80ca01ea0bbc08d02ed08f6034823c814b022c052427d811e))) (q (q (ReplayFast.packedGroup 6 0x8cc24a85951e6e117420742bd85360af417f86430d5e3d0a3ffd031221a10fc79c473ba16e44e226dc16700d207d485d803f0dda1bbc36a87192062055c886843d1e7110ee8528e391cfa06dc04682bf02ce1f44376914100f10f5673e8117007a434c757816922550afe25684ab1e861ae47a042bd857e0af4352423f8e76040c50c841101020e6c21d80f7047e32b48268db9214a380c0b381b1222a39c41a481a1092a3a3c02087ff00f108fe39d81030876286404084db1bda395c0b390a5098e3b1c14e8e2703420d241ea823e9d8f41743f94e57a22a42940d780f70342125424b8ec71cae389c85b83490ffd3b1e0d091151e0203dc77a8741216d37b60d780f7020607e4167808f012637b40b481671b6201bc0e881610a4237e46f884b5203216d40638dfa9bdb426c02c81d90206024c849829b092a125c0d28ded0d420e4c1cb8ec7059e1bb407b8069011e06bc3e884a5109a187432d862d01ca1d043aa81d11b611cee054873a93c3449c376473b94321044040839b08761cec656904d1b72429470181670362445473881a113c141360fc82cf02d200f482691150dda1bbc818907f203a08f482c82810d0a41b4193836d0f0604d43bd811506b11cee21d8a190102136c39d801d00ae0164841909b02d2059c6d850c9859e023c13e90650ea2416c83990a1099642f27c7c00708811cee39d90a5035e03dc03482cf011e3e3c0b38e6108be191c8649091895239627c7d0a5035e03dc88a81a113c23bf4713845f0e8242f24f0c0f706921ffc85e90b708be3e3c24c91728fff03dc379873913c2079239dc1af01ee07640fc82cf011e024c39d816902ce36c40378dcf0ffe406239dd0930536424484d443b81021c148918e68882310ec39d8f091e5a0b5c02780fd010e118c12e844b1e9a3bac7a78599009a16c41f8841120b11cee21d804f01fa1cec78382d1010e118c12e844b1e6e3b8c79c804d0b3207d42d883f1221a10463a1879f08211cee50c873b04ba39c4748829d1eb316c43f94a19801239da21dc08114323c247aa809300da03f47ac8e85011a3cb416b81f9223a3acc0d780f9087640627acc4ab1eb207547ab511d81fa448a86ec51302b13d6625284ad01ca0bd47ac4a19810228647838f3f01f639f404682d100d2013c07e806d0126021c225864722463abc0d790c9226a43740ea8f40a1bb129425680e505ea3d0a50cc73b1cee3a5c0fc80fb04ba39c432391448e7701cc26d461d94320bec52344db8e0a002404084db019e033407e81031a6203dc0d781f900d20b3c047914921161f4485687670e660a041b283bd077e0c0432281e91a6a15bc39d44ef8d621a9226dc08100121c1427784db01ee06bc0fc8069059e023c86e8d310c3a422c856827d053a447230ed0dd1a62187488eccd10692068424b91728c3b07e414e87f320ca187469a86b9223a34ca86ec1f900d20b3c047870721161f4485687bb04fa0a7466881a106920f5435284991a42191c22c84d49e030d248b949e187aa0efc86e86a48e0f12a469444db80ae06bc043825d03421c1c233844b01ee07e403482cf011e136c82c89e11e02422a26dc0f7059e1d0c3a5903120b61efc3af827d053a3bf432384db03c20c024f0c0f7059e41648b484a91dee07e414e89e120c9438e25584b51f21278632391688e0f097404380f7035e07e403482cf011e1c1c4f0908b20323c06856827d053a438a4f0c2cf03f2278413e829d1dee125c25b86a50d5e3c024f0c2cf0ea241dc82c90e301662782383c44b012606bc0fc80690e0e03dc167808f21161f4485687330f7609f40f2829d05f6135477e470780da07e416784a5229609f414e8efd095612b477f87071e01452e07b81af03f20b3c3a8875320ee1ce482c81e722d212a42668ef7228b0a74832512f83ce05d439b50af8a9e15340ab90af02f141ee0d7875320b640cc39c90a102f2079c2a68d330d72409e69a84b71a51373e2528df7095612b46fc8dfb0e0f075489744ef81ee06bc0fc8069059e023c27780cf019a03f40818c7b1a62045c84a83650e0e058c64a8161077a14841df8d291a6612d42b790268e0f033406780f7035e01a4167808f077a0efc0f287330e0e1f4432284ab22891cee35c8d328e0f033406782cf0e761ccc3b3907b224d13be0ec81f9059e1c1c277827d05020a741b28dcf18f6058c64a81d102c2148429181a50d420e4c87fd15d0779373e0ec804f2296021c12e8dcf034a058c1cb8e2703a20584295836289df024c07b81af00d20b3c047905b215a428427790ff18f6058c64a806f03a2058429091651a6612e469a50ff809e119c04344ef859e01a407b808f035e416c85084ef18f634c40b184ab192a36a469944ef859e1d4483b90590736097427790e29b53074451bc52102c113be167875120ee41640fc823d0d0a1d4c819873f035e01a4047829d0ffe045c0b18fe5009205e41b4821b0db20d642bb84ef21fd1c1e04981d903f201a4167808f0e0e09f414d829d1b5245b46688059092e06943508393072e3b1c4268a1905f6291c32d84df05ea28dc072856d03aa34ca8b6c46304ba3bd46e78ef70096045c1f8913d826e1c5c36e4da9853607646d48cd100b242460d286a30d420e4c1cb8ec714320bec89e4ec78c02160c2c882329b5307640278087034a) (ReplayFast.packedGroup 6 0x424c845870b215a1f2439c827d03ca079c14d83bf0ade0c7c7b7863f0ca61884732509383aa417e731904d896a3962825c25f0126405403682e705ae07e404780691d7640a40ea8f710dae412c25c84ab04fa3dcc7b7829b0ca60edc18f502985ae023c03480e5094a3d541df9028a0971d4c8198119209605e280ac1af036e384a7e3c1c71eaf0f5c0f84f5585ae07e40478069211642b488c47a1838e0f5c17382d703f245ea0bdcd9505ae07e4004817b020e04040858cad1a36319c78e83670f4242520bdc00902f63d1e6568e4184be3a1a0bdcd9503f200240bd873b1a361cb43d0ce4100061be404f473b85ae0eac12d825f1ddd153612f91211fcd05ee6ca82d703f2023c03480091e8e3c7439d8d1b18ce32fc1b390b101261e841408c9503ce1d4c82d806f206642840bd84a50a9a34cc0e980e51a520ba425b8d348e773654004873b05ae07e41b382810ea241dc12f8f4da2d641627a3cd9503f23d1c68d8c670e5a045c0cd8c7a9e8f36540fc8f471b3a1cb485881132266358a7a3c00904be36540cd8f439eba07e439681171bc93cde12f8d988e77097c7ae404d85ae097c7778f630b32013439d4f2780de444a791c1b9036e394a78ec1b9035e3b0a6cac0a519c636546c380e91e1300ec30e4f018cae19543524ed9807601e21d3c3bf07c20e9c81291209d671b2435e4d958012040404980a519c639dc7838d951d5203c472b8f1905ce3acc020803d1e3a141c6e94eb381e206bc032808d1fda01e41df86ed0de641cc38c911f0e72079c7598e2f0232200c0bb81790a960d947928ec783aa0ef2759c06f03a20394252905305b63c9c06382bf202a3c8a72bce410dda01e400180050e5939061b382d9223e41fc3ff8011050136566ca8f0e85730f5c1738101033e0ae418f8ded8c1e377636386a49b2b02946718e770336374c08b803d1b2a43f26d0c2591db1365673b81171e0e447c3ff90d31e311ffe1b381b902ed02960528f0e8feb0ec4072475585ce075488447418c1e1a9239fc1d5057d1cee0fb827d2172086a39ac5890c011c161f884408e030e341c040a584be002605280091e8d104625a9018818f074403780c6801302940048f30858b443400a8442857f0bd47e341eb8b061802040d04f088d002600481f905a2020414f827d215a1c0407680a28103029474380a51b321c1400480a501020afc68781eb02d2059c6f290a51c9107ae0d782c50822392407b81f905a201a40f58f6f0342125424b8f63008201e4376903122aa41620f5c11b01ee023c86481eb21523dc2208c0f7082212543a090b71ec5104607b8f6f0e8242f422a8f6688073d8c24a8f6e858b1d546f242bf8e0a06bc07b800905a2029407e804f010e08fe0fc808f08ce45ac7b3915f1edd0296040823f057e3c247428f2d1b2a02340528eb3035e03ac2018d010e7600ec1628ddd214a1ffc72042c58e760b12201cd951e120b5c75980eb0756097477543ab8542437a052cf2d1d0a36540528d0101d200ec1d58ddd0a0e3d3416b845d00fa1bb4818873487570f4c0e381f905ae045c16281651c8205842908f57037642541b283bd019e07c2162c117007603a41d540a59e5a07e416b8d9504ba3bac02282a104fa42b438080a4857f08fc040800905a20afc07b82c51cfa35bc0fc829f04fa1d4483984031b7242947018411195a00ec0b38078882303dc73e81f905a235bc14f827d04ba39c4022905e880703dc0218402858b0b142088d8f0e7e05a40b38dd9214a38e239fc03b01ee18768598078887f0c941b5441185a207e421f803b082110fe3aa8d4f214a0b4407b808d035e358c08c83d5008236843aa85071a9d0f560b3806900f21bb438c90310fa2200c82c843f1b450b1607b82c51b1e0f5467945e1a14a353a162c1f901ee0b4416285e118cd0b160fc80f705a20b142f0c29f04fa42b438080a2858b441407b8213058910ee06780cd0779104607b8403853e100a15fc00905a208fc15f8e7d1ade07e414f80ed04fa42b438084110fea32b2208c25d21be39c215fc00905a201a411f8081011a1c146c78eaf01da071c2088cf308760afc71c81610a423d0479c81bb20690afe1e981c7011a06dc0b28dd920d2363c01d8f3f057e1f44376807d08b644fa21dc41119e600ec1e981c701da0b4403c86ef0dea1bec80e87e1087638e4852913302c23764018801d0226049c0928135013a0cd414d82a306c63b8c34a868d046619e42ca859d0b063cdc30e845d0c7e178221dc03b00f21bb41e981c7011a01a40db87d1057e41a479f441181da0f56168825d1dc607d41518045013a1bf4380873f20ee1d9c10d911b2219002673b80091e0d08fe0408411047e3c247428f2d1a02434c759873b08760f547aa4a1986721db43c983c287ab1cec07881af07aa01e4377901d143239048528ddd022e04da50cc08d0fff04643ff43d580820f523ffc2d703f201a403c86ed20621f44368912d20b11cee0b481671bba4294720443b81e206bc046843b09b71bb422f90bc88770b5c03487d109523d3a1eac4951e990af607f84e6847f1044040823f1e0e39f4679806905a2023407983d51bb2429471c81b70232066c757816708763cfc26d8ee30692015c8528e3901e60b44034873b0dda1bbc37a87190fa21e7c3b381570ffe07cc00a8005057a)) (q (ReplayFast.packedGroup 6 0x36c2310c1f91f0241e46fb454d80123d1c0bd8d9500121534310878f1dea319c0758cbf214a1e8464a4ef584be37ec0738fc68f1f188477a8d0f214a32540cd8cbf01f234c408c82e707a207e405b80b9212a0d943c74ef580ae039c77a81d10236057429380869deb039c05c819b04be02dc75d80f91ede097c24b8dcf00da024c3aa82e703f239247b881191dea1d4413e829b063e06846ee4ef5a07e055c2898f669b9f0f341ecc3d90d4918860fc80b901ce18846e78c6701d632fc3d090b69b9f097c6e78dfa9db303ac6cc4dfb9b3203ac75d4dcf85ce0f5c0e381a913c30e341de46218c4231ec68780e7017202dc8b38cbf01f234c408b81f9212a0d9417383d1216632543c7c3bd03aa34cc3c7903f02ae144c694478f817602e407387510fde09f414d831f0c7e194c8ac47619d7603e47b7462181ce3f1c12f80bb0172039c75d80f91ede0b9c0fc87610ea21fbc13e829b034a0f3418f863f0ca618847b94761a0ee3d322a6cd9502f602e4004854d03f2346c393c36705021d4483b90590b6234a22a6c25f1eba07e405c836705021d4483b80b91e99100e0fc836705021d4483b90250a990e9612f82b99a3641e463d417b801205ec15c83a508063cc22f0c62b0d75100e73e84031bb2429471c8119036e0f4417382591dc642ec37686f30e32447c39c815702ee05e41b283bd03aa071c7a08eaf0a96079a201c3d105ce39f401e80790dda447c2f084031c7117861e881d121360d947f28eaf0873042c0f84403807a01e437987390dda447c08b81b702ee05e41b283bd038e1c9c75743a582f63cc40bd8d950572002479a82dd04b23b8c0fa90bb0dda40c4898910c857f19b434e40818102090215cc17b001233cc0f2c25f1e6105ee6ca800902f60e940f282b91ade00ec16b81f900f21bb483f90ca85730794743810105ce0b5c1e882591ce242ec15c86ed035a449a15cc2e705ae023c03490db21760a6c376831f0fa2449c3c781d51d3107960f281bb035e0b5c15c82bf1aee3b4401d80790dda40c482c86b907ab3b4c2da8ec8857f0ae41ea81e5035a0b9c16b83d708050ae61ea81e508720ae40808093037606bc06181ad05ae4054768806f057e1d547698ecf1d9216d422a86d320b110e60d781ad05ce0b5c85d86ed224e0f5c75d43d583ca06dc0d682e705ae0f4489386ed217601e485e8041007600f44f085e11ac507960f283d4886b12ac3e843d587aa453c37786fb1b3200ec04f4403a24e1bb48a743d583f20b5c21a828106ca0b9c1e8909b080609640fc82d7086a09f41ea808f00d210e437686f30fa2449c39c81d51d3e389c6fd8efe87ab0b5c047803f0542358c6bb811907a910e685d8079007635fa201c3d105ce071c1de41e588720b5c20186ed03f241fc13e829b0de61ce43b08ebb03ca3c8c6f241e585ce04040f283bf063e1b1c76c476188061bb481882d720b207e483f827d05360a041b28069011e1f4488f87190202024c17383d121360c7c1de80d903aa1b1c76c8dcf022e05e47918e130ec23b4276cc1a10e8137ee0f38119215d373e6e785af0ca637ea201d0bb00f242f402089e108be100a4f0c2591dea117c24a8efc88730b9c16b83d7038e278485d843905730ae47774439a17642f412c84571ded0e960bd8d95001210e4745902321ae3b641d286ec9db33b646b750d782f610e40048d95204635bc16b81f9086a432e13e82a11ce2096474350239d16408c0d98e69074a1bb403c803d22490e9616b81f9206241fc7f383a50501408e74590231cd23a1c16b81f921ae1bb4379903120fe1ce47f390cb0501435e85d82591ce143261ee86a4a0473a1c1f081011d160b5c8728f099c061c760e281f0887305ec21c81b90e3a06e478e819b21ae379a72bc66b0dd20d6221ccd9502f60b5c0fc8439086a0a041b3871d9e12367221ac2d7011e01a43a8905b20e641dc8508079217a416401d84351b4510e60048d9502f610e472b871d1eb91cee174831f0c1e1944352471d9cae1c74761814905ee408c864873aa1bf182430050c985ae07e485d86ed206241fc7f3905905021a141b483590eee0f0a811cfed04b200fc7794f23822e00f4878471d85ae07e404780690336379c08b803d00f21bb481887d10da21c7482c44398872395c729443985ae3c8c81183551eba046421c873b84b23bca21cc2d720460d540fc808f00d200fc85d86ed0e321f44368815708723dea0bdcd95001205ec39d8f468f1f12e42558e9b0ca63a5a39dc2d703f21cec0668107021632fc0d7878f2173325468790a5213631ec1b2811721291e3e0d782e705ae07e408c909506ca0ef41e88d0e8e770b5c0fc873b0f1e42de64a8d0f216707441e890a5213631ec1b282810ea640cc7f281f1197d1e3e3c78d0ea0f70eac12c8cd08f1f0f4408c81b705ce0b5c0fc808f00d21e8465f909506ca41ec13e829b063e0ef40ea8d330dae12e42558d350ca634c239dc73b0f1d40a62c1859e8f1f3f1c3c79028a13707441738f3787a20ef23c7cfc70f1e3cda849c6052097189c2ff478f80da0744173809301ca129416b904b035e06ec76882bf0eaa3b4c7678ec90b6a41643a5878f0c82187a825c06d03a20b9c04980e5094a3d541e686f1034940a679b825f0126405403682e705ae07e404780692096384c81481d51cc6) (q (ReplayFast.packedGroup 6 0xfc8bc436982921c9c1b490a505ce405429a81671c921c54256453585ce379c29a43698e4e0da46d0c11b21510da60a482e7202a0da42aa8167095a39222aac2e70a6b3aec256c3d11ea90da68b881670d7212b20a4c72705ae07e4034808f1e3a37946d081490236074c6fc8f811d863e0c255856f21161c2c80d90ad0f8e0a041b48fe720b21a141ac815f0ef2142c2aa8f7b0a6a16cc4004df983f201a415e8df7a1c63e742548f929bcb1bc46d0c1f91a6a3c7403482bd075a059c8488e60875b07e416b836705021d4c3c58e1306aa0eb269acec302ce394a39dc4f50a891c9e1d5806f1b421cec087872703a2420c84d8161005604943488755018e0e0c35086ba8e4f0eac16b81f900d21c9c6f281d320f207e40348d349bcb1c9c83c8f1d0e4e0af42528367075634d485485210ad2044c298907c8e7701a40fc82d71b420eac0478de503a2426c0b083650502416c2908411035e05a439d90a09bcb3c743938de50579379e76784ab1da1379683c83ab0e76442c8544da19bca05a475d4d6386ce0a043a9878b07511cee39d8df68e4f379c0b48ec287570eac70981691b610eae0b281671b890e9e11f80a505ae01fc00483a70e4e36e4743819b04b235bc1d58e708e4f042c0b28d62874f0024085823f014a01fc6fc83a7219e002403f80a5047e37e41d38727087206b40e281c91eba0b5c0fc8069011e0d9c8908f711b423922393c2d7087206b40e281c91dde066c3934eef83f201a415e84d720bd390689b8280874f0b5c0fc83d7074d12b673084ad1cc90e9e1f083a71eb937e60858df90f0e07147ab8f431bf3042c1f090cf07c210e40fc81ad038a07246fc811702ca1cb47294df985ae07e4034808f1bce36c47928df89b43046478f4d359bce37e46f881b9096a0af23c3ce4902ca379239dc4ab1bf11c9e12c8da08e2b39842558e628e0f037c0f842bb823205943968de6847f029416b81f900fe00243c3823f195a32fc15c8d0f195a1c1c16b81af0e4e346c38a83d105ae07e404784970e7640642d782bb1a691cee81382bb85ce043c329831f0d5e0aec352472785ae07e439347079a1e34c47208d1b05ae1c1c08087148e0f0b5c0d787070e2b41ec633470787a20b5c0fc8069011e1c1c850908b20b6406c13e829b03421cec38a910c9c8306bc0fc80690e0e0af215cccbf035e31ec0b190b9057133466bb8e9f1d920a847ac44119d923b442d881bb082105ee16b81f922d63d7482c836702f61d0a11fc009014a390412d810705ae097c77782d7009e021c75d81af047d1e1e05282d700123344779804d0f0d3c961b38f2382320d5478fd06120f90136052800904b6118c0cd8f0f1d52100c0268e71054235ba787c10b1f8d3bce08581f91de632b47e382b89de73904085825f1ba73f1c7a14cd18012029416b8dd31de61e1e0cd8c670756334412c8d0e874f0d9c3c383a69de7002412f825b014a0b5c0cd8eef9b320eac777440385ae100a754cd9d1de60a843a487f29ba700240528dd31d0e00240528dd302160b5c8b081c51eae3d0c0524dd39ba638be12f8cac9ba70f846c3810b03f201a412f81f1035a071c0e48d1b1e9a34ca6d0cd9d07563bca6c3cd3104be3dba052c07f1cee029467180651b0e3aa4078816902ce374c717811b214a42a478c8f251e3e3aa40d782bd002236526c3c0a519c601fc0048da101d2361c79191289b433c3c004807f014a338c7918dd302160f840cd8d871b42433c78c4da185b20eac6d04f4d89560af2791c10b02ca3c3c3d08e2e9b2b023c16c909e8a9b0e5c1a542bd811e0b641b3908082f7416c140407f801236540bd80b9057a153467980f101d23abc6c7819b00fe3b8c12c8f3080ff376401e81f51e72115c2d8807f203e4432747c3551eee1c7c11e4621a0c644322a6c00903ca0af60bd80b70172039c6ca80090a9a03c407a80e9057a39a474b8d6f224a00f431082e707ae071c8938e910dda01fc22884951d1d188674586211ac7380c74387a1838a0f840f8462186aa04547f3871f02a90af60bd854d01d203c405c80e71b2a002415e8d770c423c8c6ce90a50f42358a791c1f906ce0a043a8903f1eee3bd68128d628c43353c08b86211f8e3672310c1f90e590af60bd854d01ea03c40738009057a18840cd8ecf1d76125c3c7c2e707a206847914621857a05ec2a680f501e236540fc80b90012066c7618ecf06ce125c140875120e641dc82c81a10e5a0e0435280030cae01fc2e78a10886344847ae42bd82f615346ca8009057a03d407880b5016e02e42188dc51d9e3aec01e811703f242541b2909b1c261e3c376862100fd1e3e0fc80690e3240c4368815720b210f4764462188ba45da218c0f521a637947b782e7038e02e41eb91270dda00f403f8f6708a212547b142bd82f615340788d9503f202d405c8069057a3b0c6e28367022e00f4140875120e641dc36c807f20b210c476442bd82f6153405a80b91b2a002415e8de5022e00f47ae81f900d20d9c140875120e641dc36c807f20b210c47b342bd81ce0f8438e80b901ea188405a878f022e00f477a83e10172039c24b82bd033e3c8e35286571dff02cc18f42bd81c60ba41848f850b5e416415e901b08961bd403f4ef583f201a41b382810ea241cc81f90770db201fc7bb9059086239623c7cde72162) (ReplayFast.packedGroup 6 0x13ec2a04db18d961d026d0c6050d493676333859a9b3318343314d878eea0ce26bbc3290705358e27a85089a6b02cc0c481a899a313d465fc4290a11271e36783190cb527061c786a493770e3c1a649ab8312266623f854492fb10a42d24969863a3f52489c2891fa523ae2c185fa916b11fc29f487b831215023d0c80d0d2d199636786a489af135c36389c10d8a271c33284290ba626aa332c4d71332151c4be84f50f421e0c407831d0d8a271c284812f028a22d4332833a8f43023404788eb101a1db443d89ab0f4219dc190836f0852244c2848329025e0cec45a487b89ae1b1c4e086c50ba6271a412c1430a111e8626b887b12fa1e843548825011213d421485090cf2050c09e89358b0e161401b48eb89ae1b144e387a110f625f42af8fab12d11e863d0887b12f91996332869690f7151c4cc47f388fe1fae27a853e8f43135c3648935011e13d42a0818912263e94475478f8c5a03923c3c6970ec342341e2475d8fce203c34b4751828a0d3a3a4c2fb054d1cb630b872787161a9230fc2890bf9135e30f808d0116023c3528393072e0e641c68935116a21ec489832506de1e1439487e9054e0bdc17d89c109ae196a38ec32506dd1c5610082928e1b024404785548c3f1a8c048808b011e183c30b86090c26270443d89bb135615e42f687eb0eba0aa4153821304320bec45a8935028a0d741a845598d6e0dfa26bc091011e186431384d68aab15e42f644d78bd626ea256c0690f5a414480d9053001a4432219c09109661f42208cfeb0726039404981a688070fdc22b83d988860f5687b807c875707240869106874f019c28988071f9e05621d2c4571c7d0da602080f308ba01f215dc5890bf50ae60208451088609f687b807a847f0ba432984bf0c7907ae091913283cb13ec29f41dd8c2e12820ebc6410b5a187a0bdc679040a00dc2c28232814b0f040d98fec80ff06f41aa815480ef181c0f5404d853a07dc8324009801201fc0268f0703ca33cc03b8eaf02d2059c7988dd9014a38e20a4c6ed00f9029608d90a91e82429479a82dd01e239f40d7808d00d23ce425a87d10dda115c03e803f029101de79881e519e601dc05280e90336363a052c077014a409471c40a583ca33cc73e80770336363c01d83e1021602340db811902f602948678f34814b0b74052417b83ea052612c8ee2814b0d54219407783ca33cc6ec81651c72042c3d0404d80fe0024052814901ce02ec026807701e203d4074817b1d9e35dc75d8e6905ae07e40eb81dd1c26429408d8ec306ce0a043a890510e5a057c009850b08823b220eec49709ae3b0c17383d103421a9432b831f05361abc1ea87f283af39a41d58dc520f23b0c841909b024a0e341c1417b82f63a1c0bd81d7033636620ebc17b0f0e09f47a1417b87c205ec6b7819b1b720594784417b87c207e40bd819b1dea04640f881c70e5a36720bdc1f90e3a07c40e382bb1b6241e4729404d80123d1c0268149014a01fc00481d7047e07746878149014a002412d817b05723b6466842b98292039c0288087001202940d0849705ce45ac3f9829b09c20f6418f41dd816e039c16b81f904be32fc07581dd18ce0ae464a90a51ac6346a15cc49704be135c3c78d1a847f0b5c0fc82b904be119c0738087009e37ea0ebc04d029200243b0823f04be03e4698404d82920e940eb8cad033601346b780ef1d2d075e0a480e7001202941d281d71f8e0da21d2c1d71d0e075c0a480e7014a374c004427d838a3d5a0ebc0091c5e09f481280090292039c05282d703f209f40eb825f216509f613e8149016e039c05282d703f200241f083a5009a325408c841105ce071c8b743a587c207c40e383a484fb0524004827d01f2361a13ec009074e052407380a5001209f47e3817a84fb02dc13e8403038e097c208c2d703f2346c1b383551c81100e1f080e703e10e9e11f8eba86d3343c12d819b08063aa213ec25f192908fe12f8cbe83af07e41d24149814a0b5c0fc8069011e01fc004823f074e0524734816902ce3a1c6dc8e03023642948548e8b1d3206cc0eb8e970de23a4425a908b215a1f2413e829b02be148c1b48e9b0b6a188a1b4c0df021e194c18f83e30d7d075e0b48db902ce380c8528e8b0366046c8548e9905ae01a404784ab0ade1c2c3e3815f0a1615620a4c3a7047e029403f80090e4e05240eb90a505ae07e4047901506d2059c731904d20ba40621b4c2d703f2023c20841d79b420754173901503ae059c72483d11eaa1ae473284b71cb1075e0ea85550d723b4c25b8ec88293002403f80a5047e0e9c16b8069011e3c741b481491f061c34845901b0e9241620a4c1490e4e12b40eb811b1e3a07e403482bd02be148c69a87151ee212d47b34d359a6a12e425a8f949a6b3e4c25b8f9e8e2b037c08786530d7e1a841f1831f0a6b02cc0d344ad8de23c740fc80691a6a0af4256816720bd12b61b382d703f201a40478e131e463b421b4c3a7001201fc052823f02920da439343ad8b22450a1b4cda11e3a043c16b81f900d234d41b382bd05021d4c3c583ad02ce0ea41df8e59096e39941748653063e0a6c7ac414985ae07e4034808f02920b9c1b480cd035a07440ea84ad02ce398472487151cc60f4484587d1215a1eec13e829b063e18fc22f881a895b023c7678de71d76414c83982591d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1417b83c307360e7439288310c320e3432486a50c9a213a6f3c33b067204bc2848429108a08644138cb98732379a4afccb9074a1a2473588df2172078434480dd019601bc03685290a5a257c4a48151192e324c2738437219e265a85cc6891cd632e446f83a521ee24cc037806d0a5214b4493892302a242e287bc6891cd642bc867892f127614b42ea892291bf237c0f088ce99730e9406c80cb0d1239ac0f880dd00e201b46588cc1197a16c465c88e9219e14b42734cb98d1203640658e6b03e20e940368cc321e232f40388cb10b6201bc641835502a232e435c85c30a52259a878c06d197a01c465885b100de320c417884906aa170c35c8cb8a1c71db419d50d7929220e40f08922a197059c0b48db2874b036406586891cd607c436280dd00de14a429690cb09ce183c35290cf21ae0e944cb8849126623a44b381e102a2115c70843a5a1ae037406583a509cd436e4af81e1124d0e9606c80cb03e2172c22b845d074a436c76285070852370c0b28844a1b7036c06c807102ce20bc42284291e360e341aa83bd1ee90e9622e84570b9601c40378e5d1c223b4472a86530d7210a41d28e51078224ba86bc0d9019607c4038806f129220e449188d5128625440f090d382a2381c2d88e10a19f01c431485c2a197036406581f100de432c4a48839124623544a181e102a23852865c0d9019607c4037845708ba396c7658f8901e2059c283882f107a37cc0a98712a17310dc64950b7a15e21127f0c6891fc13ae6037806d1c8e34340b38eb8a167212441c8437107942c6037806d1c9634440b38ebca15f01c43e1c5810b81145634187c30a29426e37987ab08aa1104003807aa12b0b4480c50918da644323bbc7770789423e3398677042142361c5837ea10307d4269c2df221903f6269914d0f79013e02780fd010d41f62c486028bc31b1c2f0507b81c203440f8472f8a76063237fc367053e1bfc0bb800300223b3a37fc72f206642b437f827b000a027283cc38d0d49419629b817c9d9f0b3c7675061836e04640ac505f89fa417620386788cc30b5c122465d8cba1a7c330504d837a0562825c17306d9407e1c386a4a02b18a47c2c68f0d753e0e27d85249e5b071c74f4e6b86c239aa781c47f09413b6e2c0859e9dab0cb409f834e9ce7186c2bd85e6884f0e6430b80b3058d105e20b8427006d1cd604c80970e6939b63458e6b8d9a1a726c3cd870fb53606112835090eb21d448489078a8e1cec483487590ea3604736477d8d1e1df2700c39b0d79362604c80950a8536063a286cd1ad71a2434e48dd8d161a7243ac87511b923863028f8491bb23843408393012602540d4812f028a402c45548a98eea35aa43ac8dd0e76024c04a8393035204bc0a28547204622a2438c3190cc51d163a28f830e7621c42a388749ad7205434b4d658fae1dc2478c2290581224e049809503511d161b08e6d0e8a23341ae88930646024c04a83931f5220343b6901506751d161b08e6d1ec6024c04b809506ba0e4c7b783e107a623c46b287451c01359647088dd8e76151c46e474586ba0e4c7b783e107a623c406a80990126025c01687451ad635946c482a31ab60d546c04d899c6a0d547814d658496095c6b24d6b8126025c79482a31b1535962d481b9074635946c78d8918ba41246c64d658b520a8c0228ceb1e5a03a42018f2a8e8b0d741c98f6f07c20f4c47880d50132025c01687451dbe3b547718edb03720e8c12582570b52331c8248ee08e8b0a6c00d802d07261d147b748f185360264049801b012e00b413a8d6506ce3b9c4788d7a9acb09d414d80990036025c0168d6b1aca23c6119807711e2407c45d4e019ad2380473c8e7b06aa0a8c739824f1cd5409e18e9086a03f407c84350239faa407e3ba88151f513b9e150829d1b2135ae049809505420a746b54d7b9af60a7c7734ed59dbe38741aa8ed4a02b04bc0d44ff58d0e3fd27f6c98d0e77026404a873a9cdb026404a89a70a8e3fb26b2c093012e02546b28e6b053e39b27f6c73b13193f3e16088869f030e547c04f838c2e0e4404980971f053f1e13a836f0bd23e7e3f487849f3b00ec201c4af08053e1604c809720953e0e18682c69f03089416446e98d021ba27bbc7810ef11ba61ac86970dd220527b9c4e7093d3dc604c809509f615127b7c093012a069a7b1c02b01a6056a7aec20d041e19e27acc6a1065e3d5e33c820f07053d5604782cf21151b4603481f50da13d3625983f70b6a11227a3c1190f513d0e6dc84849e83024425887d09e630b740e0905298af03b407b8c569e4b042c791c1c701c93c7e0858f1d83920392784c2e3055a3c1e10082909deb014c0434beb8bae174c5f54be78b9a17442e48be69de713ec43d4eef8af2166a76cce9f01ca02541c147618ec23ea213ec27d08813b4e08680ff1aa13b4672f85af1c590f56254845507aa111a767c29f013a423c84c4ec3836e04640bb417582ea1bf275dd10f0df93aa6309859e9d3f025c17680e49d3718242fe4e9981e601e274bc115023234ea743c1290319399636a86ee9cc3326c2f28c948f53019c3d44e5383ee0a8484c427f859e0bf413f90989c8312dc2d684429c5f072c709c12302b9380e0e6837905da0ef26fdc3791f5d37e618e87949bcf02cc0d54de586be0d326e9c2250695371636686a49b73) (ReplayFast.packedGroup 6 0x18c013851f18de1a648c484e71986467c66f8d1f1926338463c81bf0cca32f41a3850b0a5e1a6c35281a1073231941c68197011603ac023809f052232ac37c8cf10232447c16b81790aa6415a1a3c06d0cca32f40388ce10cae0d1c3278d2f0b5e33f21a3c06d0cca32f4352918f068e14a486d883c99fb01c42df865b132e212436791948caf01b40388ce10cae194c69785bf0b5e259c352918f0a520d1a66fc44b1986037406584e700e201bc03684b5089e337c6488665037e144c2d88cbb234a33f432985bf1a4e464c4cb51a58b620b4407b84ad0892003c00a9094a34714bc8d0c4f30a11467e34c8c6f00da26a4686518998de1a6403690c9a06e347c22c8d2aa06f114c8c44f61854240da6dbc3550ff931ee37680788d33117422b8c6f0d32278622f8f888d3331bc22b8f6100de395422580dd0196139c661869902ce1994762469980e23c6c0378e5501b6036463d88510d361a64735882f06aa1a944f08f7498f717442ec85d71092213c4228c738c1a3b6a637c507233e147c6db844b08ae31ba638c3e3219131be03684b501ba032c038806f00c631f46378c730926121c24a84e718f60fdc2d888070f4e1ecc23785310a6e31c46f186650355467e2298db780da36dc283919d9be6117c63c515984ea3e9289fc06f0ce619b42924de381b200941c6818c9b6f112c28f85491bc603740658507090e37c424984e70a0614fc24a913f085236dc4ba85d7131136de29b91591b6d466e3488524a27f1a6c352913f2172068a6f1c06d0a0e378c63b519981e60b443e887a90dda000c03c519783f24062729c2d71ca546462d79080a3170b5c82c51618c5e0aea872c1bd21c944d61de8d189353113c685451f8a3e0e944d1844b0a5e17442eb899722c226423e6c80d0eda3fda0fed0cf132d07ee0fe81fb0dc1147e03684d10a3e0e943e68c7d0896037406584e70a5e32fc036807118e631e486785b1135227123e6c3a50a3e134422580dd019601c4036918b0f9a34ac68684e71986463c8c891350b7e21248cac1e112650d1e1a38362a32301b406e80cb089634ac2738cc300e201b467091350b5e34ba8c7c6cf1f69462e28f84d108960e9406e80cb0f9a463c8c8918b09ce330c8c9c61900e216b42df884903c2271c499518b89a2147c036918aa323112c06e80cb00da4644273918aa323112c03685071a4e46241d28cc32269349e2278d26a26b193c89a86a4a31f01b428f844f0a0e342a3e6c5730f9a203c3918171216f214434b85d10cf621242eb90b6a31b16042d049a98ba2175c4d4518b8a0e46262278d22a30b183c332518188661bb28bec7b30e8537ae16e90e48a3f37ac268918108960e94037845d08ae4614283852f1f16395428f8167215e45f28c3d0cf09cd46066f584d10896115c22e9181230b037406585071f123b148c1c4e7198619928c0c45d074a01bc2838e5502ce21442e88848a2ff1b3c80f4665a2e642e43324deb88ae37aa8bbc76d067d37ae268844b074a03740658df309ce11746f59177219e170a8bec85122f7175c42251778b96174421489b48b8727142eb8429135116fe2e1866d0b7d45ce06c80cb03e1378e22b8de2a2e339140b38eb6a2df117422b8f609ecb11447b2516d801e11228b5cf0104d11346229806d09a245a622f8d0ca2cf3cbc14f8f4489a3117c268516580de38446e1c1651b8532fe2798cbea2c31a4c857515f88fe17ea8aec55f1de54566363913e89a3114c036807119c201bc64984c909a2112c1d280d9019614bc2858571197a07c41e98d19037a0d5416e8811195606440c78c6518f2022c08a906ea2ab185c05984a2a29f07d484a514b889614ba8a4c60f0cb1433e34790cea28b024481e51438abe14ba7a3c1b71e8d44fe06c802520f2063289ac34707260d8a878c883118608644da4e1981b2032c0f88dc082eb05d404f4e0da256343246fc5770a290e9629483a48da701b42298d0c874b43c446f913f2286237c06c9121019607c41d2913501ea01c40378e171c22381c25485b10da60f64706910c87b3005400283d89c1b0b7c16e8e190d7238328a1c8df01b2448406581f100de01b48a191351905450e46f90f1227f44fc0a891418a5a250a89fc8df227314b446a51358a5a435a46fc0d92242032c87881f1074a117c89a90db226e054446f513780de01b42298c92a26b01b42298cbca24f15ec28a50f1874a44c4344912101b2032c42081f1224e15c422f90f0a26314b441c512d8c1a167a6e0c06f00da3702895c45508b63d82894c6ed0f4a1102893c06d224b114c22f8d2ca2431a24735511da1761bb411d87d094330c8c50c42b987e20ae288dd0c506714466304863c9b8336bc6e08c7700de01b488ac163191937060378daf00da32da6d7cdc102ce05a46d74dc19b8205947055113848a1c7c0ac510b992e058c63e510582ca392a87eccc30d4942e606c80cb20070e4c0f84cc381ba032c30784e69933183c8014c7f80de01b464c8c7f198542ce1b081f098ff058c63f4de78b6216bc7cd495f8a8e20fa1d2c0db01b2032c038806d0032009c34486c51fc20d7c73581f1074a257c4208835105e20ac19185290a5a151c41f84f51bce1dc43b686e50f2642e413290f70d4a0e641c68233077a20c4857839d2166346287bc019004e184c30b8232a173)) (q (ReplayFast.packedGroup 6 0x36e6046808f0e39367e26282ef01c93616338837c9a4f08641544cfd8312170a384c7090002003c13e4cc38d223aca648c37f070a0e2c7e04bed8cea17025f3c5830c0e16825f1c1671bd5278607983d893530ca41c4837e90830a7484b480589860bbc2fb863c87b30f64848466183f219823cec55f1b711cbe18282328e3717542e785d918851c4e1c182ad1fb91bf62e385d50ba62fb237ccbe917ce2f8a36ec12b0e5d18760fa82dd0479170e27a854089a7163401b44cb840e3eca264c12321050ff6304858f08fa17ea1b9c03d1d310d1e0ff824a856f023408c81b7205504d62da84d280ff037406d860f2231010e037806d00fe04d4225804308ae320c2648372808704d422b8347056e0764021812f03550ade036807f00de04d415b8373a26e325a15bc06d00de12542278c90808704d422790b900de01b403f8135068e036c0388063004e115c6438c83056e32441b98c97092a121c6298c95008612bc1fb84cb0df2447c3ce846f08e214c42f18de31902045c0d7905702ee0b5c1b2829919110dce03f9136856f036c037806d004e023c045808d1912314c64082b706e60a4203fc3470b86059409a807f07f9170e1a3813500fe170c0b1844b00da40dc264844f1975170e03f8135068e0ff622583fd025e46821fec3fd0a5d01fe36e807f026a0d1c038806d0dfa1c4c0b2871b0c3a201465885b10b852016225807100da132467285b1138a17648c289be8c3b0594225871b022a01c403685a90b7e18744028493091a330469884af07ee01c40368ce50a5e45cc28583d3089234743d581bd06aa3f340ac461d81ba032c036861d1982193c27348058896059435280dd019601b485c918719811cde2a084848e3714a41d28513085225842ea85cb12da433c4b34713826a1c4c29483fd87fa0e92389c6fd0dba112c0378503108214bc85b88130f9e15cc2a4919a8dfb0d1c097844b02c61bf42978851197e45ea37ec6fd0ada0e9237ec34702c6210236ec45302691b4e3a1910c8c3b0f948b942b38a6215a211bc3710565064e0d880f70f51055636386ba813b42648568f5480ff0d1c097807f1b8201b409a844b00de027464684550992441204ec06d00fe0d1c0b2844b025e37042648d1100fe0d1c0b286d280ff01b430e807f0da6344203fc13500da01fc30e89a880ff0d1c036806f0c3a323408a807119b604d422580dd0196018c24a8c610086121c68784af07ee139c0aa8cb7013a1c6c03f81b7194a064c8b5409d811601c40368cdb01b6018c01387b30df61b5466f847103ea33b42f18ccb05260a6c156809d01da33e203fc61d00da018c1a3807119b601bc646844b092a318409a84871a1e12bc1fb8155196e045403f81571a12142c2898d131f8a13d42a286b1032643f20aac043011604540d884cb01d61bf437c903f0db21f4411b81548c3b115c09a43fd8a2620f21f9c1bf02eb144c0ab4135826a05d48b78135068e01bc0ba8e4702ca00f422f8f69092a365c074861c82eb112c1a3813502ea13241fe83f302ca1b741e991728dbb0fcc038845f1e423d447be82d101e643921f9c06f07e5154e17d83c8899303740659182886711744f043fd87c245ca0cfc19f0d4905d609a834702ea0ff401e8d7501d242246ba80e9025e45942a943fd88be117476584951d890fce22f8e5a82eb0fcc0ba8135068e01bc72d811502d203c438943f3826a0d1c0b483f3108105d60ba81b1026a0d1c037816901e200f422e8e5500f212543778d610df6132a0bac135068e112c06e80cb1986139c1fe8175099210ca2a9c03d221d10ce0b480f1007a018c3528f010c9e117403c86ed0dde1bec2658d931b4e367c16884870866368a264c0dd0196112c2738cc3092a122c0b480f1007a018c352864f09920b7c22e8f87230201e20bac135068e01c40ba8d85092a117478d417580de01c4716811502d203c401e817487fb04d422e8553026a0d1c0b480f1007a01c41fe8d851d76132a1fec553026a0d1c0b480f1007a01e437686ef223e1bec26586dd1b3e121c1fe46dd8dba0d941b98fe51ad91b7606d807100da009c14882b3055e09921fec16901e200f4037806300f21bb4377871920621bec2658d611b46363408a8803100a0b5c66f905906a63d0427683fd0a29154e09a834702d203c401e806f092a01e4377901d08ba395408a813689a311747c344c988ba3e320f3c2df05ae3cf209ac06d00de324c1a38d0d0aa6132465e81b1022a058c0ab903f0e6e3f3438d844b026a34ac07c81e707e715bc26841359986407437d806d00de324c65e8163022a01c4670812f01b6018c00c8027197231bc63284950916347c694804b07e604d466f80910dba0cd467881f50526333c814823299bf023c0fc86d498df010c265c0eb013d1326036806f19260454225917321720f9426490fd1a5513268b9806d00de324c1e98d19037a01c467083e119fe0b441aa80fb099241bc408808b1956064463244c98992132c8c2899c8d33183c2d04553868e01b42a98d0c8ccb10a42cf86578ce614222a9c50b00da01bc649844b01b2032c29783a50aa634ac32b90b31979195e0b1856f1081154e285806d0a5e0e942a4806f192604bc06e80cb09ce330c3328cbd02c621042a5883f09ea14fc28fc4870a110d1e22580dd01b6032c038806f00da) (q (ReplayFast.packedGroup 6 0x1dac3eb87c11dde151c2278ba90a5233f45d185490d0e054428d526f8a5a00a4936926f0a8e2e92937c5470baa2e42936c38d241a1b1483c86890312497c33b832f0a8a21ec23d84910a9206a41d281432415487e29686c520f2183c014926524d2487c8eb854724d717545665269871a0ca4933c1451bc9494e197837524a54996344818909ea33f439d8545104a152423d83a52402497a931cffb1bf337e419d52618d8a1c942628fe4a4bf0e348ec838309ea3d7292ec4c10ad1446626e911882df05440b7525b964a46a453a525983c2277292bc189243549561af8fe0a4a71c941778292a373183489685a108c246e2928c6190a922fba926c0e305de4932927c181098a15a2926c6c9198615a4360524b824e057a924c4fd2311491e02d81a89eb30ecc7ac524584921702921c5810b454906306918ca47f18342d3523d83c20f2291dc691236d48e602a8264a46f08bc2d34ee5a1c20ce276ec41f0b3d3b3e3098021015e10b48bd4d7986461a041ab4ccb9dca3b746bc8ccb00763b3a91ac5b52129479e06991e6a46711dc24d4f738126026406480d71ee548c60218838a45f48041be428b804e084414580e4a45b025401691d8a457043480652298a8e28ca913c1851fb9489634483b3236e1c94262856901a64222911c13d0a11488626084c317dd186e2bd861b0bd1487e2a38aeea43b151c566521b871a47f41bf9219838e0692569c5d915a5485e58585d915a900a62148028a42b0dfc1c080972401484e04a8097070148462628fc2a41f13cc8c4520d8192034c0f88f6ea4170e349008037241306148ec520781a215a2902c547151d480e17d82a6a4030cbc1988036a3ff07c40d34f5987020dfc04b86711eb147f60d281a901fe07c28bdd17b094147ee250810309cd47e617d83c2a113073c8f346a998023fd451c4029805213d439d8cfd031214242a2813d02861aa27acc6c907663fbc1c082ef0d792cc633f868116611aa60c4838d23b611ec35486b11eb242247f751f7881200da8fac69f0d7947ce0718568a3e30df47598678a36f1b241d986be80530e3430991f10a1200a42508195236d00a630980290b3d47c630986730b3d37763068ddca3df11ec01b51ed849e1a728f5c1ef07d940062748669200146de2cf91b70b4d479e06f81d51fdd439630990e4a3b7184c83c51bb825e4022800d0010a1146b630984290b4d0a9e1c687590f2a0f0c1e4839b03b20df40d5826d01360a9a1e3c2fb071a1d643ca8fa1055609b404d837d03560e6c0ec83c697df1b148d64be597de174c2ec8be497df31142eb8beea02b0e1c80a86c92375047617d8219143100a621485090c2600a433a8587080e4764242811d0976476a6ceca93185a08648f38697025e203428487d30eda102c6ce51e98c221c9a8f3cc3b21662bda8f2c60f20f1478e0a88e20a3c3163433c51df983a151c61851dd815e10ac25151db8132209401b83ff0946065428451d987060dfc1768292a3af2ba42a38af2a3ab0c8c80451d3968e151c59e51d18c1e1b1c83c51cf825e42ca871c6970a12203409790e2a39b0e6c1c0517f8c1e45fa8e3c31d0faa0cf48e3859aa397161c11085a0a3931a4c33c4d659aca3bba8e3c40b025e14228e2c06100ba14228d2c60d234921c63678870a38719c42e051af85ee46ba8e0cc3b237f151c61351bd8f921eb26cecd9d06711e8619188010f4146ee1d98d848fc31f843d651b984b2198a802c39b200935966b2833e8fbf1f7c82951b78cea3f728dacb4d23522a5a8d9c2192327464c7d451b18432401e19190070d2d46be0ec83c8a2030c6c88051ad8d121aea8d5cd870b3546a610c91a786460ce282ec40520b9469636586588cbb46342df824d0cb9467e19182130671466e1888662a32b1a4c2dd4d859b0a1afa8c9c323200d463e27a8484a3131a4433c51878976139a8c2c6930b8942ce8598696a30704f401b51818ba6175c56b517b890a12ec2514bf18ba617545f84825885620928bbc39d0ec145be3628fe4a2d7010c4ac51658086248a8a8c03100660a640718484a233138c07240298052446289bd09d0d2d447e2a38afaa2330374242510f8d921aea7fccff9087d25a64b487e6a20b1a3c2e250fd880e0ffc2cf50f9841e08042d0475d8cfa1d7473950e5883e3b6a86dc5810b7540561d99014a16f151c578505fa0be1212823c30d208d42ce8bb880ca15b37e41e4509b804e036c14c50158d924052848c71d1ff2421a844c0db006d108621084a28f9b1f347d4506789c2107c23450658386039244dc0431135416611485a6a0af08a42d0504784520b2a81bc2ef0cb940ae10382eb0531405636086bf0d1e20127f2c6890d7d03f607a80fc8dff0b4c37f4d958372365215ec1b905793f6e07690469dcf03d484d4ecf81da3b3a6bdcee71af53cc60348f3087ab03d41ea43a7837e0e9a0ebc4b703ad3a3e16e8e8e992319d46484fc5808a419a66fc06919bd3f060dd906497d717245f54f2585ce3c9269ac38d1a693ece30791509eab05a487c427b85b209ea40dc0f91035206607b8818902f12bc40b480985b62022403c06b100d315e0798c569e430e1c7ed4f1b8b6a135a475c60711d51b760e786dc846f0bb411b4ebb8d8e4052759c5f51f811c9636287249b570bac6d54e999b7224326f1c5b507b1) (ReplayFast.packedGroup 6 0x230c2a3821515e105ee0fe833502f6054c014821718762c742798d9d0d022d2258ec1fd02f6085c549821902a630ec5ff867f200e2d2210bc217163a05ec74e8ee58bae149c53b4e9d842e2c740fe817b2366175c2938b26977b13ac3d0421783fa2c742bc8f57066a05ec2e991d1042d2c765de8b1c9b0f1a4c33c84d38b16134a5dec17b02a6149c5f091d11763175461e4b1d82f6054c7ab8c1503fa15e458dcc0309d62c72535c58d248929a627b8fea93b306241bf41fd93b205ec0fe8a59a3a2174c57c41fd82f617242e9838d028a0d3c3f6922d02a63bcc0fe899c93b305ec0a98afb02f6054c1c68145069e268c3f6922d1de505ee2a3817b14d60e34438c4f3100121be30784e110e1199e2938b2482f705ec1c6922d0cce29ac279915d163629a452c886f13b21a04191918903c240243b0812f073614241be88250832083c9054b1ba2ba2a368d98b1b1802149c5de4a6b8cce05ec7ab87d58faa474454647d592fe08643ea8bb10af229ac27486690a12102c6b2cd871ddd2ec64bf91b1168129ae53585d318011f564bf91ce8fa7149c8e891808ccf05ec3e98f57078f47442e98aee867f1f5418e833f067204bc33392510a1105ee2a3817a8517086419190c482f7054c0bd83c705162cbe8bf8527185217545ec480187661a448f88cc285170e3491681891fba47641c184cb05150f1e0bd87d302a63d5c613857917f22a3c1c6908904323c8436483b3030238bc1be8b4504da132c926926f05261f9c10085e9146618640a886bd1c361a3c71285b5184505c66b2833f0ee61b9c293817108ba2f620bdc17b0fa642240a983c72436149c0c48a8f17562ef45d843c782f6054c3e99089100206245478c2717562d145fc82190af249bc1e38bb09003054c1c6838303522004136809b151e2d1458fc3231dc905ee3e990890fda0e34916815302860d8c59784f3163e0624547898904321a440bd8e9c963f1a4458f4b2f82a60d8c1c68b2f24c6063c0c48bab14662d145fc911b83c20544705508982a62bc47abc18910013a760c781891d3a2eac0f08a32965f04bc0a9838d06fe0e6c4008af1175628cc7ab8b4490030e341bf84f510011f4e2a387d292ff19fc3408b2e8fa742241c68145069e3f740c487ed245a054c10f822b22361a043e9897f1de51f4e1c681450d2e20343e9834f1fba0624109922d1dde17242e9840b0a123e9c4c190cf12f5446e46d8ef2a113151c0a9838d028a0d3c7ee81890fda48b44c4821f045615747f7cfa71fd710642844ef38456087c2ae8fa70a12100420a8c398d2214ba2aec21f045600da1d8c2f505e216fa145c38d03120e0c107837f07623bcc2ae8feb05151aa6364886f0d522a362e98a8c98671b1c3148ebb0cb61d5432c4c01a3a22d0a5d8d1d118510a9e40782a6813b0b3c04e47a18d021e8258ecb4d163a46d25d7c31f0202042c0d3499b831226a4194838d10032c7c35b887a8f2f11ac2aa46a98c5a0c2c8f580e4842f300454a4215831213d492f8545104a286a0a9c153071a1e5a0b7c38d03123d620a9c16f00521aa45a3816f00521aa45d68a91185a0e346d88c2f05f649b4608926915e60c8c4ca8993131e14a45fd84eb0d0e266c1cd83c314321e4c3c88215042e1dbc3b6880106b20cec2be815102a644f24cdc6c51cae42247f246a9933605bc354838d1b6230e42e38e6d1865266e0b786a9175e2a4c1c68db118720bec5d8926915ee08644cd8b491432171c1cd8c330e4a18ec7f781810a52395a5d8c16f0d522ebc0b786a915260e346d88c3905f606249348af704321a2492f8b4924a6473450c46a98a521aa2535c32322351aa61c69265244a1aa24edc52d159d1fb61c6803124111aa635492650302395c1cd816f23f22ec42bc8a4f150a29ac52d8a7f064613ac34387ed0dc220043ca876b0ef20f1419d835902c6276a5d8c52d071a36c42bc8bb1243e30065a58c1315f2300410c832309d6431634390c5234d487e2bc82fb0baa0f0c5938bc5159e1e5410c926e97632ec42ea8b92a3f31aa493281811cae0ddc1c692669caf1b147f292610ad12c76343832321892b9e05781aa8d530e34939816f24ca49d4906921f025e15e4190925307020e6c573833b0eda1e4c3b58db10a5a1aa458e8a5b23f22d2a354c76f0af21aa472b8a8514fe13ac34386e09caf17548fc8b9295cf2b9c5538adb13e213ac34381511cad49d61c68689163e141490d52738652051490d52719cda3082937c3230fda13a48e347ed86461a1c3f652639c5e057c018833123b139b61b08e6ca4b704bc0b5523d85f648f2928c40b0b353b9610c8ee4a43f0e340d291fd01be071c7f750ad8af217a27abc32324c530962a38aec963f3d5c8ec4a1b88f648020b7c38d02de1e5e7ac81890a5248920b7c52d0d8a41e43078029243e286c58f8797184a05bc6fcc547183530962a38a8c82df08642a38c2514622f5c5a181e1234e1dc43b987d70dce14a47778bf708ba05ba3cbcdf91fe60bec2a38bd3145e133c0f083c90f2e1e6437287cf0c9249442b94df98a8e2ef42ea8a74977b0bec2ea8a1f24b607848564b1f8d8a41e4344838d0312497c33b832124a615141c084910736069c0d481d9025e37e41e24a1ba43e14b436290790c1e00a49378bb7177a2e6c50d8a6f163e086419183390ee2)))) (q (q (ReplayFast.packedGroup 6 0x39be35086629c432f642a38be09bef025404980c901a61fb26d7c66f0ce204b220dc585083536760748f9c9aff05a40b18c8a885f183421792369af716e433c4a1ba402286a665c4f509f2063250dca1b006d088e2c382230b411c1e067870698ef070c0c64c2b806e061490a44fd89fa1022152c275054930066d78cb7222a31da5ffc29d07852ef604a809707052ebe6bf8eeb053e3b8a5a4cd7b1e52362c1518ede950b02645424b4183aa0dfa59bc6a10cb51f5e0c387d696630b8c17485fc965f0b8c1484b1d84ea0daa58dc201052d2a4e194834c951b072c091815a951707340c64a8587fe00da53fc4b11bed266e4cd8a548dc71b8c19c417f82fe06940e2812c94b7144c7a34a598306150250dc13d030a486a4e5c1270cf1266e55d8275161925fe2299168827704ec01b488386560cb401b48718a46147433c485580d246623fac7f523f9203e76a834f065600da400c0b3093d1c2603587088243047c09086788feb07240d247ed83e2068a15ec1f905791f5e28085408fab182c1448399016608a416443af875e1fd23e9c4890d490a9e33b882503120a9a354c5c90ba62c1a333c04310d1186e0c48544878f2a8410c8b08854f19dc39d8a1b0a8909ce1098260842f15dc1454215961e175456c41fd8af2179a0bdc5cb189905c65518219161d054e2e59270805305c4014816f132226540a98c3102f619dc190832915e607f45a3417b82e205bc014817b15e62a440a98c31071a4744617821509e620045a38bad0d020c8c10b421582de00a40b88b4702e205bc0148f5717f6054c618867f23a230bc0bd8af315220c8c80486970b9a04bc4078c2b0d1e1f549018bac82f70e340a2834f02e205bc01487ed132226540a98ef282df05c4014816f0a8e3064014815302e205bc623838d09ea06242a283f5028a2bfc3548f5682df05bc2a3821506520c8433b817b02e200a48ae91d7054e474a0fec8250d0209ca0b7c547042a0ca4190867703fa05ec0b8802902de475c4bc897512fe2094139421582e200a47ab8547167a07f41c6887102f605c401481fd1eae1a042a3917f18361a5c40687e502e200a41c683b30faa0df4347826d0c36305a0fec17b02e200a40fe821506520c8433b91d723a6151c153c8250d0225e44ba8273a40210648714215805205c40fe8ff3042a05ec014817103fa474c2a391d10d020c8c5d28c1b042f0bec8048fa9025e0a9a10ac1fd02e200a48eb87ed071a48b40fe817102a600a42a3838d028a0d3c4ba8ef283fb05ec0b88029071a13d40c48f570e761514190867107ea04bc0fe833b0eea205410a8fa911c507f627a899b02a60d8c8ae81fd1ead05ee014817102a6477c014817102a626d44dc82731ead05c60a9817b065205c410b8af718762a4c8d98b48842f199c1e382170af205c43e98a5b150a2ef47728a7e8fa746cc2e991d11695199e0bd832902e2296410b43c7842e05c40bd83210cee0e340c4915d0a8a2cc41fa812f201205ec194838d03123d640a9836322ba07f210bc15302e205ec1948afb0af2085c60a91d1187a17545f085271635085e0a9817102f60ca457d8a97169a0e340c4915d1eb2300c343821682e305c40bd8667078e1aa42a38b4123662a2a354c3210cee0e340c4854507ea04bc804867f0d02457459b43c782e2054c8df817102a6272c4e783c702f5199e0b8817b065230940bd832902e222e445d83c786620cbc33b838d031215141fa814323dd05c60bd867102e20f1c3e987d710aa0e3436483b31eb246dc35e80950302159433385470d51199e10c91930a8e30042ea866690ab0f1c3eb87d302f60ca42a3917f0a4e49ac57747d7a2ba0f1a3e9c3c702e205ec8ae87d30a8e2a342eb852714e91f4e19487d2878f05ec33883c702de1f563648b1c878f1f5c0b883c70a8e1f521e3c7d702e205ec1948547078d1f5e0bd83210cee0e340c4887b0a8a11ac1fa812f0fae0cec3b887e90aaa09b41c086b10d4a0e3433b818910f615142b1873b0ce2085424880cb23fd1f5e0bd832902a60d8c0fec38d0cee062443d83310ac6057439d83290ce208548e880db105621544448895114222f45d7815105f638ea0b8c7d702e207f40a98547165d1f5e8ae81fc82e307f40bd83210cee054c8ae888302e20864902417186721dc43eb8eef081614240978547175628cc0f08170910705ec0fe915d0652054c85b41fd82a607f40b7920502a605ec190832903fa19dc0b790b706620cbc33a867111052c761c683b31eb246dc92786bc910708642a3898d13122fe45a2917f104a1a1c614803708321424097833d14661dac0a8876f06b6171c11a85c11845085e0bd8677064215e410c91c70fce0ca4198832f02a600a41c6836519fa06242a291e708d6057410b85e683fb054c0bd81fd240a054c443888304e719c410a41fd82a607f40bd8329065e19dc014838d0432151c1398bf9168a20941198a3324c60d8c8f1427382f619dc0a983210af208648e387e706520cbc014838d03121514235855504da09cc1fa814306c608cc1c68cfd03120e0435886a5077219dc2a2873b0ce20d948f2821509222ebc0368cca87eb142424781a8842f15e419c87710ed61f5c3708eef07ea102c28481430a5e0d8c119844b1cde3884761872b20a2390477641fd82f60ca43388153118e) (ReplayFast.packedGroup 6 0x19ec4678363064646ec70c427d8aa209f4368853f107e152c287453f8cf61b4429f8697102a1e6c34a801900e201b40f083c905ee0d8c70c812f04e642ca2a8c6d104fa15b413e86d10a7e15ac2a885b30086235434a801901b2032c47984e103e20d8c858882e8b6709f4368853f0ad619ec34b88150f360f1402185490cde0c8c1ce9009025e14242d9887b11fd16ce34a801901b2032c0f8836308c23af22a8c67b0d2e20543cd83c905ee20343b6807100da17342a891a70b57084c13245518d1e23a229fc27d0a921b4433788891f5220343c086911142152c452853f073a21ec447453f90f6223c2a083272095122640a879b10261f3c0f1857301f60f2213ec695003209f41b184891c32143e348883c891309f433d812f0d2222848ea88d684fb09f424443f983c23afa13ec67b0da21a5400c869710161dbc1b180cb01b207c4338868f04fa20ac41a8849105e0fe419186b30d6e4024097925710620e7485b8f5f0b6a3d6a13ec68f0cf61a5434b880b0f821dbc406876d00860d8c338806f1d72370409784f107f23f5435986b704fa232419ec189071a0dfa13ec32302a23fa419e8e4f06b613b425b81f504f913c6037889522362222244c50b0032032c06c81f10d2a037403785690d1e0d8c1fc8889131239321fcc07100de01b47268f6b1e26344c75f850f02ce21242d9882e83831e0411d40199346006434680dd01b207042b4868f0d920e4c35283f911d2183c30988f30b8e238a1fcc3930d921a94359867b0d1e1a5c406876d0ce219bc1fc85450c3605cc244861710be46cc309890a89131e043b6866d0cde3f5438e812f04da180c30b80430c2612248d98275135d12260f3886887f30e4c235853d0c1e3c841fc8fd5025e12440d443f989e224420e0c67b00321b444d1868f0d2e20343c086c9038219bc1fc84890a7e15047da846b0c1e05cc4ba86c1073608ec48888c909e324643ae89170c16181c42f91b3121512261c9867b0d1e1a5c405876f09120e6c35a867b0a8e236c4bd83231bce0d5a244c6c90d1e1b0403f86a487f31b24347838707663614360823981ba036c80f85f10c7a47a401441c193461b4400c868d038219ec34b880d0f021b242a4839304720fe446b854b11b50fe62a486c90cf61a5c4068781072608e41fc854712b90fe62a58151107d08e6347866f10f614fc2a086a502e6183c4ba86c1073608e411d883102a2232211dc32506d908e64b385cd12d9079e20e85088383268c00c868d03ce235c191868f12ce1b241df867b0d2e1ba4406880b0eda1dbc1ad823b047207042d9848883830704021882300c6122425a83f908821e9c3d5878b0f8e0ea42ad8fd5210e13c402486d48913010c4a1866d00de391c2e485cd12c246e44b641e78d1e15244d186d1003219ec2a8854b0a9e1224474897b06463eac374880b0ede0d6c2d5850d03cd16ae16e87c1008614640fd86e107f61882244c6d10a9600642a489a30cf6122434b880b0ede1f0428c85ab06460d6c2d9c5b30f4116ae33d869710161f0428c88db130616ac37049838cde0c9443d88c892eb037406d85ef0c791226368854f0a96154400c85490a1a079c03786c90cda010c72389470b9217344ba91b91305079e037806d192601c471686c90d1e19bc06e80db00c614fc7da860f202a11fc31e909b091a122424890f71c6e079c72a8e5b1ac2389402080f51ec1268e36880190d1a19bc450868f0d9222cc4d185490a96229429f8fb508d6183c45e875d08fe22e24d1c8890d1a2284038806f134638c44c48e2c9c631a3400c89a31112228433d869710161dbc71886690a1e0d6a718c68d114219ec00c88890d2e202c3e08fe91055268e34788b3114216c4444868f116601c403789a30d66262476849a380de39744c4c1511055009e036848908d10066344807100da006401389890d9e0c6413283930d4a18444d1431580da0c6403882650032009c4e383151347183411949898d1a25bc47c885102a21b44038806f0d1e27144c489a30b5a16c471949a380e201bc76849898d1e271436488f910a2054433780dd01b618f435989a30a96262429f85ef1f69268e038806f1c6216c472e468d93461a34862c52722d5268e34980431346149c4a849a39346010c33d852711aa0c8c86291bb234143162938edd808610a42e4894a9347149c44d499d8d2201bc4cbc4fb0abe14924c8c5830c0e3b724a4c76d064a400437046d192921b444cb4949a18a268c021894900da17242e6899120ce2672368c68f218a268c85789910ba6433c4ce4149807e1b440a450e38d1e1702732ce6500f94316021852d129142de193839d06ad0c5630886cf062a196a844c6790a0a0d3a823c06d20cd187e305861e87230e448234a7f8a9229fa831c0b303b940e630a905892fb184c4be4fc581da3f12781c6091e053e763628f9c844718541114a9387122a4a7f9c06922393f9603390388daf023436b4ee78d16436a13ec5b520c604d2009c1671dce11547e688030026000c13e4fdd87660fb41898f589f3b1a2435d82f51fc93d5e02880869ba70e546e94f478d1e18ec35e4ef39d7618a43be87550cb53bbe619877c9dd7167c8e584169dcb0434842478f8c561e3a23bc4770a7d3b8e1748f1e9dbf0edc1da80e49d8717f42e2cdab0b893a7604980990941)) (q (ReplayFast.packedGroup 6 0x1b444218eee935f1604309900e934708a430a85a093131b1c314860d1de619624c1c4c51dc525ee3178bee92eb1a442b386be92bf0d8c131495d839e2d0248cc0651231248e07980f701f6330248cc06700d6324a3e3c0f30c8e1f1a48bc6a3034d0bf617e90ba92232fbc3aa8724921704540d8912e9207184c2d346258c4a0aea479c09705de3b92477cf5b0b623c2a471c2dd0485236e23d8408919f0b44464c5b10e45230e2d882dd20e922f6827918a916717dc14948ad896e378a452c0e900f9228631e84c50d7d225617782988eff3e941ce877e911f1b2476f86be911326e44438219118d01ee01f807a90df00ec7ed41e983d21ce43b241578232055a436c393034d21a67ae829090bf14dc68948599a5a14dc694484d9eba3eba17ed0bf05f920fe2d883d886db0c9c1b6482b83a6058211dc23b1afe31d2413c08f011a35a213fc1f7053a09fa411c03500660ccc200481f82c6351a3e3c2cf06011e8e78683551eb51c0e3d187028f2347f40e281a48f1704140f8478982c2057c066801d010d1dee2d790810e961f8c2ee4723895a110c38ec00f0dd3005480c46d38c1a271a0e0c60703811b0625c86228d1b019c034835a8cf7337c36946518236057a326c1d102c1135625384d48c43018411942bf86be08b4301834b0d461a8415f85a08c0719c433a869d0d3e16822f8c389069d16ce2c585c08a2318246e2450d80c22a120f2c55f03c913c613682a1175d125e16889e089130a341418028887b070c04a810d2081028e257806b012206dc85086fb01450fee07d90e8802f1ebc00b43f980ca43421facb250a8e2c9a157d1d10ca2193417785f7052a0abc35243cf821201b40ea9106875312bc1fb8440866f0a54148820f0bf50c561ed83cf0d4909ce0df90dc847705a40b38dac8473182c2c190568383160c2fe41498c4e196a099c1c10f2501fe31385fc804f0bdc1394019804e04cc4b7883d00321b4406c80cb00e2052403f892703e2078475c8ea30b62259c86790af12da174c4b0407f8292009c41e813312de228400c80dd01b201fc6e088d7217208e448191b70ad213d40c483f50c3508e634086d10086250c2a3860312b9052606c80dd02921b2400c8027026625bc11d86bf0ad21af4450807111ae1a041c98315120606241c0837f0cea170411c43158086180c4a1423b92de2284038806d07a2235c34085ab200d01fe3648027026625bc4508019025e0e4c352807f0766240c81188d680ff1af403f90af11ae25848d9861710d905261b18133804e010c8a040278266009c0a4852d113505262f881510d8a00641d285490d7e0e6c368854b0d0e010c19183590ef21dec3c087950a5a251c27a854102e608ec47f91b71ff6248a013c133004e20ac4288fab101a1db40a48363234e084c0a5c07100da099a0a4c02710a23eac40687e5105614bc0998687062a05240a5431592be1b420a5c4f50d9220ac00c85b310620ecc1c3901f0c36062435e846b0bde0e0430c884d04da17aa0a4c423108a46cc2e98827109e18447e840278a5e04cc0a48027118600640a541db846609920b7c0f300f9052e0a588ad215e22cc2e6886f1179052e2e985c9117a22cc3148314804f04cc0a486c90a5e0064191814b03b6009c89d816e804f05441c986a5066e01b42348497004e01c403790f71c3632147128e271ab201042d880e908050cde03790f71c45076e2058423136a076c0b791aa83b701c42ba85770b8227120b7c07100da084c878830d04c9052e099832302921b240a8852f00323eac374880d10160e6c3b687c10d7e15247f4841d200105260a880430da20364065807100de01b40f883631b8213c47058c8d1c5204bc283832303c2076c0ef8e45127a0104374867b05ba0ea48a687888267010c36880d9019601c4037806d026615241d2816f03e220bc444881f06c6233c47c8dc11d7207847d5867f025e141c7058cb71d4612248598eb7029605220fdc4c7083a11a20b7c88901b20374099856909ea1b2400c86d103f623241d9901f0d7a185c0b785ef0c3507ee06c80dd026615a42a483a503f504ce02180190da20fe42a58133236e222446a88db119214b40fdc04311aa188447c413387f21b442b688cf07f2032c06c81f1105e010c09985131d7244e41b1413387f2032c06c81f100de3844286851100da320c70586d1105e2224346854f0086018c3608ffb0f2a1e4439181fb02d604cc098833700fa1bb4818823d048202f421e8e64866f01bc0fd806d1906384403180b9016a03cc11e8e090e86096436a8e0507f60cdc37046c180da01bc06580d903e2320c70880430032036c1cd82dd0d7e1b1c2d883d901e603a47048eff1aad1ade373925b0a111a36038806f1c0e144c753467b8cfe402a310c67f0c0710742d945f1808644c22d9d00b0ad704bc6b143f9905e0e9447c88890da200647d5880d0f020fe41c986c9236e1a9435f88c90c2e0e6c42c823b087e151c0b9827511b6150c23f88ee87f30e9436880d901960d8c46781f107f105261f881488ab3162430f455180de31fc2a88dc902ce36d22a8c16502d2385a29fc5470da109f6338866f031221ec1c68558803309f400c8689218a25ba00cc01904fa143c36880d9019601bc34488f910a207c41b1911a8a1f1a2449e427d803209f441a88950d2a) (q (ReplayFast.packedGroup 6 0x17544e1835f11c2212c45b89bd02a20c8c64b8d650ca616aa077c0d5005a092c069802b01de2724476852912d605746438151109503be06a802d049603bc7b18c8681df0354016824b0132338c1fb84af0126316c04a8c9f012e335c03580d701a6022408c81b708de339c35c8cdd05b20d9c0bb850b0ad214c40be873120661ee4385847501da03bc2f18cd9047e33920bbc09719ae025464f8cdd06ce06dc08c809919c61d1422583a90f4e40bc0bb47458e8a172c4dc852912c91d164ad8529128911be04a8c9f036e026467183f7095e144c29b855b08de1f122a1ccd70bca33a2237c7b308dd0cd643a8279812e025433d41db8b5209ec04b80950dae076c3be88070a8626e44e789d30baa09e433d887484f326e419a89410e8a20a4490806b0132024c0448097012a23f41918f63073a318c68d8ca7191e33bc25783f7023209e422187a70daa011c0228d649053025c04a90a28e8b25044e980d50192006c016831f110e08cc44482fb19911bfe04b80950dfd150e04b80951fc2150c37fc7450cf70e1c1c04543a2de3f843be8097012a1c04069802b02b616a404c8089012e025437f825304b220a433d8ca119e633bc2a18cd7198e06e425781f505ba406233dc0990126025441b8c631a36329c6478cdd199a0fdc08c82d703f2011433d4837813202541b38c9f195a320425783f706aa239c47b85d5118520a6487891d0baa14b448046ff81a600ac0ad85a900d6026404480950df620a437f8cfb1a02328c64582d903720d9c25783f720a620cc466905102a2112237fc5a90df620a441b852d12ae191c37f48378896114c37fc0d70192024c04a84e71a3a31a465781b90dfd20a603580c90132022404b8095194233cc6778ceb095e0fdc0dc82d320a64144221844b08a63efc67a48078efa201c7f0835f06c2034c064802b1162230444c85d5113e14ac0f888ab02ba228c416888d03c205446414807812a26e44e788c7135221d44e985d50b52250404a89a9124201ac04c80930112025c47e8f63073a318c68d8ca7191e33bc25783f7023209d413c8443110e1e9c11286d5008a33320edc6d703b63f844e78099012e33b468788070bca3452403c1db0132343c04a8ca51fc21ae46c4885f131913c604b8095071235da0edc4f103b60ecc3a247f9900e43d47e046fb81a6024c37d8c5f18ae03ec8348c688df703b407780eb1a0641a465a454381a60324049809718ba03ac0f88cb283b71b5c34785430b7e1704314867501aa034c064801b012e00b404a835f077a3f4c18f81da8a8703540698093012e093c1de8253058200a2278c6d70b5209ec04c80930112025c04a89b9139e15e441486190d7218a44e985d50a8632b46338cf30bce34cc3f281bb096a1fe42788ce305ae07e480c80ed01de1922278c0990126025c127825309e23f3a2a1c6d7139e20a435c8d89131a16a404984af07ee110c3d387ad0df6406c2a1918b106e14dc6358ce7049e094c6698fc51a0920de0498095193e31541278253193a3f1465145438132025c04a8ca119ee14dc2a148298126025c2df824f04a60b044438829106e1794421cc5d198e0a8c675483798da341c1518cd490530264049809718ce13c467946d78d1e16244e3427b8dae09ec04a8cab012e33c406a80c910861a3c41486ad0d7218a468c883713a60d9c3518921203e1c9c4a0831f110e0bec67f484786ce3462421c0951956026442c45438a86263241bc0951956025c6788023005e006c68c921506ce2482414c09719e202646948d2f0b7617942c489ce84f73f84345809719e2024c736835f04f6094c127883719fe0b04667829d105109ee2d480951956025c67880d501a6006c0168ce10b8207e48c586750e86416c4218ccf04660a6c7e9827b2269210e04b8cf103f20254655809318ca035406982a11ca609ec1b29134906f034c015815b1926025c67880c90126094c1278cff0582333c14e88790b3220dc68f46d781aa034c064802b005a386c7118fe1108e0d840ad824b192633842d78d2f0dae20de41b81f1197920de0b1850718f11b5e04b8cf103f20b5c069802b02b6324c04a8cab013234a40648e8f106e34640f888430d7232f469681e309621b5a423c0930132006c0168d1f108e1664667835f03ba08ca423ce2d1366034c015894f0a56211c0ad89651c4e239a4d9c5cb0b9e26ca716c60f1d39389e0a88c929c4726e42e585c712b6274c04c809309c2183c24f48598a8621644c64e1b93920254655809719e20354069802b005a092c4768ce123161d0c8178d0d06c2056c6498355023206dc68c91750779386601a80330665385e1c98ddc8caf10a432b897c9c171a3c8f04e0185920b2c84d90ec9bcf106423d81dc9bc70624153886d062a0dfa03bc097013201da161c395044a0b0a6e4c5d30b9a28f2354c6a915fa17345804dc58a7a3f0a6dac1d51d3d31be37786fb18dd36b6100850c9b0b15942f04d7f93f608645214d698c5a196a6abc3251a2709d41b74cb78c0a189c3628cb70cb1337e30686c5234a32de488865a990b162431785fc880b101429c848498ff048401b4a398c5e162488249b5936a28e44d78a3518fe174c51d4c7f935e28d44da8a390baa14b45104c759eba0a4a5d7c6191c012d062c4862f232927861428fd2938f18bc2dd49b58c1e) (ReplayFast.packedGroup 6 0x27241af826704d2089418f86cb1ad508fe07792550b5203bc27880230126025c49088fd047e16fc137827110ea221c2a18941073a0f344e78275056e362a1e6c099012e41f215bc03b01d2026404b8f3508063cca138c093012e08946e98253058109be33886750b7508fe01180ef09e2024c04b826f072a089411f426f9ec623f4490806501aa032404c8093012e025443a88870a8625041ce862913a60c7c17d8e831e523d246c88f4b1c7a09c413784af07ee03a401d82b6866b14cc7f6423f8c2e0b22077c02301de23f442980d30056056c06a833512820d8c11f8f6f071a24841de839d1d6a059c721439182ca378219ac02301de23f4069802b02b601cc06a8093012e00b41df833507263dbc1e983d704d2092c2d483911e5e3d146cb82cf053e21ba1c8c02301de0264049845712b60e447248d9d1abd0e4642981510a4e25c21abce890b6239d2077d12101aa034c1ab8f6f071a0ef40774357a24208fe06980c903e1046622b843281df02748b740a380ca02640498089012e02547828e751b063c647158f171dae07dc074803b0232115c1fb8e64813b035c069873b0a5215a203bc41f1d39008e077802300ee16044d1809d01460354064831f248209343f740a3876609e204ec8750b02035406983bd13460354064877d063d01de01180ef00ee03540498097005a092c04e823f05f2028c2a1835704b20e4430183cd08da0a8442e88630e02219a236cccf0b6233121e6ccf10b62335a1c8c543012e24544768937137a21f413a839d19dd028e077823f01450d5e0778023013a0354016824b1fc2272466d85b11a190be62d58334847f03bc30a802300ee035c06a80d30126025c04a8391134608a418886750cda0b2431e8fd30d420ef435e409d8126025c04a809d0c2a0e444d1822904be19d433682c91fa61a8434e823e813b096c12f80d50192027418f860d0b4219b40518fff047f035406983bd005a092c47e8941124227241ce88ee814701dc014409d812e025419a83cd10ea0e0c33a897c804703bc01180a30a8602741d98543047e13c41cd80c90036025c04a82f91fc211bc12e80870d4611941c186750b450be606a802d0496024c04b88fd118e221c4e486850646257c109825d234e1dac3b783570b620afe8b38d96847f024c04b86150e890276077823f0046028c2a183b3057e0d9406a802d049601dc0698099011200ac04b809502b61bec236887d0b3a027467f8d0119d6328c66c8c8b095e0b5c0fc81b72031027648c80ef00ee165404c8089012e025417c829f05f602746508cf31912176c0db84af0fbd167604c80930112025c04a8c5d18ce319462a8c5f18b6314c0fc84af036e4252236c0930b3a11b4301cc650b62316a2ceccff0b623362236c91901ae035404c8089012e025404e85ad0b62335c6718c9f190e33a414f82cf095e06dc31e863f2021027648c8099012e02546948cf11956338464982d703f20a7c0db811910fe426404e875308da40cc0be42bf81aa00b4051824b00460e6c0778093012e13c41d988d3113224dc1918685047e0994433821306721dac3b783570b6233c4632829f19fd028e01180ef01461fbc11f85430b3a150c1d9894110ce3f8412782be8b3b160404b809504a2095c2d086a30706180c1d98940814703bc2c0868f0b82028c128897c814703bc01180d501a60efc2c0868f0b7618a411f86af077a13c41cd80a30c26167215fc093012e09ee421827b18b20a7462f427b853e0a8466440a38126025c47e88c713a6221c17d8ceb18be0a8450c402381de01dc04c8093012e025419a8023057e23f44e789410f8a09ec7b18921106e0e746538cef18c6346c67d8c8f04ee09d407680a284f701dc0498097012a0e04414827b0d46221c8c6824f19da318414f8cf88f8b250447e80d5012e00b404a89c904961f14380c837073a16c466e42bf81de0afc380890700ee20a40144701812e02543808908857f03bc01182be906f025c04a8cf1108e32aa2cec5810d1617048f6918c857f1c947f0868906ca01dc06b80d5005600b415f8333106e093c3e1863d0c1a212c2ce8e9c9097183433c85030b3d20de06a802d04ca092c403c6132319008e403802288df032400d846e900f184c064801b1fc211be12e808708ca169a011c077139e23f406a8023005e006c04b802d012a0cd44a0823f110e11bc1258251231a490435189d3242a0bec490839d04ea3ca2237c33511fa11bc4e487ef8b02438a237c941012e0254237839d0f8b1c04490423f8126025c47840ef847e03ba237c093012e23bc12e846e8e8b0e2c16345ab876621d22a1c0d501a621d41de446f85822d2444343a98ce22fb213dc5bf012e02541c28c91238508fe06480990126006c043846708ca12720edcd3f0b32352a0bbc6cf138103be0ed827b01aa00b41258099012e03bc0bb8cd719c6150c67484af07ee16b416d8623135a26f43f7909320a2270c2ea844282ef034c04c802b012e16c44d689c911da05dc285815d047e212c0a88c89192a326c16b84af07ee179431191bd1c8108fe04c80970baa270c470884b137a05447308c8882ef16c411f40ef81de16c44d689c902ee08fe294896a82ef16c447680d5005a092c06980990056025c285815d02ee212c0a88c89192a12bc1fb88bd088505de7f0844f08a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353c1a38d39038a34f41e08841212e0fcc6a1829b1aaa081c45943479a8e095c477887d1aa6234c38c86411a7a070c74b834691df234c38c8d4d02eb06b40e881cd03aa34e474b81751aa5234e37687ab10390fce16a83f28f571dec07987ab217921f60ea81c90c8234f243cc4b71a9921d62898446903b03ec62847ab88ae35323bdc5dd1a8919062ee86411aaa037c6a282fd98a235241e082d301e21f1469f803f05fa0a6c14e8d43040e1d341498d4d0b5217dc2018d4e8c8331440788d490bba351432188190ec61f1483990bb1a7d17761298d4687e7190c180434787e6353205cce9b080901ee22b80c501720b34038802307ee17742d4874d04960d1c6a180311a7e0b3c01f8d4500fa1bb43d284410a16190469c851300f61cfc6a9464183a205722eec0b9080600fc45145db82163c9a26acd4b07e21772120c25503ae3512082c05301f7095c6a340539a9a21f46a9874f1a96014c6a08023020a01b42d8844f07e212d422187ad20a2406c3de918b1a860bbc1208d39038a3c9c77284c31aa2353c42e8d4501f6191c26a42419a8216c43a78d4b089e0fc443e8d53096a110c3d6901b2316350c3d58fcd00a609041aa8d471a92097412f81c71a7e20746a242418482004413940538e9e355443a8d410b5e014c69f81db0ef64204225874b0fc6176c34a91a280a7014c7e48d510c82353243ac64310bd1dee69f81db0ef520761778097020a01b44798d5110ea0392122c36702f9002e0de806706aa002c829906f20ee0044122400b8016003488947538c8a03ec16682f105da35046a187531a7e462c7eb87e087ab0b3417282e71a8235240fc835505ff091438f906085b7162474d42d9811e353403580e701a2033406780c905b2314408481051112354469e8d450952191c167829d202206d443c8d5285b307dc1098d4d0b52039c01f845700fa100c37686ef0dea353c16c873d0ece3514167829d04360bfc0ed8647090e354216cc10f1aa2231c0858d3d021e354407380cd007e16a40478d4d07aa142c40e82d905b635246aa85b70b72234c69c88ed8a26239e35c8d5291a70574466c12513952076032881d0fa234e40d78e2f1a75221e0fb82d7221901ee0878d51118e35340858d3d020e31440b381b1011e01940878d5101ce1154009851300f6354c37690730fa2221c16d87011a91231e2548d4c9183059c45ec15b1a710286167829d05fa028484c48b78a16144c43341eb837e06ec0da8d391a7607ac69e48b18f4a1d346a685a908ae111a455cf371a8d228e6a3824f1a7d227e2f1829891331d1469f46cf9e9a1b3c446c7691a9d2226036810701c9221e04782d920a521fe16882d71a8a43bc6a1487d80da04143a781c91a961e2c1c9887d1a9a35441f884a9089a008c32084c501ca0b3417782f31a8643346a0487d88ce3efc6d891a290f306b40d881af1a7234ec2908e1290eb07d416884a901f613142618d531a9e024443a8d3d036a16c484a4875812212a4035884b10ea414482981bf037634e40f58d3a90eb0fdc2d8844290df04147698c51109600fc431486782ba34e21e7c4b5079e354a431c0f500f919063a78d4b07e235540eb86411a8a096c2ee485f9a8a217612f8d4689b303ec32384d890b316c4886484b88aa1134628874f1a95211e36391e88fc30a7417f45dd8b5a352c0ed844f1c821f842ee47b587ee205c3da90511c82113c22b8d4b08c63142421c4c1080920de034870f20321ee400a84748fdf023c8cb47ed9a86380c69d47538f621d4a3efc01502691ec607d82df08aa22b21e7c4af0952353c6a88099079d1da62438d4a8ea731443a2c25d1a8d0fee3a28d4683af16b422984a903ae110c82883fa83af114c25481d707f71ef41fd41d7802a001c32282d501f61d4c17f829b0b5a114c254907320ee01f48868c511a82094469f829d1a86132c2f181d70f621eec1fd475388a612a43a987688f7f351416a80fb08aa22b46a087bf0f8b093c6a347bf9a8a115425480fb1a7e00fc03e86f70ea71efc1fd4745835a1d1469e9133024a048c69d81b91a920f4c89180cf24360ef23a2c1af151a34ea380c6b91aa91bee09a8d4c8d9f16d41f884b7089107a61e081b303d1197e1cc80a70355180e36380e50f1e178425e865e8b5713cc29245a18c220c44161459d81e241c22a1c54305420a746ae45439ab20a7c70f446f89f622d21efc10d07be11b60e481f0886734dc22b8f96886323843138cb717de15241d243cd89e647221abc275066b0bec3bf40778c2601da077cfa91fe23e92069c093012e3e0203bc4291d39008e0118093012a245c0d185071d39008e39d80d3004603bc4c2402381a61cec01185d30bb2173403b83350a8e265203bc077135e254a03bc61300ed0cd601189850ba625e2069c0d3019207c415bc6cf04e30e4c3a0423f872e051444940ef8a8e268206ac6c709c24522051c2a1053e3732016c3871779008e07784f100464954490402381de00b40119255128100b62788874804708fc06a802d049603bc2788f630046034c0648095077e0ef4138925511fa0e741ab82b710a60cd405185b11ca2059c0f88ec0866b03bc06980c9012602541a487ec856f23f406a80d301de13c41df83bd047e00b41258f6301320cd4218427181aa03bc1df823f005a092c01180730192) (ReplayFast.packedGroup 6 0x17d415e46e982f20dc40918d3b011a007c0dc80bd1a8201a40198125024e00ac012801301ca1b0438787b90db240cc1cd81130062354c3748d4f0a6e3f041b38d4306361bd62f1847507ee3532374cd3b0e6e1b6e03485e30bee0af615e8d428d8321f46a684a91aa21b042578d4e8d83139436046d982f20dc40918d3b037202f46a08069011a007c38588c7024a049c0bc81231a7606e4046801f017a350403483710e1600ac0128013094a03943d58d530eca1d1c1cd80311aa23b4c8848d3d1a8a0f04180863f1a9a12bc6a786c10b52462c6a185f706351b0631e85578be611ce359867886e30094015801301ce014c07284bf1aa105e60918d3b03720e6c05e8d41024a007c0898025005600c40098d5506e2039c02980e51aa212f425d8d4d1aa6353c2da853702f21fc43db86c1102e0e162f1831b1a8505e60298d51097a354c25d8d4f0a6e40cc0bc43719aaa048c69d81b9017a3504034808d003e21e4829905106e2142c6a685b50dd211221b8c1231a76023400f81b9017a3504034887921161f244158d530b5e007c36085e3024634ec0dc839b017a3504092801f00620c6c6a188790fdd0c6e14c908d05250b3625b824118a211542d686da817b353409381250062092c05f8d550b52048c69d801f059a03ec62880bd096e044c01880531aa212ec25e8d4f1aa60fdc29b845708861ed43d38d43205e1ecc7e0831388ea0b5e1b2889e817b03ec05e8c50859b049c0928031049602fc6aa80250056004c07282cd18a209040848d50859b00ac012801301ca039c09381250062092c0918d3b003e02f605f8d55096e16a4046845707f61b6a00fc2cd017a0b5c6aa8031003e18bc12542d99aa23b4c0848d3d18a2059c22b90bc85af0b5c00f42bb8c120aea05ec01f017a355416bc2d50ef502f600f82cd0062092c31c801f059a009401580310026039405e82991a860b3c6a282d705b2228a16bc31b0c7902f601582cd004a007c019801d0062480405e80c1849602fe2db8d7a817b00cc0158025003a48041b2801f059a044c01881270a0204ac69c84851a76353c12585a91a9a02f43fc88e6817b42342658384803f0b34019801d004a00ac0098d4105be0b7416882d71aaa35246a28d430c3a354400f8f25111234f462880bd24020de41b880bf0e2634fc35c803f1aa615bc0628d4d08aa03f205fcd4105ba352416f8d5511ce350416b8d4305be35542fb8d4f0bc60b746a480bd06f234ec1b280c5022614dc7e087310f7211ca05ecd4105a23514009802b059a007c16e8d49004a039416b8d4300623ebc18983bc803f350416f8d550986353c6a683f7098a354c012861d1aa20b5c6a182d11a8a0b746a480c5018202fc05e82cd022600c431a829305320ab41b283791a7e34ec0fa85371f821cac39886d90f9600fc2ab8c510ade007a30ec2df1aaa004c25f887e888f1aec33685fa85ff0b7c28985b505fd0fce2d487f71a990d1e174908483b7350c047829d202106b635c8d4882eb406c330405381ea03e41f9401f820a34f2009cd4d003e35440098d39038a34f407c84a9039634ec04681ad068e350403481d11a920b743e887bb03a6354c2b7805321863142029c3471a8201a400f8d51002634e40e28d3d01f212a40e58d3b011a06b40e88d4905ba414c82880cd00a6021c02a87891a96142c226870480a7007c6a884a9002634e40e58d3b011a06b41a38d4100d2071469e80f903a2352416e905320a2076a009c01f1aa212a41a38d4100d206b40298d3d01f2004c2898d5303aa073c6a48d3b1d2e0b741aa808d20a63f94828907702ce31440ba81db889611948ad8d4a82eb0d1c6a080cd1dea1872009c01f1aa2014c69e80f909520d1c6a08069035a05d46a481cd1a76023437a801320a64144229844680270d1c6a082d11a8a007c6a880531a7a12a407c801303b51bd61a385b11a8105d600f8d5100a634f425480f9068e350416e85b10015014e00f8d5109520d1c6a08053038607240e38c511a76354c6a480f50a26204200fc01f1a8a05d40edc85d18a1007e0ba8c5108ce033437a83471a820b440ba8c5101be118c0438ef503b6240c00f80391a7e07d4391910d0e861cf410d829b053a350c1498609094217dc6aa85bf0c863102391c5b11a991bd60ba8c51020a34f407b83471a820b4403481ad0c7e1d1437a846303b648fc4a687230ec61d7c83b87d1103a3532391cd3d103235240e681a28deb05d462884631a96113c6a6461d8c3a34fa0bac3471a821bd40ba80f11a7a071469c81c91aa6071c6a48d4d06aa16c422b85131186005404041758dea0d1c6a081ad1a9a16c422b872305ba35244778175204242f2477c1c703a234f40b38d3891a7194c27348b39eba0a6237ac0bb0dea21f63d58d528deb0d1c6a081ad03a607540e48d390dea352240ec0c5068e35042d884b50486354c0e981d51a720d546a446f597c634f21a3c1ad068e34f408281c30392071c6288d3b1aa635240468d4704a6093c6a28d3f01e60b4c37a47ab896a35321a3c81d068e06b40b380f11a72351c0e881cb03a6093c1298d491a76354c69f8d4505a6023437ac03f1a9a115c25a83f8868f1dec1a3864181ee03cc1f9cd3d020a31421a3c8d3035a037c6a38257049e314469f80650f5621f437a8d530ece23bc6a482d31e82)) (q (ReplayFast.packedGroup 6 0x35440848ed318a236dc69e40f38c8206ec6aa826f1a8201a469c81b71a9a007c089803301c60bd41778d491a860d9c079838502fa12bc2988d4f0c6e12120ddc26f1a8201a469c81b71a9a007c2da84b703760bfc6a2864106360d541898d4885ff06ec0718d4d04de35042da80691a7206dc089801305c60b9c6a18d4903f20f541b3835505fe142c4048d530e8640bc159817c837735341378d410b6a01a469c8113004a00ac00981bb01ce014c32082cd01ca35446a28355097a12ec6a48d471aa6353c1e890d90ff106ee6a684b704de35042da80691a7206dc0468067003e422c387901b0f5e0c6c1d38d45037604d46288015000a11240a887fa874f01a469c826f1a82351c6a684b7036e007c04680672116406c2da8259210234fa18dcd4d096e01a469c81b7003e02341378d410b6a40ea166cd4d00d234e408980250056004c073805301ca354425e84bb1aa60e9c6a7426f806209bc16686411a8a0b66172824a859b09bc16c80691a7206dc0468d4d003e0b346aa8d4704ae31442d690c6859b09bc01882cc85b3353401884b71aaa0b36179824a84df05cc034826f059a35440b9831b05e211c40348d39036e02346a68067003e00940158013097e039416c86ed0fa217d625a88e6859b05cc18d82f108e216a40348d39036e02346a68067003e12a4166870f1aaa1ebc229847390ea239a238c06906e209ba1fdc0691a7202340db8113003e019c816438580d234e404681b70226007c033909e863705cc6a680691a720094015801304de0bcc18d84a5095203946a88ed3021e042469e8d4518a20bf60b382fc863701a40b9826f05e60dc42d480691a7206dc0468d4d003e351c12b90c718a109be6d7826f0b7619cc096431385ce0bb46a28d430c821fba07dc0fb1a810c061aa81ac85af01a469c80250056004c3aa810f1a9243ac1aa8d4084ff007c3a68d43011e0fe2128c16f000a08f20d7c71f0cc105e62ee8d4081e71cac83b81f9017b0d5411e40699a9a02f40bc8d5505e6350403482ef1a8607e400f885880d302f40bc8d5505e6350403481231a760bd46a482ef1a860d9c0fc82e91a8a190407980e3011a007c08980330e8641dc82d902f20a60a040be84af0bc606ba0bcc2510e8602f40bc8d4505ca35041718d4303f21bea128c1231a7602f40bc8d4505ce35241718d4306ce0b946a081f901e6038c00f81130066416c817828102fa178c2f281af8a6212146a741799a9a05e46a081af18a201940918d3b017a0bc46a482eb1a86190408984b71b2906be0918d3b017a05e46a082f11a920bac6a183671a92041469e83c10c8209fc1288d3e82f319040bc8d53097206ba0ddc6410b6a453c44c41af81e601a40918d3b011a007c82990512116406c0098d4d0b6a04d400a84490a1605820bcc013146d03ce05e80cf024634ec00f8025005602dc0dd81af0372354c69e8d490e7e04141788d5518a235046a68457115902f66a682d71a9e0c046aa802b004a004c07980e501ce05e46a480bd1a8201a40918d3b011a049c00f80330b6a12dc1898d3d035e422c6d487c90e6e178c31142d7860235540158025002603cc07280e702f2352405e8d4100d2048c69d808d003e044c01884b31a9a16d41898d3d035e1c2c8458da90fde40cc3e48d531a863f0416b86228627039c0828ed30617212c4568c50860300ac012801301e6039407381791a9202f46a08069024634ec0468127024a007c089803300621ad435c86791aa606ec15e8d4f09623d0429b870b0e1e1d7c81987b91f820d9437a82991a861fbc2d4863d077a18fc1df830b0602351215ec5f30e6d03ce6a6831b1aa202f46a080f3057a350c2528069024634ec046801f0626355426284c31aa6353c0dd853720790c4e0fc84a5024634ec00f801d026a16d43a587ef0f5e06ec1898d5307ee13046a7431b81e60af46a184a501a205e46a480bd1a82048c69d801f0056031c25e8d4d1aaa354c2da81bb0fdd03ce0bc8d490246004c0298d510636314407980f11a8a34f41eb9068863704140d142bd87f6129405e8d4100d2048c69d808d003e0074385908b20a61c3c819901b20a21ee41228d55057a12ec6a68d510b6a1f7c189c4a501a2110c3fb8312857b048c69d808d003e129405e8d4100d21c2c819870f0f7209146aa905320a20344089801d0062353c15e829906ca3f046a984bd1a9a35442da83f721aa110c189cc510896021a15ecd4f094a023400f80690e1e1ee42f18d4d07ee11c2122c4a5022600c426284c31a9a354c6a785371f820fdc1894179817a350403481231a760234092801f022600c41cd81b902f20dc436c9033048a129426284c30e1e35346a98d4f0f7214dc7e083f706ce0e1423a42458db240cc0bc8371024634ec0dc839b017a35040468127024a007c01882450b5235342398d4306360af42f185f71aa6353c25a8537106d11ce0dc801f022600cc0fc83670fde462c0be84af0e8614c46a7905b090a178c14042bd863617d423942458056009400980e50db240cc0bc8371024634ec0dc839b017a35040938125022600cc01886c10dd20af46a786db06363f2c6a1853104890af60bc86e906e2048c69d81b9017a350409281270056009400980e50d821b64819839b022600c415e831b1a860d9c299817c857b01a42f186b30cf2) (q (ReplayFast.packedGroup 6 0x2c2b790a91aa501ae6aa84c31a9e13146a9845307ee02440358053094a002c00982071a860b3c0f5905320a222dc22041358412092a00ad0310f4a04d400a8e4082b3160c2d2412b8a160572079c0b718a10306005801302b502de0788d3d0c8235140298d510026351c034c3e120d1019e0878346803f34f46288167003e06b405d80c300e200966f58d40803f008c009801f05d2442200fcd3d18a235140128d410d72314400f82fc804b36dc0d6401f85e60bd46a08db71a91002e0198d4d01e634ec094812b0016129425b84b5095e35546a98d4f0a7a155c242400b81e634ec0348d39003e044c012802b002606bc6a981f9001602dc6aa818b098a03940338d511da6445c0848d3d1a8a31440b3819280cf002c0d78d53048a07e40608d411a9a01a469c801f00ce34f40d881ba80cf353442580b71aaa06bc6a9810518a201a469c801f00ce07e40058245031609bc87340b7801606bc6a9802501e634ec05b8d45222e35446a680c11a8216d412281f900d234e400f817d036234f4082830a816f35340608d410b6a06bc6a9800b048a07e40348d39003e0094015817d036234f408283ab18a21ec46a8400b83f203046a08d4d00d234e400f80b7048235542da800b1a920b9c1768d451a861d4c8c58d510e961ebc36740b781c607e40608d41035e354c6a680691a72044c05b80530c8235446a282d705d20b8c0ac8d551a861c842da8174848307e40608d4100d234e400f811305ea0bbc6a48d43037a0d5487d41f9818235040d78d531a9a004c28581f900a619041228d511a8a038c16b82e905c615a46aa8d430b6a19848be827e83f335340348d390a1603046a081af1aa603cc69d8025005607e40d881bd1a7a352408286b918a2355412083ab1aa21ec46a28f1f07ae41ea120c0e3030e3f0a0fcc0c11a8235341208d49059a0b9c17682f51a8a350c6aa808f03f248d2166c2e503160b346aa42e5818235041208d491a9a16c40608d4101e634ec0348d3900ce007c01887ef2032350c0fa83791bf6380c69f8f0905360efc8098d44848335340348d39018235041aa824105ca35540c585b1003e030481d8d4085cb03046a08d4d003e16d481d82cd9a9a03046a085b50c3206bc6a980f31a7600cc047809109ae350c6a784c10a7a12142fc9104848303046a081af1aa603cc69d8d4d0066038c120808f0122350c6a782ef0a7a12146aa85f90b6a441426b4241818235040348d3900ce007c8299077048235541778fe71a8509066a6801f0b6a090a060c1af1aa603041758d4305e63554047801f05ca351432080691a72019c1788d49037a1c3c3dc827f20a640fc07181130026090469e82cd0f52200c40f825718a10b36285856884ff03cc69d8d4d0a6214f440b8d4e8483030417882f301c6033c0d78d5301e634ec009818703e2330c2b440c181e634ec095812900620904060426f837a06b2120c26f048231446a685dd0f7d03060608d54848309046a6427389823712137c1af1aa609140798d3b1a9a01a469c8067003e009401580131aa20eac25e8d3d01ca06c40848c5102ce09bc28585690a6214f48a28d4e84df35340348d39003e044c3d48709012211444464245804a00ac00980e700a6039425e8d50835f06bc6a080691a7206fc6a68513003e17746a28d470c82095c127824518a234fc01f807d0dee09fc1fc87af0b5245b2122c25708ae31420d7c26f1a8a353417f8d550b6a06bc0348d3900260c0412282cd06aa22ac6a441af9a9a01a469c811305c60b9c6a18d4906aa06bc139430181e6061469d42ff84de35140348d39037e353428980f31a76007c089801305d20dc40c5906f05fe0d5469e8d4907ae06141de418b81e634ec0198031011e02446a1818b1a9d0bfe1378d4505d20dc40348d39037e3534289801f02261ea40b3881f04be3142140c5b502f909be320824580d234e40df8d4d0a26007c0ddc5b102f9062e26185f70532062c242417d895a1c7422440f381e606ec6aa826f1a8201a469c81b7011a353400f8113004a00ac00982e906e205f407288890216043c6288d3d1aa2059c2548a5b1fca0c046a9417d837635540348d39036e02346a68067003e129426184c5097e1c3c6a78d531aa21ebc0be40f3837635540348d39036e02346a68067003e351432082450e1e1ebc07984c3098a12fc6a78d531aa205f61fb851308a61102079cd450c8201a469c81b7003e023403382450e1e1f2c850905b04de35040be8d4706aa352407981bb1aaa1ae46a982ff1a8609bc6a081f91a9a01a469c8513037635540db801f0066004c357855b0a6214dc6a784850bc617bc1408365077a0f2c35242ff9a9a01a469c81bb1aaa35140be826f1a820d546a486b91aa6144c32081b7003e023403382450e1e1f2c019855b0a6214dc6a785f7090909160348d3904de35040be83551a9206ec6aa85f51a9905f66a280f304de35046a680691a720094015801302fa352412284a509520f3c0728ed318a21ff469e42459a8a05f46a48641037635540348d39036e02346a6801f022623b4837417d81e619040dd8d5504de35040348d39036e02346a68067003e00c4009817d214220441c283fb205e1ecc28585131a860d946a982450532178c2fb8d4f07ee0acc23a417d9a9a01a469c80250056004c25284a901ca) (ReplayFast.packedGroup 6 0x33c009808f011a350c69d820706f237ec815860b0cbe0c541de4005801a030469c80fb18a2002c37987391a8e00141df83d302e9001607d8c510026001469f81f50006039c067800d00161bb4818823d002a41fc0298d450142350c88680c11a7200947018ff3036e34ea00ac0c11a72001469f81f500161bb4818823d1a8e003400180e701f631440328167009a34f43e883d30049002e0028d3f01f6314401f80c11a72000c073807900fa059c69e845f1da500160608d390006032c07d8c51001601d40b38d3d1da604ac376806b1a9600143a590770f5e005404780911a8636b46a7401581f6314400180c11a72059c69e8ed301ce019482980151a9a11547c78068800b000c0608d3901f6314403a81671a7a3b4c09586ed000a08f4026815101863532002c0fb18a20014082412b801a03ec62880c11a7201d46a381671a7a0f4c00180e700ca40c401287d1009a06dc0df823d1fce34ec6a981f31a8637ec11b82b509dd01d600680c11a7203ec628812b077e01d4379816f0e7205d669e81b10b3901d600180e701f6314403c80f3000201d20b7c3d31a8d04ae0298d45001a030469c800301f631440128075037e06c46a98d3d1da635343d8870081e7000c0608d39036234f476980e701f6314485e884b1a9901d60298d45018234e400180e701f6314403287d120a61fec42a86ed20ee001485e910d086e3532029c00d1a8e0f440078025811e02343f6400f818234e4001810b1a7a06c40878d5101ce03ec62880650fa2136a006c0c11a72000c07380fb18a235240de800d1a8a042c69e8167004a1dec006c00301ce03ec6288065018234e46a481bd001a414c83b87d10e661bb40078d4106aa37ac12880f300ea0412007c0c11a7235240de80fb18a2019400180e7001a1f44376800f1a96014c01c803f014b34fc0ff8003019e032c07d8c510016092c2d48a851a9e41246a64053818234e46a481bd01f63144032800301ce00343e886ed0016004c3fd88c11a7a04ac769400f81f631440208052801b35240608d390006032c005808f012200040068d431a9e003c69f82010a1a352c02986ed206202f43e28d4080a7000c07380fb18a2002c009806b00f23b4c029400f85ee03ec1098265000635240528d3d1da603ec628808f1a86003c00080e70e9a117c03e86ed0f4a0fca052c0fb18a200040608d3902ce0292095c0fb18a2041600180e722f103ce0608d39037a000c07d8c511aa23b4c0878d3d1a8a0f042ce40c38006039c0dd400380063532035c04108b6218a003c1b11a79000e0058013000e030c001404d8016004c0a688bc802b002c009850b029e219a003c04d1a8216c407d8c51002a0b4432081048007000c095800300de01ac25780071a9d01ae00a804d1a820b4432081ba800f01ac6a880fb18a2004c821800708a21da2003c015009a350416880fb18a219044568d5505de16c46a1918b0e9640c43d786ed088a001c0b7400380d6354400a804d1a820b4407d8c510c8234e46a380f30b5205d46aa8457020a412425a8d4f1aa6007c0bc81ad06aa238c3a390311f9a1bb4826800302dd05e60358d510a1609cc1ef81a882eb03cc2d480fb18a200540268d411a7201ac6a882d10c82004c45684b70502112c02187ef0a26350c6a984bd1f7e3a7c3be40f39a7200540268d4105a203ec628864100ca03cc6aa85b5096e0a0426b901920761f44002815118f503ce69c806b1aa200540268d4105a203ec62882f7002616c422b84d7092e412481a8d4f1aa6007c0ba8d43231640c437680f282eb23cc40289510c9e3eca035c015009a350416880fb18a2190422a84a9107d013600a82f701f6314403582f31aaa01346a880b78f7e3532026c06b05d6350c1798d55002a190407d8c510c861f1469f804d016e17943b18d4f20e603ce24383691a9501ae038801300d635448218d4f1a9a01ac6a88071002603cc6a984bd00460392079c06b1aa201c400a80fb18a2004c01180e5097e35542d682d503d64122035c071002a004c01180e501e635340eb806b049503ce6a685a901f6314422f80150c8e190400981d71aaa131426186311aa6353c86a87ad20a21d9c3de881b1a7a07c41df87c70606350c14d84ca816f0b3c3f04015802a3512034c45510c5014e4608d3c802b05e439180fb18a2014c03780711a7202dc6a08d4d08ae01a447483551a92351c12c8d3f03ea00fc03e86ed0f4a40c400a910d1aaa031423940699a8e014c0348071075216fc06d80130d720f441de8ebb0d6a0c7c2e08259071644fc1a7801880d303ec62880711a82353403780b71a72002c0098d4905ba06f40828deb095223046a38d5100d234f2029c17900a6355407d8c5105be03cc6a684b7020b115c1ec4053804603ec628801300ce0ba46a880e500a6129426184c51a9a353c6a990d501221eb4828901b080600fc69f824d1a823cc48c58d491a8618d4784823706f20dd438940fb90be03ec6a881090046041469e806d002635340ba817d1aaa12fc07282f305de0bd46a08d431a92462c83b8763108222620becd4d01f63544321874508c613520bac109004601b400985b10b5a35046aa82f3210903ee07d817d1a7205d46a682d10952114c2d884d90f7a414483b82c482fb0b4432081051a7a06c46a684a908a623220bac1051a7a)))) (q (q (ReplayFast.packedGroup 6 0x18041778868883f07e4326916e882f184c332440d83aa3e12202c6a30945100e5c685d516dd0fee5f28c4717e2313a1fcc09520c90fde88783bc87e7022c0488d6e87d73e9c28443e987d239642588e5c87d312d42578e6287bf140427f803687ab2d745e0839d17190e461c88d0887a70e2c14490b4879f0e546c043cb8a0204b21d3c0971b3d0e160fa885886eb033407084e686e30e1c1be436d80da014463f40a38146000a0b4caa11546171c54e4079807a03c40b4807886d7043c27341498d8e05221b3c67709ee13e42ae80a0868f02cc30b917a86670a1c108431b82e604ca18ac4eb0a961452111c6a10d460c441148be70446196a11bc54713dd088e35086a3045241646cc8223046d04ce09983c4846f125411b4313843a089c01b430b889601f2181c39d06d908568c082148603157c3ce86910d7e07340df42ff8c5e3a6a0cec207033902f616e80bc85fb0e4c8f542cf859e1df2120c10f048105d63638174820b1a4c082406b872a01aa007c10f001d0bc60e29068807700ec45242eb8d2616ca03fc60500fd0b96303902885bf1a446c242d78c0a189216ac08b104d0b4e1c68c2a82a717540a942cfa19e30ca166c3871eb10b16306865c81e714f407941b780ba3ff20abc1b702ad0a06168885884a30e341cc8b2e849b14f47e5418b85de17dc38a411f9c1a3da2060c143027a134a05bc0c1161602dc5868af7117222ec2a38aed023e3aec58285c90ba22bfc56a860d0fae051a08fcaf7016e2c341268ae1023e3eac40987cf0a8e2bb40608b0b0d8e15242b98741031613d426386a30a7a0b12126caf7184a1a441288ac5016e2c340608b0b0d8e047c2af8ebb0d7e2c141cd867d0f0d047e57b825105022b12060c63f016e2c3445c88bb0182485c12685d30d1e2bfc2c08423248608841178fa70cf2142408f8029066502de36280b6858318447db40b7917222ec05b8aff0a5a2b541608b0b0c1e172c7778b04858b15140cc849e858314b456a80b70baa2bfa15dc39d04e506763968028816f14b445c88bb016e2c2c0cbc6130852106c89686730b0e14244129182816f27dc30980b71f6e294a05bcaf704a22b140f0863f15aa184c17d854715da10a427a86a50a523b6c284819d032e2b8458281a10a8210dc25180b71d6109be214903884a3094458682b7161614b41378ad4857319dc33791b70a763c82128c2b704a10ad636483871fb9094612880c0852f15842f0418b8b861e7436388b90e821a8c0c5829715a9062e270841d03150a5e34a914a850307844fb427f82e61512128c251161509ce1938ff4849b2c2c06085d304990946128921684df173c7368b0484a3174c8728afe849b009457f424585ee44da0f4c42918e503de07b81e8848312fc469423d824a0cca11bc2cb05820e2c44a409b8136150c6ad4231851e08420b3cea31c52059c66d420985e2092a103c60920f1076e1d981db236d05663038158813f157c2374047808e1034381809e817f16e405f820b066507a60f4881883ff050c28391f683f3148441541f78aee1a0c33541f38c721aea0f5c41f1205076e36483eb07d2260c35e409b8136150c70e82a31c69075e1788ec6837f43fc35f41bd96ce07845af406980d212a489441bb80ba01640d441b18bd23e7c1b541af8c4e1a4436386bc8017002c38d817b0bae1744620417b8e3605ec62441ad8c12457a0bdc5950e3605ea0c9c03505220a5c17783fc83171b1c35284a3093640340d084c10a1219bc339840502ea36d403f417d83aa1df20bcc60b05120e2c16441758c4e1af20b7c6c7061235a20a3ceeb239624d420b923682570e54407411188561422082c58b0b7503f61ff848481f702642608f1c81f3107429740f3839e4972061c41d0945030658285cd161502de0878fbe814b1d6c19c40a1872e1d4203dc4610a1101d630582890c0101ae1188147069d01967f7803680a7032c915810d0a1a127a026c6090c2e00a201cc6171001009630a82292319007e17a8f22802b0e4c1f6400f85d2194c18f400d81f210d2005c6f917d61bf45f940078a2637f2002c4790575000e002800b1a82000c6a482d30ef5000e0058d410bba002c6a080c11a7203ec62880071a7a059c00280c50006039c6a2811105aa0b3c6aa8d431a9a1d3403d85a91a9e0ae43b4400b9a8e001416e8d4905be355400180cb0c3a354407d8c51000e34f4062800b1a7e00fc22f86b91aa615bc07e400b800a0b4412c8d44800f0014001810b1a8a0b4c6a482cf1a860b546aa82d11a8203140608d3901f631446a680070dda23b445840078006042c6a28d4d000a0b446a0886f114500160028d4d018234e400180fb095212dc25a8d511da6355400f8d52800b00146a0800d018234e400180e701f63144032800702ce351c69e824f1da6042c69f8d45001e002c6a98d4d10de144c32386ed1162076a009c3290be1002e00680070006030469c80fb18a2059c69e810b00163b4a007c0fb18a2030469c800302ce34f40858ed3037e354c005c6b9016e3552003c0c11a7200540038003002a03cc376907f018234e40db8d3b001a00146a0800b001e351407380cf01f6314400980391a860094451403983de380a012c1f70141005600680051a82002c0078d450006039c07d8c5100ca1fec01c8041007e02946a5400b8006) (ReplayFast.packedGroup 6 0xeae0088f2c874b004474f43a380223b621c8c01108210e3e00883aa86d700443aa40e58022039201bc011006d0d860088fa686ab181416743538d8a06721a4c58f24910c36038861e85334954593828b159d09a61768174848b0e5c6d0424393ae0bec03e80dd13fd07ee2bc81f784ea06c20b3c011016632e48aa9063087a06a20a7c3c304da0bdc213414d8c3207f20a5c3931b6105263ba81f682771b1c7dc41398532225417686bc81eb162476140dd873a286206dc60922c1036630b80b30591032e5cd85d31739031600886050c4e1b1c32c806d11c2111c2fd87550cda05d205dcb3102020c7a040c4f5135501f64f68219144501ee33c807180220eb2037c62f0ab101b6302814880c7162431785fd0d3e3e12021cc770355010600881410275006608d815c8023004400c83610082010c0a28a92808700641d28549002201041c786cd01b2051422a89bb1382126424681a90fd63a1a020c44500330064020804308aa11c2021c01900220d742384041883a00668b5801100320c34020835d18e2010c333889b11aa46cc2374041a2d6006400883190082213c2ec88388083010c00c801100e201b402083d71b9e37040a290f704cd01068b5807100de01b446a86810082390c7858d0907220d4c0b281452012226a020c06f00e20064008831912aa03741b586d100da01047238e29191a392c16e80f5099a20fa020c6d100de01c446a852f0a16208400c80110632255406e836b00da018c3d1814d06aa059c66d8f1107ce03d426690e70746067447f4019803211c4008807100da0d74134401980220104021916b06ba235400c889b0d0213cc19191bb0086004446a835d1136142403d84290892252c8d9866680f7004402188d506ba135444d40698d923ee2020c07100da09a2013cda100510046228814b03f60044424867d0d2e20343c080d906920e5c417814523fa11cc1c681fb002221242288329095a0d3a008c2450a4e009c0a586d103c2036406581f10022091406e807d00f6020405d84f500d1009e0a586d103c2036406581f100221144020807d01023eac40987cf0176144c0138572817701b46e18cbc804f1144368814b03c201040408fab102a1e6c008814f01b2032c0f88027008601b425483c91246233a040c027002211440a5845b11ad01a62b485130aa101062938244804f0044021814b01b2032c038806d0da207c40f08ea7196205946de80271d56141c752804107e201a4285807d828a0062013c0d9019607c4038806d19623a9c228824503f6010c2308ea500820fc401386ef0f3e138434a840f0b9212dc4df402781b2032c0f88071048a1184752806d1962010c06d803b06d235cc75081a11e02122c831831e802301c4037801101b2032c29d81f11c0d00460a58515004e02ec06285210a1e010c040880d10261db4373816b007a01f437686ef20624074121910d002207d48d38138810307ec22882451f56149c4b340278a42143c228802700860364065806f0a7607c470884971c12096470281f50a7e3eac7d480808a7f42740a5453b8a2a052a290c14b0a2a0364065806f00da07c4641450f8296143c28ac1e10da1143e06c80cb00de16c40f88e1088a309140fd802702960364065807100de143c22888510a4e1b440f8896f03c2434c47c4451848a1144013450f88a22712256c22d0b922112122c027008607ec4a8834906be0514122446f8c26252a1a4c027088a0d8a122c04312b214bc2798edd0a1107ee01381fb048a45ac1af8444848b149c00c84ad08dd028611280a083f707ec86780430d1e42bc122894b0a4e2582122c2450ba6149c4b642458086250c4ce853f128d07ee02181fb219e1a3c4aa90af0ba6252a0fdc0710d1e170433990af219e07ec42785d3108907ee013869506c6052c33f80d9019601c403686d103e207840fd850f081614241a4824504c9143e037841d1c1e144c76241fb82963eac40987cf00da07ec26d45018a1613be34a852e89b707842b944d9873a2ffc7d244d58426464a25dc12f0cad12de2e985c7138912b6339866f00e2170223ac2f708930e6405986170595009e013852701b2032c0f884491fc221440a5883d00323eac4068781105e05141cb81a5152611ce0b9830310611126224802708e3149c00c444981b2032c0f881451b81009e224840b08aa009a22dc3550ec1009e0a5889b1fc245ac02190d7004e235222ac145072e142433b834c889345cc037806d0892141c685917124611126037806d180248c2013c6810d2e20343b6807100da0c8c19c8027226d111629480188297112449d84551266111406d80cb00e201b40a58269063e08a42e3892e88ab112449d844501b6032c038806d04d20c7c012892f1fc2174c49e44498892433c499414b888a052a224d165089201b42e49067125d112649e86cb088a143c34e4445a2ca111449d90cf1266115422485c9125d1126222893b208e4592222c44522ca112422d84f5003211be20e90c088b7037406c85688893112422289268893142c2249173106a00640a28550889345942248455927a1146295835f0031112622489330d1e01c42e987c3125d11262a486d1088a249c2a5892b09ea1fac45a846b0eba24e2222c52722c91106147838280bf017c92341db870e0ecc90981da886f2ec45f044358bf6)) (q (ReplayFast.packedGroup 6 0x8bc11080368837106c011859f0ce619b429945b388ae114c63e44df85260b8c81b42c189ca137c072425b976a17445ca42558d8e0b0401184e101aa183c20e87411f6647747d884a308d2068412d82550a12423c00845a5897a196219bc3370bfd16761b086788b2713d433c45878d4639ba2bbc6a3166d15761cc82c886d70dac32c450f8046143a2adc061247115460ea80e48a87151c61043cb830e0f2a29fc63b0c720392299c1b70a11135609e8010886f2f6c2ec8c2e87eb058c4854299847e0d9a0a4c3990a69032e318863301c9009e01386891cd60a640a4802701960ede21880288533032c42381498a66032c01386890a5210dc0a4873b052e066c289828b8c1e13520fdc39d03f507de1ce81f682934954218852905160edc14c8b8f17222af45cb8b1914ce13ac192814923510a6629482990a8e0fd45e18273143d0a6653b8bdd17a22f142bb84eb05310ede75d83b70ef90a2e5af8ab116ce2c445b18b6b140a298410c83230af207840a891a91aca0a2c3b9840b09d21ada299c13b0195135634486c702de1354331419b8ac645bc0e685c280fb15a40df4027804e0adc0654027804e066c515402780fa032c3638027108e032a26ac4e509a9143e30782ce80fb143c0cd80cb140a01f409d89d680fb27b441d8a23019601f484385c90ed62894835877d059e0e6c302843f04ea289a287c499019512b63138658860314bc348855f0d7d066e06586c709320b04256819b004f0e34013419b8d8e0b041808b9d0a1e2b645f08b6f064a07840cd86e28a4b09d485643018d8e0b0429785250a660c048d9853e8a671b1c18083f48a4b1a445338a4d14ee29840f085470a4a29d2256c0cb0d8e06742568b288a4b157c3ce85510d7d145684382750ee242443f485330aa912b65ca8be917b62da40f0917689331b1c64c448d91421af20edc68f03b511d634784d30cf104b60968111006d0ede0ea8391a3e60ef20f6c305061e03920cdcb6f173a0e745964161838a0582083c1ef03da3f0c1d381890cf5032e06581070d9206720c7c56501c9041e0659121019607cc2828c390336032c0c7886d03e604f4364852f020e157c5468f82831f30e406581f3031e14bc3ce814503360e4c36486a50c12141c1db85651f4612747e58e1920bd066e06581f30a0a0e4c36480a903360654049852f0d220edc2b385650722116c35e82e907d90ede34886c90d7e14941db86f083e70e4c36486a50c12224c23a85090a5e12642468691035206ac0f281ef03da31dc74386790b2607cc072845b1e8d07ce348856503e511d61c986c90d4a13d427c80430932468a021c043035106f635f92110d79041e54589750319032e0838353020e06f4065802917be151c0408bd68197032c08381bd005202042568be9144629e45ed82fb03c244dc3408b28837b06f4065c0cb172906f608381bd17e628a40508ad717be07845958215a3261a041098475226d06f608381bd042a0e3439684ad054e33f435889d8895b174c7104243a34e3fdc109812f0a8508565f48b2906463ea48c9868120122054109812f0f36150a0dec107037a028410a41bd95a2028619480a0820f12b408386890a2a06f45cd8abd17261574533821916be249484385470ee22e4439487e909ea20941218b990ab315e413a82a50c8617a20dec515095a041c36281bd16da2b5c5148bdf064a07847dc8a7b04321b8c1ce8b2a8487266423f8609030e01c421a41bd8a2a12b408381bd0ab214a42ab824309ea156c17d821901ba0cfc59389ff0f2a48f2121c5290ab2090c2c382fb043203741fa458794ee295c1398a728ab7156c53b455d8aae041a2adca5714e609cc4eb4559959e2a944f682730a522b2a0dec6c5140a2ac45b381bd0a8e2d9427a8fb914c208642a9833f0f29155e3628fb88a2b041c2948436895b041c0a28397095a1fd436e823f072e05144128feb081e3792256c6890d8a45bc28a81be886f2da45ca8bdb16522f1c5118273873a07843bb8272820f008c08384ad0aae10dc2a3914317b1155e2e98bdf0a5e157c2a38bd681b711fc06d44ad97b614bc2af84ac8aa305cc1cd81328a8732e48d784488a7f487456745218c5e3ec2287c52115b103661cc80d8820f30e408384f30a5d041e29f813d0286150c2878037041606dc1b18267020e098a287c143027a386429785250a1e0d2437880df01c2074431e86c28a7f14bc348853f0d4206fc35f81d10a49041e08380868a9738bc3c84543872e05141b3853f8a5e1a44292853b951a1e42290c21914f914560e69218895b151c5e9427984f20c5c256427f88d609fa1f5c6c71b41004600883ea874f00441d343f980220fe21efc01107bd076e00881da836f00440db436780220d9a189c0110625030600880c0832f00440cb4513802244020ffc01103fd04ae008812a81f7004407d44d38022134a287c0111b0d143600890428a17004428640678022019a00fc011003d0196008806489ab004430144cd8022378a25bc011126912b6008910289530044447449780222622239c011122111c60088cde88df0044917445b80223b7a228c0111dc91116008878e828f00440a342d380220b4a21ec011143510460088a84875f00441d7440f8022220a153c011054d0fc6008911887cf00442ae43d7802248021d6c0112429) (q (ReplayFast.packedGroup 6 0x182c069823104ce01441b6850508fa106415884a08463098c035c05b002e182c1ca80d3044a3b5412a806b00e208c412983330b1508c602d80170c16034c12a806b044a08c4143858b872a3eb476a825500e200dc2c5908884c7016c00b822504c61d34118458d8ac6296220acec70d7508ee11d8dbf196a0594704405b827e016a122c0a31b9507967b881e480c71624317868f1b56018c2fe81d723e904461fe811080b7005c02d86c70489016e02d80170d2a105202dc0170d2a051414c81e700b614bc25f800a865b1a3c317832c882b0514009822b043e0ca4278835d053210f420a83490a5d162e35383fc8aff093c51c440f8c1e138406140a18b1a0282196c5890b8a3a6a161c37d039a0e0a0c9c4f1008216240c942318c160b0a02dc32d065619d41cb8893081e11fc02d409b8136059413d4193849208c202dc3970326016c021457d8afa345c22b8f748afb11742278d188ae70154043456b96620c7a2a7ca8d03f2170a2a6c0330e6d14665c38275153910ce8c384a087bf36241ef854085b34494219426784d60b64133440f8c12437c25785fa83270ca420781930a09145e06f80cd063d141633a8505081d142e2c7850588fa437a276c47d0811139e26785728747024c04c80c901ae0e8a269c50704aa0d3a163c48f058e17e48a844cd8c0a198a25fc589079912ee3018026896f12dc2d785b11ed912de78685ad1e2912be1778290889b17f42ff809900e1047e08f844d1eca3442226d12b089a342a237c1511c9e392c3228e3a86bf1a2c1af869c828301dc214814088db112406c82e3116507960f2879d08f6061c01b40f981f2358a030c449084e455401c8201012e01841ff850b05a61f5c8a8445b8c5216fa22ac2f30d79110e34886c70d7d10de0a185e488234554208803888371a444cb8a8d0f39063e2b3818e85330a648604407a34e3fdc10984ba822319dc08840b9898202e215ec67305790fce086846c83ff02341f941b58a0a07fa029c0a900a500360da800c857b101c15e419780ee065a1b3d21308dd0d760a2823f06ba0d9a12ac67704a9105e34784d30b390f662c5924887970f2c1f343a389ce12721b3c36707450ea611f80ef083211521d1cfeb01dd0d465bd854716e5044619580410222103a12ac32b065a0d0c0888feb006d08461dd83b90745079e11f81e683bf382c02041319986159422d40a18492084200bc3d9004602840ef85d3002e17345a7841b1552149c599867f23a613d420e8421104a1424097813d201200dc1908e0a802f0f640ef85d30142106c20e8017146a27cc2a387cd0ad628ba00bc0a103be174c2e683d90836105c20e86810d2e202c3e0844b04aa008c21b85470752005c097813d02861f3435491d709ea108401b83511c15005e0a885470d0214246b184e923ae30644bb89730a2e1e8428c91930f9a153c2bf857d08860124098801687532b741d48bf4886f1a0434b880b15e6263c4c98c2d17f60c8c8c987cd009204c43b781511fea0d6c0fa82dd221a1d0c36a857d09da1b82210c58b082613fc46d43d98b3e0282188c3271a25077e12a80a103e6077c5a58b5916a215e4293831108362ab434b880d1016151c20e894916862c5c014804d071a33f40c482a7016645544ae81a7099a138c0f841df8142149c050841d0d02095434b88130dce202c3e0876f101a1f943b6841b03e6077c3e69193200204bc3d08d630b2e37e461741df84aa1a04050844b016e27e457c8b0115c6151c2e4857902a22bbc6b1812f02d605b40ef856d0a36145c3348ff506b60b7445683d9095e179a20dc0230142079e0a2836703cd105e29380a084230a1410843f7985e172461a43db96a217245aa43ab897a12fc1fb43a99ac604bc3e6435184920ea21a6c67f0d022cca188c67f0d022ce212ac2550c220c441a686c70cc50d3627080a083a7074c0e886be84b7159c8a94255814200a412a4223864e3f1a0f1c67d044505063399223096d03be0a0822b043e03ba0bbc0af084105061cb854d06a2050420740ef872e0104207834c814303bc05086950016078c09fc22d235903be0f1813f004e078c050825b072e17442eb860f005237745a7817701dd096e1ca86110b420894188874d0c3a0b2a111c67f0d022cd209fc60f0852105c91f813f083506961cc818505a606a47e981a5014e0f6c83d83aa83c7078c10ac1f3004d078e05085d70ba2078c05b85bb15562bf46ee8e1704460e345618a510be22ada0f1c5d10bb2175c05081e3188207ce21485b483c702840f185d10bae0e646ee8b4f0d021a5c406876d0ba2175c5a78311233e11220f1c023032e00a42e885d701422d3c15b80ef8ba2175c0508a99187e2e0c2f8825a814326bc01389af0a1e17642eb85a9188a2d4421b81f3053601a45db80ef170a29040f0821501422c02077cfa9102a1e6c405876f0d020e740779177216e0f0c13b918b03c63f620f9c5d70a1e17645a88c45153607cc5db85f100522e120f9c50f0bb2175c5a886810d2a00a45c281f3025e05148058b008c3b013c1324603823243222fac97f1a22115c7b4457785ee18642bb45f184ea03ba2f2c13d096d177606f91f280b3016402e81aa8b7716ec2e68ad28b772b5c2e88b068b7310a417245b58c26105c481813d0835167e0118613028f105c09e81468a67) (ReplayFast.packedGroup 6 0xb5e147828500510b16364913a858310b40ac8ece849f3fe47ea403b80762db4362823da3b6009a01dcbdf0d122cac7358a29173609cc294803a8223004c56b403b8222093c5c7823d178e00ec5e682c1179e1b4c31380168583093c8908b8e8077093c5c7803b22422f3a01dc03b0b9a2f22127c24f058229ca127c24f17960a6c11e8bc7058a00ec5e4857b128a2c8c00b8323179e11c430c81f700522d8a162c23d178e00ec5e48bcd0b9a2f3c36291db058229cc1278bcb16c609d416242c1849e0b0411e8bc70c2a1b147db42c5979a0bec1e4424f847a16e45e341e9890e0b92088c013159500ee01381110b2a16a42ef802514e607a45e68111179e39b45c78b230b0216a44be87e30dee1f7481882fb00262b2c10991a70ee21ca47f08fa1055609741278259231600ec66c4111822218bc00b411187ce0fdc5e682d702220b142438c72822304445e78043178d0fde0888bcf07ee174c5e343ff8426201a1fbc68f21b50f9e08882c1802e2f3a11ec595004d04467738026819304445d9401b80360322101c20304790a46784865a84cf09cc53242518d121b140fc826722dd08ce0608508812f08041fb8605012e05bc148409787ee12241c68201012e0f9c1608251030206ec11943f780522c6a128cddd04a201b21f3c60f040209ac26f43cf879e113c22e8cbc8467080400982328563020423f9063056101d6489867500e90f6e10c83250af205cc6658d57238e1e0a1ecc9e504ea284a133c1d104cd071e0e381c922dd0f5639281d717dd0f3e762845719750f3622f84531a310f2e329847287932c8c3bf8b62838706ac0e181a8878b0b9c39243b59b8e33040b28e148483090423943ad94da496454843a99afe27921b6c36d17dd070e0e184388563184c2c1815908fe0ac21cbc2a11e55028e00180a30546375a00cc0190a95017e0a1805f0a11034e0a180d2860f162423e841908110b7e412843c84232c3c2e38b08836b113430084c3003d020e3638627099a05d435d81d50581010e021813b0105010e04186c723ca020c0da834f002e182427086270d2a010c2438211104a14bc28481af0d2204f4426844c842319bc339821084b7182420c847d093506d634a80170106096c0da852e84d71b1c256425b8162020a0dac6c7099a189c16f88e104b5032e14380d88107020c0598595002e175c01380cb08fe3c0c23080388197005c36b85c90ba616542a183f681070d3c00b85950d2a182400983070b120d8c2eb8027004610741af856b010606d41c680cb03020eec8b081bb08fa0eb20dac32d002d020e20e8589065209ac1248083002204f40da80e988fa00da023c0e9008d0e5610e822709aa0c4a1c4c37520d103d631780f4835b182427a808108fe20944cc88b5030e01c40d686b308690d7e271900c869f005c304823e868b13d41a041098212021a1a1c14315cd0d062b08476866b158431c8f848213042480642c381ca0fc4919412b87fa3a6c14780368197032c3048e9b0bf612240954269866a0b4a108c26900fd05e606a80268163035400b40ab8c120e2c1448179016202ac285809307ae0d9c1618211020a11e42ff4335851e0d9a06ac62701a909fe13f8554860f17242e986a907b646cc54f42f9862e0c1c17c80e482cf0e640b342ff8b120bfa05cc67301710af626182bc84f30f4413c4107898a041a096ca69025906d609e81b4817f004c05f43298026257a175c01322c50a6670c905c84ab19cc21b8508847f1b247da41a587ae00dc28381a4845b157c91d422b8c4e0702112c1cf01c9088e1518d96843f2f9c00b41e7a0ba418a0efc603032711a4013413f8582161a09cc0cd240d04ae23c80e4820b18dc31a80e481df3d7409c40a18d920ed47a3405180a22cec3418b5680a31a143438c0a8087189c30290930bf619b4134404185ca005a009c13f06be010c19484f1027e0f3c1ec8051044a0284020801280a304fc0218329079e0f640288013032600a2028c04309e203bc1948389027e0f9c2bf922680870f2c29483a9027e0f2c02184fb1ee201441a183d903bd01461e580430abe3dc46b187eb0a9e0ffc12a834e808705141ae813f0796010c75d877d0ace0ef4307816e808704fc1e5869306ba014411283951daa08fc29d8043014e02b4082863b03cd0416112813f020a04aa028c35d079613cc09f8051072e084c10f822d04560d142bf824f06820bac1e68575047e0a64293853b082e102c013812d02fe05cc19a859b0fb21f6c3e7879b0b7e0f342ba86930c3218ec31c80e50b5602a42a481ab03b20f145388b2116c2088c5df43c5878a0f241ea84e705f62a5a19acc49153a0cac5dc8b87066a2d4a1cbc397047e134c14c43cb827e0f3c1afc6c506bd0d3e1cb83cb069d018e0318a38827f495409f41e7831e16aa0bdc0a9094104fe02881e7027e009c24c817a879f079c29742698d8e098c134833286db3e7431e40c98192021a1a5c5f5004d0cce3638627082a05d2195c519188d0ac630085fb0c6e3c1a12dc25b0a25099e0fc81be8497432c88542098496082422a406ba15201aa131cfb1202e1af2118c3bd091904465c0839d1699034e2128d6280d7420c35f405b90561afa028c05b044a0e5400b860b01a60144317806b02220d2a028c05b072a0894035834b065619d433883cf002e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c36286130d4a04fc16b842f2396060c1ef404b843215e41928275210e42446b287710ed6012c39487e920d6349c15285e90bda10fc07682e1096606e482a421d8d2216aa10bce19069107662928baf1639075e0ec82171322075a10bc1d9002e14b45c041d983b22e040eb8b671626085c2e88b7c842f004c1ff8ab283b3075c4d781d883af075c5c0804316f5075e5bd81d703b307cc5bd8b7d0a5a172c5b341d78a5a2d9c2ea8b7f02cf39b475d877d0c52075c2df40079be6001c6d941479952113c65540f98b9a174401d40c9802e01fa023c52d0026036c07c80c9182a30a402381d903c22eac3648393047e185c0b382c5033a451c5478771183a2de461381470e521fa42ac41478a5a2bc4109821906863072023c52d0192004c5788047151e051c07c8c2902ce1dc43b687290fd21e4c2a98bab0d920b141c9819d183a451c5bc8559184d059e296801315e22a3c0a391a71689051e109821903d63072023c52d01f20324614852717f2036c20e80691756051c0b3838b17f22634009844b04de45540598347183a119c01983ef043a14d40b08b4506c605446af8e45008e32320b3c52d0a4e2fe460a816701b5051e0348bab182a051c0b3c21716f1051e037807f0b8e1f5460e40c9828e01a42a38147061a03e4296801315f6149c60180db019210748aa906901be059c09782710ee61b9c0b58151169909c60098afb1fee2d320a3c30d01f214b4009911f04e2151c61e8a971766154c3c9876d028e2d32138c6c90a5a004c88f80f90a8e0674138430d8a5a004c88f854706190d0e21185a70b461a8c7b78254861b076407c80c8829f041418640c98a5a269c0098343073201a41378cb90a6a2ecc618813d043a2e04064814e843b060410e43438a5a10744d38c3d152e09c41c68029033a0d0c3648bb305f60ea4618821907b209a427b858f09d90f661cd8a1916990ea64c8802884e314b461e827103e6477a138c52d17022a5c2e3807f04e20cb461d42718432145207cc52d0a4e09c41d483d9180613ac07c8b4c87b3151c13843a98026447a138c52d0d8e479406d8527182a2fe41388b791756085e1398b44828f14b44d391a72352084c1f38c3081f3149c2968c030c1e13848798ded059e30dc1cc8147152e085c61840db81f204ec06d852d147648a429680db01f2004c4298147148613d46f686a3071a16341d4841d09c23f8c52440f981b614b4429841d01f2290c12a8ea881f314b407c841d0026036c51d922908c229242b183d900520ea21ecc5630732418c8aa8069016614f483481a68753031450983250af213d42ca89e507b20ea41ed91c70a8a1f9c3cb40f981b614b407c8a49081a1fcc519440d8a5a036c0a6c547147503e629680db147603e423587eb245103e6296852701b628ec0a68547146633f407c812f0819053629680db149639cc03f868f002603140a690e50736290c0fe85550c32443c50e84691426053c1ec44698a5a036c51d8cfd2451103600980c512d2284a0a6ce7300fe1a3c87286c3029a290a06dc0b101b6010c0208a40828f18340a340db802e036c4c88dc881b71b5c00b404188460102062c0c513f611a406d40c58a5a27b406280db83e627ca062c5d501890016362897b0c5e036c00285290ad210343924469802e11a406d85c913e911a64f7854713e1118678184f51ac606544cc445588aa12c425c8f9488ab3e4c2598f9a889b32f40b1c16319250ebe22b84d085233b341e08f7e8383181414881c086e3038406680df03920fe439b4311875e0dc216bc60f0ac605bc09f421d8b2a0b5c06c8427044e0874397831085af0b5c21bc2830621016e326805a879b013c7ab81a285630f347be84571a3908de214804083d3005c0218b0108520ac4577854715f103164fc81e9018a27ea0f4c9e703d2183c4168689059e27d403680b71cd627ac1a985571b6227a419389d483d3031411b89fa818b183c021801713e609ac0f480c4846f27c4307882d0d8e0f2c32c862b0a26066c11b42118d520842098c2bb1eee4562088c131022110b62fb8fb0884b14c424244178d96237220ac091094e3eea208c6c50d122fbc76386bc864f0c9c13a857b0efe15dc0fb43ff87fe464a205c2a5204e1d6207dc0fb071e00e21e3c39d029d0e0e040802886bb071c0f842df8426087a09fc513027d09fe00b8bbf16b60e745c5407f80fe2e2413f835d005109fe13f8c3700fe0b7c5c4435d986e01fc5c485470102308a16fc38d139202cc2a38c23031213d41538de707060a1416f407f80fe09fc5dd8b57073a004c584814f86ba04bc7ea876b0eda41ac3c9814f087d0d760598399197206a40ec831a80ff004c584827f17762a840f98c43078e01fc62682fb01ba2d5a03fc013161207cc62183c7210e1dac8358aa106ca09fc5dd8b571f4a45641368c4b00fe1814336816f06650c4630b83f102ee104213fc069186e27242a38c23035a0d7461b854718462d5c6258029171209fc1628c4284ff2a8413a8b09064613d42bc83c7238e1e0c3f3827f06210fde25e855087cf108c12a85a2848b00a41de421184222c0a051c4c709b5026e04d80a304890f261e4845708a633021e4cecb08be32f219bc609066d0b960a1836082231a44887403b80762fcc013801717ce084c59586810d2e20343b691a70221) (ReplayFast.packedGroup 6 0x22042e9887681770244045808f0e9222fc10c89b081731d5c0e1858312fa084c00980bb0eda02e20cfc1b9060636e40cf41b9840a2242040c1b90f02070c04081e5071a0faa0dcc1c30b0606e44be41078002010c083418d831a224205ac7810386085c109808117ce02d210bc7811b721db4102d1a7119508060f981ff8002010c47241e5802602d20e1c01700010066045808f0031067e009888a8333173426b41759f56258a083c8e5234e22ba05ace99115d024605a809081e71db43ab80bb017302e442d40bb8116023c15440b9a34e215a05ac34f000102460f288d10002005c045808f0122219400f89310b060a943ac822905510246040826f126102060218000803f022c0478b1e803343848d34001800223ec00081c3000226940448019110a007c48f8547131602cc69a8de70312050c09e817e803f000408383c7127d00660838001127e02340478019123e1dfc84882fb042608644e889b724822f9c26b89cd064e377200cc29b0002269401485470102262a000c10706a6155c044808d011e004c34486c50002488400c809122de2fbc15e80b51d0210ec14c801f1cce02e48c7873681730b54046808f0bde189c24580bb1cfe39e42b7892d10e60bec4cf40b58bee098a048c0190002155c3628689012202e439280b5011e023473d82d50bde05d42f9819f091602ec7338e7f1cf20f042b8892c816b0b5442180b4817300642ab800101220b5435c80b90d8a02d6248848f0d4a06842844091a4421b14344808d011636ac13185f90bee1c940ea884d074a14e405485691ace35c48c28f1b1ad9006600080190a5203ca00cd16f1f3a07341de40018d12155c05a80010122023c0ff8201042e06640ca8191039a14a466585090032213424a8e391bb2081475742178402155c3628689011a02440478e7d04c60bb419b8091011a023c73e85571b5639dc29084d7011a024482242018aae07fc362868900260234048808f0e4a085c73e8e8b04c612bc3c68eb302ea08040cf80bb1ce239a474283c110ca225c10c90f91261085e392916f0aae07fc36280b5000202440478199032a06440e786dd0d4a1e346ec8eaf0a52142400c84951c72081679f857107e907fe36286890122022c0478d8f03fe098c102916f0e4a1b743c68eb3086908160458091011e363c70181fe83cf244c144833107020eec0a741e58026225a0c6c3031115041e0c6810703ca151c4c541e58026151c453808d011e07944828db921221e0c3c28213063a1fa47ea812f0726144432b89810e1a25da0f2c6cd0339070e00988c4820f448400988c5020e247c6dc87850e52022c04782c5136e349c0348884820f1b241c383b3057208b40c4861b04fa21ec2c683810d7a0e9c08385f70569063689089a482530b8400240fd816610cc8aa40cb84960ed2032c39901fa182c11f8065019602cc0e140cb81960e6407e860b047e48340c681e50d2213cc0a1813d032a0c540db82870ab9032e1cc80fd0c1608fc906818d03ca1a44279805f025204f418a81b7019504a629d87f5043901961cc80fd0c1608fc906818d03ca1a44279809f089220940598205072a00dc28381a9025201948c441e58026085a0c6c0fd0c1608fc07e82890c161a44293839909e602ac28583eb040a47147b9843c81fb1a4427980fd22ba2094236820503c903f609d852700d2063483d83890c2e02cc24f80fd22a906361658317068604ec348852709e60dd465c8149084e112409e81b7031a10641bd81e6868704ec2938317021e185c0598cb90a0e10ca18bccb90a0e4552165c39900d248320e0d0a7059505fe01b83d713c103a604c80e880cb13cc2848399016637dc65c806502fe41a421c81c1093d0c5690680368623161427e41118d920c5c17e40d781ae1a4425481110c6e063a135d24b04d619e2186c0cf21550c1e0098ade85c33f540eb42df85d20f1216bc1c70f1501f634486c500f907de36586112335035e06880d70c6a04420b3c1850a16081c038860906ce1abc2fe40ed846e20cc00980c502ce282c29681f705be28342e78a110a52075c4fe8a0706460b5c507857b062a03b450442df82ce26bc5054167846e059c50885d50a5a07da0b3c23705be07dc2e5816714190b7e296823685af10c411b42c780260d8a11bca13046e010c5054237846e284a152c31d05be469a11ec0db0a5d07de0fb80268453084c4be41f783ee289c2c1883b1442151c4be8a1f045206b20fbc2a50bc620ec00980c5004e0b1c50a89ff064608f401d8471092e09bc30c8a2513ae15ec0fb8029140908f61638a15054a009c36289ff0026031416b82130452275c17d80dd047a281216bd1ad004d0b1e89082a58bc6005c515408385da020a13acd35070500b6016831084e313cc18340e381c2038a135c12502bd078e302826a80a3078c028422b83d22c3a0e0c617058d038e07183aa830707045f3400583062bcc002804315f5020e0ba9005010500162ab8004830709bc002c18315f6276c0028af50456173c57c422b83062bec218822a800b060c57d8005045708ac01481d6845702dc0c18afb149e2a9c8908abf018a04c42948ada8307060c57a822b0b922bca115c18315ea005c2c1897d0372173457c41b9812e08aa0c1c9af00862bca09fc3930d920bf41f681c90a7d03b6238862d0d12)) (q (ReplayFast.packedGroup 6 0x17cc03588cd02b6057c04486a1011e420c8998014811303342f780990d4a1a6c06b82c680d719bc29186510a3d00be25a8549094a12c4010802f0cde148c546854d02bd00be25a8549094a12c4010829b005e01ac1798a8d057a09ac28e8871024a04d405f908302b60e04350897480d7152425284b509620084015809901121704045864f04d621c4092806a811718f40678f9d09520b1a044c4b50a9212c40508020805f3acc17785f7085a0a4c01a820d090a4744402808b0b2500ae14d8f45011a062c24582231dd900867b38f4f004200ac0898125024e048c08d8e911be200bc29181611eaa3b22017c29b0cf23acc79c829f1b46040c24a80c71f0e3dec3ff872b20e60da2010cf4f004200ba039cf551be100be14d815f0a3a148c2938529005e3ce4177886902b60dd48bf82c6805f0a7c14e8da31dee024c24a81b7234100860af802f004200d41b0829b0a4601cc79c8eb3083213f2039c02105360a7c14e8da31dee125418882ea80df020403684b50a92115403784b509723db4039808905e23b3405a82c702b6057c2958374811312e425a8f6d01122a34048c48b10d9022608681c520060f943e940739ea60a6c2458da7053e0a8c79e80971df501be25c84b500da02042a48455013200c42528f6d00e60c641788ecd012237d42458da704b201bc04440919eaa3a540e5851280e7020425c84b51eda01b42a48455053601cc25c84b50a2e41a476680b502b5022e33786931c5e1cdc01a80330526037c0ae4081896a12e472f854907d201b425a829b1c8e024471f800f00e70f8c1ee87d280db00c425a84ab1cb60a6c03684b5095612e425285491f3229fc54682bd010214742918871024a056c06f80ab0a523da45468e93024a420c0458ecb00e60b1c0098f551be6141c33d8e1904063d0c0ac84ba815717dc63a406d896a12ac0368f69010229fc04c84a50a92148c2958a8d058e0af4438812502b6033425440819c5e3a4c32881611be63d54765406d896a12ac25c8f98806312d425584b900623e640188081077e12d425c854905e202ac7b68ecd08aa01b4037c06f0ca102d625a854908aa12e408d806d891637d40368da6815712d42a48455096a12e4055848b1b4d02ae25c84b51eda0efc1788ecd00da37d48528089052209647a9408985363bec15182a11ea63cf408782e3063e19542838f8d0b4e02aa040c031096a12e472f4031896a15240188081011238fc04883e88157117401340918536024471b818b091638941518d6081230a7c2458d60811302040188073096212d40448f67053602342fb818b09960982046c48b057d02260408031077e12c425a854905e20234044829b1d663ab476480911d61022604480a1951a0af2044c3bf1e9e022417a81d1077a0d4c163408d877e02342a4916f058d024614f848b1ae902261e080891ef5023e29482c681130f04044408d8c9a420c0928870811302242458d9a81130a6c151829f1de2062c7994081806212d425585491cb629fc7a880810a3a148c0468679024a022c8418088811b0a6c75982bd1e76132414f8f7d1b4a0f040c88eca8117049489940899efa0f0476540818c9a3df41e081611d9500c61df84b509560a6c00780311cb501be29582c680630a6c00784b509563da412c82e90536003c25a84ab094a152453f80231df201bc07281011b4a0a8479d85f7006101be14d800f1df201cc28b81cb055e0af479d8699054236942478119032501b66378078806303340678293052a00c4197820f10e20572025c6c901420cd40724025897a089200fc0010095006600c814d1465006600f8019046d007e00f8a4300260314668812f1faa1dac8358013018a10a4230823d14921e7403281731aae279200fc013018a0064076834509ea214c412858d003e1fac45a85c30fae11ec52483db006e27941cc8617016607b40e0401f8abe08f200cccfd054e0674358833c8003070c0008025003217342ec84d7003e01b403790e510d501b600f80190002173426b85d3004a070c0378876803f00640008081101a173426b85d30386007c5a08174803f000404882010032004c045808f0e921d642ec81c3054a264444e4019803223d4040880d038600047d588d9003e0e6c0d7401f8032020447a81c301221e4c1e182f700d9006600081c3003e135c2e8808902f200940e187d50386023400c80d510d502360e1801303c6138444e40198002006410f40898002007c26b85c90386004c4d881e904722f9c44080198426006200fc001010200943bc81c301120234009806f0c5e28e40f48881046a092400f8d7913620e6c3038807045e23ac87e82d2811b070c0448354804b0004048808d01021e4c0e180ab07860e6c012891b0d8e189c3be818309ae172448640258002024404681c3077e174c2e6890d09ae009403140ab8386024400082f700da246c17d85d310c208e4486408d81021de40e180010122023c0558681216e1dfc11a82f7011a004c0368a39033222fa046c08f00020244055808d2122084c04086810efe0bdc3bc90b7046a0efc34a83288157004c445808f011a42441098001043e07fa040c0130172084c04080b50156070a05ac7810122023405a818c817302e40e180810eda1f5408340b98f021db4048808d033d020600980b901021d5c00080f30176) (q (ReplayFast.packedGroup 6 0x1dac3f4876f004607f419585ea8047005c6068b5b1fea0e6c088827e801f07cc031801709ea1074011800f0c2e07746f38fd1018600ac1cc8149031200ba015c37120d1003e03180170046103c03f80db0026149c028841d1ac604bc298809700820544108816906463fdc3b587730ede1f04373835b06b21a340b5816d05ba02b40d980f10a36003c015856d222101065ae85c716a5008e27a8063083a358c0ca8545092211ec2e185630082015c00b807f0e76077c04282c3027a068411f80370d4a0b1c123802280c71074230404189ea10746b1848b032a1512017c41d06be3a740599155008e137427a80ab0b1a0e547004027885201dc12a80a704b60ff428583750141002e0f98043069e002c5d68501173e106c013400b801608542ec8b510d8e00bc8f28b14805f08541a7800b005e0d9400b85d100c62d3a017c13b0bb22d42005c34f0d2a002c017839d0a5e01941d68760805f002c27780651522298c8ae802680171a040098697101a20543c0879b0016031451a87cd232604bc26c80ed04ea009a005c681069e1a54009869710261f3c40687810eda0a6c00b84ef09e620940208691053600bc0fc800b00f7189c0aa4041858e182402088e11ee501062798825013e1a44020920f069201ec2c8813d087a04b40b9830306a1010634885ab09e62094304809f0d2215242b3804120f20f5c35683fc808319d44128609086a3a1c02091a3091e121c0d1874f0695010610a812f0a0e04a408480a3023d00be30486910e6a09c425f83d701e9009e2a3802080471ab425b402183e60084017802700462e92017c021013a08540f98e6d0296008c01785cf182d009e0f980830bc601040108023167a009c5438c1100522dcc1ce91590dd63fea041c021004602c4010802303e6306429480410042008c3628bf5182209cc1038b728083008401181f3145d009e2ab80218042020c0cb801711c2009c05a8355182d009e04185d1004d00860208021183602d602180828083020c2ec8026804300845a18041010500860418013004e176404180210426464c5774083804e020c8e880b51851020e0098af1004e2de419280b918521b1c0cb813b0c1e3074547823f04322eac84387710ed61db43f4906b0f26172c03f868f0106076461340b9804e02d60f985d5183902c60f98b3c80831764020821481070bfc34786090e6a020c3be40ad8b620322055c617016611ec20984a0814f25f4214822f0442135429940a58b664672050c609020a17dc0bd4093865e110203ac289071a182c04982c907a60c3c11380a100ea02640f340a185120e3430580930592089c1e9830f012a0282049c38d0126029c05681e7014306140c0814e813b112c0134073864601ca04bcc0f0b8e301a048c4c30119023e35f84c50d79023600982990909022e363865b0d7a0dac35d40898112010c03f8557145a2a040098adf011a2e845fe808b16690236890807f011a301459a8051060e22a4203408d808601fa045c32301160ce419d91a9042604bc32b8c048117078414d87750eda20543c98fa91ff6154c03f839d18120edc5b8408983e63012040c38d04d101be3638653021e1af435d81d505ce0fdc39d856880db1b1c31585a50bc101ae06583c908be114c0b18c788077115c2278d24801b417420084a080030004006402b80021c2a011c02b0aae008c8908431061200ec8b7806f048900ee013802b2242008c01d86c50026155c218809d0796183c32c91e500d900ee20b825308b5008e0158023051644842ab802b004e004c01d843100de1c9430c85cb005201aa037c02b086200ec8908557004e004c0ea83bb17de01b630c85cb00d72bac5d38b75183e2a2459f832503f500ee0be8eba806307340e7916e805f00ac60d8a3116861b146098529058a476c5fb8ba904e62dda015c02b0baa009a015ca310a522fdc0138b430056054c5d4402b982609cc1a98b76804f00ac01781f3008e009a017c02f032e010401d402f804e02c40218c1a805700c41378031005601a401785d3174a01ac0328bf480d73eac40688150eda1e6c1218b3c805700ac0238bd8806300ac018806b00da2f641d4806e80e702947d0406f80562a3c5d582fb130e01ac0178c1d04322d148d4811d0b8e1dc43b6839b07420e7c03f87290fd21b943c98fa10556154c13680eb00de18643178649184e15e42f38571082901be34786bd0d3e3214014406d80da174c00b80410b9a1b5c60b406d8c7e005c07c86d717a901ae015802f00d601bc0368a8f183a2de45d5821905f603745a2406f805600bc035806d0ba6005c2e68063182d01b60f5821300822a3c5bc8bab05f6102c4c88c2680d700bc53a8b9116ca0bec035821301ba2c92035c021004d00c6017802b058a01ac60e80170b9a00c460b406b869e2d141918a8f131a1b248d485c70ee21dac03f87e920d61a3c0188c2703b22de41d981db236e0b3435e84c5039e09e409f40318d1e1b243178a390d7a0b6c1d98daa805f004c0158af1159a004c2e985cd15d24394575402b8a5a0852010c2c1028225f200ac29f05463b82007c4b1096a12942a4803100da0204037801500423d9c087829b05d2003c04c850d0bb6072c04840218536003c1e886ff151a0f8408784a90cde148c328851f1d9201cc7484015896a12c4010802b005e) (ReplayFast.packedGroup 6 0x41ea006c017001a0ab44148024801b005c1428283105201a42f1861701661124016802b0d22003401a85650066063a006c0b30c2e0a14414838d029201641bd800d05a500ce1c78053093e00cc212402b889200b4141882900d2178c015803501f6072406882b2806b00d4030402b829200ac29740359f72185c1428283105200040868039005600d407e403980020e341bf86710d8611440078374805b185c142828310520e34017837f029206ec198805301f600b200bc427071a0df43388381030220a418281ed061e005c36184c300ce00e200bc017098200e2034c0750031018e06c800d062500b60318069005a05fa055c0ab1d96022466040ab811a022c65e407981160234226403d9be634ac72d803d022a059409b87170de601e41b98ecb1ea21c1c7de40a593c6008c4ee401584f6022400a40a1807600da038c6730b8101ae03f80710015010e31a806b0086111a048c44b0141023622982148117117c10a408988ae0852043c459042901f6227821480f7117410a406f899e0852010c545004101b623f802080d71204010404b89060082024c5630041010e2b08020805f0624010402d89fe0082015c09500850096007804a803b00041b64017812a009200ac0ab002a363414e8d92802b00541cb4001a3a20002004c5470111000600b8529056e022c00b86890d8e00040de81c7072206fa000c0170d123ffc004850f002e1a242968215056e022c01081f30d8e00048b7808f1cae152409c803103a6007428385030ae602bc01681f7056201ac076804909d600aa016c6890a5a15cc037802c803b0adc00b850f0d1214b410a86c7011600240008e5703a600c48b781390a921c94048808f004207cc31f802f00de192c6d884a1003a013c0d084e9079e15f42ab80490476151c07b4049802603b406283250056012451e9127147d012600980c5064a237c4ef80ad148900ae015839d140100be10a83cd0c0500763078db10a1206842504009856e022c00b868900f5000600b82b704a2143c344852d087600742b989190d8e140c057843101de004c28382150736022c010860f02de01b41de808d00620754016806f04b20f2416c806b014a03b4062802f009201f40008e9308be32aa000c1170a6e04dc0048f911e721c4413b800080fb114c22b8d310a6e32ba017d06d0a6e3bdc2298efc805b07cc3448149005d007600b82b7087614b4045802d010e007454583cc805b005c21882b70d1214b410a808b004207cc0ef80e300fa023401881d50162115c01640b1805a11741d78f8b0a6e3a32057c20b0411022e39d80af09ca005c045819b0889022e30780170d12022a057c60f0d8e198c00b860f21e61a2414b819b0a2501ee19985dd00f502b610c90870ee21dac3f4906b064a076200bc50f00fe005c0f9800a802f172c00b40ab9dc235f414f8ee88077061c010400b801600ea03fc00b00fd02a600581708147002c20140a18016177a04fc00b176502760058bc0812f002c551408980162a5a042c00b1879020e0058b4c8103002c5ae40718b96085200cc00b01022efc00c807081030e4c1628ded001e0fea00cc00b238206240148149001600a44238c4f033a4574606818904ea002c5ad86c9204a170c2b186ad00320fcc163843908dd01c60f9800b171630ec03885470736008400780810d8e0fea040c00f060101c60058c3b002602dc023800b0a8e008400c879d03c20c6a034c5410041018e3eb80208017003c005405789ea0082028cd630041013611986788097112430b872707160364142803522aa043c78080fc806b106401a40438302061405983990c2e109c0e084368083170c010403ba3be011c0218bb900262c0c298915d0abe1e746188b8702e601041cd84431892019454e8019007648f2020c0410265011e007852e8087004c034804307062e1a021c00f042a0adc624836509ea0e4c58189b9035a1b242c6834105f20cac02181ef05fa02a41cd81ab025e093a021c9b90096173c03f403b9862008401d804183c2290a01dc03b00262c0a01dc7990f9e1e4c3c08c31170e0a6c19284f5001e085427385490b8622d40b9832b06dd00d621581a4805f156c132850305d500b6016802f0a6e051a017c03b1a5900b6690844f1a5100ae0158ba303e62e7c494860f001e08542e582cf011100ae0f98b9f001e008e2ea8214802f0854007c52d001d00462a38004801f07cc06d8011001e00842938017069e010c1a6869710161dbc2a381d7175a2fec15d8b46802f003c0234011801e005c20e804d06be3a740ce850914d219cc27c8023002200ac059802901021abc095402b9d3a0e340d5917b01020a3c0da4023883a142433b8a69009a0d7c1c68177015e2b9c26e917b035206041fc81f1051a00b200bc41d009a3a74007813d0286008c1728037002e02cc014847d00e2102200bc41d009a003c0118143027a12840748017008d008e0a1841d009a3a741c68035004645ec14781670125008e1c680b3032a024c014400f801e008c27a841d1ac61cec069813d054e11d2011c063001e439400b80db00261a3c210841d1ac604bc27a873b0a4e034c09e858d018200dc0db8475041611b419085bd0c3218ec29f83f1015212742358023067629545818abb13362abc05b8ae50af206c4098839b02222b22011c0170ee2)))) (q (q (ReplayFast.packedGroup 5 0x9400a80ca804b02ac03c824a802f095c012400380060056046808b18f1001e0048001004a001c0ce8161001e1b5c00989af00ba01ec01a807f00ea098c07f810b00ee00ac0ef86210a0e00a400b80150149005e2838161013600e452f801704ce2a0a01cc50700f60584037803d004600e401f8a63073a2972014c9b501362a540118a90804f009c014402f801600ba008c07300161824008402f8002017c304806d005d007603280e1003900ae02e8a6a805300a469180891f11002e015800a807b00ac01e401985be0062018c031003102061a9801880ff0064015835c80fb00ac208801880f700ac1c44077805610ea03ac5570031007600e801880e700ac118406b80560f5400c4069805637da033c02b0a2d019601581be80c7498400c4061a2de006202fc6c500310176345801880b31a2400c405380560c7a025c02b0779011e0158a16808b00ac563404380562b0201fc02b14d9005e0158a6e800f1a6c00c40039be6000c00780168007001c6ef802504ae09740018dd51ba20b442d883850e961f8c048859908ca37ba001c02504ae375412e8dd103ea001c6ef82d1009e000c01f82811be500fe02282a30e8641dc39e87630436008c36f4007804a097c0218019083e00941298dd504b2374401f86ed206246446ff81f504be36cc05e8de90d72001c78780ca800f00ac012803f0dda36cc1298dd504b237440fa9031017a37a40038dbb1c06376c44385b11be5001e6d98719000e055a01fc047004a097c63e82591ba200fc1858016808f00ac00c802504be31f407380f106ba371a021c0190a56005a01cc07d01123de43a78d1c806b006401582d68067006434480e324c100be02191fa805b090400c402ba2420062014c07b00fa34aa013c08b010e023468f40259fc20062005c1bf0016455c159400d812a003200cc009008d0046036849e8017023c1594009800214a4008800f00d61a4c005802309e6004c115808100ca02a419f87830012008c04b801304560cb40518019015a4564364809c802f31f40448df2802332fc03b8529235a01740a281410012029c70c9248801b02640104009801200343048028801300340148001002608fc0128c850d1e18bc86d800d0052005c008800d001609b40148017001208642a38085013e01cc0414009801a00a40048016804b0034014823f000200940058991004d009603f800d0052005c00085470b8e021200bc38d241a00bc02b80210126017c025843c801b003430b80b31f721aac00b8095030a0de41bb8062802f0e3405981a90292185c00683bb07720ecc00b920d004a04f40728fdf00a5005e0a4800d0766) (ReplayFast.packedGroup 3 0x294001801d004628fc5018357008d00961d8807d00961ae40188040803f004400780070032141c004805900be016c00a854713690076520801f148d0066008800f0002016402f8009003a077c1ba800b0032015c028806b017e16dc09040198002003c00883a300b2006200ec011001e016400d801700332fb4038804c8023003c000805900be002400e8fb90a06141c215802505d602bc0348265003200b4029806702020042012c00100b2017c004804f08c615cc06780cd002100760128027009e00d4009805900be127425184050532182400e824d034d0096000805900be00240198375061a00bc31e807c802b)) (q (ReplayFast.packedGroup 2 0xc02a801100be002402d801b0ae6005c2818507019a29ac5f6800b006e00ec09640038026016400c88230022003c000805f0012140c535800306ea124c243842b00163dcc05080208007002402c805f00b6003c00889190dae00642838503000e0054076801f001a00940308f4700c6012407280010cbe) (q (ReplayFast.packedGroup 1 0x10c0118044800f2ae40118ab4800b004c0008003000a2aa40118aac800b0024009800100060314002827315ba008c57140038032003c00980591046) (ReplayFast.packedGroup 0 0x2040f9800f0026000c0008007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33854 : (runProg 6 (evenMask 217) (s33854,get4 s33854 0) p33854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h78 h84 h91 h99 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4804 u76 76) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5799 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2770 u125 125),Z7176,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z4243,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,Z5280,Z1049,Z1049⟩,⟨Z1911,Z6748,Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z7340,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4376,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5405,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2128 121),Z6833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7556,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z628 78),Z4635,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1497 u125 125),(R Z5570 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2535 121),Z6959,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7782,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R Z4842 u76 76) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1751 102),Z5829,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2849 u63 63),(R Z7205 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4278,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,Z5305,Z1082,Z1082⟩,⟨(R (R u102 Z1975 102) u110 110),Z6767,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z3203 126),Z7412,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4416,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5441 u91 91),Z1235,Z1235⟩,⟨(R u108 Z2222 108),Z6857,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3428,(R Z7613 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z695 78),(R Z4664 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1559,Z5620,Z1559,Z1559⟩,⟨(R (R Z2608 u116 116) u122 122),Z7010,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4022 u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z4891 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z5854,Z1787,Z1787⟩,⟨(R u52 Z2884 52),Z7242,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4304,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1123,Z5346,Z1123,Z1123⟩,⟨(R u71 Z2018 71),Z6788,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7454 u99 99),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u78 Z483 78),Z4464,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1316,(R Z5484 u91 91),Z1316,Z1316⟩,⟨(R (R Z2344 u110 110) u125 125),Z6888,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z4699,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5650,Z1614,Z1614⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7072 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z5223,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1855 108),(R Z6721 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2929 u116 116),Z7278,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4344 u91 91) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5386,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2068 102),(R Z6811 u99 99),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3327,(R Z7505 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4598,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u84 Z1438 84),Z5519,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2441 127),(R Z6910 u99 99),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3546,(R (R Z7741 u28 28) u99 99),Z3546,Z3546⟩⟩,⟨⟨Z777,(R Z4780 u76 76),Z777,Z777⟩,⟨Z1649,(R Z5691 u112 112),Z1649,Z1649⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7128 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z4818 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u99 99),Z5808,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7191,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z194,(R Z4254 u91 91),Z194,Z194⟩,⟨Z1058,Z5287,Z1058,Z1058⟩,⟨(R u102 Z1953 102),Z6752,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7363 u99 99),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4396 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1215 84),Z5410,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6839 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3385,Z7582,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z635 78),Z4642,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 Z1533 126),Z5579,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2544 121),Z6971,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7798 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3984 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z4846 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5835,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2856 127),(R Z7217 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4284,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5321 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6771,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3243 127),Z7417,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4436,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5448 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6863 u99 99),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3443,Z7634,Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4674,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1577 u63 63),Z5629,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2613,Z7022,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z4899 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,Z5860,Z1791,Z1791⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7251 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4314 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1127,Z5350,Z1127,Z1127⟩,⟨Z2035,Z6795,Z2035,Z2035⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7468 u99 99),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z493,(R Z4486 u112 112),Z493,Z493⟩,⟨Z1328,(R (R Z5490 u91 91) u112 112),Z1328,Z1328⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,⟨Z3505,(R Z7698 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5675,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2668 52),Z7079,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4206,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5239,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6726,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u57 Z2947 57),Z7301,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4350 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5391,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6817,Z2083,Z2083⟩,⟨Z3339,(R Z7515 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4603,Z557,Z557⟩,⟨Z1464,Z5526,Z1464,Z1464⟩,⟨(R Z2449 u112 112),Z6920,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3551,(R (R Z7749 u28 28) u99 99),Z3551,Z3551⟩⟩,⟨⟨(R Z782 u14 14),(R Z4785 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1654,Z5696,Z1654,Z1654⟩,⟨(R (R Z2741 u54 54) u61 61),Z7140,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z4823 u76 76),Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z5817 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2813 126),(R Z7195 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4259,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z5292 u112 112),Z1070,Z1070⟩,⟨(R u102 Z1960 102),Z6756,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7377 u99 99),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z386,Z4402,Z386,Z386⟩,⟨(R u84 Z1221 84),(R Z5419 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2206,(R Z6843 u28 28),Z2206,Z2206⟩,⟨Z3412,(R Z7592 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z680 78),(R Z4650 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1541 126),Z5590,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),Z6983,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,(R Z7818 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3994 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,(R Z4880 u76 76),Z907,Z907⟩,⟨Z1768,(R Z5841 u112 112),Z1768,Z1768⟩,⟨Z2863,Z7224,Z2863,Z2863⟩⟩,⟨⟨(R u102 Z292 102),Z4292,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1105,Z5328,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3247 127),(R Z7437 u99 99),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z443,Z4447,Z443,Z443⟩,⟨(R u121 Z1280 121),(R (R Z5474 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨Z3449,(R Z7646 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),Z4683,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,(R Z5635 u112 112),Z1582,Z1582⟩,⟨(R u52 Z2623 52),Z7047,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),Z5203,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,⟨Z2913,(R Z7258 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z322 71),(R Z4319 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5357,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z6800,Z2048,Z2048⟩,⟨Z3317,Z7476,Z3317,Z3317⟩⟩,⟨⟨Z503,Z4494,Z503,Z503⟩,⟨(R Z1340 u122 122),(R Z5496 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2408,Z6896,Z2408,Z2408⟩,⟨Z3521,(R Z7713 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),Z4723,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z5680 u112 112),Z1637,Z1637⟩,⟨(R u52 Z2674 52),Z7090,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z5245,Z1028,Z1028⟩,⟨(R Z1894 u38 38),Z6732,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4356 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5395,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z6822 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,(R Z7532 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4616,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1475,Z5554,Z1475,Z1475⟩,⟨(R u46 Z2469 46),Z6931,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3568,(R Z7756 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4792 u76 76) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u1 Z1663 1),Z5703,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2749,(R Z7152 u99 99),Z2749,Z2749⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z4834 u76 76),Z882,Z882⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5824,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2825,Z7201,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4264,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨(R u102 Z1969 102),Z6761,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u108 Z3107 108),Z7385,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4410,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R Z5431 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2213 u44 44),(R Z6849 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,Z7599,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z686 78),(R Z4655 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5594,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u52 Z2576 52),(R Z6995 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3618,(R Z7826 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,(R Z4002 u76 76),Z35,Z35⟩,⟨Z932,(R (R Z4886 u76 76) u112 112),Z932,Z932⟩,⟨Z1776,(R Z5847 u112 112),Z1776,Z1776⟩,⟨(R u127 Z2868 127),Z7232,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4298,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z5337,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6784,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3257 127),(R (R Z7446 u28 28) u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4454,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5478 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6884,Z2332,Z2332⟩,⟨Z3472,(R Z7667 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),Z4688,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),Z5641,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2657,Z7062,Z2657,Z2657⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4194 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R Z5214 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1830 52),Z6717,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2925 u116 116),(R Z7272 u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4335 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5361,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z6807,Z2055,Z2055⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩,⟨⟨Z519,Z4506,Z519,Z519⟩,⟨(R Z1364 u28 28),(R Z5503 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u63 63),Z6903,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3530,Z7722,Z3530,Z3530⟩⟩,⟨⟨Z758,(R Z4776 u76 76),Z758,Z758⟩,⟨Z1641,Z5685,Z1641,Z1641⟩,⟨(R u52 Z2683 52),Z7112,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4232,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1041,Z5252,Z1041,Z1041⟩,⟨(R u102 Z1900 102),(R Z6741 u99 99),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7332,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4362 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,(R Z5400 u112 112),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6829 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3372,(R Z7547 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z621 u14 14),Z4628,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1487,Z5564,Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z6949 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7771,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R Z4796 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),Z5794,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2764,Z7160,Z2764,Z2764⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4807 u76 76) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5800 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z7182,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u84 Z183 84),Z4246,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1051,Z5282,Z1051,Z1051⟩,⟨Z1914,Z6749,Z1914,Z1914⟩,⟨(R u57 Z3032 57),Z7344,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4386,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u20 20),Z5406,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6834,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3380,Z7567,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z629 78),Z4638,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1498 u125 125),Z5572,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2538 121),Z6962,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z7784,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z4843 u76 76),Z897,Z897⟩,⟨(R u106 Z1752 106),Z5830,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2851 u63 63),Z7207,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4280,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1088,Z5310,Z1088,Z1088⟩,⟨(R (R u102 Z1976 102) u110 110),Z6768,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z3208 126),(R Z7413 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4422,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5445 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2225 108),Z6858,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3434,Z7618,Z3434,Z3434⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4666 u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1564,Z5622,Z1564,Z1564⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7016 u99 99),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4024 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z4892 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R u52 Z2885 52),(R Z7248 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,Z5347,Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z6790,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7455,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4478,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1317,(R Z5485 u91 91),Z1317,Z1317⟩,⟨(R (R Z2345 u110 110) u125 125),Z6889,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7677,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),Z4700,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5672,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7075 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4200,Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),Z5229,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1857,Z6722,Z1857,Z1857⟩,⟨(R Z2930 u116 116),Z7280,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4346 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5387,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2069 102),Z6812,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3333,Z7506,Z3333,Z3333⟩⟩,⟨⟨Z547,Z4599,Z547,Z547⟩,⟨(R (R Z1443 u76 76) u91 91),Z5523,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u127 Z2443 127),Z6911,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3547,(R Z7742 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z778,(R Z4781 u76 76),Z778,Z778⟩,⟨Z1650,Z5693,Z1650,Z1650⟩,⟨Z2719,(R (R Z7130 u28 28) u99 99),Z2719,Z2719⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4820 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨(R u126 Z2807 126),(R Z7192 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4255 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z5288,Z1060,Z1060⟩,⟨(R u102 Z1954 102),Z6753,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3046 121),Z7364,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4398,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,Z5412,Z1217,Z1217⟩,⟨Z2189,(R Z6840 u28 28),Z2189,Z2189⟩,⟨Z3386,(R Z7588 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z644,Z4643,Z644,Z644⟩,⟨(R u126 Z1535 126),Z5582,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z6973,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7800 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3986 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z4847 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5838 u112 112),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2859 127),Z7218,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4288 u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5322 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6772 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3244 127),Z7418,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4438,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5451 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2276 108),(R Z6864 u99 99),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3445,(R Z7636 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4675,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1578 u63 63),Z5630,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u52 Z2616 52),Z7024,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R Z4901 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨Z2907,(R Z7252 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z319 71),(R Z4315 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,Z5354,Z1128,Z1128⟩,⟨Z2036,(R Z6796 u28 28),Z2036,Z2036⟩,⟨(R u126 Z3301 126),(R Z7469 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z497,Z4490,Z497,Z497⟩,⟨(R Z1336 u122 122),(R (R Z5491 u91 91) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2402,Z6893,Z2402,Z2402⟩,⟨Z3506,Z7699,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),Z4714,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,Z5676,Z1633,Z1633⟩,⟨(R u52 Z2669 52),Z7083,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4207,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5240 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,Z6728,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7308,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4351 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5392,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4604,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5528,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),Z6921,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3563,(R (R Z7751 u28 28) u99 99),Z3563,Z3563⟩⟩,⟨⟨Z783,(R Z4786 u76 76),Z783,Z783⟩,⟨Z1655,Z5699,Z1655,Z1655⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7145 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z4824 u76 76),Z864,Z864⟩,⟨(R u102 Z1739 102),(R Z5820 u112 112),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7196,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4260,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5294 u112 112),Z1072,Z1072⟩,⟨(R u102 Z1962 102),(R Z6757 u99 99),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z3058 121),(R Z7378 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨Z1222,(R (R Z5424 u91 91) u112 112),Z1222,Z1222⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,⟨Z3413,(R Z7594 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z681 78),(R Z4651 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5591 u112 112),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2556,(R Z6985 u99 99),Z2556,Z2556⟩,⟨Z3615,(R Z7820 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3996 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R Z4881 u76 76),Z915,Z915⟩,⟨Z1770,(R Z5843 u112 112),Z1770,Z1770⟩,⟨Z2864,Z7226,Z2864,Z2864⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4294,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1107,(R Z5333 u112 112),Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z6781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3254 127),Z7438,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z454,Z4450,Z454,Z454⟩,⟨(R Z1282 u91 91),(R Z5475 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2304 46),Z6871,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3469,(R Z7653 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z4684,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1583 127),(R Z5636 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2629,Z7048,Z2629,Z2629⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),Z5204,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1824 52),Z6714,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2914,Z7259,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z324 71),(R Z4320 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5358,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z6803,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3318,Z7478,Z3318,Z3318⟩⟩,⟨⟨Z509,Z4496,Z509,Z509⟩,⟨Z1355,(R Z5497 u91 91),Z1355,Z1355⟩,⟨Z2412,Z6898,Z2412,Z2412⟩,⟨Z3522,(R Z7717 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),Z4724,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,Z5681,Z1638,Z1638⟩,⟨(R u52 Z2677 52),Z7101,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3776⟩⟩,⟨⟨⟨Z141,(R Z4227 u112 112),Z141,Z141⟩,⟨Z1030,Z5249,Z1030,Z1030⟩,⟨(R Z1895 u38 38),Z6735,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2961 121),Z7320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4358 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5397 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6823,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨Z599,Z4625,Z599,Z599⟩,⟨Z1481,Z5560,Z1481,Z1481⟩,⟨(R (R Z2479 u44 44) u64 64),Z6933,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3569,(R Z7758 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z4793 u76 76),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5705,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,(R Z7153 u99 99),Z2757,Z2757⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R Z4835 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1744 102),Z5825,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2826,Z7202,Z2826,Z2826⟩⟩,⟨⟨Z247,Z4266,Z247,Z247⟩,⟨Z1076,Z5300,Z1076,Z1076⟩,⟨(R (R u102 Z1971 102) u110 110),Z6763,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u108 Z3116 108),Z7387,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4411,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5435 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2214 u44 44),Z6850,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,(R Z7605 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z689 78),(R Z4660 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,Z5595,Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7002 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,(R Z7831 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4004 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R (R Z4887 u76 76) u112 112),Z935,Z935⟩,⟨Z1777,(R Z5848 u112 112),Z1777,Z1777⟩,⟨(R u127 Z2869 127),(R Z7238 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4300,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,Z5338,Z1116,Z1116⟩,⟨(R u71 Z2007 71),Z6785,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7447 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u78 Z472 78),Z4458,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5479 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,⟨Z3473,(R Z7668 u99 99),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z720 7),Z4695,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1595 127),Z5645,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2660 u99 99) u116 116),Z7063,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4195 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R (R Z5215 u91 91) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z6718,Z1831,Z1831⟩,⟨(R Z2926 u116 116),(R Z7273 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4338 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5383 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2056 u38 38),(R Z6808 u28 28),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3322,Z7501,Z3322,Z3322⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4508,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1365 u28 28),(R Z5504 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2427 u63 63),Z6905,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3531,(R (R Z7734 u28 28) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z765,(R (R Z4777 u76 76) u112 112),Z765,Z765⟩,⟨Z1642,(R Z5687 u112 112),Z1642,Z1642⟩,⟨(R u52 (R Z2688 u20 20) 52),Z7113,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z3783⟩⟩,⟨⟨⟨Z163,Z4235,Z163,Z163⟩,⟨Z1044,Z5255,Z1044,Z1044⟩,⟨(R u102 Z1902 102),Z6742,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3018,Z7334,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R Z4363 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5401 u112 112),Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z6830,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,(R Z7551 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z623 u14 14),Z4630,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1490,(R Z5566 u112 112),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6950,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7776 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z825 1),(R Z4797 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),(R Z5796 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2766 u125 125),Z7162,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4814 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5802,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2800 126),Z7188,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u84 Z186 84),Z4247,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1054,(R Z5285 u112 112),Z1054,Z1054⟩,⟨Z1923,Z6750,Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z7347,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4391,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),Z5408,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6836,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3382,Z7569,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z631 78),Z4640,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1499 u125 125),Z5574,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),(R Z6964 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7786,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z4844 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1753 106),Z5832,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2852,(R Z7208 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4282,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5315 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R Z6769 u28 28),Z1977,Z1977⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7415,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4424,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5446 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u99 99),Z6860,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4667 u112 112),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1565,Z5626,Z1565,Z1565⟩,⟨(R Z2611 u122 122),(R Z7017 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4026 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z4894 u76 76),Z943,Z943⟩,⟨Z1789,Z5857,Z1789,Z1789⟩,⟨Z2888,(R Z7249 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),Z4307,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1125,Z5348,Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z6793,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7461 u99 99),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4480,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1325,(R Z5486 u91 91),Z1325,Z1325⟩,⟨(R (R Z2346 u110 110) u125 125),Z6890,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,(R (R Z7690 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5673 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u99 99),Z7076,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5232,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1859 108),(R Z6724 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2941 57),Z7282,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4347 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5388,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2072 102),Z6813,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z548,Z4600,Z548,Z548⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨(R u127 Z2444 127),Z6918,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3548,(R Z7743 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z779 u14 14),(R Z4782 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1651,Z5694,Z1651,Z1651⟩,⟨Z2735,(R Z7131 u28 28),Z2735,Z2735⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4821 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5812,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 Z2809 126),Z7193,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4256 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,Z5289,Z1064,Z1064⟩,⟨(R u102 Z1956 102),(R Z6754 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z3047 121),(R Z7370 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4399,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1219 84),Z5413,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2200,(R (R Z6841 u28 28) u99 99),Z2200,Z2200⟩,⟨Z3388,(R (R Z7590 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z651,Z4644,Z651,Z651⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5584,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u121 Z2548 121),(R Z6975 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7802 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3988 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z4871 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1757 102),(R Z5839 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2860 127),(R Z7220 u99 99),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4290,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1103,(R Z5324 u91 91),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6773,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3245 127),(R Z7427 u99 99),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z436,(R Z4443 u112 112),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5452 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6866 u99 99),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3446,Z7637,Z3446,Z3446⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨(R Z1579 u63 63),(R Z5632 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u52 Z2619 52),Z7042,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z5196,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,Z5866,Z1819,Z1819⟩,⟨Z2908,(R Z7254 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z320 71),(R Z4316 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5355,Z1129,Z1129⟩,⟨Z2038,Z6797,Z2038,Z2038⟩,⟨(R u126 Z3303 126),(R Z7473 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,Z4491,Z499,Z499⟩,⟨(R Z1337 u122 122),(R (R Z5492 u91 91) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2403,(R Z6894 u99 99),Z2403,Z2403⟩,⟨Z3517,Z7706,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),Z4715,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,Z5677,Z1634,Z1634⟩,⟨(R u52 Z2671 52),Z7084,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4218,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨Z1885,Z6730,Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z7309,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4352 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5393,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z6819 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,(R (R Z7524 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4610,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5529,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z6925 u99 99),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3564,(R (R Z7753 u28 28) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z787 78),(R Z4787 u76 76),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1656,Z5700,Z1656,Z1656⟩,⟨(R (R Z2744 u54 54) u61 61),Z7146,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R Z4826 u76 76),Z869,Z869⟩,⟨(R u106 Z1740 106),(R Z5821 u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2816 126),Z7197,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4262,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R Z5295 u112 112),Z1073,Z1073⟩,⟨(R u102 Z1963 102),Z6758,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3071,(R Z7382 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),Z4404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R Z5425 u91 91),Z1223,Z1223⟩,⟨(R Z2210 u44 44),(R Z6847 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3415,(R Z7596 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z683 78),(R Z4652 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1544 126),Z5592,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,⟨Z3616,(R Z7822 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3998 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4883 u76 76) u112 112),Z917,Z917⟩,⟨Z1771,(R Z5844 u112 112),Z1771,Z1771⟩,⟨(R u127 Z2865 127),Z7227,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4295,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,Z5334,Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z6782,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3255 127),(R Z7444 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4451,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5476 u91 91),Z1288,Z1288⟩,⟨Z2308,Z6873,Z2308,Z2308⟩,⟨Z3470,Z7654,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1588 127),Z5638,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2632,Z7050,Z2632,Z2632⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4190,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z5206,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z6715,Z1825,Z1825⟩,⟨Z2920,(R Z7265 u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z325 71),(R Z4322 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5359,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),Z6805,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3319,Z7489,Z3319,Z3319⟩⟩,⟨⟨Z514,Z4502,Z514,Z514⟩,⟨Z1358,(R Z5500 u91 91),Z1358,Z1358⟩,⟨Z2423,Z6900,Z2423,Z2423⟩,⟨Z3524,Z7718,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R Z4768 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,Z5682,Z1639,Z1639⟩,⟨(R u52 Z2678 52),Z7102,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3778⟩⟩,⟨⟨⟨Z156,(R Z4228 u112 112),Z156,Z156⟩,⟨Z1032,Z5250,Z1032,Z1032⟩,⟨Z1897,Z6737,Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z7323,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4359 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5398 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6824,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3357,Z7540,Z3357,Z3357⟩⟩,⟨⟨Z615,Z4626,Z615,Z615⟩,⟨Z1484,Z5561,Z1484,Z1484⟩,⟨Z2507,(R Z6939 u99 99),Z2507,Z2507⟩,⟨Z3570,(R Z7769 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R Z4794 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5790,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2758,(R Z7157 u99 99),Z2758,Z2758⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R Z4836 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5826,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2831,Z7203,Z2831,Z2831⟩⟩,⟨⟨(R Z268 u14 14),Z4267,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R (R u102 Z1972 102) u110 110),Z6765,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7401 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4412,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R (R Z5436 u91 91) u112 112),Z1228,Z1228⟩,⟨(R u108 Z2219 108),Z6851,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3425,Z7606,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z690 78),(R Z4662 u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1554,Z5596,Z1554,Z1554⟩,⟨Z2596,Z7003,Z2596,Z2596⟩,⟨Z3620,Z7834,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4889 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R Z5850 u112 112),Z1779,Z1779⟩,⟨Z2874,Z7239,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z309 7),Z4302,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,Z5340,Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z6786 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7448 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4462,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5482 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z6886,Z2336,Z2336⟩,⟨Z3489,(R Z7672 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),Z4696,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u91 91),Z5647,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2661 u116 116),Z7069,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4196 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R Z5216 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1834 52),Z6719,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2927 u116 116),(R Z7275 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4340 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2057 102),Z6809,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3323,(R Z7502 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z541 u76 76),Z4590,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5506 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2438,Z6906,Z2438,Z2438⟩,⟨Z3534,(R Z7735 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z775,(R Z4778 u76 76),Z775,Z775⟩,⟨Z1643,(R Z5688 u112 112),Z1643,Z1643⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7122,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4236,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,Z5256,Z1046,Z1046⟩,⟨(R u102 Z1903 102),Z6743,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4364 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5403,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),Z6831,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨Z625,Z4631,Z625,Z625⟩,⟨(R Z1495 u125 125),(R Z5567 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2524 57),(R Z6952 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,(R Z7777 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4799 u76 76) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1678 1),(R Z5797 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2767 u125 125),Z7164,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4817 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5805,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2803 126),Z7189,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z189 u76 76),Z4248,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1056,Z5286,Z1056,Z1056⟩,⟨(R u102 Z1951 102),Z6751,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3034 57),(R Z7356 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z5409,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6838,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3384,Z7572,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z632 78),Z4641,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1530 126),Z5575,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6965,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7797 u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3982 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4845 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z5833,Z1754,Z1754⟩,⟨(R u127 Z2853 127),Z7209,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u78 Z287 78),Z4283,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5320 u91 91) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6770,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3242 127),(R Z7416 u99 99),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4434,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5447 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6862,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3441,Z7622,Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4668 u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1574,Z5627,Z1574,Z1574⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7021 u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4028 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z944 84),(R Z4898 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,Z5858,Z1790,Z1790⟩,⟨(R u52 Z2897 52),(R (R Z7250 u28 28) u99 99),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,Z5349,Z1126,Z1126⟩,⟨Z2030,Z6794,Z2030,Z2030⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7462,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u106 Z486 106),Z4482,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1326,(R (R Z5488 u91 91) u112 112),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6891 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3503,(R Z7691 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5674,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u52 Z2667 52),Z7077,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5235,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z1862 108),Z6725,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2946 57),Z7295,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R Z4348 u91 91),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5390 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u112 112),Z6815,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨Z551,Z4602,Z551,Z551⟩,⟨Z1461,(R Z5525 u112 112),Z1461,Z1461⟩,⟨(R u127 Z2446 127),Z6919,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3550,(R (R Z7748 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4784 u76 76) u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1652,Z5695,Z1652,Z1652⟩,⟨(R (R Z2740 u54 54) u61 61),Z7139,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4822 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u38 38),Z5814,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7194,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4258,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,Z5290,Z1067,Z1067⟩,⟨(R u102 Z1957 102),Z6755,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7371,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4400,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),Z5415,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2204,(R Z6842 u28 28),Z2204,Z2204⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z679 78),(R Z4649 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1539 126),Z5589,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2550 121),Z6976,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3990 u76 76) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z4877 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1758 106),(R Z5840 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 Z2862 127),Z7221,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4291,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1104,(R Z5325 u91 91),Z1104,Z1104⟩,⟨(R u7 Z1990 7),Z6774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3246 127),Z7428,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z440,Z4446,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5473 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R Z6868 u99 99),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3447,(R (R Z7645 u28 28) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z4678,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,(R Z5634 u112 112),Z1581,Z1581⟩,⟨(R u52 Z2620 52),(R Z7043 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4038 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z5201 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1821 52),Z5869,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2912,(R Z7256 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z321 71),(R Z4318 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5356 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R Z6799 u99 99),Z2047,Z2047⟩,⟨(R u126 Z3305 126),Z7474,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z500,Z4492,Z500,Z500⟩,⟨(R Z1339 u122 122),(R Z5494 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2406,Z6895,Z2406,Z2406⟩,⟨Z3519,(R Z7712 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),Z4716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,Z5678,Z1635,Z1635⟩,⟨(R u52 Z2672 52),Z7089,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4222,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5244,Z1025,Z1025⟩,⟨(R Z1893 u38 38),Z6731,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2956 121),(R Z7310 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4354 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5394,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z6820,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R Z7525 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4614,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5530,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z6926,Z2463,Z2463⟩,⟨Z3566,(R Z7754 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z798 78),(R Z4791 u76 76),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1659,Z5702,Z1659,Z1659⟩,⟨Z2748,Z7147,Z2748,Z2748⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z4832 u76 76),Z881,Z881⟩,⟨Z1741,Z5823,Z1741,Z1741⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7199,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4263,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z5296 u112 112),Z1074,Z1074⟩,⟨(R u102 Z1966 102),Z6759,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7383,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R Z5428 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2212 u44 44),Z6848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3417,(R Z7598 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z684 78),(R Z4654 u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5593,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u52 Z2564 52),(R (R Z6994 u28 28) u99 99),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3617,(R Z7824 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4000 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R (R Z4885 u76 76) u112 112),Z928,Z928⟩,⟨Z1773,(R Z5845 u112 112),Z1773,Z1773⟩,⟨(R u127 Z2866 127),(R Z7231 u99 99),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4296,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,Z5335,Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R Z6783 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3256 127),(R Z7445 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4452,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1296,(R Z5477 u91 91),Z1296,Z1296⟩,⟨Z2310,Z6875,Z2310,Z2310⟩,⟨Z3471,Z7661,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),Z4687,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1589 127),Z5640,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2652,(R Z7061 u99 99),Z2652,Z2652⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4191,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R Z5210 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1828 52),Z6716,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2924,Z7266,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z326 71),(R Z4334 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5360,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),Z6806,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨Z515,Z4504,Z515,Z515⟩,⟨(R Z1363 u28 28),(R Z5501 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u63 63),Z6902,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3528,Z7720,Z3528,Z3528⟩⟩,⟨⟨Z754,(R Z4772 u76 76),Z754,Z754⟩,⟨Z1640,Z5684,Z1640,Z1640⟩,⟨(R u52 Z2680 52),Z7107,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3780⟩⟩,⟨⟨⟨Z159,Z4231,Z159,Z159⟩,⟨Z1038,(R Z5251 u112 112),Z1038,Z1038⟩,⟨(R u102 Z1899 102),(R Z6738 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2963 121),Z7326,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4360 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5399 u112 112),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6826,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3359,(R Z7546 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u14 14),Z4627,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1485,Z5563,Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6940,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7770,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4795 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5793,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,Z7158,Z2761,Z2761⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3915 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R Z4841 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1750 102),Z5828,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2848,Z7204,Z2848,Z2848⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4268,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1079,Z5304,Z1079,Z1079⟩,⟨(R (R u102 Z1974 102) u110 110),Z6766,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z3201 126),Z7405,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4415,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R Z5440 u91 91),Z1232,Z1232⟩,⟨(R u108 Z2221 108),(R Z6856 u99 99),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3427,(R Z7612 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z692 78),(R Z4663 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1558,Z5619,Z1558,Z1558⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7009 u99 99),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3633,Z7841,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z4890 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,Z5853,Z1782,Z1782⟩,⟨Z2878,(R Z7241 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z312 7),Z4303,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1121,(R Z5345 u112 112),Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6787,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7450 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u106 Z476 106),Z4463,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5483 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6887,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),Z4698,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5648,Z1606,Z1606⟩,⟨(R (R Z2662 u99 99) u116 116),Z7071,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4198,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),(R Z5219 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1837 52),Z6720,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2928,(R Z7277 u99 99),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4342 u91 91) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5385,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2059 102),Z6810,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3326,Z7503,Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4594 u112 112),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u84 Z1435 84),Z5509,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2439 127),(R Z6907 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3545,(R Z7740 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z776,(R Z4779 u76 76),Z776,Z776⟩,⟨Z1644,(R Z5690 u112 112),Z1644,Z1644⟩,⟨(R u52 (R Z2690 u20 20) 52),Z7123,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3795⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4240,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1047,(R Z5278 u112 112),Z1047,Z1047⟩,⟨(R u102 Z1905 102),Z6745,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3021 57),Z7338,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4374,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5404,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),(R Z6832 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7554,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z626 78),Z4634,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1496 u125 125),(R Z5569 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2525 57),Z6953,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,(R Z7781 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4801 u76 76) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5798 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2769 u125 125),Z7166,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33854 ok33854)
