import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s42202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 8191291221909447508030) (lf 90117)) (node (lf 10773348927599370608644) (lf 7896071240443822080028) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217821735768159698950) (lf 1035933474525855808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574767) (lf 1130514569895690302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11610988677) (lf 98964502642699) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511117) (lf 8412580083304722071596) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 9150621006130030886998) (lf 6376005711) (lf 6376005711)) (node (lf 8121147481) (lf 855758701897170952) (lf 8121147481) (lf 8121147481))) (node (node (lf 14429659287) (lf 1117024657037197323) (lf 14429659287) (lf 14429659287)) (node (lf 11437260579116744491030) (lf 8855337974269622157364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769369) (lf 1130488177992351752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277077) (lf 828753600967917590) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 8855337958876459368472) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187619047604256) (lf 963870384271835190) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 137999044771866) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 909828290805055524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597573) (lf 864774695634010123) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 900805695837372444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9150548940839411433544) (lf 44535120453641) (lf 44535120453641)) (node (lf 7583965233) (lf 1130525565817438282) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288604689) (lf 1035933474257109003) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 15101206729) (lf 1026940570264436826) (lf 15101206729) (lf 15101206729)) (node (lf 69826438225983) (lf 828744804203675660) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 6641602569237720039448) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639157) (lf 9150566944242804670516) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 1130491476795719692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 999881586957287446) (lf 3211553) (lf 3211553))) (node (node (lf 1826967) (lf 981868290106933272) (lf 1826967) (lf 1826967)) (node (lf 9445602264933595545776) (lf 8855464076158700388406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927751) (lf 1130494776941264932) (lf 7449927751) (lf 7449927751)) (node (lf 3260747) (lf 8781505954281794551846) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 1008892085552283676) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 1026930673317609544) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 666607517547266056) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1117010363385823243) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 1026915281496997932) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 8781415867995595816972) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 8412526029114077249560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 1035926878798266420) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364418639) (lf 1130496974890811412) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 999900282681540634) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972785569808) (lf 1116976278525526040) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161600707) (lf 8412616123096857378880) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1130514568285077542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 101166881636400) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987273641295879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1409195) (lf 1116978477951549468) (lf 1409195) (lf 1409195)) (node (lf 14698504387) (lf 8486484176279750525014) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 6494019600652427411464) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 1117015860944044039) (lf 12147957909) (lf 12147957909)) (node (lf 1387137825643986964) (lf 8855256909476329340980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215052822) (lf 9150666049822886068324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 2214830107) (lf 7379562404179991855128) (lf 2214830107) (lf 2214830107)) (node (lf 864795044384964764) (lf 7896107283534492270646) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332287299617) (lf 1130514567211335702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473719) (lf 1071957877122252832) (lf 3473719) (lf 3473719))) (node (node (lf 11208532131) (lf 8412526031313100505116) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 8486484164185122619456) (lf 13490495621) (lf 13490495621)) (node (lf 1630361895557480490) (lf 1130507971886301232) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342697) (lf 114361558040656) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 7674737355146901635140) (lf 155655)) (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 117661167575234) (lf 1080969471202246720) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826438324271) (lf 1130534361105285182) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 139271) (lf 1008906378532012043) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 7896107278036934131756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1080981566769725526) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477880) (lf 7674728314962298044424) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429905047) (lf 6346382606463792283672) (lf 14429905047) (lf 14429905047)) (node (lf 11437512784544503480342) (lf 8265105214304626065460) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987383320) (lf 1130496974085505032) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227927) (lf 792716003695263766) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228692) (lf 8265105198911463276568) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 981884781439172662) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 8781505953182282924068) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106663500726404) (lf 1026904284635267083) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282290339) (lf 8486466129995403804700) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 8486484168583169130568) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507191877809) (lf 138003608223832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 1116998268757737483) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 981879283881033772) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430984) (lf 1035947769519194202) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249018097) (lf 7010456379322219577356) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573015638421438472) (lf 7895981166252251250712) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288719513) (lf 1008905279691817012) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126020317460381850) (lf 1130500272888872972) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178789) (lf 828753601236353050) (lf 3178789) (lf 3178789))) (node (node (lf 35736342732825) (lf 8855446045267516456984) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602263833815416992) (lf 8855473083357955145782) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526599) (lf 1130507971080994852) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 828759099868315690) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 8486529180390187106332) (lf 101166882275492) (lf 101166882275492)) (node (lf 936859236700815496) (lf 1035937872572366920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 6493929528659879837704) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 1026940568519524359) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 1035922480751755308) (lf 434227) (lf 434227)) (node (lf 1720468) (lf 1117015860944126048) (lf 1720468) (lf 1720468)) (node (lf 3318163) (lf 891813890684928012) (lf 3318163) (lf 3318163))) (node (node (lf 1946378259) (lf 9150395792063801491480) (lf 1946378259) (lf 1946378259)) (node (lf 4228210715) (lf 9150666023434607001652) (lf 4228210715) (lf 4228210715)) (node (lf 123710025195735) (lf 1130525562193559572) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 936833390794637338) (lf 3244337) (lf 3244337))) (node (node (lf 12953329817) (lf 1116976278928293912) (lf 12953329817) (lf 12953329817)) (node (lf 8338874188302428700867) (lf 9150485886046581620800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098343) (lf 1130534359494672422) (lf 8121098343) (lf 8121098343)) (node (lf 3244383) (lf 891817192172601406) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13490004101) (lf 864790088797028363) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 810742498040643628) (lf 26941055131685) (lf 26941055131685)) (node (lf 13624713357) (lf 981902374967394390) (lf 13624713357) (lf 13624713357)) (node (lf 8523800663) (lf 8781415865796572561416) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641530511650192507012) (lf 125351439925259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 8043645206227906461748) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 1117019159479009382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 828753600833699860) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 8412580072309605793816) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358271) (lf 8486403093894271664182) (lf 8523358271) (lf 8523358271)) (node (lf 141302345375905) (lf 1130534358420930582) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 855771896036704288) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 9150395794262824747036) (lf 11476983971) (lf 11476983971)) (node (lf 1613957) (lf 981890280339488832) (lf 1613957) (lf 1613957)) (node (lf 16175177901) (lf 1130517867491098672) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 130854232637528) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 8191291226307494019142) (lf 286731)) (node (lf 12148056197) (lf 864776898818342940) (lf 12148056197) (lf 12148056197)) (node (lf 126458200121538) (lf 1080969472141819968) (lf 126458200121538) (lf 126458200121538)) (node (lf 16108085478) (lf 1130534361507938372) (lf 16108085478) (lf 16108085478))) (node (node (lf 9961593105863934033926) (lf 1116992771199516683) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3288719403) (lf 8486403088396713525292) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1008926170412744794) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 8191246156226359771144) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 8043483061248158040088) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 8855401024664405458996) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087579) (lf 1130512367248523272) (lf 6376087579) (lf 6376087579)) (node (lf 3408153) (lf 101165136805910) (lf 3408153) (lf 3408153))) (node (node (lf 1319067) (lf 8855401009271242670104) (lf 1319067) (lf 1319067)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 1130507970812559392) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 882806693175001126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 83571339624459) (lf 2483101701) (lf 2483101701)) (node (lf 126456052375714) (lf 8265123215508996046876) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166948361) (lf 981894678385999944) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011731837104) (lf 6272523563778688778248) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5570256915) (lf 1008916274136809479) (lf 5570256915) (lf 5570256915)) (node (lf 11216124835161333678124) (lf 8486511174787770613804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839151123) (lf 9150666044325327929434) (lf 5839151123) (lf 5839151123)) (node (lf 17248952513) (lf 828752500785184780) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954929289) (lf 774702705905336344) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 8486529193584326639668) (lf 136901614297241) (lf 136901614297241)) (node (lf 191321466421276) (lf 1130514566540247052) (lf 191321466421276) (lf 191321466421276)) (node (lf 3260711) (lf 7010528444612839030810) (lf 3260711) (lf 3260711))) (node (node (lf 35736342700049) (lf 1026904285038542872) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033746499) (lf 1116992771199942710) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1130525563267301412) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 999900283755282474) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 13221666949) (lf 13221666949)) (node (lf 101166882259080) (lf 1026906485403975708) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362699776136) (lf 1080973869248757832) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056403) (lf 7010483398720960593928) (lf 2056403) (lf 2056403))) (node (node (lf 10268876947) (lf 1117012562409111559) (lf 10268876947) (lf 10268876947)) (node (lf 12148170915) (lf 9150666019036560490540) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1117015861346893920) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 10404368996933625331722) (lf 7896026202248525037592) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 172627486654490) (lf 7896071254737473241142) (lf 172627486654490) (lf 172627486654490)) (node (lf 123160269373654) (lf 1130493676490096662) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391797) (lf 765699903489130528) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938201) (lf 8412490002516081475612) (lf 123705863938201) (lf 123705863938201)) (node (lf 1459221259681832964) (lf 8412679173491640680512) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7584129097) (lf 1130511270018580522) (lf 7584129097) (lf 7584129097)) (node (lf 3408225) (lf 999903583229689918) (lf 3408225) (lf 3408225)))) (node (node (node (lf 221195) (lf 1008905279020367879) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 8043600165833586163756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906513037) (lf 9150593984532266614870) (lf 15906513037) (lf 15906513037)) (node (lf 7986667575) (lf 882806691161735176) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 125352782102539) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163571348) (lf 864790091615698996) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287348809) (lf 1117019159881777254) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 891794095985967124) (lf 3211535) (lf 3211535))) (node (node (lf 10477894764999764770828) (lf 9150449835259330035736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8523341879) (lf 900819989488533558) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564843680) (lf 1130496975293464602) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162431) (lf 891800693055733792) (lf 3162431) (lf 3162431))) (node (node (lf 15235113123) (lf 8043600157037493141532) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 8855446067257749012544) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 138001998348358) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 882809986475393086) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 999913472794493008) (lf 548899)) (node (lf 125905692565637) (lf 8412616103305648078876) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 8412679177889687191624) (lf 4899528773) (lf 4899528773)) (node (lf 1974385) (lf 1130525565549002822) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 981890277923356679) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 900814491930394668) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 8486529214475047567450) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105581) (lf 5682272791614206427148) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346057) (lf 702645111867277336) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 8412697181293080428596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 1130525561388253192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 8191210135125922136086) (lf 3244315) (lf 3244315))) (node (node (lf 1269911) (lf 8412697165899917639704) (lf 1269911) (lf 1269911)) (node (lf 106115288670369) (lf 9150593966940080570422) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909249589412) (lf 1130517866417356832) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342663) (lf 101166210547750) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 963856087935844363) (lf 4630618117) (lf 4630618117)) (node (lf 12416589991) (lf 9150566931048665137180) (lf 12416589991) (lf 12416589991)) (node (lf 5436416009) (lf 8855446071655795523656) (lf 5436416009) (lf 5436416009)) (node (lf 1153054011597390000) (lf 5903624711100845686792) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 8486529189186280128556) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728659) (lf 1026943867457142880) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 7010528436916257636364) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349897) (lf 7379508360984463310872) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 1026919679543509044) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 1130488178797658132) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 8781415875692177211418) (lf 3260715) (lf 3260715))) (node (node (lf 10625612834976674545680) (lf 8855473066865280729112) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 13624713411) (lf 1116992771602710582) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 138001058676774) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227993) (lf 8191210146121038413866) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 7181017131) (lf 1080949679992946716) (lf 7181017131) (lf 7181017131)) (node (lf 12175256455500754599946) (lf 1080973870188331080) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 1026943867054456843) (lf 99516339658901) (lf 99516339658901)) (node (lf 819754100241744018) (lf 8043600170231632674868) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641372183) (lf 1035953267077333092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 999876089399148556) (lf 3178761) (lf 3178761))) (node (node (lf 119857237680274) (lf 819738702179123224) (lf 119857237680274) (lf 119857237680274)) (node (lf 12953559197) (lf 8486367065097252634678) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 138001058545686) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 891813892027105312) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 7379508363183486566428) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 9150548936441364922432) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 138000118513706) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 107764488273988) (lf 3391845) (lf 3391845)))) (node (node (node (lf 80999653353768227677749252) (lf 98963160465415) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 819749698637578284) (lf 97318390292645) (lf 97318390292645)) (node (lf 129755929673868) (lf 9150611998930776129622) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577781975) (lf 1071957875511640072) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238889312262) (lf 126452293746699) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1499191) (lf 8265042163909842763828) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1117024657439916144) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 6272631657866327261206) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 8265042148516679974936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575607) (lf 8486466144289054965814) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 765702102512386084) (lf 3375425) (lf 3375425))) (node (node (lf 55528894275619) (lf 8855256896282189807644) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 1026926275271098432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 138003608961118) (lf 62129856929839) (lf 62129856929839)) (node (lf 3539315) (lf 8781541996272953114686) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 8781587032269226901566) (lf 155653)) (node (lf 11611185315) (lf 8043645193033766928412) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 8855473088855513284672) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 1130517868430622782) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11611119757) (lf 864791188308672523) (lf 11611119757) (lf 11611119757)) (node (lf 130304007577741) (lf 864785693569187884) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1035945570495938646) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 8191210127429340741640) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118209782161559) (lf 131949851967499) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 9150485879449511854132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 1130491476527284232) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326229) (lf 7305658333195195957270) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 9150485864056349065240) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 8265123229802647207990) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1130525562596212762) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 900803493189844999) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8043744272225569259548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286983) (lf 963880279876485192) (lf 5973286983) (lf 5973286983)) (node (lf 132507192107217) (lf 1130534361910591562) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5436088337) (lf 105560230330375) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 963864886713696300) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 1035947768177016922) (lf 16174948553) (lf 16174948553)) (node (lf 1720444884563640414) (lf 7453160222693544607756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573015638421454868) (lf 6715389545532692463640) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107974297) (lf 981883683269722164) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331868874) (lf 1130493675819008012) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244321) (lf 1071939182068957206) (lf 3244321) (lf 3244321))) (node (node (lf 1827007) (lf 8412724187497681911832) (lf 1827007) (lf 1827007)) (node (lf 9445602264933595545760) (lf 9150611981338590085174) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927719) (lf 1130496975964553252) (lf 7449927719) (lf 7449927719)) (node (lf 3342667) (lf 891803991590617126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 85769020735499) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 8855446047466539712540) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 8855464086054305038408) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 8191020976244990836744) (lf 679987) (lf 679987))) (node (node (lf 29138736029715) (lf 117656200593419) (lf 29138736029715) (lf 29138736029715)) (node (lf 131954281685164) (lf 1035922479409578028) (lf 131954281685164) (lf 131954281685164)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 828759097855049740) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635278472) (lf 8486313005409049673752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1080962874132480052) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756520526) (lf 1130500273425743892) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3522861) (lf 7453340374375221149722) (lf 3522861) (lf 3522861))) (node (node (lf 10805813401) (lf 83571340296216) (lf 10805813401) (lf 10805813401)) (node (lf 15235342531) (lf 8486403099391829803072) (lf 15235342531) (lf 15235342531)) (node (lf 7584145509) (lf 1130517866820010022) (lf 7584145509) (lf 7584145509)) (node (lf 3490139) (lf 936845485422542896) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 1116987273641295883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544125602) (lf 7379508371979579588652) (lf 11544125602) (lf 11544125602)) (node (lf 14631395522) (lf 981902373625217110) (lf 14631395522) (lf 14631395522)) (node (lf 8121147479) (lf 828755799051681800) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1117015860944044043) (lf 10537312389) (lf 10537312389)) (node (lf 169328347742228) (lf 9150404814656219037748) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976533143) (lf 1080989263351119972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 693635712381304852) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 7896071238244798824472) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8043681236124437119030) (lf 1564735) (lf 1564735)) (node (lf 12986944728738332016672) (lf 1130517865746268182) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 7231979448788838760480) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 8486313007608072929308) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 981890278997311552) (lf 15369576645) (lf 15369576645)) (node (lf 13355938164155175485482) (lf 1130511270421233712) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359083) (lf 999913478834339920) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 891820484265033796) (lf 286727)) (node (lf 12148121765) (lf 864776897476165660) (lf 12148121765) (lf 12148121765)) (node (lf 126457260597442) (lf 1116998268758081600) (lf 126457260597442) (lf 126457260597442)) (node (lf 69826438291535) (lf 1130512371275055172) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 1026920777309929483) (lf 385035) (lf 385035)) (node (lf 8707709976289488486540) (lf 8043681230626878980140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1117010363788755030) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477880) (lf 882780299661443080) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 963870386017198226) (lf 6641530511643681980440) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091751) (lf 8412679166894570913844) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1130500272620437512) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 855785094336987158) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 8412679151501408124952) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421857) (lf 8855419040162426601526) (lf 106115691421857) (lf 106115691421857)) (node (lf 1035953273856082082) (lf 1130496975696117792) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260741) (lf 828755801064947750) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 1035911484024225803) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8855401011470265925660) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 981894677043822664) (lf 5436416069) (lf 5436416069)) (node (lf 132507057660081) (lf 138004682096728) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 105561572507659) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 9150566939844758159404) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 1080983764853407834) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954929301) (lf 8043555118842196099096) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184567) (lf 8855446060660679245876) (lf 136902151184567) (lf 136902151184567)) (node (lf 794715) (lf 138001058463756) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 7305658335394219212826) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 9150593950447406153752) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 9150620988537844842550) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 1130511269615927332) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260753) (lf 792726998811541546) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074117765) (lf 85770362912779) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 1026906484061798428) (lf 96768164659336) (lf 96768164659336)) (node (lf 936859236700815496) (lf 8855473093253559795784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1026940568519524363) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 450611) (lf 1080958476085968940) (lf 450611) (lf 450611)) (node (lf 14094467220) (lf 123153758896224) (lf 14094467220) (lf 14094467220)) (node (lf 3326211) (lf 909828289194442764) (lf 3326211) (lf 3326211))) (node (node (lf 50029725442067) (lf 810731504266543128) (lf 50029725442067) (lf 50029725442067)) (node (lf 3422904347) (lf 1080962875072053300) (lf 3422904347) (lf 3422904347)) (node (lf 15101321435) (lf 1130534358286712852) (lf 15101321435) (lf 15101321435)) (node (lf 3260721) (lf 999883785980543002) (lf 3260721) (lf 3260721))) (node (node (lf 15100813465) (lf 7379472334386467536924) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 900825487046672448) (lf 1613893) (lf 1613893)) (node (lf 7584145481) (lf 1130500274902138922) (lf 7584145481) (lf 7584145481)) (node (lf 3277151) (lf 909831590682116158) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490135177) (lf 900818886352863243) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906463885) (lf 8412724221582542372950) (lf 15906463885) (lf 15906463885)) (node (lf 8523800631) (lf 7674638242969750470664) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1080989262411497479) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8265006135112823734324) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 126452293779558) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260685) (lf 936849887495585812) (lf 3260685) (lf 3260685))) (node (node (lf 2214830101) (lf 8486367048604578218008) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 900819988146356278) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589668560) (lf 1130491477735243802) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473723) (lf 8191210140623480274976) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 810733703289798684) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 8412724209487914467392) (lf 15369543813) (lf 15369543813)) (node (lf 1941733) (lf 1130525564072607792) (lf 1941733) (lf 1941733)) (node (lf 3506539) (lf 1071978769453793374) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 999907975236354118) (lf 548875)) (node (lf 15369412773) (lf 7896107269240841109532) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1116998269160849472) (lf 1646665) (lf 1646665)) (node (lf 1966319) (lf 1130514570432561222) (lf 1966319) (lf 1966319))) (node (node (lf 1140957193) (lf 100064014286859) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 900814490588217388) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105595) (lf 936823495189987336) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 8264843990133075312664) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 9150548929844295155764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586635) (lf 1130514566271811592) (lf 6107586635) (lf 6107586635)) (node (lf 3490073) (lf 1071957876451164182) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 9150548914451132366872) (lf 1319063) (lf 1319063)) (node (lf 106115557171377) (lf 8486511180285328752694) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 1130511269347491872) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 774704900767711243) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 8412697168098940895260) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 8412724213885960978504) (lf 4899512329) (lf 4899512329)) (node (lf 1085498367919390896) (lf 6493884492663606050824) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1035937872303685643) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8855446056262632734764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761491) (lf 1080983765792981082) (lf 1761491) (lf 1761491)) (node (lf 17248821441) (lf 738667310608580620) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462601) (lf 9150359763266782461976) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 1026919678201331764) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1130525561656688652) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7674611231267590848538) (lf 3309863) (lf 3309863))) (node (node (lf 53328528744465) (lf 8855464059666025971736) (lf 53328528744465) (lf 53328528744465)) (node (lf 5570650179) (lf 100064014712886) (lf 5570650179) (lf 5570650179)) (node (lf 131407143297191) (lf 1130534359360454692) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 1071957877793341482) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 900814488306286599) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8855473069064303984668) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1117002666804592712) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7305631303900850290696) (lf 2056371) (lf 2056371))) (node (node (lf 10537312403) (lf 1117012562409111563) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 1080958477025542188) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1035953265735155812) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 8191210129628363997196) (lf 3514795) (lf 3514795))) (node (node (lf 10537361555) (lf 8043600154838469885976) (lf 10537361555) (lf 10537361555)) (node (lf 172626681348122) (lf 8043645207327418089526) (lf 172626681348122) (lf 172626681348122)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 8191120068630932701216) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 8855211860285916020764) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495683) (lf 8486466149786613104704) (lf 13490495683) (lf 13490495683)) (node (lf 8121000009) (lf 1130512369530224682) (lf 8121000009) (lf 8121000009)) (node (lf 3490145) (lf 1071961177267748926) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 1008905279020367883) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 8412535047308448284716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129756332376260) (lf 1008923972731666518) (lf 129756332376260) (lf 129756332376260)) (node (lf 16712130791) (lf 891813890416492552) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632912558071889926) (lf 126450951569419) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 828761849185206420) (lf 9150449850652492824628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769431) (lf 1117024657037197418) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 828747003898052630) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 864774699795087384) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341871) (lf 8043744286519220420662) (lf 8523341871) (lf 8523341871)) (node (lf 140752589553824) (lf 1130500273828397082) (lf 140752589553824) (lf 140752589553824)) (node (lf 3244351) (lf 936836689329520672) (lf 3244351) (lf 3244351))) (node (node (lf 8338730055520019054755) (lf 8264961085922410414108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 9150593972437638709312) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929895) (lf 138002266783818) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359091) (lf 7674737351848366751806) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 1071971067906162768) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8486403079600620503068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8486466154184659615816) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211025) (lf 1130534361642156102) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731785) (lf 981890277923356683) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8043744281021662281772) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540187664) (lf 1026940568922259546) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105533) (lf 6051207673089068548108) (lf 2105533) (lf 2105533))) (node (node (lf 18143619751945) (lf 8855139800492854706200) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 8486484157588052852788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1130534357481406472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 891795195497594902) (lf 3277083) (lf 3277083))) (node (node (lf 1564827) (lf 981868288764755992) (lf 1564827) (lf 1564827)) (node (lf 141300197695665) (lf 1008906380545622070) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062975421309026468) (lf 137999447425056) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457353) (lf 999900283486847014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 981870486713761803) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 981870489130188828) (lf 11879637129) (lf 11879637129)) (node (lf 5973286921) (lf 9150593976835685220424) (lf 5973286921) (lf 5973286921)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1035945568885194759) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 1026915280154820652) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 7305676342096147333132) (lf 3195139) (lf 3195139))) (node (node (lf 6789122479188201341064) (lf 7896017195049270280216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 1035926877456089140) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701911) (lf 1130491477332590612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 855785094605422618) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164750401552) (lf 9150620972045170425880) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161584323) (lf 7896107289032050409536) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 1130507971215212582) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277145) (lf 8781541985277836836906) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 581639) (lf 581639)) (node (lf 7181033515) (lf 1116978477548781596) (lf 7181033515) (lf 7181033515)) (node (lf 12175328513094792527882) (lf 1117002667207360584) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126035161941164210) (lf 6493992579054663139336) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537345173) (lf 1035951066443415563) (lf 10537345173) (lf 10537345173)) (node (lf 1482805) (lf 8264961099116549947444) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1080989262411546724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 8855256894083166552088) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 864791191127326774) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 1130507970141470742) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 936849888300892192) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 7896017197248293535772) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 963875881829974080) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098570) (lf 1130525563669954602) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 936857586492899398) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9887580933094851559428) (lf 98963160465419) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332327052) (lf 1026938371241181270) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 131948912394251) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 8412616116499787612212) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 1130480481410842632) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 6493992586751244533782) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 8412616101106624823320) (lf 103914386186389) (lf 103914386186389)) (node (lf 12886466742) (lf 963870382929657910) (lf 12886466742) (lf 12886466742)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 828759099465662500) (lf 3408193) (lf 3408193))) (node (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8855464081656258527296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 138004682702958) (lf 69826572574823) (lf 69826572574823)) (node (lf 3252619) (lf 909831584239665214) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 999903577189843006) (lf 286725)) (node (lf 12148056227) (lf 8265006121918684200988) (lf 12148056227) (lf 12148056227)) (node (lf 127008023060679) (lf 9150620994035402981440) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833871) (lf 138001460691006) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 94568470126724) (lf 963870381587218443) (lf 94568470126724) (lf 94568470126724)) (node (lf 6936768500368374268044) (lf 9150449846254446313516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1117010363385987158) (lf 5302214727) (lf 5302214727)) (node (lf 141303956299961) (lf 8781505937789120135176) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14429642899) (lf 136347898544135) (lf 14429642899) (lf 14429642899)) (node (lf 11437512784544503578646) (lf 900818889976905780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210438467608) (lf 1130493675550572552) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162391) (lf 6494019608349008805910) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 900803496814116888) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 8412697182392592056374) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1130534358689366042) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 101166076330020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 900803493189845003) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8265105201110486532124) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 8265123239698251857992) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419363537) (lf 1130525566220091472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436219409) (lf 105560230330379) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 8855473103149164445786) (lf 16175079633) (lf 16175079633)) (node (lf 1720444884563640382) (lf 6125012663782550487052) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573011789929414664) (lf 7084324427007554584600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136901614297269) (lf 8412724202890844700724) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868826) (lf 1130494775330652172) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089))) (node (node (lf 999903581619568790) (lf 8486511163792654336024) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9445602264933595480224) (lf 1026920779055136822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6912794663) (lf 1130500274499485732) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 8191246172719034187814) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 1080949679992307723) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 9150593952646429409308) (lf 12416589961) (lf 12416589961)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 5903633718300100444168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004497941) (lf 1008926169741606919) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 8855473077860397006892) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1035951068054077536) (lf 14161584277) (lf 14161584277)) (node (lf 3285391) (lf 792710506137124876) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635262088) (lf 810731502924365848) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 1116991671688314932) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913288357932669026382) (lf 1130507970007253012) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178801) (lf 8191210137324945391642) (lf 3178801) (lf 3178801))) (node (node (lf 12953329821) (lf 9150666008041444212760) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 900825485704495168) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 137999850078246) (lf 8121016421) (lf 8121016421)) (node (lf 3178845) (lf 8191291214212866113584) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205143287027277830) (lf 94566456066059) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400994) (lf 8043591158634331406380) (lf 1400994) (lf 1400994)) (node (lf 14027415749) (lf 8855419057754612645974) (lf 14027415749) (lf 14027415749)) (node (lf 8121147447) (lf 7305676339897124077576) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 123153758814219) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740181) (lf 7379562419573154644020) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 1117018060370149476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 828750302298767380) (lf 3178765) (lf 3178765))) (node (node (lf 1946378261) (lf 8043645190834743672856) (lf 1946378261) (lf 1946378261)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 137998776336406) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 7453340377673756033056) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 810733701947621404) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 8855419045659984740416) (lf 13490495621) (lf 13490495621)) (node (lf 16175177957) (lf 1130512369932877872) (lf 16175177957) (lf 16175177957)) (node (lf 3391851) (lf 1071971072872398928) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 936856480538820676) (lf 548871)) (node (lf 11611185285) (lf 8855301932278463594524) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575462789314) (lf 105561572851776) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438291503) (lf 1130514570298343492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647179) (lf 1035927976698888203) (lf 647179) (lf 647179)) (node (lf 8707709974640019669132) (lf 8265042159511796252716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 8412724223781565628506) (lf 7449731143) (lf 7449731143)) (node (lf 16712122552) (lf 7674737322161552801800) (lf 16712122552) (lf 16712122552))) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 8486466143189543338036) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087635) (lf 138001058430984) (lf 6376087635) (lf 6376087635)) (node (lf 3293463) (lf 909828289865531414) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 8486466127796380549144) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 9150566945342316298294) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1130500274231050272) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 828759099599880230) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 1080947480969019403) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 9150548916650155622428) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8855419050058031251528) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419117745) (lf 1130534363252768862) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570207763) (lf 963880277192015879) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 981879285223211052) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 1117012562409242714) (lf 6107619411) (lf 6107619411)) (node (lf 17249018049) (lf 693631314334793740) (lf 17249018049) (lf 17249018049))) (node (node (lf 84122774184073) (lf 8264916047727113371672) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 9150593965840568942644) (lf 12416639129) (lf 12416639129)) (node (lf 745501) (lf 1130507969470382092) (lf 745501) (lf 745501)) (node (lf 3211559) (lf 747682206444732442) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732817) (lf 1008889887871205400) (lf 35736342732817) (lf 35736342732817)) (node (lf 4765294659) (lf 1035927978309894198) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 1130512369127571492) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 936849888971980842) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 8855464061865049227292) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514207752328) (lf 9150620998433449492552) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023603) (lf 675614716802023432) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657363) (lf 1035947767908483083) (lf 86321931657363) (lf 86321931657363)) (node (lf 417811) (lf 1116987273641803820) (lf 417811) (lf 417811)) (node (lf 14094467220) (lf 9150666047623862812768) (lf 14094467220) (lf 14094467220)) (node (lf 3350935) (lf 936849886958714892) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 7084369463003828371480) (lf 6107144219) (lf 6107144219)) (node (lf 172627486720042) (lf 1116991672091082804) (lf 172627486720042) (lf 172627486720042)) (node (lf 15101321431) (lf 1130488178931875862) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 828753601639006240) (lf 3309873) (lf 3309873))) (node (node (lf 15101075617) (lf 7895981168451274506268) (lf 15101075617) (lf 15101075617)) (node (lf 1459205866317692932) (lf 8043744292016778559552) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121016393) (lf 138001058709546) (lf 8121016393) (lf 8121016393)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109961364447364) (lf 963869282075574283) (lf 109961364447364) (lf 109961364447364)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513093) (lf 8486511197877514797142) (lf 15906513093) (lf 15906513093)) (node (lf 7986798679) (lf 792708307113869320) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830433718291) (lf 1080989262411497483) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 8412580087702768582708) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 9150666050922397696102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293453) (lf 101165002588180) (lf 3293453) (lf 3293453))) (node (node (lf 2214830093) (lf 864774698452910104) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956087) (lf 8855337975369133785142) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 1130493676758532122) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506491) (lf 7305793446681575456800) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 7084369465202851627036) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 8486511185782886891584) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 1130534360165761072) (lf 15906676909) (lf 15906676909)) (node (lf 3539307) (lf 7305793463174249873470) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 1071965570348023878) (lf 286739)) (node (lf 15369281669) (lf 8043681221830785957916) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 8043744296414825070664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16108085478) (lf 1130517868967493702) (lf 16108085478) (lf 16108085478))) (node (node (lf 2214731789) (lf 900825483422728203) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8855337969871575646252) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 9150593986731289870426) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056429) (lf 8191291192222633558024) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768329) (lf 8412417942723020161048) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 963869284760207412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107521051) (lf 1130517864806744072) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 7305766419586253045782) (lf 3162395) (lf 3162395))) (node (node (lf 1564833) (lf 963853891597418520) (lf 1564833) (lf 1564833)) (node (lf 106115557171361) (lf 1008906379203444790) (lf 106115557171361) (lf 106115557171361)) (node (lf 129757741859012) (lf 1130512368859136032) (lf 129757741859012) (lf 129757741859012)) (node (lf 3260743) (lf 909828290939273254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 810733698323546123) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 8486484144393913319452) (lf 12416508069) (lf 12416508069)) (node (lf 5973352521) (lf 8486511190180933402696) (lf 5973352521) (lf 5973352521)) (node (lf 9445818464107209818288) (lf 5534689829625983565832) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403094675) (lf 1080973869248479239) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 9150593961442522431532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794259) (lf 1117012562812010586) (lf 1794259) (lf 1794259)) (node (lf 1157561459784024256) (lf 828753600296828940) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88520954912905) (lf 774702707247513624) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 8855464075059188760628) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034775) (lf 1130534357749841932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 765696604954247194) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 9150611964845915668504) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644392003) (lf 9150666024534118629430) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 1130496976098770982) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 7674701312056231444522) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 963864884028997643) (lf 73735) (lf 73735)) (node (lf 3154485291) (lf 9150620974244193681436) (lf 3154485291) (lf 3154485291)) (node (lf 58829979639883) (lf 109959619362888) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 7674566185375712411656) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 119855223881739) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 1116987274044571692) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 8855473108646722584676) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 7453376395475658784780) (lf 3547567) (lf 3547567))) (node (node (lf 14698127515) (lf 8412535036313332006936) (lf 14698127515) (lf 14698127515)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 6510338129) (lf 1130496975025029142) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 8781415878990712094752) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454617) (lf 9150359765465805717532) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495683) (lf 963875880487796800) (lf 13490495683) (lf 13490495683)) (node (lf 8121098313) (lf 1130514568553513002) (lf 8121098313) (lf 8121098313)) (node (lf 3514795) (lf 891820490707484740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 1026919677798285323) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 819749697295401004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114362766885004) (lf 8486529212276024311894) (lf 114362766885004) (lf 114362766885004)) (node (lf 16712130775) (lf 936849886690279432) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777027746147745798) (lf 1080990361923141643) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846776247694688404) (lf 7896107282434980642868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348761) (lf 131949851967594) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 828750302432985110) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 7896107267041817853976) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672815) (lf 8265105215404137693238) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 138001058578458) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828753601907441700) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 8412535038512355262492) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1008911878103760960) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826572574827) (lf 138002669437008) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391859) (lf 891817185730150462) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 774702701744422923) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8855337961075482624028) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 963880278534307912) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584210993) (lf 1130517869235929162) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 1008911876090232843) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 8265105209906579554348) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 8855464095949909688410) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941693) (lf 6272568601973985820684) (lf 1941693) (lf 1941693))) (node (node (lf 48930482233365) (lf 9150287705672744402968) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653868811560468630) (lf 981883681927544884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 1130485979237498892) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 8781541974282720559126) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 8855419023669752184856) (lf 1826971) (lf 1826971)) (node (lf 141300197630113) (lf 8486529194683838267446) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741613220) (lf 1130525562998865952) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162443) (lf 1071957877524906022) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 8412724189696705167388) (lf 12416508041) (lf 12416508041)) (node (lf 99135164195684672269221896) (lf 1008916276150272072) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 974899) (lf 7305577260705321746440) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1035945568885194763) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8855464070661142249516) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 765688908372852748) (lf 3219847) (lf 3219847))) (node (node (lf 720660063086346376) (lf 8043591147639215128600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 8855473082258443518004) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 1130493676355878932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 909828290133966874) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207516209168) (lf 1035911485635477528) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235326147) (lf 8043681241621995257920) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 1130511269750145062) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342681) (lf 855785096081817648) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 94565113888779) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 9150666010240467468316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519692063694858) (lf 8265123247394833252438) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023543) (lf 738665111585325064) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 123152416636939) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856932) (lf 8412535051706494795828) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511432038939215151126) (lf 1117018059967381604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 828744804740546580) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 9150404799263056248856) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 9150449851752004452406) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 1130511268676403222) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 101165807894560) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 8043591149838238384156) (lf 2885984291) (lf 2885984291)) (node (lf 1646789) (lf 8265123235300205346880) (lf 1646789) (lf 1646789)) (node (lf 1630363545429098538) (lf 1130534359763107882) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 108863999901766) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9887652990688889487364) (lf 1080962874132037643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 7896071249239915102252) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1035945569153761366) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 7305766411889671651336) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 136347495776267) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 8486403092794760036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1130484879457419272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 828752501456273430) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 8486403077401597247512) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 1130514567479771162) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 792723700276658212) (lf 3440961) (lf 3440961))) (node (node (lf 55528894275589) (lf 819740902544556060) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821732469624815622) (lf 9150611986836148224064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897103) (lf 1130511271360757822) (lf 62129856897103) (lf 62129856897103)) (node (lf 3375481) (lf 8191264200311683235902) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 1071961172301512766) (lf 548869)) (node (lf 15369281699) (lf 8412580074508629049372) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 1035933475868033088) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139275) (lf 981884780365135883) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 864785694911365164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 9150666042126304673878) (lf 6375989323) (lf 6375989323)) (node (lf 17181909238) (lf 7305793433487435923464) (lf 17181909238) (lf 17181909238))) (node (node (lf 118209782145171) (lf 136347898544139) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 8043744285419708792884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601495359512) (lf 1130494775062216712) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211543) (lf 8781415873493153955862) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 8043744270026546003992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 8486484158687564480566) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 1130493677161185312) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 1071957877390688292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 1008889885857349643) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8412679153700431380508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528713) (lf 8412697192288196706376) (lf 4899528713) (lf 4899528713)) (node (lf 141303419363505) (lf 1130534362313244752) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 1080969471201902603) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 8412697176895033917484) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353737) (lf 9150621008329054142554) (lf 132506252353737) (lf 132506252353737)) (node (lf 1720444884563509310) (lf 6272586616372495335436) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10330573015638421454856) (lf 7379472332187444281368) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953526455) (lf 8486511179185817124916) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331803290) (lf 1130496974353940492) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326241) (lf 720660608680460314) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 1008889886529028120) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 1035927976967716918) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 8781650069469870669862) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 1116978477548142599) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 1008892086894460956) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362699792580) (lf 1026930674659786824) (lf 114362699792580) (lf 114362699792580)) (node (lf 2056439) (lf 6051207670890045292552) (lf 2056439) (lf 2056439))) (node (node (lf 29138736029701) (lf 1008926169741606923) (lf 29138736029701) (lf 29138736029701)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 1720516) (lf 1080987063388291168) (lf 1720516) (lf 1720516)) (node (lf 3293443) (lf 855785093665898508) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 8855247886883911794712) (lf 1269787) (lf 1269787)) (node (lf 4228276267) (lf 98964503085108) (lf 4228276267) (lf 4228276267)) (node (lf 12913288357382577635406) (lf 1130517865612050452) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211569) (lf 8781559990880253329434) (lf 3211569) (lf 3211569))) (node (node (lf 15100813469) (lf 1080947481909264408) (lf 15100813469) (lf 15100813469)) (node (lf 15235375299) (lf 8855337980866691924032) (lf 15235375299) (lf 15235375299)) (node (lf 6913040457) (lf 1130525563401519142) (lf 6913040457) (lf 6913040457)) (node (lf 3211615) (lf 1071953475720118320) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10268778629) (lf 819754091852234763) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 9150566962934502342742) (lf 14027415693) (lf 14027415693)) (node (lf 8523800679) (lf 765686709349597192) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925125) (lf 1035953265466703883) (lf 12147925125) (lf 12147925125)) (node (lf 103915996995733) (lf 7896071253637961613364) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917328870719638) (lf 1080990361923174502) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 720657310145576980) (lf 3195149) (lf 3195149))) (node (node (lf 1946378253) (lf 8265006119719660945432) (lf 1946378253) (lf 1946378253)) (node (lf 4362592303) (lf 8412616117599299239990) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 1130525562327777302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 7674701306558673305632) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 8855247889082935050268) (lf 15235063971) (lf 15235063971)) (node (lf 1876165) (lf 9150566950839874437184) (lf 1876165) (lf 1876165)) (node (lf 1974509) (lf 1130514568956166192) (lf 1974509) (lf 1974509)) (node (lf 3441003) (lf 122058139484248) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 936857580050448454) (lf 155659)) (node (lf 15369347237) (lf 9150449837458353291292) (lf 15369347237) (lf 15369347237)) (node (lf 126458200129735) (lf 9150666030031676768320) (lf 126458200129735) (lf 126458200129735)) (node (lf 16108085478) (lf 1130525565414785092) (lf 16108085478) (lf 16108085478))) (node (node (lf 647175) (lf 1080963973643681803) (lf 647175) (lf 647175)) (node (lf 8707709976289488437388) (lf 8412616112101741101100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8486511200076538052698) (lf 7449862223) (lf 7449862223)) (node (lf 17181909176) (lf 891787498916200456) (lf 17181909176) (lf 17181909176))) (node (node (lf 18143619768341) (lf 7895909108658213191704) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 963869283418030132) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087627) (lf 1130507969201946632) (lf 6376087627) (lf 6376087627)) (node (lf 3326231) (lf 936849887629803542) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413179532) (lf 963853890255241240) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389089) (lf 981884782781349942) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806309) (lf 138001058627616) (lf 6778806309) (lf 6778806309)) (node (lf 3162439) (lf 855785095410728998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 1116976278524854279) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 963856090620674076) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 9150566955237920948296) (lf 5973286981) (lf 5973286981)) (node (lf 1153054011731837136) (lf 6051162634893771505672) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1812127763) (lf 963880277192015883) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 119855224012890) (lf 5839151171) (lf 5839151171)) (node (lf 17248952545) (lf 720652912099065868) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094462613) (lf 8486276976612030644248) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 1008905281033994292) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 1130512367516958732) (lf 794653) (lf 794653)) (node (lf 3227943) (lf 828755800259641370) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 8486529178191163850776) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 1080963973644107830) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 1130514568150859812) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 101166478983210) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275464) (lf 9150611967044938924060) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362699792520) (lf 1035937873914544200) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056419) (lf 828750301493461000) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 119853881704459) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 94566456573996) (lf 12282405043) (lf 12282405043)) (node (lf 1605780) (lf 1080987064327864416) (lf 1605780) (lf 1605780)) (node (lf 3416479) (lf 101164465717260) (lf 3416479) (lf 3416479))) (node (node (lf 6107127827) (lf 7379517368183718068248) (lf 6107127827) (lf 6107127827)) (node (lf 172627486720026) (lf 7379562420672666271798) (lf 172627486720026) (lf 172627486720026)) (node (lf 14967070935) (lf 1130491477466808342) (lf 14967070935) (lf 14967070935)) (node (lf 3375413) (lf 7010528447911373914144) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893785) (lf 8043555121041219354652) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940559313576148996) (lf 8265105220901695832128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098341) (lf 1130507971483648042) (lf 8121098341) (lf 8121098341)) (node (lf 3375457) (lf 104465953390654) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106507) (lf 981883680853491723) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 7379517379178834346028) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027366541) (lf 8855446079352376918102) (lf 14027366541) (lf 14027366541)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 1117018059967332363) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571364) (lf 8486367063997741006900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798001593970114710) (lf 1080990362862747750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 7453340371076686266388) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 8855301930079440338968) (lf 1946329101) (lf 1946329101)) (node (lf 4228309039) (lf 9150485880549023481910) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668512) (lf 1130494776270176282) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 7379517370382741323804) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1008911876761583680) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 138001461477438) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 7674728344649111994430) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 8781650087062056714310) (lf 548883)) (node (lf 125906229502117) (lf 8265042150715703230492) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 8265105225299742343240) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958118) (lf 138001997561926) (lf 1958118) (lf 1958118))) (node (node (lf 3288473613) (lf 963875879145439243) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9150485875051465343020) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 1008926171754922074) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056381) (lf 999873890375893000) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233367) (lf 8486204919017992585240) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925142) (lf 8265123228703135580212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 137997836812296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 855766398478565398) (lf 3195163) (lf 3195163))) (node (node (lf 1826977) (lf 8265123213309972791320) (lf 1826977) (lf 1826977)) (node (lf 106115557105825) (lf 8855446061760190873654) (lf 106115557105825) (lf 106115557105825)) (node (lf 129757741858980) (lf 1130514567882424352) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293511) (lf 936849888703545382) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 864776894657298443) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 8855419025868775440412) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 1008916274808094792) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731607728) (lf 5682263782215928414216) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12013707411) (lf 1080973869248479243) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 1008900882987483180) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728707) (lf 8486529217773582450784) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 7084360455804573614104) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 9150611980239078457396) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 1130485979774369812) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 8191120065332397817882) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293649) (lf 1026904286380720152) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 1080963974583681078) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 1130500274633703462) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178841) (lf 855777393594843178) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 981879282806915079) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 1035913684658733084) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979607107) (lf 9150666034429723279432) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 720650713075810312) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 1026943867054456839) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 7379517383576880857140) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8191264172823892541452) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 8486322012608304431128) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 8412580088802280210486) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 1130500273559961622) (lf 6510338081) (lf 6510338081)) (node (lf 3506485) (lf 855785095008075808) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880453062808) (lf 7084360458003596869660) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 1621357445350457416) (lf 1130517867088445482) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3539297) (lf 936856486981271620) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155085) (lf 1035926877187244043) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 9150404810258172526636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756332376204) (lf 8855464093750886432854) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712130743) (lf 101164197281800) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238889312274) (lf 1117019159478976523) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 846777897163456660) (lf 8043681235024925491252) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 66526426882121) (lf 136347898544234) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 720658409657204758) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638235) (lf 8043681219631762702360) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732696719620923899950) (lf 8412679167994082541622) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338083) (lf 8486322014807327686684) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 8486529200181396406336) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929871) (lf 16845832280) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424627) (lf 8191246185913173721150) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 819738698689216523) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 9150485866255372320796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416071) (lf 8855401035659521736776) (lf 5436416071) (lf 5436416071)) (node (lf 62129856716849) (lf 138002265997386) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1026926274868150283) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8486466138791496826924) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 9150612001129799385178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140754267504828) (lf 6493929530858903093260) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 48929945329673) (lf 702645113209454616) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 8855419039062914973748) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 1130488178260787212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 936831191771381782) (lf 3178785) (lf 3178785))) (node (node (lf 1564823) (lf 9150566928849641881624) (lf 1564823) (lf 1564823)) (node (lf 7121298999747529801888) (lf 1026920777712959542) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 1130534359092019232) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7305766428382346068006) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 1026906483658555403) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 8486511165991677591580) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 8486529204579442917448) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 7453151213295266594824) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 117654858416139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1026943868799320160) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278484) (lf 8264952076524132401176) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 9150620987438333214772) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 1130494775867523092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 101165405241370) (lf 3440941) (lf 3440941))) (node (node (lf 10625756967207516176400) (lf 1080947480969691160) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13624729795) (lf 8265042170506912530496) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 1130512369261789222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 936849889374634032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085461003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11544125602) (lf 1080949680932519964) (lf 11544125602) (lf 11544125602)) (node (lf 99740291233317385788735498) (lf 8412697199984778100822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 828753600028393480) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876933) (lf 1080987063388209163) (lf 10268876933) (lf 10268876933)) (node (lf 169328347856916) (lf 819754095341912116) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511405016791359471638) (lf 125352782151780) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 675621313871790100) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 819738703521300504) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 864791192469504054) (lf 12684992669) (lf 12684992669)) (node (lf 6510288929) (lf 1130512368188047382) (lf 6510288929) (lf 6510288929)) (node (lf 3424567) (lf 999900283084193824) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 8264952078723155656732) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 8412697187890150195264) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545428901930) (lf 138001058758704) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 1071965575314260038) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10537246853) (lf 1116991671687872523) (lf 10537246853) (lf 10537246853)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 8855473100950141190230) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7674701293364533772296) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 8456585227) (lf 12282175639) (lf 12282175639)) (node (lf 65424633159703) (lf 900818888634728500) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 1130485978969063432) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 738672808166719510) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 900803495471939608) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 9150548930943806783542) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459491) (lf 1130517866014703642) (lf 7181459491) (lf 7181459491)) (node (lf 3473729) (lf 855785095276511268) (lf 3473729) (lf 3473729))) (node (node (lf 10773348927599370608674) (lf 7379562406379015110684) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821735768226848774) (lf 1026926276613275712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574799) (lf 1130512370872401982) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408249) (lf 936853182003937342) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p42202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c0388057091e028404886ef0d721d146e6829706160dec1be861d056d2aa614e80730d2212242ec8aa904ba1cdc35e86f1012202846b5851b1b3900360cd8027003e1a5c34a9105050e215c3498691045208ac1bd837d010a068c0cf819502b6118c1d4823d0c6200348748d571aa235346b08d6704d2176428d8aa8a1d3015c86285d921d22b3c56585fb158543a62ec84890d2243a41348d6d1b62146c30e8caaa1d336346b98d0b1bd6045404d90e8801b00346aa4dab9b56341420d8daca18b0a740398de71b5e365c71082690142123c86b400d9b16372c6b88ddb1baa028414b8071015e123c28d800c90af1a5c34a8857218a43848819107850e44160f48264a207438487f8dfaa203167c20050ff871a43d6185837aa1c3372487f8ded2202215c87a827b1bba0a640398059034638b486680910de61b0439790d905f24382880d0ff1bda06546cf809b1a36067c88090e1a1c20dea880c6530c8e091418c50ffa18a36cc6e481db10ae099c0cd8d8500e243fc87e80a1032a367a87fd0cd034638b287ec29300b2024486b86f306fa1b041bd872f05f2087a862d0f510ae099c13e827f1bba37b403982910346067c0ca8e2d1ad2367c86680570142024437986c10e5e43146e490d721b243ee1be82f906f5431687a885704fa3774039827f1bda0a440d18e2d219a067c6b48057032a367c05080910dde1ae43a28267055e0df4862837aa1b7435c86690daa1f3202439550f59a6a215c87981951b3e025403786970d2a43d46ee828d0346067c0cd8e2d1ad236140af90fb022a43e287dc057219a125404882990466372287cc2411a3543de4058716a1eb34d442b90f3032a367c04a806f04ce1a4413c82651b66009c01b819b1b0a057c03c86e50d721c540d1819f08c638b46b48e23015e146c0a850f38d2e1a54878c28b21df0a3c876c1e304c943ae404878e8f43024438b86c590161bc2006c1510e2e1c6c35e86c50de21e84048800d08b1215e42b8dfaa1d3015c039849504aa0242873c71f0375125605780570929215e1308ddd032a367c42b8ded071a0dec17c830d061635a46e4805703be0a6411f8245043e36cc68d872b0062026c08a8e278d721b6402f485784c2377442b82691b6609ac69a804b1b3e090c68d8e2702b60212713c05501420a4403981a3033e066c7168d691b0a433408a8e11815e024424ac6ef0de21bcc35c86bd0d821c7c38b87090376054429a80f487eb028402c81b90e3e1c8c39286b90d821b14377872b0dba1d2c048822100ca017c15b859f07ea12540198e1b1c4e413c70850e5843e438e38587ef0e61352e079805f139f1c1440486d8939b1c8440586fc90af2734348885704c2377432886470346067c0cd81951c5a35a46c280af139e388c83a8e1b09de136454d49cd939a1a4432886470346067c0cd8e2d1ad2361428d8e2320ea352c70d50e1871a37ea6a5c4ef09b22a8a4e6c6970d261a4432886470346067c0cd81951c5a36146cf853d0a6e146c6a58e2320ea13bc4e68a9d0316119c2b850df90261f9640687e4a1bb1ccc04886c90ded436e0cb8e2ca1b3077c10f50d7855e435604890d38e8a434640486ee939f36146cf8d4b219a01c434b86910a362aa412d89cf02a2062c38b871b0d7a1b1437887a108b202441d780a31c2211bc7134d4b82b605740af8d4b1a6a433e0248084a19b1a4424584871c3641d471150cb865e1a22864c3e70b29431e1f184c6a18b0c2c6fd47638c2e18c236ac6d50ec5422e8458764a18707ac0f6865aa183426c858d0b1101d42fe0818318a17b197c3535085a10a1d9285dc2c921731a0c16f90b78ffe42d64068750a16712d485550b18dae1ff434150af859e0bc2856c4b5099142ae1ee84c6a153030416f50a781821322852c6770d5a0cac34550a38d521a1a850c65f0d05427e0f38028a13b1b5c3bc50978966425a84dc66b0d4d42660da8384a12f039426450958dae1de41c25093870a0c14848c7790eb720443ad508f89661d4e06d84c88da31d4c1c286d10ef94236407908b90221d3a844c2c705bd1fde07783048e271fdc32246d38da61c4a843c7c30faa1db2842c8110ff9420e34e83a4a103074c2b9507f8da21d7c18247af90221eba83ec71d20f7200c3a950798d561a1a83bc66b06da0c0a83ac3bf08c541ce199835505dd41c605980e8a0db41b4749841f1d1d41be355868ea0db10d42118e8ca0d70acc834c72b10121d123b8c8090ee1419e1ab869ea0cb102c33c8408a0c704d403650618f2a417e3f7870a83cf07940f3865a89cf19e420584e6a0bb19d42a8505b8c9219542745055a0aa126a82cc6ad0d1d415e339868c893b11f424e50558f1e20243d244ed89da192c27345698ad21a7a2b2c5650d3d414e689851b1a31414627484e70cf2413e21f904d876e102a825c44308154126222806ca08f110c2045045888612a2821c6650a021a0a820c35f0d3d40fe328903d86b21a7a3ecc80d0fb140ee32890398bde1a7a81bc6a5206b1ff4819c811101d40c633184fb0d0540be325902d8d560cc4345502b8cca1a0a814c4b7097200a2813c6830bf318f416e45f78bee17e4048502585960d941a6502383d208c2810d02109e613dc5df5021977613f45e7501fa03e2d8427e8b74a03f13cc27b8b64a03b2f645f984f11791) (q (ReplayFast.packedGroup 6 0x23e360803f001a215c34b86950d26193c32386310b72023c6d791850c3a168c1438da322aa2b22047c64f0d2a165c12590fd0d2e383435c9185050e1874047826904de374c69385a719aa16442348dd0a30b1a448c1c265004e118a35cc1db00b20a5c8b791830442187439586b90e8a065415980a11b2d38363489075230618742d1808f19aa43cc2c880411c1a1104036518384ce09a48bfc2611ba945f61dc847aa223027404b911108ce33ea8bdc19b1add339e360803f001a215c34a86930c9e191c31885b922f6339a8b4c69120ea45a2673c6911b8241d430e8dbf0b42339a367c0a1013a340a360c8570d821764367803f001a45ea8bccc01223a17ec60650fd867a0cb41bd46c1a2fa45e4367805910ae122403a803f052e43f4130917f032a362c04886f30d821cbc8c08d090486368c2d181db0441460602c80910de61b0439786ef0d721b6408a805f000a44ca8bfc2610142452e0ca8d8aa1fb45e4367805910ae122403a803f052e1a5c34a826721fa0a1c1218d090c3a027486a50fda1e6099c3678857091201d401f800d0d2a1a4c327864704ca06540ec819b21fa02846b586310b7218742d1914aa2fb1b3c42b848900ea067c01f800d22fa35541308265032a099c0ec8d4f014243f28bec5d922f5442639b9109056545ee34a86930c9e191c31885b90c3a168c6735179801a067c8bbc1950d7945d626a8c62a2e709a469150638086418a367c00d0d9e36e28b8c02f00bd1b3e42b800d007e067c8b88db50bb20d8c8b98d89071e0dec19783210d2a1a4c32786470c6216e430e8ce719e62d0c88e85c505920e1466d877b0b2e1b3c0fa875105b945ce42b800d007e067c8b88db50bb2354c02b848900ea0a5c34a86930142024437786b90e8a18c430e90d5056e09a41be8da106f6090c1968d07022a26fa8b8cd5300ae122403a829704c2099c0ca8d8906170284185516f9b82169c709516d90161b9a86ad0d5056545ae05280971b86119c69251699c2a119c69751678d2235bc6be85a720ea35ea8b2c5a11b7d458e82784c68daf1b5c40786a6a2c30f2c263515f809602128aec07300b2077c89b825d0e5a202c39b515b8082110c0365117a22e1cba8acc1d30751455e02c9136a2ab0964673514b8106452a564cac3159217d4047515382be4546048807b229f1bbc40486e4a29b0104042514b8d2232940a68a5282631a5c8a5806d026204b40c4514b8d2e452602080430319451e244848d1c251b363cc80910d9a1be2364c72b0e661ae436486d90f2e1cd28a2c6f30121450e04886ef0de61ae436086d90f261cd639a8062a28302441fd86f3227f1fec3c95115a22a0aca89ec05900b636fa89dc1d904c944de0ef8220807f067c01f50e98bb2146c22e403f9aae44dc04390e910ae2b4c0068db70542193c32381a3033606546f58d731b1a02bc051809b1bd2342c35e82430b72168c01f46bd8d2e1a4c329864706320ea41bd403f80b236940ed82210e5a1ccc35e86c90d761e5c89d83ab003600fc2378de2a2771a44231904b1bce379489cc3b109b2100289bc85715a600346db82a100b2066c6b9807101221bcc360872f0b4608840ec81df04ca372a89ac5a707f543a642b8ad3001a36dc150805921e634a41308dcb21d2077c15080590de61b0439791338b460882874c06f032a024404a8d8c95a71a44244848d1bce41d46f24ac58bb20ec428d845e811f2b145698aca801b215c874800d032a023a569c60315a5023e34b8693011e0ea41bd830f0346377c14e80731a5609ac04b8df91ab2123c02b830b81221bbc35c87450c3a0aca047c29d00e643cc1308235061608f41bd837d0346067c0479133218a348468e8d2321a233ea899cd8d1b4a342c8688d56a18b01cc13580970015023e348808f0912123c24690c5226341d470c50e9801a43cc13090e910ad44be38480f2a25b123c0cb8ddaa25702bc0cd8d70a25335ec83a8d7ca24f017c00180f2856b0ad404851258bb237ca891c6e72213202c3a3400d801a08d4006910510ae1a5c34981a3033e066c0ca83a906f60be411b8d592212377a890d119012144268899108a23f1fec384511d982230243018c02a2371a543498630a2331c2488bc7fb0de544266868057052e02746c78d752212045405786f520be03ca15ac6f7056a4456364874c8e6b001c1fd400b852e1a4415790d70e8a002c02b805b0d7235546af873520ea09742ec8d60a22701c40398d70a223029404e8d14a21f0f642ca510ba216369a886c17f219d442e1348dcca2072024382400d8d2e1a54882828710ae068c0cf819b032a43a4039829d001a36946a88d6d1b0e36c4050848f2206384408a8da7047a3412881c15b02ba02140248d3c801b215c88290e9053a01cc0ca819f034600346c68d571bd6123c86891031a15384602b8e10a20708f46ef50d180ae00c404d81151553017c044c09121a21b62006c857220a003487481dd053a01cc0ca819b033e068c34b8695050e1a44327864704d20224554830b06f608c41be82af0b6e1d1483a86b90e6a09742ec8d6100ae4312554d1030113022405080a5155236642338d96a2070a7403991030e8a1ae437791099ab237e402b848f0121440e14e82b30c3e35646fa80571552119c6f950e9832a066c0cf81a31b9635c46aa8ddb1b16) (ReplayFast.packedGroup 6 0xc8429f894521a22dea1a3c0c9068e0b343b288110ef21bec6f091a9047e36a41c191c4a3530d1c6f746fb81920d1c6bb81991ab6099c1308dcf04aa0b343b288110e9e09a41358d2d2356351405486fb16f70b2416e40c9868e0b343b288110e9e099c1658b7b033609846e78255019236ec8d3cdef046a08e46d482691bc103260cd826704c2373c03981991ab637bc064826904da37841228d0f033a06447038d9121a2121c2458481234745a4700514b9c02122470440c99bde099c6d482dd048608fc6878de1019234b41358dcf20e7078c13140c9813a46b40cc8d5b2356351405481112296468c0644b7b85960be41a382cd0eca20443a782671aee09841bd8d71033e06546a68d6b1aea43f4199838d236235cc6808269022a0b744a2434784ce0d1c8d3837106ca30348de836304ce194c5bd9073168e098432786952366368a8d3c347059a1d94408874f04ce46dc8d48369234e46d61308dcca3530d1c1b191a9033246fa8d3c64f0d2a469c193832115e20b740fa85972385469e327869516b6469c16e81f5236946de1a383630ca6191c8db42cd8ca6191c1668363068e0d4c16591b7859246fc0cc91a906d2471c8db8235234e0c745ad51c78ca6191c8e391a720e60c5c56f51c78d2e194c5788b5b06420bba8dfc267237b09846b8434784aa0d1c8df91bd06d2471c6ba91b1046a08fc6808d6f1ae6015404e90d904d61ccc3958d1f0f9a20243708745056e18846bf846f1af210cc0198062a38f35b46ba91c58c9e1a542cb91c316b62e7c0fd91a6a3870c9c1908af103f62fe28dec3630c9e1a545d991a9238635b48e283212379471634b86530c9e1a5417791bca38735d411f83271ae630341bf91c1832635aa8dfc34706c61a5c349837106ca30348df8d75046a08fc6b783a505fa064c6a651bf8ca6193c34a8d6d20e646f65a391b383f6165c66f434786c61a5c32786930d2a0d1c1b88365181a2dec8d9833f19ee06441d282c119ea165c8ddc5cf19bd46ce34b869323652dee34b869323661a5c349823f23710d1e0cc834706c61a5c32986470d2646a41b48b7b236e08d411f831d16b646e60c883a4a36f066434b86530c8e1a4c8db4b7b83321a5c32986470d262dec8dbc31716b646ce0c883a296f7194c5bd832120e62d6a5bdc1992352193c34a91b315be2d6c19f833d1762256432f8b7b236b07ec2cb8b9e96f7191c3288d5105ba1d643c1880720621a0c5bd81190a0613ac6828b6b0882131a8d9c6530c9e191c34a831d064e0cbc1168c0b0b2e30042e28bf8a353194c32786470d2a2ecc18b831d065e08d41168cf70b2e33ac2e28cde859b0d3c1a882cd05960b2412a86fba3521bec0cd8d011aea46c612282431ae609a46b651af8146024237dc2671aee343c0cc8d5b235e34b48a691ab02ea35146c8810f0332356c8d58d4500ae03cc382870b10121fbc37d87310192436401d8dbb046e36a28d7c26d04d636a41208de0a35346a46bb91af032236428d7c1991ab6026c08a91ad00aa099c02f86d90db62024405872b0dfa43646dd80c91a5a09b41358da904663782064c69123563514064815b02b2007404251ab8d2246aa8d6c691005a00bc6968d45235702d40bc8158a3530154039819b033e068c0ca8d4d1b0635ac04d811501e61c1438588090fde1b6437a80910916121c240918d1af9469e193833315bd46961658371069d203e408880f2179468e37e880b0db546466b885d91af9414e8298d0085730ae415286970d26468c8c8837aa3470ae48c986530c8e46860cf8318a33f193c323919d8b7a185a8cdc291052636d28ccd13d1b6a374c2d28224a3270a9401f86970d26456c8c8c1950751456e1bd822d0c2d0ae613082a50d261a548ad803f032a067c0cd81a30c2e184c88986190c7212448c8823d045a16cc367837b06fa0ae43a487fb0dba46646aa8cff1a9e359c1488055232643528ccc6cf00ae46546c58d9d1b2a0a4424590d4a32b015c8cb829121aa464c70c91951a31465e02b8d091ba6465608a842700c9464e24584871a22463470951918d22193c3238d531b6a36246e385bd00ae0a44050907521aa121c6e046c18916121c360515ba1fa464c8c78195043a098432786472322025c05280a10c2e34846cc915b0b7934f669e810f1aa1464e8c7819504c21b3c8c8c293043a016432786470346185c3098619033616f488983ef232243548c484871bb5464614980590c2e184c2cf861920d644da8c7c2a5007d38361648e0ca2ef097404886c50e6d45ce8bb91731a4d4636348907522d2357c016918b822a017a8c4c6911baa41d46e95187a2d24606016807aa2f71fec397517784de09ac6d151718e4645ae3fd86dca2ab1a4468990751a21452e02c9170a22301c48bd4ce78d22122424686c19b8241d46df46b980ae024488c80fa811f02bc8bd403f801a215c348864f0c8e00fc0cf86c1011e37046a9916b20ea17046df91851b6a01cc2468057052e1a5434986310c3a16848aa90d4811f067c006917719ce1b040cf8857007e003434a86930c9e191c87e808f048618c42dc86b91ac2344c30e85a3137204540ca8d968d73090c02c82972222168c35c861d19de23d430390d49c1b0b74845834e959320443b246b98b46461488882970c3a33bc47a91550c0e34246aa91812295))) (q (ReplayFast.packedGroup 6 0x67402a8691235a3644703809b022a017c36c86dd0dbe20243fd87ef0e0a1c8c8f980f301f22e3c053853b23e147de3488369171d47d66cb90751b2947ce392870b00aa1a4408a80f301f2029c29a91f182b2056c0dd51ef8d420dda8f5c09106ee1bd43f78774a3c3362c8e38d869a6f0154348811501e606e405391e08117022c0a380c90322066c0cc80550d2e1a4c6a78d5b01360a7c69b83a523ba0dfc8f48371115547a60cc81911a9e066c6ad837f033a359c8f190d704ce098412c8d549a6f06640ce8d6723c6066c6ad829f0322353c04d80550d22479c04886ef10121b948f48d1d005a47ac85b8d37016a05640ad807aa3db358c53a8d68a3d706648f48d1d005a06746b391e30336356c14f81911a9e026c02a91e71551389e71386eea3d306640ce8d6723c6066c6ad829f0322353c04d805523ce024437788090db246ac69b802f0236017a8f3c07300de35548f2d1d11a39478e34884870916358483a8d5e811706440cd80550d220bf48d68d910136045402f86d90db6202440586ef0e0a1b9c8ef808b05260a646f08dcf04c2474413282671a5a008c03c91e182b605628efc19b0322364408a809b033a381c02a869123be351405480f509b237fc83a8e0100ea121c04851df833606446c8809b033a381c02a8691235602d4696815900de056c04884870902122c8c38e00a3bb378417e8d56a3b7447c38c46c58036024436286baa3b336948768dca861b0c344d851d7a3ae36128e3c1e3238d475e1a48ddc8f131fec3c451d583c60a2a8e9c6f907fe1e663bb8798a3a309ec130514fa29e02428e7c09b032236228e6c0ab015235bc0cc8d52a397372c1a48de0a39333d41c44d2b82b6057c6cd8d2aa38f09e413150b7822242da8e2d17103712e265d98b88a3872ea41b88ceea383193c3238634a37f0154049807900c246ee8b586e8a37302bc07951b78d2e1a4400e804f009605648d9c191031d46c61b48382a3271bdc37680910902121c24591871b2d45762378e24a2b7204c3b3c80d0ecd438602a809b037203cc88f87228e731fbc39c50b78236353a84ac7cd0dd9366e13f915e9acb07542b94cf590021df2675c41b1af130063f786f497672e546a7812119fd2e5608c81171a052e266b28d9b022a345a567c6970d2604bc09583a294eb18a430949b1871a0dea3dfc80d0f7d1d9684a87649003200c40049599aee06646ad47b58f6a1f5440c4931821e0b7a185c2c905bd032634880c9126225644d8819914ea37846ad805703223644050819d1c0e0c2c6e78265220a009c6dd84630526380403a848721aa18643098acb8c3a3822185c0a100e60a441858e090c26185c30c859f21aa45742458dbb0b6637fa185c48f06152b0e2318e0086170a44039830a957708d46f74a8384ca373a53ac1990d2e1a4c53a91b916b529d634b86530c8e1a5418e8317220a08d41938287159e0da454149b192b235dc49880c90d2e1a4c55d8d6f13620e841d2832714e92aee6bb86970d2644145618abb159e0da4541832707412aee34b869515752b0e6bb86970d2a46c455dc287046a35d253ac6910326065c0e68d4d1b060bf45d98b890a6e2e524dfc05921b2087c89d8d70936325644df89b1238126fe6bb86530c8e0c745ad49b19ade01644988d7312b235dc14a80c90d22194c323837f014222945f18c0d16b6435c18e853f0342360a4acc931019200fc0cd8d7312b235bc02c829313620dec30b82f9032a167c3098d6b044a1864050906a936324c4064819b1ae6256401f837d1ade0a4c02c8691032a068c6b5919f1b06028483a8d7d00ea121c86b495985721a5c34a9105232608d41434931819225640cd80c912b224c41bd838d1ae924c60648a7512b2191c349893105760e341608261159635c44d8822d0d122b0c2e48acc936335bc14c915d0b3e17ec30890e0926303244ac81951ad6194c32786470d2a067c6a68abb063243f411f8245065e34042cb8115136224c44e082bd0b9e26fa55dc1a31b06067c6a681951ad608cc11d915b220a35b468088571ae2444c247829d21a129d64ac86530c9e191c34a8acf057a0aec67a837b033e3004675831892b3194c32786470d2a25646bb8a75057a0aec5ad8abb06d233d4600831519d708cc116859719d6170c66f4c018c9e1a5411f832f0b2e46ec67b4abb92b235dc53a82bb16b60af43298647157608b46008314957718448bc8d8494eb25646bb86530c9e191c34a8acf06d20dc45418a7505820c9c5658315046608b42cb8ac30b862aea4acc6530c8e06644ac8239063a42dc5ad82bb23632b3c1b88a7496b72d6c1b2837118192d6e5d9836916b542de3278959047e1a542cb81990ca6191c11c831d0d26300485b8a75173e0af45d785cf0d0e2ec285bc2a5059646a41a74c018c9e08fc34a8597216e08e43238a8317f20af460485c30c6a30028d4c383213b42743b250b785760cfc1608acb1576173c56649598332194c323831712b20aec56790b714e925663298647062e25645ad8c0d216f0dc46f749598ca6191c18b8def0df70da41b28bb28c6b184c2dc4347a16e0b72166c4a50c6903261a3819b019235d212ac6690a761a9a064c34704ce098406482cd0eca20443a7869121fa06540cf819b034635ac6a68d712226360c12a91b11a0204544e189591336) (q (ReplayFast.packedGroup 6 0xa6c01680b501220564377815b10121b9403c826b23bd095e1fe808d0eea066c02a8257000646b4079829b2241095e1fe808d0eea0154348825702b2029c6a543fd8322017404d86cf01260ff46c642578322017412b91f10336095c71380551551389e14d82911bc1095e0a380c900aa095c1fe8d3704b6024269bc0551c4d1b9e69091ab1a750ff60a380c90322026c04f8d991a42119c8ca8d9684af056c0a380c900aa024c1fe825715510ff604980f1011a1dd40cd805500f246fc37486e708261fec40587090de203e404884d109b20a6c14e8dff1c1216cc20740f1a20a02343ba8191033a066c02a8e071b3a376c04d8073053603c404886ef0de620243fd871f0e1234dc1bf8df9047237aa078d105033a376c03987750322367408a86912402388483a84631c3200941dc847f091a05647078e251c5a056c019841b08ce184c6998629237e09ac6f5408d8eea00440c8819d0336015434882f9011a371c7038d9d220a026c08a8ddb1bf201cc14d82351b6200c40ee90d100be1b64404878f0d6e4804710907508c6386401383ab077208c400d8e0f0b3e03c420d83fca40312142448e191c5a0dae2d98616811b1dd4008819103360154348808d239e36ec6c481150d8236b48c58db504c209941338023004e0564231815b1b8201d41b5880b0dce01e469291d11b6e0dfc14a90d686d71bc4390809106d606e28c5c0111b5a1b043ba81911b1204540cd8dbb239e0154039829b155136b6016802f1a4a46ac69f4dab80aa00cc21980608d831a44360408d8eea064434891051b560234243848f0902122c86691890c2e184c2d98e131b2a38542319169022a11943148025005a382c6f28159086609ac0ad91be9b571dd40c8819b00aa36ac3c788090db236b4018920123163642900cdad006236ac3c788090db244143ba819100aa48046c5918b8136462a903c2a31bb948066d587930ff61bcc0c8805500ba01cc14d92070122026c36791df847236328cac5d914ea367a6d6cdab0f261fec3798191033601546d68235240a36a46c38073053648026d6cdab0f261fec37991050322066c6e68dad00e6481c6d44dad83361dd48828dcd1b561e543f7870b0f261fec379878f10121b6437282f9028e03240c8819d03320174349869503c208c41198dad1be601d42ec92030c2616cc30c86390922481c6c891df1bc2026c12b9194a40f015414d8d8f2403026c04851b7a20a1a4c34a86190c6216cc6e98de51b2a37fc14d809d22730dfc15b4dad8eea051c064819d03320174348864f0c8e1a4c34a865120ea118c27785b7004a184c0ac86391b5a056c23384d91a5e01bc04991809b5b1a4c34a8639236e06440cc86970d22193c231846708ca0094145859502b2086c0c780d9171224a412c8dcc9b570be43ba80550d2244e49008dab03c208d41188df30b3e41d42318df10756109c1fd4dab80aa01743488daf20ea118c6d683ab077213646d583f8a40b44146e682351b4548063ba805503360be489c9101220a1a449028dd52312480423151018d22380483a84631bfe009c1d584d9220208c2902c07322721dd40c880550d220a6c8688d9720ea118c6ca92018756136421383f8a27344143ba8147019206440cd8075227217646e78d8b0546373411a91e7a1a2368a89cc2f90eea01548f392010b3e44e490185b31b5a08d46f852039b6608d46fd52018462185c0f08db2a3cf01d488287750322066c900861700ea441402a859f227216cc6ff8d9523ce374a900ce091b3e37748f3c29b21a11dd60088147019206440ce819b033201546a98d4f1ab6359c882809b23c63554039829b01221bbc37988090ff61b643c9877505f2479c6b085d90e6a35a28f3c0550d2241d42318d5f004e0eac1dc82311aba167c8c9c41b07f51dd60cc819d1ace478c0cd8d5b0022354c8828d55053606446a7809b00aa01cc04886f50fde1dd437987fb0f261bbc40486d90e6a35a4350837706fe356411c8d568e6b015430b85b30b3e357c21387348117157424f4011832206740cd819900aa022c0088d4f1ab6359c04d829f23c6464c8f380910de61fec397913ba1b2087c89d8d54a32706640cd80111ab60a7c0c88d4f0136022c3298647043a0c740a380c900aa1a5c34983a51aae0dfc44191e88023064402e8011232647c604d86cf1b19464e0458191033a066402a869123e20a7c5ba90b7022a34ec6ce91ab016a34840ac806f02b647fc39987cd232547fe86c821f23fb44ec6c54b7580aa449c3e68733043e00540028d4a8023022c0c8819d00aa47c414f8b750022367408a91270f9a1ccc86c821f23f744ec6ed512780aa1b84386912696eb47c414f808b0322015404d80931a4246ac8e88d3b1b16044405490d921c603ca008d1f1053e022c02a8b750fde1bd4398821f044a00442cf80910c2e47e624790cc96eb47c414f808b0332066c3298647043a0c740a380c9032201548fc91f316ea224c8fd82bd0c262edc6cf85f30bee445e88b8224a3f7098453c82591b152dd604581990336194c323821d063a06440ce864f0d261a8429e85371b3e185c30986290b7a36642b8843916ea10145b251f98e4a1c2c8f8808b0332066c3298647043a0c740c88691171e47dc3508b531a6e0b043098d9ea3e3022c0cc819b0ca6191c10e831d0322) (ReplayFast.packedGroup 6 0xa4c24a82b7012208840ad86190bfa184c1fa40f186de068c08a809b00aa06fc0dc815b01e21c1438588090fde1b643a286f50e62017c0158001000a00b401984951bd61574249449585260abc15b80910442099c30c85fd010a184c69a44939a52378c2378de881e3026c08a81b9037e1a4c07882f906f61a5c0d3836f0752068c0088055117201c4057815f092a03d43a4874d07fa1fec3e68deb1a661b7437b829300be019404880330926457470748b99b06156c6c046b78d2603c417c837b0d2e069c1b783a9022a026c008805504fa1b6436e88090ff61c143918749037e06e424a8d7305260abc1338269237912560ad81a3015e05740af80f507fa37ac6998d4905260abc13390ce87fb1a4429a853b21fa26821b7c0f105f2068c08a809b002201544d88d751bf202bc1b78da704fa1b64404870501ea13546fb436f802235d40388115013601548e38d2b1b9a06e424a82990e4a02443f78481090e122c37591871be509f602a88b884af023408a809b0022015412b827d07fa0dbc6bb8de1015e46e4870870502b6057c40490d11a5a1b640308d9b006236a21b7c25704fa045404d829f16e909f612b8011011a045404d8d6f1b7602bc35b90e104fa349212bc011011a045404d82571ade36ec35b8d2506de09f60ad815d1a7e433c13e912f869236d213ec26700aa474413e8db71b420a5401882af00be36b68b5874886df1adc69280111ade023408a809b03721c941b783490fde36d43a5826123a2099c1578db68d6f00446b78071011a045404d815f03721c941a487ef1b6a1bac1308267005a01e212bc1a70022045404d80550d2e1a4c17e8d771bde2a0c03880af04ae056c0c58dad03720e94391872523a21fec3f78dcf0d7e1b7438486f5053203d404884d10d6e018400d841307e60eac2048dfe8d6f00c411f8da884af004417e8d7700e22a0c04d80eb00aa434435b8e03224e00ac0168031006634b46d48dfd010a366c133846923ba3804149847d21ad023608a809b01d6004402a837d011a0be41bd825705fa35dc0388dad21a22a0c35b8e03224e00b401880331a5a36a46fe8d9b08d24774700829308fa02240325127802235dc05781a701d6069408a809b00aa1a4434980610db2202438280f509a215cc2a846b7a1a200446bb80af00e2069c07581a5022a026c02a8691216e018436c88090d6e1c1400d80f50756134423185511c02154c89350b7805a00cc85b8d2ca24f00446bb80710136015403086d90dba20243fd86b70e46006c0dd83af224e37f2541c1d903be2a0a868c413225e380c8688dfd08623812897c4371c0943460088d77015e01c408a809b00aa434407a870510121b94893846f230234b2893c15f08de34b2868c4d11c0a135c8908dfe9b5b004417c837b05fa35dc0578115013601540ad90d103761c8c3fd86dd0e1236b407a841309a2381426b84311bfe37f4890c3b70811434634b81a70022062c17c837b05fa35dc05780eb034a045402a86910aa6154426880f50e0a202436c8dad1c0a15847018431216f11bc6fe4dad822a352e04d8d3780aa0192554c1bb0e3313442a9855084af0df404682f906f60d946dd408d822a026c075801100aa02340788d6f00e246e4382870b10121fbc36c86f504ae024438c8da1117300c402f47198136015402f802b005a34946cd80851b6e09f48cd4367805a1c6212bc6910ca6193c3238ce70d8237246e3861703460c746dd91f70df611546e090750b7903c608a809b00220ff40788d7306ce35b48e382571ae10d9e08a809b002201540ed8b75224e0a843e68d850e6622e2078c3fd01e2045404d805523721c1440486d906ce34a4016805e87fb045404d829316e90d9e02a811523721c2c3f787310e0a202436c809b06ce2dd402f82a1000a00c41fe88b984461dd62cf86168e33057c03c43fd9bba471c6d94367822a026c12bc29916e902360468697034e00440c580f180aa045407891b90e0a202436c870b0fde1cc408a809b00aa2dd402f829305320a84002803123b2088c8e8859f0c2e3772078c115013600445ba8293053235cc8e88d70811b1a5c0d380110316056c08a809b01d601543488d6f00e202bc8dc87050e161c2440487ef0ff61b6437a871902a202346e0907508ce11a46df8dc31b7a10840198060811b01c432986470a36371c0d1831d1b761bec1b384550121004634886530c8e06640cd819d032200443ba808d01e20c748e78dbb1b8e36246d6918b1b6a098413282670046009c0ac846302b6370403a825706fe47dc6db91f323a21fbc69286eb00f1095e08a8dad239e06e48708725239a1fbc69f86eb235601e469240f18eea06440ce819b03321a5c3498695220a03c41b98257090e123c240848b219a462430b86130b6636546ff8e151c2618a48b4846708ca0e941458de50946382c1bf826b086629ea1b9c6910c8e1a4c328807300de01d46c58d271baa462483a846709b213bc2b88dd70aba22e212bc0f1220a02343ba8191033a066c0cc805504ae373c6c5809b022a0dcc04886f307fa1fec001912e86e744146c586470d26194415182951bba372c30b86130c5216cc2b88dd709de374c2ae84d906e631ca1fec775032244146c58115013634da12bc7750322066c0cc80550d220ff412b90b7022a363c6c886e71a76)))) (q (q (ReplayFast.packedGroup 6 0x65c6a7809b0ca6191c18e80550d220234110859f0802185c6ab8d690b4e357c83a8d610912024437788090dca023a200c399002235340388d4f0136356c02a86970d260a941d28b5b0d7a35a430288b8873307640ef82651aa9023602a803f0342068c6ad80111a9a354c0cb8d4f01360234038829f0ca6191c18e86970d261ccc39587cd10121bdc3a2839923ba0e9415b8b5b0c3217dc3098d688733068401f80111a9a068c6ad87330f9a1bb4047c08f05f70d246aa408f802206846a68071032e353c04d826123a2099c1b38d1c811b01c414f869122761ccc39587cd10121bdc3a28091069235541328261004e099c23182af1ac2355c244847d23d900fe329864701d6023404782fb007e0d8c17e831d0e0a124c2008093092a0bf41b180eb002206941cc80af05fa0a7c02a834906ee089410f859f03b2076c30b826523b2368c6ee8d270d42366c0e28b5e86ef1a44399872f0f9a1fec386877301f60ddc29d853d04ae07345c1440185fa1c140578071053e0d8c075801100aa12540d283990802076c10f87330e5e1f343fd86f70e1a1dcc04880fb0a820dda2fec691091212348fa439986c600440d28df91bd60e642fe82568927023404782fb007e0bf4382829f00aa02741fa8493092a1e5c716449585fa1254382479780e20a7c3cb89bf8692376a3cbc69104ca0984013826708c6435c2448e208927015414f82fd013a0fd438280710022124c3cb86a1091e47aa3cbd0db23ae1d2e133826087eb185c309859f0c320fd41124705853e00441fe89bf0e661cac39787cd10121fec37b86e10e8a1dcc1bb86a11b0a184c30c87051ae6027415b47058c26004402a86291afe027c240843901220004031440186924764200839904ae2d7c0a6853713da071c5aa44019b9a471c6d3403f802200fc6bb808d1b22023c54180eb07021adc17d80550e9637bc38284011c121e5c8ee809d0d791e5e30986170d22193c32385bd20ea380428d8be3057a098453f82591b9d10060088d7700e22a0c07580550d220a8424788b923ba168c11087330f9a1bdc3cb80910802024c7008d2d0a3647445f185d91b9d22e61508055013a024437786f310121fec3a2872f056e088430c85f30b3e45e2382c0111aee01c45418055038a0e648ee809d05261af4704848f21ae099c1308dcf218a09a4696915f1b511af614986170c26167c30c822107eb41a415b403f811a0bec0478011032a35ac382803f05260a641508d8d1b16367c13082bf0c2500fe02a8d8f071a363404e803f1b3e185c309859f0c320adc3a487fb0e5e088489b91fc876b09946c5403f8be200fa17dc08d00220fd41c082fb1aee06546b54381832e068c6c842fb81d602341fa86b706fa023c382874b05f60a4c14c82a10d7a477217dca8300e2015434882fb1c06027c24080910dde1bc4379880910161fec36c879f0e5e08842cf86171c12169c6ff90751c02146c22c83ab000e0bfe205841300c50bee3a582ff05f62a0c0578055076a088439987cd0f2e1004700848707011006348907508c637fc1d584d9091610021dac59f0c2e168c704438180e2015437b86c70122027485b838100361dec1d983b50feb20343fa86448e972a0c02a874b043e1ccc3e6870d23720464702474b85260a641508de10d7b373c35e8e088e0b023c046819506f60be4249829305320a846c68d8b1b3e1af613082bd0c25124e02a80eb00ba124a35bce07032a36721fac08f011a03ac00880550d2e194c323869506c60a7c17e831d23ee1bec1fa83fd00e212540d286bd1bd602745ba81111a921adc1a4814d1bb627f4132826102fe078c14746b78d221adc11287330f9a1bdc04884550c0e38847169075233d1af617e85fc8d6f167c30186171c5917f6038829f00aa0d240a68ddb04ca09848e881d904ce34cc10f8093005a01e484a8732892b0bf414f80eb00aa01740cb8493971246e438587ef0e6247fa1fecd83032e35aa1fac2fd07fa0da400883f509aa36021fac53301d6191c32883f487fb0d8c07580110a6606948fb86470ca20da40a689fd038e2e6c29a83f589d22e02047c08d01d6004434886530c8e35bc6c48195032e0c746dd8dc7011e03c428d8dc108c6009c132912e81e30d948fb408f811a36240cb8dc70d8203ac0ca8dbb0ca6191c18e80111ade01c402a8691011e3724309861901e236d41328261004e099c2318dc10a36095c15f8db7013a0a5415a42578d222d4c1b88be881e302346c481951b7600441a48d6e811f02346c481951b7600446b7912f011a36240cb8dc7032a36ec35082a30d8200446b7807100aa1a441328261004e099c2318dc10a362fa46dc83991b6e027486b408d811a095c07883f5011e0be44d88db8811f0fd4046825701e2068c6e386c1011e44440088d6f022a026c02a91b921c21c14385815f10121fbc692871f0dea47440df80911b6a157414e8dc314ea37221fac257034602340788dc7011e045404d81a701d6015434986950d7a00fc309863906de017c6d5802d1b7a11bc692436f8db21b7440487fb0e0a1c8c07a83fd037d03c60d18115013601541b786b701e21c8c39287fb0fde1b74384872f0dea1d2c02f811500aa000c07a84d1022a026c02a806508260fd48ec8deb053244dc26c859f081e37921fac02d000a0004015809b00aa) (q (ReplayFast.packedGroup 6 0x1fec36c87930e121cd408a91b91ae900fe0088055011a023c0cf819304fa184c30c8493007e35bc6c48dbb1b8e1b04038809b01221bbc40487451a4244e46db4d21811e064c01f8d89013600446b78071092601540468dc70d82024437788090f4a09f430986190c52370c4acc55d0872127a01fc49304fa185c2cf808f032602340088055007e25646c18d9d00e2026c6918d2b1bd60dfc35e81d903be3482695c6130c2e1a4432786470c5216f4712907508fa3882691c0910de61fec3978495226e47ea690c2651bb52566249827d0c2e167c04781930022015434889591ad6026c5418b7504ca009c0ec8463092a01d46be4b75a22635c40ef849495071a44243848b22512566249827d0c2e167c309808f03260154348807112b20ed45418495090e122c8fa4a83813a027c6c686291b310ed60ec81df07692566038803f092609f430b859f0c260154348864f0c8e026c2de83ef20ea25640ec8015000a077c1329189090e146c04886ef0de21bcc37a880910161fec3f786d90e2e1cbc3e5805f02a208941b881ab0a89256630c849504421204243872b1c3a202431487452272379a45cc09106fe1e5e86982b6807f124c13e86170b3e023c0c9819f011a00fc02a89591b222a0c7038071013612543b9c691090e122c70090751bfd124e13e8613011e067c249829f05260a646e783671bc1124e13e8613011e067c6dd829b052a36d46db8367857a098213ec08f033e09f417fc2ff05420a8c6dd42ff9b920a7c704427d8926023c0c9819f011a004402a82ff1b0a367c7048e2d219a01c404886ef10121b641b38ddd04ca078c6d9827d024238aa1b3c0110692361217fc493011e067c046801106ce371c7038d8305fe26fa302d1311c4110068c98e0e85ff00446c1807100aa1a44132802703b2078c2318db11c4200c424484950122167c2d386ef1c32202417f43678926023c0c9819f00aa1a5c3488693091e0d9c1d284010ee601c404886f30ff61e4c30287971b1236ec6e08db70d4222e23cbc7970d261a5c0cf8193074a1a440ec81db150609948ec86a11b16375445cc37f0a362fa23cbc48f00aa01c404886f50fde1f2c37987fb0e5e1bbc40487450d261a5c0cf8193074a125410f85a705f22dd435087971172365c28d80f096eb167c2478e011bfe373c6f0851b04ca0984013826708220acc26885fb0a8d1e5e35088b906fe1e5c07848b980e2123c3488be911721e5e28d8de68ee71a4c34b808f033e064c1d2848f002235bc6bb8d6b1ae635c4350837f04ca22ac0ec88b888031a4c34b808f033e064c1b383a5091e004403984011ade35dc6b58d7303be0dfc45c4367891e124c00880550d220d9c0648d6f0ee6444c6b891910122176483a84630de6459c6bd83ab07721fec6bc879323251dce008805504ca474401381d91a3e01bc0168091092a1bbc2cf85a7101235ec17fc6d905fd0d9e2478493011e064c0cf805500e2024437786f30dea20243fd87ef0db21e4c39787cb080218141b38d891b22365c6c591e10d42146c132827d0a8e008c8ff810d09a20be40854367891e124c02a807101221bcc3fd87930802181437a87ef0f961bbc40486d90dca023c0cf87970d421dcc28d8dd504c2474413383671a611e5e0388dcf04c2474413383671a591dce249808f032615142ad87731bb11e162dc840e8ee7004434b869123a2471c0c58a3b0356057c13e8d228e0b1a8428d85570a891bb63488dcf1baa1a8428d8ca88c0b0154348845308c6009c1d583b904ca37446da86ed23111006247849300aa01c404886f30ff61cbc3c986f110161e7c38b86ef10121b940478193033e1a44200907508c60eac30283b90922119c38287850ee634bc0af91868f0b01c46de8d250066057c03d477380aa169c89b470580aa36246ca8d930ddb169c8c946058d22023c0cf8193091e015403880910de2202c38b879f0802118c1d590750de61fec3c986051b1236646ca84212269181604781930d22067c247805500e20244378880b0e2e1e7c20090750dde20243d283491c0637fc2ae842109311006038848f0bee0d24700851b0bb210022fbc3491b21124e0478193033e004404d809d012635ac6c88d8d1a4247441ccc3491b15023e046803f002201546a68d531ace01c41cc91e3011e35541328027092635a415085f7092a027404991e51aad17de32386510b3e169c6af84e90821124e01f80111a9a02346b3808f1aaa354c13091e3073201c402a86170c26167c249849505260af46ab4495a1ba0882047c03f011a359c8f18d53073200446a6807100aa0a640478d690c2e184c2cf82210e661f3437b80910927027404f8d570c52358a047c03f1aa60a640468d6723c600446a6807100aa1a440478d610a36176465786a11ab606546a7809b01221bc440587170f3e100622f801702c20542047c0550d2241d42318d5f07560ee42d38d5d0066106c1fd878f10121e141e6408d807e06846a983990022353403881a31ab60a7c0cb8d4f0136194c323831d00aa1a44327808d06fe1bec0788d57011e35a430b86130b3e18a411085bd1ac61ccc83a87cd1ac21bdc23e8090811f0e640088d4d00e20a7c04d8055011e1ccc3e686f70dc2024422a8483091a46346b0408f853e44ca046c03f0342354c1cc80111a9a01c40d18d5b053e) (ReplayFast.packedGroup 6 0x181424f855308021e4c3ca87fb0fde1bcc3858091053635c46ed81a10aa2355426881150dbb02bc07a440180aa1a441ff83fb09a20ec42a884008c0b109c032800b0c2618a430b859f002200fc88291130c09022e02a803f220a004488986170b3e019421386b90016184c3148619011618166eb829b0c091ae634887a90f5a1fec3bb87930df20fec04883ab07620a6c2318dd480cb002c01f801100ca35dc87f8d7480cb002c30986290c32185c2cf8055084e019435b86b91b22380c0c98d5b09b241541ff46cd90121e9424d46b9801600fc87f81951b1d1ade1c086b680cb109c00586130c52186430b859f00aa1a440328533034602347018115015e1ae41fd878f0f2a20243f787a50e16127c38c80f48d73001c8934065801600fc0328e0721fe37e2032c4270016184c31486190c2e167c02a86cd033e1ae405780648d9b1a44701855d093e1ea43fd879307f60eac1d88ac28d73069c005803f002206942fed0ff1ab10e668b587a880cb015408a8398801700fc0088055001635cc0328de1032a067c0d1800d1b1a355c6f5861706d60454057859f1bca109c245839989b203d483083fe80cb00fc882800b1b9600441a48d728017004401f91052226019400586170b3e16cc2fe82950732065c35c86cd084e1812366c011007e441436646b9807e441400886b90d9b35ec1a48dd28d7300fc8828011091626fc1fe43998bfa00fc0328011220a0e62302c055228517f6005803f0c2e16cc2cf8065002244148898055070217f46c58d911b2a3674148819f084e122c6a7809109b2474a2fec0650702002c01f86170b66167c0089105222601540c981951ab609f46ff8e07084e136424586cd07fd002e0328011007e44148898055001a09f436e8605007e4414006827d00ca004435c85fd00160e661cc8d6a8bfb12242fe400b802200fc8828193001635541a48d4c8017004401f91052226003413e80550122181437788090e8a1b640c980650d721a5c34a800b1b9a481411a8031050e0abc02f9173022244346a0400b802200fc88291130692032412c800a8d73004401f9105222601546cf8ddd032e38b486680910dde20243a2920304d20aba302c03f220a003413e80650022015439a91d700aa004401f8065001a441413e873522261a4435c874d0bb217f404886f30ff61e4c1a48d6b07fa35f40c9907508c635346bd83ab0772136467583f8880301543488e2120ea118c70c83ab077210022fec6910bfa123c302474da226362c6b8912d0326065c0488d551bb61bc437986f5015e202c3fd87ef0e2e1c243e586fb231213641b280fa8df71a84057851b02a214bc2a246b9a2261a4406486fb05f20d246c5912d0326065c6aa8ddb015e1ae435084d9195e146c8c44605891a065c3024749a0ea388239ad10522261b761c08d911aee38246e78e0703261dcc6ad8091015e1bc4405879f21d2124e3b980910de61fec3c986911c02440483a82f91bfe136435c436f807e44146e7801122260154348803103ba006c12e83ab0bb22b0a032c065007e184c006836f0c262b2c3098011007e441430e91d686df1a4c34b81a7007e0194309800d074a4414008869106de124c6088be5181209646ee8d711b9e1a840a7814d06e2376c0d08d55022a4382249d10506fe469c6e7436f807e44140328613001a09f43498697034e0e9400880550d2a124c1bf836f1aee01dc0af818b0516274a249d113056a3044604860723ae38221b7c37f1c120dbc2418489091a468a1b7c011007e4414889805521a90196349869500ca18c2047d1471c361214711408d9c0e06846ad4065811a004401f91052226015434986950c2e16cc31c808f06de0a44134826b09261b740d18d3300ca119c36c8e2110124804370c6ef0121124e01f8493034236c411a8df88dbb023c1b7826b0d261a5401f86390c2e16cc032808f06de09ac14886930d2a00fc31c86170c32069c00891052226015436c86dd10121fec3778749012246dc89c84851a5a1b062338e00892704546a882351ab1019602a80651b56109c705846f1a5d0dbe01f86170b66023430c910500ba376c0d181a104fa373c6aa91391b5a465a047c6930d2a00fc31c86170b66023430c8011220a444c02a869706de0a2c233808f1bb6374c6ea81a3090a09f486a408f8d261a5401f86390d2e44141b7828b08ce185c2d9808d0c320044889805505221b040d1808f09260dfc6bd8d7d090a0ad2360c03f0c2e16cc00891052226015470c8e21090a4352249c291011a18641a4808e86df00fc30b808d0c32069c88286970d260ae41d2827d011e0dfc5438371045a29b2047c03f0c2e16cc02a8e071bfe06842138d5b056604543a680650f9a1b82046c1a7007e441400886970d261a540468481091e121c2458a83219a462430b85b30c72384c233846522d2128c0c5828b1c16057c13584331395023630c86930d2a18c4008803f220a444c02a808d04fa024404786ef10121d1489c8aba84fb389c14a8dce811f024486a86ef10121d1489c8dcf04d236a2046c03f0c2e16cc00891052226015404690f506fa023c14887970121023e01f90f506fa067c882805500ba3554895811506de465a046c03f033e069c88286970d260ea41bd82f9011a0a446e6408d802200fc882911300aa024437786f31012))) (q (ReplayFast.packedGroup 6 0x37c237cc03f220a37322fec6f50fde1f2c378880b0f3e1c5c8898691034a17f40a880170df20d246ff8e0920ea117c70046f98de2202c3cf8459231117f634885fd08020d246ff907508bb38042ec845c8bfb1a446e78d8b1586376c6ee86a10a8a06bc0d58be9159e2682249c03f0016019424f8011220a444c02a84930bfa1eb40cf8777029e0dbe37c8090811b019401f9105011a06540cb836f069205222a3cd670a363582046c065007e1a442a381a3029e023439a878f20ea0dac3c9c34922951e3e0d18065007e441439b4735a20a374c1b586b6829f053c14d829d1bfe0dac704414fa20a373c6e9836b0e690236008803f220a444c02a80910a8e14b43a486f30ff61c2437788090e3e068c2998691029e0d240468d908e931bcc3fd87090dde202438f81a3007e44146e7878f1b151cde6e9870b869237fa35cc7fb0d7d1ade8c484891bb91816008803f220a444c02a80910de61fec38486ef10121c7c032800b1b9e46246c58d551bba1e5c6cd91e68a8f01940058011007e441488980550292127c2a381a50bfa215c14e80910dde1bcc40487fb0e3e1c240a686051ace1ae46ce4605829a00fc8828065029200442a381a50bfa215c14e800b093e444c348851b0d6e41d46cb86051ac11ade0328011007e44148898d951abe181608a8e108bfb002c01f8011034a43fc032836b1be1151e01f8065220a05240cf834906dd127e348849f23f238649008748893f184c1b586291c32120470a449380ca002c01f861306d618643148e191b2a256470a436f8d2237fc70390750a3638020a4d1890a36376a032c011007e4414889805500ca127c0a48d851ae2302414e809082930dbc0a443818bb238021b7c4930a8e01941f7803f220a1a443238651034e06540cb86b71b9e38241b78d5b09de136470085d90a36318a0a4c1490926151c24f8065002200fc882911300aa0e042fe80910e160fbc34886470ca213bc0d2873710ad17f624985470016004401f910522261bc4405871702a202bc2fe8d5a870305242498547093e0194008803f220a444c02a814f07020244302870b8346373c14e8e088c0b00fc882801100aa1a440d28857053a362c6aa8ddb09b2146c38c8dd50e16118c3f783ab07721e541fc841b1ba10e062a386910dde1bcc40487fb0e3e1c24302853303460e04046c08d022a2aa438c46058de61fec38486ef10121c7c249800b007e004402a81a521fe363c30286b9822a06e487d91b88c0b124c3488d670a36358423186b907723572249c547093e0194008803f220a444c02a80eb033e02346e78e09053a0244378880b0f3e0dbc5628e0086df004401f91052226127c02a854700ca38246e7829d01221a4423186b9077237f20a4c54700ca0fbc008803f220a444c02a86910c8e19440a6814906de069c0c98195032e1adc6ad84ef1b9e382426c829d18c61764249436f86de068c032836f10ae067c1f7803f220a1a44323865109de181439bc29d1aaa376c26c8c630c1231a2302c36f033e002c01f90ff093e0044882911300aa024437987fb0e12363c6ac871909b237e21b7c15b0a8e127c032800b002200fc882911300aa373c7048d91053a05740af80911a8a34b43788d9b219e202c6d482670d761cdc1b74547893e0194008803f220a444c02a873501221bcc37a87fb0fde1e4c3e5860518122aec0cb8193007e441400880550d22475c1a485471bae35546ed8dd50842136423183ab07f134863488695010a00840268ceb88c611ca604c06500221a444e984630d720ee46bc4abb86922aec3028011007e4414889849f00aa019439a80910de61fec38486ef10121e9438f8dd71b1610843c78ddb0aba1262565c04d01092b0e6c5815d1a812aee1a4815b0c0a004401f91052226127c02a80650e6a024437788090f4a1b640058dd71b1610840af8d271b36368c01884990356018238cc055022a03d2382c3b908c51816008803f220a444c24f805500ca1cd404886f50fde1f2c37987fb0e121bbc404871f0e32274c55d8ddd1baa151c6c587970e0a1bbc40486d9001600fc882805502b6366c6d1803108de18146e84abb80ca1c641a489d3807e441400889bf819246446c2445f8bb2117a382c78f0e0a376a3c7c011007e44146b880550f1d1e5e01f91051b1600446b880550d2e349c0c5815f0e9a376c3c7c1a11aaa04548dc836503711d3634886a10a3628ea2a3c193032e35546ed84d90d42146c2a347358536481a38cc49f00ca004401f91052226015423287191bba374415186b901211c6624f8011007e441488980550536024435c83491af11ae637788090db2015401986058836018a24fc065007e4414008848d1b0a377442b840186923822032c00b007e441400886130c520194245847f1c4a375c6bf81a301170d24701406580ca002c30986290c32185c2cf8011007e441488980550d22109c35c808b0802127c1ff83fb09b20eac1d884631ac2064c6cb449fa2261e4c3fd86f301220a6c24d8dd68803015401f91050022444c30b859f00ca109c35c800b0c2618a430c849f032e376c2008e24893f022c02a803f220a004488986170b3e019421386b90016184c31486191b163664200c29b093e02442a986f90f321002045c055007e441400891130c2e167c03284270d72184c30c86910116) (q (ReplayFast.packedGroup 6 0x16e4825445d80161a446838cff1a36414c68c82fd18c505261a48ddd1b6a355417e8d2282630d9c04781930342052422e8443026213bc00f804104ca127a277c64f0c8e01b40808784893f0d246ee8d271b161adc6ed445d80161a5c68d8d191a060d2468491d103161adc67d41498342064c1b3808f07de1a5422e84ef093e0522277c6530c8e2b4a22ec6930ae2002c3488d1b20a6346468a8d030d42157464b43678c2611741a483671ba91176309836708ba185c2cf8a75053613bc1a485f68d730af469045f7832e01c46eb8d8b1b6a355423e80a300b20bf437d44ef8ca6191c22e831d14ea023c00586950ca2069469584ef04ae414c2398441076e13a420444ef8c2629d40e282bf1a4111763098367034229d40c9808f07de11740a4c3490d2615c43488dd71b1605246ed855d17060dc464b445d8ca6191c18a82450a8d023e04782fb80163022047c647233e193c2e08653011e3704711916f0d82467c711916f0c8e193c2e086970d22064c0d08e210d4232a41a4814d1baa295c8e8818a811f467c17f86470c9e1704047913d00e21a5c3298735063a11740cb84ef05f6094c8e391d104c209940c5826703b21bb44e98dbf1aa636242fb8da1076202bc0af8037012a006c35c807893a70bf46af8d4f1a3a169c04a84948ddb1bb48b285a30ddb1a445c3814d13ed0bee37682fb225d13be323864f0b821a5c3488dc91ad2386c17e85a5170e475c0a691d1031627da22ec6530c8e1cd418e919f069213bc22e82608e6b191c8cf86970ca61a4c0c981a10e6a091418a83a3159e095a360c31d1ac20bf45d38bad06920da42fa8dd516b21b045d442fb85fa0bea376c34913a5151e00583491a1113be3768dda88bb11742a38d2c88bb191c32785c10d2211746e48dbf1b8e146c2d08b8688bb194432384ef0d2214545c38b730b46117470d47358c8e193c2e0800b0d22341c68d8d1120a61cd468c4d2d8576095a35cc6b90dd134ae34a84769a4b453c03e45478a36151c17e8dc6981330246874d238d22376c0a48c638d422e3a4e9c6910c9e191c6e985c113a614545c34c09848a37ba569c24506291e7e0058d0301463452376cddd0c9e191c6e985c113a61bb214dc79f05360a646dd479f8f3e373a567c51b1bf12b168e086108e031fbc3804ac386fe06e255dcabb1ad109f6713827d1b952566323864f07de17046ed89d312b12aee2ec8d5495531a44654853b18c1274e6ee85a71b6925666ee8db51aaa1a8417e8bac8f3f0a7c6da46cd81221b343774797a1d61b6212bc0f104ad1e4e1bf82568f230cb418a478f95a637b23a6c6a10c62187465947498b7232a239bc2611b9d1cd635085a719511c5e3488cb31956180c652470b8c721842378c0910bfa1bc237dd11701211be614c90d88d830afc13046b782be1d32302c7910bfb202c3cf45f79b6a4744692449fa3a211da249c091223203d222fc42d0931100625286388703076424a430f852a0a7c6db414f90ae3822045c02d00f9019618785bc807f1a4423140118c9e191c882919c80170044005809d0126027c01f8d731a3e35fc2338a7513a500fe0328195032e100401f83491c0d00fe200803f0016027404f808b0702053c049916900ca065c0ca81930d22191c32883491ab6382470085d909d245d47024401807e002c04e809f01160e040a78065032e06540c991050d22373c6aa8ddb1bba1a842008c6909aa3762200c065032e064c323865109d10e06309836b1bca18a470a408b80ca065c0ca81930016027c049803f220a022c0a7840106920e0222ece2d09b235a21c0c6510c8e0fbc27786911c0e356c7048e031a5a1364233838118c51006328864707de13bc3488dcf1aaa376c6ee84d90d4231a20a7c065032e0654005809f012600fc882808d0692381c7018d2d0a361b02046cddb1a4e375c28d84671ba9022e03281950016027c04e803f220a184c046808b0c52472a046cdcb0c52375a032c00b013a026c01f8d8d00ca43fc6c740658016026c01f91050bee362a005c03f00221a44032800b1af641d41b589d2801701940058011007e44148898055011a117c0c98195032e053c24f80910de21bd440587ef0e2e1e7c3e5873706d61a4439b9075092610041a4845c8927373c8c48d551bb61bec6ee445f811a0194008803f220a444c02a86910926068c0d0814f0bfa117c3c790750c0a1adc38b880b0de21e4c04846b782a202bc37c4605807e01940d1814f0022441488980550d6e1d24048445f8bfa124c0d180650d22056c302845f0e1641d43c9470b9c363654047848302be45a222fc15b0c0a17f401f80650926068c0a781a1011a0044882911300aa1a4404886ef0de2202440586d90f3e100438590750df20d246c88e0121a2045422f800700c11be61a48d5a8c0b17f401f80650926068c0a781a1220a1adc30245fd807e124c1b5878e892700fc88285fd092601940a78857053a002c87f8dcc8bfb124c01f800b00ca127c0468011220a444c02a80910bfa43fc0cf8857002200fc882911300aa0244378880b0f3e023434886f90e6a41d43cb8017015e117c6b047978e6a1be46c7869120ea004401f91052226015404886f30ff61c24378880b0f3e1bbc40486d9011a356438c811509a21e5c22f8df28f2f01541d580070812104c030473580ca) (ReplayFast.packedGroup 6 0x3c404b8d1f008201b4221919e81e3076c07842b59b062a0c6bb8d6f00b20c3c6b9800b1a021a4c34a8d7f014a35d41218d6d0c72076c24a82218b3e1842046c0111ade01646be8075011e35dc1878d7301921a5c34983a51ad60dfc050808d137e361424480910dde20243a290d72272099c2f9838104c502360508d7706fe35bc02c80c9011a11543c982f907e9023603a808d02931864309408d8142016445c4011811e02347008149032e0ad40cb801081e3016407840119b7601c470384870a3637bc0058d0f0c9e1a5409c824304420bec6fe859b06ce0044132844306ef007c03643679b52378434b86910d2a373c14382690b222a9a17dc047209108866f0800b1a1e090c6d481db0526016434986951c06029424a859f0e150526046808f1c02052428a8220856b381c28d8221829e378432786470d261a5431885b90c3a1c5a0a4cdef1bc236440508dbb052601640058d0f048636a40ed86130c32185c2cf82210e5620243a282b304ce09a439b40f18eea1252046c0f1032e0232098cce30b8a33ba046c08d011e04c47118e210d42388c6f38dc10c9e191c349869505f504c60a480f1011a023c1b38131056a371c32786470d261a5431885b90c3a168c88e836919dd0ad632786470d261a5415a43678ca6191c716851b04ae064c18e4149811a023c32786470d261a540a48dc11bce388c71086a105f718c42dc861d0b4633ba0a4c693011e1a5c1d080f1011a193c323869502920bec6e382b58c6216e415a42fb829204c432786470d261a5419386310b7218742d191c2856b1a4428d86a10e2e32bc158c5f31951052600586910c9e191c34986951a36372471682430a360c9c31885b90b2e04cc17e81931ad104ce5c38b8b0b862e12098cded1bd6146c3508ded1b6e1a4432786470b461d22078c08d011e0c3c03886970ca6191c34983a501e237046f38e231b2e01641bf80a1029238840d0831d1ac22d6c17e8b5f0692181c2fa8dd50e960ad2078c08f01e206843298647063a1a4c34b83a5026503c63498697011e0e94046800b0262342c6db8d8d0f1e37b46f5805901e105266cb8e2300e21a448fc86a101222fa4377814d10121c7c0de855b1c3d04ce28a825682631a4c34b808f074a0234348813102920dfc0998dc919ce371c28d889901e1052634986910d2a367c6ce851b0e9904ce3498697074a1a441bf81330a2a2f8c5f485f522362f92099c0a100b20c3c0388e2d23f2146c04881490f261bcc17c87fb0e5e090c10f81db1b6504c600586911a36340c8298d1906fe1a845f4410180b2088207bc6970d2a43bc13040f1861e01c434886530c8e146c350814904ae2fa418e8133134206d40d88545012230043e5408d8d2a023c046826501ee0764013830f0ca6193c32386930ca2064c0cb86170c260c742cf80f10c7216f4274904681e3065c0c9800b1a0e414c68c8cff00b203c411080af05fa0dda07bc08d04ca076404780f70262370207bc6930d2e023c1d28695011a098413281e3051e0764013801f04ce0c3c32786470c2e184c2cf86190202068407b82fb0c7216f4221904700da13440868249026e11bc04182b11b12371469f8dbd06fe057421789fe8563016411087330e561f34404870d0e8a0ac41bf86dd1a9d0bee0058d071a061b3c02c837f0d7903de2cf81d9004e007c187800b0c9e191c34986951a1636dc6ab91dd00b202bc11386390b7a1ccc22190470f9a01b4268870d021a03da080c6930d2e0e94013801f061e01c432786470d2a06941b382fb0c7216f42219047020201b217dc00b1a32121c17d4367804e002c32786470d261a546858deb0a3618e42de82570212411a17dc00b1a0e340c367805906fe435a046c08d05f504c602c8de71b2e0dfc05086bc811b185c04786530c8e02340c9831d0692065c0c9859f061e36d46ed8d5500b2146c05782fd01e20ddc112408d811e02340d08349061e372c6da8d8b1aaa01641bf80a105fa0fd2046c3490d261a5c04783a51b6a023409842ff814a120404842fb869237520e1c6f50121023602c86930d2e023c1d2854703860d2402080770d261a5c1d28491061e01c432986471b96362c6ed808d01421e4c243814901220be418e86f302661fec036872f088646620e1c69703160d243488dcb1a4e362c6ed815f06fe146c50141498d2e194c3238693062a0e8412b41318d2615c43488dcb1b16376c6eb837f0a3615745ee408f8ca6191c328808f1aee35f46b7807500b20a7c09889bf1b0a471c8e88261091235b468f8267006e349404a83fd1ad614cc3508193063a35346c084e905fa13545c041319ade0a7c02c8d7d00ea29d430b8d7f0b3e11f40a491d104ca347c0ec8130829335f453a8d7f08fa185c2cf919f1ade002c68086530c9e194417d80990146347c6b580410292064c0e142fb853e01645ba408f811e0bea0e1c1c302fe01b412080bf080607cc01441498c2629d435c413181321252047c08f0016344c1228df2811f0d9c17f808f0c9e191c0a481970262471c8e88265004e117424f80710016341c68d8d031a0a33ec02c8489006e02548a9445d8262474469541318292191c098836705fe023c327865108ba16e48b1445d869237746da85a30bed0526329864702620c741b3808f07de193c0a491d104ca009c695845d093f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4e40187128e9b200c3d9474b90061d7a3a4c8030fb51cf6406873c8d7f1fec35f47438ff61ee237fc7fb0dfd1b8640486e08e8320243ce47398f061e0239bc7830edd1cd63c187588e671e0c3a1472f8faa1f4a395c7d50f851c963f887e88e371fc43cd47178fe21f72365c8110d951c5640887e28e171ddc3f047098eee1ef237ec7770f591bee3bb878c8df31fbc3e546f78fde1eea37ac7ef0e491aee40586ba8de7202c3c346458ff21912365c7f30c8914c63e2853080371b2c00d46c38d86006a35fc6bf00351aee35d801a871b026c02a838c8ddf016437c46ed815e03ce02b80f28dcf19d434545258d221492293c6910a4d14a634885288a471a44291408d88a60232372c00b22a91b7633990a28d8f0efc20446c18016346a35cc00b1a311ade0058d168bef002c689454580163442277c00b1a15127e0058d08893b002c683445d801633fa22bc00b19f511560058d0087fb002c68743a78bd61a7a1cfc12103750e368e2805e87031b6c40586fd01950dfe13a875506d71fc43a043678d5e18e21a5c357050d0c3e3599066861b1aac17fc6750d0d0ac63598357207109f62f7847284af1ce438d40c9874e1a6c1cf40919f2a0bf4786408d8022066c008808d06f61a4432786470122032465782c10c2632ac2dc825710ad032604880c90022023413e4091802202344d88d75002202341bd86910c9e191c15882c10c26024215ac53b15350ac6008827d834626c4567408d8022194c323808d2341095e2fd8ca282731ddc3d140918b72215c38b85f505610236008819500ea068c0468139048a0242113c4a308e5024617c809101920234008838d03460654152836300161a4468190531a122f8c1a583830ef620343a890fd0642266c4988b1c8123023400881a3032a01d40488139a38e47441308267048a002c6808d0320a6341467d80af006e057c04a807902a21b94078c8090e2902460088195048a002c6838d09053217640788d1a811b0044186800b048a33fa008c1391be602340c88010811b04e46f78011044e04e414d8075028e194c3238199062e032434986970742095c22a808d220a08dc13e809104fa377c6c7805701420dfc88590d6812301d40cc8d4f1aae12741bf836a811b00440a386530c8e066409c831701921a4c11386970742095c22a829b00ea0ad417f830f011a06741b38ddf0702363c87680a106fe435c04886f304b21fec6a0870907f90e0632986470022066409c8317044e1a5432891ab01ee11dc23c838109d2467c1db904686cf06646a78d57014247a209cc011032204e2157c06f012e09bc01b80788273004411381390016344c11e8dc1048636bc0ed8e01061e06646b0805705fa087c39588090e8a379c0a380c91b2e02841bf82af04b2099c8bf413988ba08f4121819103320ad403a808d1b7636446f08da9052602840ed819d1c0e1dcc24a859f0b46185c0a7408d8d261a5c1d28199056a194c323831d08ba01d40a380c9061e095c22a8457093a02346c68d891b0e0bf41da91ff0e661f3437b86c70122025c37380a906cd02361878199056a02348d5849f01420dfc04890d70dde099c4048261229a1c7c0ad84ee811b023407b813906fe45cc86b41399a5236946e5826d027113be0dc810f1a7a09a46a0449f856a36dc6a18da523ba076c87283fc893b06646a78d571aa202841bf90d704ce09a41308d5488bb01d40a380c90332002c34b86530c8e1a4c6878d0b19fe064414a8057074a1b3c681845d06fe09848828267063a435c22a879286d7441402d88a31abe0dac55d445d80ea06640058d0b0d9e33fc681805706fe117467e80a9021e067468c848701221bbc37988090ff61c7c38481bf01e603d417c853504ad11760058d091a161a5c3488695235633ec145826b14fe06742878d1887fb02a408780f2844f002c1138239047634321b3c03b0035089e0088191044d0bfe17f8d588537002c6864227801630240088693044e0a6c13091d1057a067469583f500d615bc254429b802206643298647063a089c122836704820a6c1c0c6470c9e16e40a380c9033219440ce83f500d613a42078381224a37ea1fac65105f6131a1c0c9591ba50d9e008822714ea09141208ac5057a098414dc6970d260e8c00881990ca6191c18e829b1be6193c32981f304ae066415a814701921a5403a845508ae37346ac82ff08ee11cc8d580411b72077c86c87330f9a1bdc3638367021a01b41e98029014e006c1c08d3b0076361a1c0d1af1be90d9e37b870d012203cc0548d3b0146351a17fc2fd1b710ad602b80591aa5089e0a380c90332002c6838d131a0633fc02c829f00ea0bf40788d1b091217646848261238e47441338d0519f6025409cc0371a4903c603a8059001629d468a879f08fa024437987fb0e5e1dd411381d903be09946844011801600440788d01047a35d2078c011001603c41a48011220a002c684823d1b9903c6687823d1bdd023e22080db00d9023605080951a5100460468197011a00446b780591afa01d40478d77061e360c0788d850d420ad46ba8d851ae6002c680864f0d261a5409c824305f635b431885971af218742c88ce2856b36146be80751ae635fc05282ff0c3e1bbc40487a5093a15646c040f19aee0ad46ba8d6f1ae6360c541800b1a020c3c09c82431ada) (q (ReplayFast.packedGroup 6 0x3aa26c5c7ff216a2dea6c3c6710fed36161a186e69b071c943b54d679ace3cea6bfc6651afd360683f88149af735ec1824d7f860a1a0c6bdc6d5100d35e625d85289aef199416582df1aeb1d7c1824d738cca0b2c1b290929adf1c4c40a48cd86ae23326b6c3e30fc535a6356868a9acf3b1c0af8f5683e318ec31f84da83df07bc0f8865a9ac7199c3524d618ef61df485a8801204d357e022806c9abb174c2e78c4a9ab717242e685c51885356640787fc9aaf15e42c94ac5958a40aa6a9c4b309d51fce3f983f886133c742d18f0286030c0431e83089aa3146c22c4d4d876e131a6a4c6eb00f5351e3ba86e89a8b00b403d4d438bd616526a0c03d01950e06218838100c134ee32c84c88927015c2494d2d8b0e19ec32d49d3a2460aca47cc2cf06ba0bc247bc63b0d4523d683d877c8a7f14fc30386a291e70dc486048db8106063a43bc1d510ed233615d83a8917b0cfc82c433b8676228606c82f0911b082c177484181c20cd41784811897614923e0c5f50d491efe3df88410a5a34ec46647bf8f7e1f043f5888d102223d2446c7c10fd623e403a80731a0623ca3e0c7c10e5634b485547bf9142236c3df88f70d5634ec46688f900e201d417f8687117a191c33b84ad0a7a1a7c446851d210e274a450cd3b114134fe2638d3d8caa165269dd0b30f81341e25a84c6939f1aa43de48e78aea1782459c6ad06821a2a42dc3bf08151f063df88f710b61aac46d87c1098e12d4450c52b119921de2b781a30745216e3e0882b0f7e1a1c47b482b8c96131a3e0c7c101821efc47b88e710b617bc41586ab11421a7c4e7835b0ed2341c43b48a18f7e22cc47b482b91ce216c2f787bf11ee236c41588a10d3e22ce323868691430d7c29788409057236c473885b0f8222cc3df88f700e201bc35688a10a5e210404180db105606d427f8eaf03223ab269ac083051d239e47387c09a671aa434f48e7879603043df88f707ce239c699887701ca210469a86ab0a5e236a69ac7bf11ee0ce43474d3380de01cc0fd82750e7e41ec3a482e10c82164a680c5e50c711f063e088b299ff1cd416e4ad3834e15ba3e0d0ad119a23e426484ab096634b445e87c10e5619a429e874d103233fc26e86a715a6192c3df88f70d561a2c3df88f71a0220ac077832f111934063df88f711f240bc1a08d01111933fe47c86690c961efc47b84f109f2236c41586ab205e1a2c446834111420db435347bf99fe1efc2648d33096622cc27b88bc9a6733fc697c3dd099d1efe47c87bf0ffe42823dfc7bf19fe1324696c8f900e201d425584b50966233445e8d2b8a7a1472694c4b5099934961b483509a4712d41f384cc9a431ac416086309a3f12cc2654d1d8d5e1a7a68dc6af094e15ca68cc2c706da0c1268bc4b3099134561f384ce9a270d5434f4d11859e0bca687c35505e134360e8856c99ff33fc46684b5098e42ac1f388b30ba6239a685c3e70b3533fe060852b0a5a236c42080e510ee33fc684c7691a0f41ec1854d058a661492681c5f50bbd34061b688a099ff23e4038807306a646941a882c9111a0d8c1b4887711420c7c1ae86b319fb074c1d14cfb8cfa040c2744ce78b0a00a2655c69d0d3618ba651c06b08a1318e35882c10751302637987a698031ffc3414be38d621a7a5adcb5b05bd2e9e07184cc96eb16142c1802896b718f43414ad38a56236a567c4b50a45273e038807306b6273a562ccf507092aee07282f493a70d644e9836511412a9e1568272950709cc53ac36b0ed51cce399827493ef0f9c26349d380e201cc1a849cf90ee26fe164835292b301d4039880c91730ccc17b48a385760e8244cc8010d05204603a80730bca239c479880d8af21782405c07509121b82404c69d08e5200e8be84628ff70fec3cb80628ff305a403c47f38f2e01823f8c4bb0a451fbe2f784788fd312ec2a485228f070edc271840883bb09a40ee87828b5f020c0c545a98062018a2b4c5a90b5e196a1e1c4b50a510e5e2c5865a850744341418396873b0f0c1e0865a850344340bf8283050215a41cb81d6812302447e54397873a0e5c34f47e38966131a3f0c3dd00d91f7616782ee8fb70e4c34f47d5863601823e9c12f01d11f3616186278bce189c34f47cba1220e0a316c2bb229918ae316862b0d3d1f162bb85928f87024c016805e8f7b179c34f47bb896642aa3dcc07b22da1c821c6c02d02be0e323d9c39909311eb68b881ba8f4b0b241a647a385ba42d43bd83828f3f15840dd479d8dc2439a3cdc1bb0eea1c8a3c9c0f523b60542361c0cb0e021b0a3c7c3b708211e360f3821a8f0f45ac03143678d961d3a144c4a106cd0a16144869d05091e1605c90aa8f070a44884825c8f03060c042477788de133a377c6ef21c61bb23bac6ff01950ef639c838487770ef41dd865a8ee7017c4e786ec8edf0c0c3afc75b0e9d1d66354868e86371b6c8b6807a86270c4c326831a892b016424a46bd80b21af2364c05b0d91139e27384e888bf027c22f43738a660dca3a8d0212039022e037808a80c70154031405f80aa017a030c05500c1087e02c821e80fb01bc03e425d80e609720a8c07102a10fee02d83fa80f301bc03c445b80ea116a1fcc05b07f10ffe02d83fe84470164111422580b2089207dc05701f503d602b80f481f3015c07c445980ea116203dc06f00f5) (ReplayFast.packedGroup 6 0x369a8f8c4b523db014c8dcc04f0999437e30191b921be358a6cbc6b11b2d47ae1b687a2a3a70a948e951e9a372437c8f3c6030cce1a8a600c2c70fea30022fcd07b0bf1455629d86a299cf12948aa43eb8b3a165c1f58ce6a3cb0b041d051c78be2471a8f1cd9305c547866f49152a3bf19ec18c51dd8cea428a8edc1fb068f0d1c81551d98d5236fa8ebc4a50ae1474e0d38388a39f129431751cd8cf2101427251cb835e06a449f51c9894618ba8e3c2a50c6547160ea856ea38707ec8e0c2c705b918de1e28636a37f07d471151bd83f60b8a8dcc57b0c06176a8d5c2c7235546de6c982e0a35f0af414351ad854a0a1a8cdc2bd233544e61b691388b170f1c2c551ab83ea0b728d3c1471021468e30186a4a27b44f45a3519d888e011c22743bd877a206a8cdc20f050d466632f866719ad0d1e1638346a32f119426384b7096a118a8cac1af0352268a8c9c2bb0492092c19e806ca24f0d5c8935191829a28622dfc5bf0d0546360698028a317173c2e98b00a3131d246ab51878b9e174c50e5109a212281a8c0cc330a06268a8bfc4fd0a0225ea8bec1af123145e629d8c5ea2eb173c2e88c52a2e70fa45d351718ed2226632f8898a2df0c9c1895169832215ba8b3c365158945961b68ac4a2c7051c4df515f8d561a7a8aec4bd0051455e8e48682a2ab1abc2b551538cd60db4352514f8182051c0c6514ba1161e928a3d08d0d49450e1ef8db2a27b0db456f513b83ea166a89cc6d1211144de83d82e2a26b17d43018c4aa26717d43018cc08b7f16fc3ff51318a7a31b2896d12d199144be47a8388a25b14dc65646cd814a1b32895c9bf21162dea6accd590d05178e2bd86030bc544a63f385e0a24f0aec1474c4998923142892c3e108f53a6674c902aa247340c2fa88178e4a205c352511d835e2b1288dc5fb1ac544662e68cb6a22f1d9c812511386d23832888c20f0b39442e50f85cf143944260d58968a0fb41f41715101836a242a87fc1af181d412e8ad86a49ba7027c6e948f38cd623ca003c09f000d0e7e04d839e80b3016482547ad884e1eb2772c4271dc943f60e8856e9abb17146ae50fb813201ea3fcc0350ff134ae2568d2a86e703ac1b948a186ba2282824c035209121061aa884086770d7419d4d7d86da426a045c093011535c603880751afa01cc8c28d70a1eb1a440ac802508c6066c00850ef8d561b9a6ddc0d91b7543a60378073108620cc399883ea1cf091431945a78b4e1b22872c07100e626fa870c1fb04e91cce4ac81fb0e661fb2437c3430d1d147628e886b0bce21f42f585d110e91fae325868a8a3b42cc870887310de1a6403880750bd642ac250887510f612ac2b589590a661fac395851ca1c314ac43750dd898e436e3258686a1b302cc68b47fb8cae16f2364c7fb0d91434e33686630cd233c2868c5d10b96175466b427f84fe0b0a836cc49189e17cc62a4c498bf617d46244e2ba0da109c7154c4d8b8617442e78c4ca19b31146ad8c3ea19712d429250c58b1200a2860c35f1d5f1abc75750b783c208c2604c3cd18121262858c0c11a2d42562928462a12742c4351508782d606ea83fc4d901e941a61568388a0cf08fc2cb505583061a7a02fc09b00bd3eee15082991f75414e06084cea09305a4824504b80e6077c35d5049812a01ea817c5e70b2d409e33e831ca04317bc042501d8c96132270ec035012a3872712c65509991f6e34c847a8f5b107c712405f822a1eb402f439b87361f6a80bc25920493e9e2fd836d1ac53e967d28e7308623f527d2c425082e39c278ec6630d053c3621b8fda9dcb10cc21d900a892b077c24a4edf8532455a3b9c02d0ee53abe2f4869e9d5b3a3c20c8e8a9d4b108c75245f788da1a7a046c08d0bed3a962178e869d331ffc85a90889c5710e421d900e9c4f1e5489f905f228a003c07a4e2588323a22711c5810b2d388632a864909d516fe85a82e28b7716fc32485ba9c3f106c7eb462b8c56093a70ec1691a8d386e321863d09b5386608a8ede9c2b197c3514e138bde020c23d4e0f83b63782705c369217938261d884589a8f351c03d4e059c0239ca701c6d106151fee00c80050ff53806210842d1fa937fe2f6869e8f470b1c3d1436786ce0b726d6cdad056537f61b1831c9bf339dc08b8e4a9beb043c7254df19be2045408d8edc9be33b940888ef49bdb37b47d285a11f4d37b62d285a3202d37ae1b6909b1bd30e0c6f3c7391035236e1af88da9bcb07d4152824a9bc716042de40078dbe1e5421083f9000e01826f0c29309291b2636481009bbf42441c24ddd875a105c1fc4dd9944e13cc51e4dd783b60a840804dd389321e1c3d44dd1808201b26e7c021004e132e81484ca81f702bc07d4637878e196a319c6330d3218da3c9c0af02ba043c3c94dcb828e114c2934dc98e2a1d3a6e3c6af1b8b12942b94dc3896619f432d4dc1882211326dfc677219536f633e84e89b770c8c47c4db7896a159c0c885249b6b176c86f86a28c23184442b4d69867e35a26d9c5810b2936c633e84e49b5f0b4c06a82f49b570d7c2f78083051536a619b806b0281369e1b683849b4b19cc6b44cff99fe1f7a6d1c20b05ed36861378eb69b3f07541d44d9d80d6050a6ccc5e50d3d365e16086389b2b084c2cb4d938e2e1d526c8c2c7018a0b7a6c7d07b16f5363674c8ea505fa))) (q (ReplayFast.packedGroup 6 0xfc008537186324dbe0cf83148da31b4416e45198ece1fd428c834ea63b434c98e536d82a606240c980bea6bb4d7456a4d198cd634629b5c36517714da61b48384a6cf1184239475fa3821d7c68c415582aa14926bdc65f1af642829b2c25926654d8e33d93590cb54d5e1b49356a6c30edc9ad5261a4c6498205ec319017a196a9afc25916894d7612c8cf6a6b70b441698028a6b30b5416b8028a06f197c81b50938cbe424a9abc37116b94d567e685611ead4d4e29d8c66a6a30da4353915b06a14d3e7f286a11f994d36814802901a61322813c1a30aa20684813534b8cfa42fa9a4c08308ed4d1e0818312a68b036417b53438cb20c529a0c36920960d4299fc36906994af695e89970a7a262299ec9a10a6a265299dc1550a514ce63a58814a66f02dc05c865aa60b197c982533585ae0c52999cb7b06d2452a998c36922354cbe3308c829007200c23b43678cca0d9a996c4ab214d33ae8598ceaa65719e42dc44e589d60684272532997762d3c0778960a64f197c3318c88a64b197c3328bb6a64717142e78b3c99d70f7425090ab099e12dc991869919d54c8e2b9817f08c611d2990c6ab1b7d4c7e2368572a63b199c6404f87958e07ec59f4f819eee3e1c2ec8f80a6370edc20653199692174458153178af2176a98ac24f1abe0922989c5c719d937f63348dfca6230ccc631530fa5ba0bba986c36d07054c2e04d8062a6132b440fd8b488a1b07ec33591c325860b1c39a850d0c894c1e2508ca2a60b19a43358b7ea607379c35243bd86da0ef48a952fd8ce641e28c0d2fd18d6423c3dd9180a5fb13dc27d92fca60314cc36b52ff934613ec63552fd98664aa44d152fb89e614044c551b783f646dc6ab52f98ba62b9297bd1611aad4bd632a92f3896e4932978c6790cb643162c390c4844f179c1ee8226a527162494952efa45a00a26fec7af206612b429e84dd0d4e03ac6fe51c78706128c8e352ed89f626b2975c7b509b9356632f8d58a5d30c9c8f24d978bce128c6cb51e58d62479244cc255113220521b3c1fb06ce12ac0fd82c705ba1d5438b92e7a2c2164a67fc4cd07961d2667f8d568c831d2483d82e305ba030432092c9a59213321bfc2c706fd4b9625b84c8a5c713cc2808986a5c340a496fc3d709994b76102821100514b6e33d822d0b0e100c2de52d9867a318a948c67d25214b5e25192d58bce11ea969c73d0ef54786052861f052e4352600c66518011be61b685f523c1070e0e186f90a850d9e1638366a5332e0c1b68c96a26744cc94c8ccea5671ab49594713858e19c438952d1828e06226d2c33f1b4922ce459864b0ea523de47b85dca59f182486a52cd8182048a902c7e3240a345a965c3430d194b261e58592a58f14dc29d8c64a58b14ac65942b58a6e0ad2961cd7d211a4702960c1fb23fd0dfe0fd837ea57f0f5c26352bd8a6e14ec4c352538a6e494a95dc6990d0d205e40b92b98af2177295bc2ad1bd54ad62958b1ca48707ec9218274a5670cfc37352b18a563272957d24b0fe94ab684c92ab91ea0b7a954c3dd2475364e6c98592a06f40dc34152a7836a24aa952c0bd0215228619b88a0a0b30d0482c52a3809a0632950c3430d114a7e2fa9152a53b0cbc346529b8cce306a94cc5f319894a5e2fa866b0d454a5625d924ca52708ac2de5291865a42fa945c67b25154a3e2f28e22a51b17942ce528b880a16f2944c33d02890e260da8388a50f17948df5285808e092a941c2150b390dfe1bf82dca50315ec30185dca4ff0b1c3328302a4fb064c828527b881216ea93cc585040e166a93bc50109fa24e293ac4f315e949ce2bd85f30bb949c630985b69a7b34f449c84f515e934f627f84f112752c5626386991a792c1e5838b230a6a2c52583c53b0a6e2c1a936d26d127e13ec584526f874608fc1d2526d8a0213cc49d526b8baa2bf2934cb430baa2bfa933c93309ea2a82932c99f09ea319a931c50109e613f44ba5261a4c213ec2818c16a4c325e427b8988a003498480085611ed549862ad85591ecd497e7b48fff0aba401292ec46308f1496e32f90b8a4b317d470a52578686415a91bc50109fa48dc847897ea4ab19ec11685810b71492e25586432495494e29d8bcca4a317946994de99bd21a92927c53d1c29493620485bca28717ac8a1524ba1521332924c4b313ed491e2f5924587ce36ca921d1370e7d49068a6844a98a331442e785d51881314666d85d318a11e8e15681fb0f4548fe1e584cea47b14ac664523b81b6133a91cc9e50a5e2ca291bc4f309fa307291ac52f14b545e629b917893d714bc4f5523386da0952918c0c5035244e2917c469099d48b633d85890cb548ae64f852b197948a629e853718e1489e9128c950a5a2912912c52b0a5e28e2911c07f07d211ea910cb190a562c924eec9dd13be14b458b49dd8a5614bc4ee521f858e42e290ecb910a562e1290dd08f1831280e501852b140948662ab8384a42f40a42635215886a10bc2119008a42714f4635521189ee31aa8ffd07b0e920b848ff8592a41f2fcc906c52f141d482e25a89f6a41316141038596a40f17946d95205879603048f152038cf2196a900c5d31879478e8f18d56a3ff0f2c06084cca3fb2cb48fdc52f13d1383e0508e0ea3f30e146f3909aa3ef0db481591650ffa155c819909aa3eb030485651f3835e) (q (ReplayFast.packedGroup 6 0x1dc7504e438d66069c2b78e430a9a4482770c0af01e93b2604a8e37034e003c9e8816d1c86069c359856f00ee3a844864e4382da025471b81a7001e01dc1f193d1034e346c359856f1c863a860ce87869c87245448d85cf117a2472720c6b3034e11942b94e3f815e054271ec5f70ae538de35981a71a8b06842b7478786b2062a09ec095001e069c359813d0f0e04742b781a11c311e1e04a816d027a00d42a9837d0f72070209ec1a70d6615cc3598095001e05b403b938b034e04f46a28e37005a0df42a981bd0f0e1c8a71bcd17034e15bc0d08e411dc238d408b8e3d087e24326a2c1a70d663a8468b841322420254007816d06fa154c0de872122da38dc6a28e3c9c6f0df404a816d0aa6003c68b81a7027a38dc0de87210bfa01dc9c58ec91c7e06847704e3f9c86119424593971c7d3b261be809502da154c7644ee19c8238d408b84d7121d3b260de872122da351271bc413224238dc77084251dc53a860ce856e87270e4c2fb4d8da1ea11523e9c4d70a091bb621f9120844302cc3e9421f805a01820dfc6650cc62d8209ec6b30ade068409e414b89ae25d207cc2cb069d024603980711d4d0056013802505b20eea007c1a70d6615bc0ce86b3034e5084086800f0ae60cf42b7837d0aa60244120846f002a04b40df872122da3a8477e8ef302be03ce01b807a81230cf422d40158d6615bc0d0813e801f1acc0d394210ae60cf42b7844506fa154c0df87230e421c7c88f917b01221bb407c80f309a2003c00a81a3019208ec16082bb033a0f5c2328409043e088c110821f00ae09840a58fbb05420a7c26b9006843f3cac26b8f2c8297087c370814b1e550246359942101d615cca0f80d101b60cf42b7809108b7068c064414b890a12347a340918bfa03ac02b833d088a011c11d82c1057609040ce914d07ae11940d18029012215340ec80750812363476483b1090a116422d82610c2645b47c080370d7601f403d814b04da3cba764cf9305fa3f226c6c0eb1b1a02bc07a8ecf09ae3b22a10c2fb0ae5507e19e813ea53b19dc94e4917947e245c0da8a08927724fc49d853b129550765108a170a6e285292fc6ab0ae51e7e051879ea003400492f427b9b3609ec0f95071808641c2a0dc3bf08215066a0c81b5035e243aa0cc96303562802a0bd41717ea25cc0d58a10a82f505c52381a91359505e0da81af123d0d2e2f4834a825f04bca0ac0b30215504e08181429b5b02746d68062a5b3073c1ac92d8a69750349ac934aa823014c10d540f8cea1a3244cc4f3113150362c384070b79502e07288f89adf35bc35354098d2234ca3e3c54302a243dc3e3540786e22e42a02c1c928070de406450d786aa435aa00c2c10d624a3c3b153ff863e42ba86bc31f0fb90296052848121ad4ff6564834ea7f71a44689475f8cd61d7a6c0c51b1e511e663358d812135006e3cc801aa7f32d8c2958b64a7ef41bc34786a9095137762458ddca7eb12141d883f8a7e710fc3c1439f8ab60e7a1c0c02f07014f769ee877a9dff045477f53f187ba492a9f7c66321754fb60608d28a7d712d49eb53e99a120d3a9f3c6691b0209523b9c0930ee54f7e9ef831ca7cb423418553e39bce4da29f0c36527b54f7e1b18d58a7bb1d9c9edc2c9069d4f6618580c127af0f7426653d5828e46929e9c76706994f4619e8142a79f1ac43de53cd8cae192418c53cb85921b2a9e4d0b50592492c36553c785960d9418153c584a60a1a9e1c5e90d620afc31853c18bda38942cd53bf83de0992003c47f000d4ef60879376a777020c3f7534586ba4d12988c35526214ee62f691109a1717ac68550fd8d5643f23fcc0950ff108262f68208a05b19dc816477582261dd243bc6b310ed38460388e109c4f015c71353b7885a00cc03047f3822a001c210905f0e32005c00187f2a76b011484f512fa25e0c2a9d9c0c506154ec6021806c911b0d6c44653af86b640e29d6c35b0d3d4eae1af9038a7530b249d3c0c521714aae95593689b2b16046ca4eed9dda39dc0888f10a74b14dc84d462f87ce179435784a50c5e481c30b53a387da179490483e7221e165432a918d09993ab67728eaca743041c710539f820e102c275539d8d3618e29cdc10706314e6618b823506394e5e28d8e08a72b14ac61d539381fa0c629c8c2c906d21b429c7c67b045a4932887c583221d4a0e12c87a487db17941f69282a63b197c98e538d8b62196a9c5c35903a6063a9c4c5330add4e1e33d85bca70b06540cd818a841316141048596a6a706540085229a4524d4c64a536ba6d6304a997c195030d434e869932e870f33d41c3538381b607442b7819d030d4e061678d2ca6ff0da48a38b7a84e3096413852678a9220426fad267156937c66f88e4f1bea38ea6e4cdc90bb9115e27782b908ad4df606d90ac9f570fdc6454fa984a6051c1a84f7d87b6373a7bcc2690f493dde34d818e9b433ea46d08f769d8b1a6c3184eb39d663eac762826d1ef93ace759826904de3af2759ceb304d63de29bdc369069d4a563259294a4f74cac93d537984b20d327c2cf851d9e09bc7e042b984c20ae4135849ea1f700e487d4ef78316063c9b980b5033601440088ee7877200a270ccef71dce38647205377815203d29bac2bf051d3bde72b8e4d02363bda72bc10f0222395a9afd35f14d54dce013819b007f) (ReplayFast.packedGroup 6 0x10148cec22d0b7505060278045028132be33186610cca197c31e865d192e31a45c78ca928da2c8ca378caf233a4a3c90381f500a608b49b58207281a2ab40149359020e0b749cc874f06c64a0a8cec65f1942197c3308ca90cca2e3c3318c690cba08b4a0685d31862101425392930b7a46749d08028a8e30af42f48400a8df197c6598661195219945c7822d0cbe1984654866318d219742e785d5194230c42028de2a8db197c3308ca90cca2e3c32e946b86420b3c1169370a8d30d6c10585f6a8cf009401080e8a8cb29740628b48a8c71a6434e83a0a8c3128423d4fc58c3618747e24eed8a6a3222630cc610a76323a76ecc93258e32ca4c3c9870a562622725c3dd08f538ee7768e3b1dba047c7254e3b8232044c71d544187ba497218bc64b0cb20c5a67ec6b306b233f2747c2bf0741393ea20842d1d1d215e3098856892b2cec2e48b4285330a6424a413d827a393aa2fc147069214a422990dea8bb0b1c9d3545b8d224eb22cdc5ed0b352aee1ae8abaa8b3028486a425d860a135484d42579232469412e825702a1515e1b882cb1af703bc27d8d7aa8ab46941b881471a0a3562a29c25912314b869708028a8a3021423c53498bde4d229ffc6570c920c529b5c5ed041e388a5f1c35917c5124e0508492929b25341b8936aa65f0d641d250cd83364cba713c629058535761aa93fe989b43346ae8c4d18ad0ffe2cf83fe80c700cc216806285670a441594493852e4512009c47f022e107426b8e270026124a713c117083a135c71345ad8b5a16d432d538d8b564e32a27c09b02420182713ce2707f151361db8dcea8971c3c3848504a893345c89046cd8c5212a230fc61f0d99006600b801901ea438c0805447873a411aa22c3bf208d018e04f8062856709a4159449580e61252a21cd0927b55106a208e8b08424032a20c41508363a4aa1fc06908a14bae2f482bd25d550f61b48bfc871b0e341b28baca8772e941b28bfea8730da41b88b56a86f0da41c64a6da86e29b41b88a86a86f0da41b28a78a6d74dac4a65435823a045c76e536b86ca25ca4afd0b704a125364a6895e9c9f3d7472781191de93bee9ab936a9db70dc45aa4e9f8232047c0908eda9d373a6c13682691d3d3a6e74d826b1df550ce1b0869ea86304246de44938926389ca17c01707f1072e0e5856c929b0da44a6542d92620e12a15cb8106ca2f6aa14c1a90779509e1858af8a53719a494d5425a5ba0bcaa11c42b201d50862599202a83f07ec9b254118e7246c2a00c22d049d4f468159085204903ce0798d7ca393179c8e453b7857a18c22dbc64d0cae16da955c1610da14a0e56492829cb73d5c08a8f0a9c670b249554e318bca5002717ce311cb638bc1348e329cb709ac1368e5a9cc317ac71147fb8c9a1fea72cc15f0375228e1ab88a29c6338c472c826f1cc10fae2f583eaa593009c01282d88c7f12ac31f92c886ef08b415e824904960cb46e8828506ee09929cbc5e91a6538961f38e251a154d0e2608e62947728ec2978c969407280c297852d17b94cf685583dd096e497298fc1cf01b6236a3f7c3d708c21fba981c3e71c26465c9dd52eb86b6082c143528986d24c0c9b451bb86d24f749b4408ba376022a8d6c5c5137146a69918b310b922cd288bd0eb0f6d1e5e3cb93f49f77074c2b74f81813e4eda7a3c76723493cb64a481fb13693cae0e792889e130db43cc4effa57a4cf44d64efd8cf60c72779c2c904b20d4a771c33323c93b2688b877a9d430d94812838304a646b228fd0b105bd0f161e2851f08c5399e99b80289ccb12d4731c5291cbb067429142178bda085c7114597841e17b42cb4e498b9e2922723c4b31c8719f408184ea9c831a4434f4e3d8a6e385271bc66925d61a9a3cdc0a90f3537e601f83b9002133ee2598cfa9a27345c4dfc051098d24661b882cb069924262f5859c8bef0c843ee4225853e08922d3c4c708b7192c9a143938cf24a4ca068028871b301c1b88b58861f12342d342b981460dba157d02506ca46a20e0c327045a09220dec74b0e9a0c1432184de81e7379c6d3403197ae0da4644400f80620182001c095001e38dc00180f3034e2e2435983591c7903ce04a800f1c6e000c0d38b89056202540078e37000604f4079830f038104f66fc8121022a3c42079c2af000638dc35981a7027a15cc0b68095001e154c1be8037037a09b40d38b89021a01442fb839306aa03a4011825f01e6398a0dec095037a01e2157c0031c6e05b404a800f06fa154c15c82af034e1acc2b7845b061f04f4001810d00a20bac074802307ce504215cc2b90242045478442b985723922157c2af038307040908efe855f025415781bd8dd61bd40de42b9822e39b20e0ce5d022e391a079c02d0242017c78840039c6e069c0b68095001e01dc1be855303821c8c390911f22da39047648e431d423b8c00180f3002213bc87982b881e7069c04a800f02da04f471b837d0aa60704390916d1d92390c7508ee30d6603cc0608d13061e3bcc9e8890912160b24170874f12322b2412c89bf071a399c2118e649de73b8c18786b31a26069c04a800f027a38dc75080511dfa0cf47794efd82863bce074802304bd0e6e01180e880070b041f3807b00063bcc1cd81431236174448a4ef38d6e11742a284d701e93b8e0d386b3263d3a860d386b30ade)))) (q (q (ReplayFast.packedGroup 6 0x2d161ab9374968717b48cd4b3b85aa48b2599cc15186214ec612495f92be093a594c04f213d2c3e04a8e5895ff03a40288d0695e3110c56f41c98392032256fc1372761282e0278029043627961ed921693a70a8c8f74079812e274c03c47ad8f5a2794505843108523a32505d009086e3a1a4f2ce4f201525b67028fda928b1aac2b5449581c6034c862445188a206ac0da8a0a88a345f44b640ed892a2ca40768af11c422d142288b4713ca14ec587913d15fe459456f8cfb128a2c769b48cf529552bfe24a8b29168e279429d8b0f0a6e2c7425d8e21168a114427e8aff239a2cec6b685c5166527960768e21168a2d1c32f92b5168612545948af10a5614bc8fc8b1d13ca4df44a2513d892a2ca40768af1036a25140d789e5211e2c3c95a8b431c4244f295ac6192996388624a8b291c421a643548b430a562c748598aff0b962cec2e892451665436e1979056a08317a48204e219c422ccc86d8aff256a2d0c2e386dd16754ad686d8aff1c42538286ec36529ad436e86d90aa9e9342ac32590a29c4338841ef90dc9c4338847a493a3168548e6266918da2e646327a4cf491c413dce1f3923a9e93125459486190bd614ac58e83e7096a39042668185095211ea710c495247121ee1f393b881db12545948e21161e03b427984f5168a53644a240eda98621eca6c8945092a2ca495a80ed214a2b7a076ce21161e2d1c3348495165214ec07680ef1e9212ac29281991e413d267108b0f01de12545948b470a760dc471b4e21a9864acc43dd4c9168921e607794dc8f1f0dac13b44518a662d1c32f80ec889f11443c7844e81db38845a394db01da2d0ca618495165225142688af1036a2bc424a8b2927c6524a3d0c3590d623902076d4df1c42536c57f84951652125c30c894509ea13442a8850b168e21e443d81970342067430984a91ee63c7c7a4901b036606ac07681510bfe18043d054e18ba22ccaa6fc4951c4213448598550a9bb0dc416593e6a9b7125471084d10aa22ca4297937d13c9536624a8b290a5e22cc4f2539786be4e5a89ec49516522d142798f1d0ffa40cc5a384d12986524a710cb0f1c4244f44a254cf835e03ca89ec495165214bc84789e49c43388489e94c38d621254594852f29860d644f254c3892a2ca42958b1d256f179c720513d9c4212545948b4715e206d48fc913d168947e60da850129864ada89ecb4723b22b7c89e91f8a56f06d428090a1212620142f8872f0c6612442b14e21961e38849248b329c432d0c5878b470b862cec33c85cf0ba22d1457f929d1b4a10149388adf15e2388489e80eb05961e62534c6ab0d151256a678b45092a14cca5f8b4329b2192433b867315be2d1c59d85c31666165c45e8a69256e2bc2195c32b19f95366a6790791689535e1658d869bcf19a41b491b11bce1a9aa6ac1a319f9534e1ea84c6a9a3036c0a254cfa97e5326a648b42a4d303049685143864e33f224ad143297e125435592691689450e24a86ab168a52fc8a18b42a99b504440354bd87be44428b7c22d22dd125624a8af11f76279429694ce892b53344a28b47297e2d0c5698495168a1a1c33b867315be2cec2fd83bc892b2d0c32f84950b9e2ccc9b58a69055a52f48ab54cf963a53142b554cda97e2d0ca6394cb968a53269349143892a173c8a18b32a98f0d0c83754c59a0e119456754c3854a455aa60c4b324fa131aa5fd00f19cd52f628184fb15fe35b458754bb835240c4a5cccf526d152de25b946725bd475e35791d6a40f0f9c903500f8d5e12940cb85729c9f393c8074e8f86ae1ac474754b5a96a33b43018cf2a96b17d42fd8ce8a96733c467c85f319ed396e72d8e6ea96317ac23083d908f152be33c84ea82ab153c0aa428584ca0a128bbc35723ca06546314ef980e645da74dcef91d363a723f4c4b50a92499c3f483b909cf06642735355a6aa3f3a93ec56b24fa15ba901c58124054b26964839ca59719d496542e185920b82192c3250fb942468488302a95b0b2c3fa54a986d242846ac88070aae52a22afc4c90182157c71954ab8a024282a54c73926d1528e3cc8813103642d43b3873929460c2aa53c5330aae2044a52c1472375528e9b4879326f552866c590a0a93f363c3f3549d88a62b3aa4dc4fd2141526619886e6a7ff4ffc2dc54978ea60d0c3f5549589e63c72a49cb0f15e252461b48254a91f316c61e84f3184552362e885cf18b51fce23f87f29a8304746a0466d8d524eda322c5770cda1912782c3df12113be603b8e9b1df209bc782548b80ee09ac6d05489873a102295cc5f52571445e245855b09a60fe488b8504a90f0d941b88bca939b04743cf89cd1a810e0605583809aa3121c6a8527384b249ca8aec0b922b942fe19690bea90b0de49a35483866e5206070947f8992509632c84b709725092a3ec5dd1b060d32977c2cf27024bbaa3dc35728f317a47204e5d9cba35e2a3bc325215d42fe33c822d217e4d1c0818659034613a2989c36916a143469148cd0989b313486893130ba6173466a5313a1a24c4c67054758a960552989c58d21a24c4a437c6a910dd0f0e0ce83c30aa14d1619b9344a8e72dd42cc546f8bce3472a36c4b3096e4e3a846d1c1211a454a9d0c6b10bd20afc31c459d8b32167432b869d05e90c8e1f484cc81bb0b3c19180dd05e54e661af8188a507) (q (ReplayFast.packedGroup 6 0x1cc0378eba8c0b382430293f491f30c8447c51118cb212dc25c92dd15753c569308993184213fc6384ef989a6135478a4db58c9a195c2dc4acb88ee2b2c2394601810617bc92e45ff8d361a749db43c387861a6c34e85ff057a10022ffc35f2222293c4238357141e0d6c4f484e7145a099c52e949b03f229843348db506d21d3c85a903315921dec35287c10f4a4da48d886010bfe3be2a5cc4c7099e328ca53c4b901d1526e1af8357141e0d6c4f484e7145a526c530540589725012a4dcb7b0e9e40cc334836922261a9c0a385110a66432c51c511187ce1a74888543b93ee19546855225828e48321e1c35f148a50ec9b583c3244936d618580c11a5e36d2912c35f149e297491290b31b6b174450f43c386be4dac5278a4509ce28b434d869d057a18c453085f10cd214ec52d85791b6a489422984b50786148aa1dc35f14aa489c1af90b3143e0d7c2e3920b149d50361ee8c4ca12342441c24285857a0a129fec52d163d4f762978b26a71314b458c493d8a5e24fa42dc52b12790a1634d869d041e0a1488844e78d02216c273835f2972489a86ad0892116530a6b6c3650eca530a340c85b09ce0d5c1af86811405323e25984c7209a391a340c4e721624f7464793890a5e0c2c3a78ac921ca42d43bd903304ce13446b6885b0baa17349fe85030d0250349f28e33256a0da48d886a5035a05343d28291091e231486a540d973626b485f8cc4a7fb139c85893dd271214bc85d852d195d4e26647885b06be4e249ee90b106161cd44038c8f10b6139c1af949b0a5628ea647c4e706be323c29787bb0a5628526b6c30b0e6a201c149902a991f323c42d835f27fa14b46b68a16a7fb323c42d84e71ada3092647c85b09ce0d7c6478a3d27d314b46464c8f90b6139c1af85c527d228fc2968c8ea7d34f8450b852d18494f8625986790fc6345c1ea83e5080a4a4c27580b3005135362598d171c8e35348be53dd90b6139c1af835b13b93be60508ef8a713174c2e68a3d26d628fa906d3dd070944562958910a1531a6c2b585730a6642a2680c7670e964a54181470d841e0af4946828584123404237828485270d941658d7705be1d3c85a875b15921dec93f80f9070a0e0c14980af022e028407a92950e1a172488a51fb89661f8c2a6927ca153069c0794e358a9a50c26bcc1171c692d6e4cf852d12392b1608380be93fb2ef42e98bde93e7064c2b749ed8406083401449d7a97a275c50845ada18616b411682d893af0dc44f6485b8a9a1a6ca60480f896641442634793834e4e222afc3850ef61df485a880116b5139e34d916906ae0d7ca5c84bb06b6536c33c867d1af21e4c273880f10b6157ca54485b93ae13f429789e313b217146b689e0901f139c3c9835706b60d7ca5c94db0cfa35e4407852f13d9203e42d943a89cf1e4c1ab835b06be52e4a6d867d1af219e434b89fd13e62fb45aa943b0b92203c2738bf093fb0d5c1ad835f2972536c33e8d790cf2192459385970b8a2c924f9c2c913fa28fc4f985c9148642b4a0690a893fb0b241b489fd061638cc3a7816127f927f60b5816523751e4e1ab835b06be52e4a6d867d1af219e43c98cc50f76173461e479386ae0d7c4fe835706b60d7c28594b929b6197433e8d790f2614bca5e479393d61e4c4fec52f14211e4e268852f13fa0b243dd8a2109fa42ec9f08ac50f2635fa6bcd4c90a1613449ab8d79165a2fcc5cc82c9287214cc4088d17028e03049f44d79a3f6483428584d10a5e529c4f4943913f5216e27e852f0f7627fa407c4bb0a4a14cc6bc90ad098e03041dc880f0f762efc42d850312cd203e57582c916aa0b7c1b8880f0e9d536e25d94db0a9e1492a6dc19d0332536625d84e8a997030419154c994c214bc6685465a8ca27129f0c52f2992199434187ff0ece46949f08a10a99327f48b889eca9870d9407c49d78a5e52a44eb531993d62cba8c5d18b263152f61b4836513f952e634d82fea94706bc9b452aba556444aa49c1a91c6545c68b892b4a8f72c944f081af15d9516ea5c90a0a87719ac1b88d590d0614cc3ff88110ece4f52a1cc3650596528c6be51c9834e38ca273c66b028e44f434d8371234a1cdc40d909b0d4a14cc2f891c909cd50361b6866b0d361a743a790b520661dec35283831cbb17c4152863090b712ec5208e471cba2cec42d5405810203a2520d17d1a2d11462288bef148206a44d3496f935225bc0d7891aa1ff333487f8a5c89cf12ec2738810a7cb4f9470553b983ea444a9bac15d26d14d0e1b48d58a5c750e4a1d5169a4ce15248b44d05828e341295ac36927b5461e8c38a4ca52b03e41a68ee121c63b7a932c64d0ca619649df522d833a06442b651f9895a14f426d51ef86e209528f0c37121354736332865f1701471698286711771466e9148cb4a2fb034406f8028a04311d48108472963b06d458e40138146004a8aac66922a944f623093429c9f19547274e09890a3822869c6b323893eee3598fbaa13f17bca5e50718d6251ea804c5ef28b5115e87984569def04b4838421f8126087a1a5c2bf06953a3633c940c9bbb134c6ee4e87865250125a3c67f168d2d162f48b44812301bc0484d138966344a3bac0a90ee902f616b80bc9cb3120c8f04e578ce616e2727c4c12529388634b8ef69c0b4b8c9324cf58226395a5a3c65f21a5) (ReplayFast.packedGroup 6 0x54a4695210772462c88585cf009a547c2968c2d176655ac5cac4b50d662e525d9c5cf0cbe2604a2b945d183e563caa2404d8b9e14b40268c2c877300546ad8a19077214b46139565096a1acc8b49563172b434c0ea819d0ae6465c29443b9802a356c57d9521291a2f04aaa804d896a42b468380c121aa4f9473181470a660ee484a40159ab63134a46952106e20054026918b0b9e2e5461c8899183e423c4c09545295623cc29587ff0a6630b43b393d521952e561ac82cb06e2197c0e986b327062604a2b8c1f096619e468b87e301821394a6a8573217235dc578846d172a1a7a026c37115f601346198899183212cc847897b22fe52ac3ff852b0ece5154613404d86b20b2c32f81d30d664e0c4bd9457183212cc33c8d170fc649f406084e529aa15cc0d090b915e211b45d9869e802b5484a468c4d1ab60dec026951f0b9e462c16583710cbe005406d908f26fa132460f8c2d095614f48bacd6f0b1e4b0a00ac371068a26046f79457002a307a026d521291a0dc46268d5b299a0134ab8953f186501368ba80db211e07442649383099e192c32a84b71eee0134926822b269945d61bd83452a9a37bc00ac4b30cf2345c68987e3002a034c272849522ea16b4a9e4e11814238426add521189a52346ad835510820cccac985cf1302515c60f84b30cf2131c68b8d1301aa13949b08407261d564e6ad88412a425234abc8c43143225eca2b8c192b2655c435991692aa5564e1b890370bea31026add521291a0dc46ad8c4d05961994abc95932216173ca8f82992b2a424407992891ae6087429985f101d6135482d8c1eab2b06a4a418980ab2755e4aaa90ad1a0e0384a9587e92acd564612c92b8aaf30394abc558f8d6645a2ac6c2bb2b171acc0e9932e917307d445c4d9f8d66367a14cc3710596197c81a902b22ce1ffc3fe880711e61d9c3ad8739091e246418191b101420a62a66d521291a310c5e0903520561874a665411855a5042ac4c8130f815356a6a8fbaa323464461355878be2416aa90d52116cd5236623948d18b1521eac29487169d56161b2836916e154a62969528ab070d543de5563aa9a558aac0c35528dd55fe29789feaafb0d843de557b8a5e25e2abcd11109913a6e56b8a6f2af207ec6c54e2f9d360464717557996de253c8188b60aaef42b461353b3929e4ecc56b5575a0521322ab9ca1f121a140450b5571988a45fc619556f8a5a30b2a95d54d2a5555b60d49068aa5731146218bc1143230644bd90310cc606a4ab1880722ae1ce41568385151e0d94a95556b8a5e30e2ab4c52f1875559e50c95658a5e30caab1cc45143230644bd8afb0cc64ea2ab0c9ff0a5e2efaaafc9ef2abb14bc5b2555b84b2203205fc0bf064600a2aacc9ef0a5a2d8aaabc52d1779555650c95538a5a309a8d9d1b3031955462958bbcaa9f2c0c49c84fb15e95536622897b09f63062aa5c3d7005155268e0908903ea03048e95547985e25dc27d8c149bbf0d940da8ddf29ad55162e789810a0230e2aa1d17325c155060f79522a31346243b45275a4ea2be2a9fc4f32435474e46d91d329e954dea9b8b02aa470d7ca91553d80da0932a9dd4e7049923e607288f8aa7312542dc546d8caa51b2a9bc1fb152d4e0e9c180db03a2133c2378572aa6b14bc50f4e038352031470155339b4a30faa98c25928f954be1c18253054a36aaa96d1d914dd54aea348b66aa5314bc6125527857653d2a8ec33306aa0aec105951c8f0301343c0552583a2236aa91c5ef01060a32a90cb6d0b9e2dbaa8fcbc70b9e2f22336c5e90cd954766d1825120c60ea2a4dc51b18293c56a4d8f14aa3700a4a8cd029257d1e160bf878501d1545e8188c12aa2b020c46d951383220632a88c6b32101543e0fa94f4a2b31acc1ac9158aa1b14cc7dd550b8a763f9aa84d01d20f1541e23f83f8aa0b1964266550384162aeaa80c1b50ac53e867d085a51ff153fe07284cea9fb0d7c14354fb89863c62a7cc3cb1a0d53de15294f586be020c2f7828ea9e70d7c2f6915ea9e31abc9d654ef89ae3e629d6c5e927593c8e26c8f229e2f130c78b54ed89f64282951c051254534ee61d85d1199921060708d3b10810cd607083351b4553ae0d89157013a04a2a74c2cb05922b6a58ac3e3162a1a1aa6dc5f12119431e32590c6a2eb4cdc2628b289f8f096465c4eb19462289429e8a4698a3186c3108fc684fb09f48a64b0798a233748ba8cf28b6b2c1ca6d8b16801b11041db800d081516ce1348eb0801b53a4220823b008e0edc2da85b3081212cc68b80d1001a430c014400d801a37e2a74c44129cf011c03654238832508a8e6c9ff029a2ef2755c06f00ea3aaa8a0ca61147214f451650058cc647327fbc5e90511130e26184d909aa3fd2261cff709ae4012246c05b091a45021e7c03d079d130626184c1005153962f7946093e714d47f345498d5612ec33a854913e613a2a49c573032e15aa42bc857002151964e29465181e2d24a498cf8a9c72fec7058ce2a9c34ea459a4da386b6368a82dd05b2655537e26a8ee0a9b72cbc29e8b08a427484c65f5035a05640d48a94e678086399a066c0cd030d187e241861ea037406c30e8fc2a99333c467c94bd8b8633929b3c37b1f990f4e1e99366a0c3418477054b380e60a448a2549b89a2498461d84f513054edea5a94b29d77))) (q (ReplayFast.packedGroup 6 0x28843e489ff83aa371a3e4cc23059626146c380ef0eba42d43b38d9101f22c140a3814d1862432c19981a11e2118fe1aa8ee28b5b0d9caaf801506ce150c5b886b10b5a204c16087c906c618fc2998e150be218cc690856721051f265b886b1217a14cc31fc1cd0add16b685a89ef0d6255645ca93b30bce4fea2a1c367002a521c3e4863f0b5a27fcab08665157630dc2a181a9035e25e468085330a5a1a9c6128813215a42d406080e1284d34062a181af0596199436b91a50ed21cdc3b3874b1036547c12e8c168daf051c0a690cb1849150e1658665070a03cc6b9854321221dec2e284d5163a1b5a61bc2cb0cca285c82d8b1d1132156c35387990b8a204c68088149577286461981af22e927fe8508d590ffe1ff44038767009a1ce407c941d029a2ef4a518c248b5b1f2433294870d5e16b41658abb13fe30dc299852d0d4e1e645de881322d242b485a9329018203848448ae4986f1abc2b7856b1b6e555a55dc6af0aa619948bd8abb0a86069c2b785330d4e30dc4094abb8596154c332905b034e15bc29986a71bd61e642e28813102a028408b87670e9606ec48c830315761c8a82dc2cb0cca03cc9448d732122171429985f101d6135410e8a1b20b6284a8bdc8b922eb35b45d99190a03f22e497080f28b5b42843ff87fd0ece013407c85ad239918fe510863f1aef14bc61e463f9796288445c83851ada1dec3be814d0c7e42d44008c31184642b48188985018203848448b04986f1d9c0b080f88f932dc44f78b4f2aba1f2445c93688f931de481992e11c15150e1658665070a03cc9448d731ada42443bd85c5091e13540a687670a8624643e48abba2f63b7a45cc1a71b8d1b5e3b392948c7f051c0a6926718610d9e36b8359002a1ac48ba863f11722aec61b84f30a0242541b387530ca21ef21b3d2370af214049318d1701ca24e41b3852b124e41c44bb4c378cbe30cc1658371186e2be496c91af24ea17143ae88131a2e30d418186a5092a08742f8932a986f03944208d1724e92aee5b2901f0a02423c4a748b9aa7e30f231fc359117242843fe903326f60dc49688abb274a18fc0268a8b86e242843ff876715ee52848ed87a503ea35dc545463f86e242843fe9033274a0b2c3ad865f0606087481b87ff009a17c43ec865f185615e430194ad0c7e30a255dc2cb21421ff43ad865f06e20c0c10e90370be21ffc3ec8c370af2180ca568c350c7e46bc57c463f81ca18fc0fa8db515754dee35892b727f122e66238b71187a315433285790d061ffc3ec94ad11722c148ed8a990a5641c461848b986b2039445c863ea5a30dc485087fd20661ffc3b38c3323de4e9460c8c270976515293ac97928ae305a8bac6d71d370054708c6b11b8b074c6e24d7784a60d2a36bd487002a3a6c9cc86d71aee2efc44c8bbb211e258428094ab11e61ff429b804d177935de1658665243638446bb80db211e1d4c85684ab25a249d48ba8b33966614dc29e8c16a5a344443a94d779e2a345c06080e51aee25e449c93e50ab638ca6bbcb1d15f235dc08b8e329c230b2c0ad902b28b638446bf87ff034e043c58e90b50ece509c9bd835d01ca4b4290dcc33163a226484ad21b12f51b5e74d82cb002a521c9cc866506f61abc9c1909512c2515c5dd84b3212e345c3f18ae501821b5c93e50958d5e0b2c84a85ad2af20d146f790412a4212cc68b87e3018249f4299879901e64f9408b8938aa43553ca90892712ea07ec3af84d5258554861659457151207eca66509592f6515c60c84b3212e345c3f18afb0182425236bc2df0a661b5c3a75399988e2f2ca908c3d273254fe280948f211e26129ccd02b22ce1ffc0d381b50ece261407c80db028e06249cc835d1532476c582552185961abc9c189852a4213ec61190971a2e2c140608d770526045c0fd86d0aa430b2c3328d7f22ce03bc0878c232172425c58251afa16a1d9c8e18b7b12322a340fa82530bd20d7c8d7551f859619943ae8813278e0c142e286a5043a03acac38c34a99b1d7c08b86d09c230b2c81588f3206a516c6bf87ff100e123c3b3873912324dec8d882911c214b862998ce68b5b23cca2d81a70b5945fe1af85ae9d37521c00a8b7116ce2d3c74d8b65163a22644a7908f16c13a6e1bd948716e22d3c35793832af22b5c1a28def21823a6c2598d170182131c84ad27d0a664f922d6c53323ad005600a8c5b16de16b450f852d185e14bc61d8b890d662e548b489831a1e30827a3c259102d343e07782cb06e242546c34b8996de2f24026874f05962ecc0d4816b13060b7c85680e1160516b62d6801516de311462d8d0f160645fc2d6801516de0b2c62d83710a5630ec0e986b32706260c6ad8c211a2e1f8c7dd857303424ec42368b892079343e1ac80e522220ccc68784cd05ee0b4c168805325c116b600a8bc906f631345b782cb188a315c62d83710cd655e458185ad185e2ecc02681a70e9e1de45bd82df236254dc060861d27323d1c35245ad96062f245b782cb06e2533461084b3211e345c6898679068a034c2728def25e216b416c81e52a795336335853d095a45d27a3c1471e8e204a8bfcc2f009a1d3c5bd81f52a4e54da026c37120662b24026909aa1ab03bc9f350958eba1e643b3804d8a66013407c4d5b81de14f43cc4bb381e635b41dcc533009b051c86540159ab6) (q (ReplayFast.packedGroup 6 0x1e4463b827f019a310c27b8f1d0ffa40cc8c09171193946068198ce30a7a538a8b8c9d9166a08b485ece4f1a0b2fec67194e31a0a45c23c8c27f0f22416e1ac81d3064e1acc1bc83a28f2309fc2ea87910cfe416ca46954d1e562f0282dcceb04fd3a6e0608d2e9aeb038c9a64791865a362ca6a80cd865a0744116867b25b601ac0a280d726b203343c8427f9d3609fc65d8abb0b9232dc6ba827f1976172465b89d9164a2aec96d867b045a31ac331905b17d60c9c6b98cbf13460b2427d9031217252843fe80c103ea4fac1268c8d00d24d646fe505b84fe3a6c65d8cbf23023cae1b4917a84ff09fc47c8e9a845f08bc9c349d98cf651aa1c8c40509660424a57427f84fe2cd41c8827f19aa19fc62689d91366335433085012176030429590ad1939276613f8e9b13b213cc82d49d984fe3a6c4ec8bfb00d6036c795505ba11e31da4ecc6610d061ffc85a806b065a42ec5bd80c124c50e4613f8e9b072213cc27e90bd18ee27646214391845a09fc59a8e9b07220c9c67182c91ae6496c91c94a1018231dc0fa84b31aea54ec2664d8b81b651b4264439184fe3a6c5fd839113662c746714391845a0cb41c88c7720b606549a34391865a08b491c8ce284ff3a6c47c8d8b0b9219fc13f8c4d166233644d782c90a02496c29580c127d6326213fc27f1d360c9c6c585d50cfe08b485e83911dc6523457d82c924b6528429580c103ea309ca9d8e4f09990e46116827f064e362c2ea8e9b0cfe0e44a46923918310e462ea90bd072231ec585865f217614ac06090ad18bd0e4696d85d5217a0e4491091918d220f748c852398cf6226454585f106c64ffa8c8c4b5167648e21c8c2c90cc64b6c116867b06b20c9c34190b90ffe030485a8b7b03ea0704126806926b20c5418c8391033206226c5c27f0b923a6c6c584f31ae646426c5c67f1b164aa46264d8b839e0ca482d8d8aa4eb1a448f8878c9ae70ca46b94d8b8baa362c295937d1631416e116867b02064d2c06b80670275362e116867b0cfe362c0fa824d00d6523482d8c189b17362ca508c7a9b17362ca4a505b91322a2c1b185f11b6a1e4213fc5c91d3609fc5988bf724ea26bc28081b520b631d4945c67f25071eec626505b8b92198ca4a91570ffe0a9415690b520b62ae293ac5c9065a423c63a84f30cfe31340358663292a4fbc3ff80c1216a2dec931c1f504a20a948ab81a70289486e59484cca1074fbc29580c127d62f7a6b0c0eb1df90e1e6b0838284ff175474d827f065a42f490d90830cbe14ac1c38aed17be48de85d80c127d50e1e1b48386a107175485e8b3917fe26dc0da90830f7631ea841c663292a455c3ff82a5055a42d4560905baa1e2dea13fc5d51d3609fc85e921b23b60d8c82d9083070e46bc59c521b8cfe52345e08b1d12f5476e116867b062a4cd496d935900d24736a00824d13da0b0a13fc22d1d3609fc22d875284ff175474d867f06c60334a46921b1781033611692db00d65004126819503360b0c13f80cd13d942f633f95710a0213cc4c58d75a17a35d28d7c1b50abe0e14060877d1002525468b8c7a870f0e1c0da9082a323423c63a517ba142201c39c903722eb18741c150bd892a345a1c3d037214218741c35083936e226481b898b0be24a0a82dcbff20b625a494185010be240da82dcbff11322f42807c52f14993a6e74d8a4d0b9229242ea8a19149628f452885f51516289c771c61325053a6e723852f1575391e2978e4681fb01ac06e80fc9c8f14b48598c8c942b0b3c6ae8a151aef02cc18c40fd971203f40144d75845a4a2a6b9c22d1a030de461bc0ff06252e2611482050499037610880dc957730cc2ea8cba951714ec2799092942b4b7486b49d9880a391a420c2a51081272e2978c3492ef0cf4a6a48f3867a367a43bc33d10ed21061b1958a8f9307d4a91479b821e1e6a388c1f529ed005600a836716de16b43888a1f2ad2287c35882cb18b60dc43358c450a5a30bc5ca907122d2260c54b8c2101de1f245818d7523851f2650f852d185e1a44ac04711802a16b4358836706b21c4461d852b256e30ba388ce9b0b5b0d9c2d68c3b2a6a0d9c2d68c3b18b62f245b78c452af22c0c2958c2f1766155c6f592c3054a07d4a7a95368b5b0d9c62d85ad0e220d9c58180150d5e316c5e4837b16de0b2c62283710f924e0c4c183451bde4104a9b94cc8f9300541b38c5b16de0dc41bd87110d5e4e0c1a28fce8e230d9c62d95790b5b287c2968b89185d150e2f38d2086cf00542a186b10b5a1c4442083672a521a4402690ad0e9e03042979583284d0d9e420801506ce150c2d687110f921ac429688f30d2201345ca9169215a1d3c06090892b02553a479c6b1201e434ca609546908300541b385430b5a1c443e48a191172285cab9884113b20cf48bb89cb238614ac3a7804d142922e635882c10803179c20047c98d6242843ff87fd0ece1f241b888f301f214cc026814d23222a2c420897728ae3054a60852f0dad1f2685087fd0d6223cc29987c9009a50723e4d0d3121a515ca608a128e2316b400a854306ce28846bb871114421ac43e48abb18451f2627d89ff13091c4651086b115761f241b18a21184634046188b95215a26140608c3701de1c4445c81229a0314b45104c37a16a364431f8b048f93288435887c9157745a42968c308f93) (ReplayFast.packedGroup 6 0x19fc45b948d178e52ec4c048b7819a031c116867b01ba173c8e690b327f922d606680dd0cfe35cc196822d0cf646048c58519859e03fc18c40cd818e03742e785d30a32031c06e85cf264e174c06688b52652260245ac0c701ba173c99393291169056605a8158916b033406e85cf0d7e031a26dc4ad0cf638dc29e865709b503366b980c701ba03342e785d30a33307c2968493a1663192066c0c701ba173c99385d30cfe0334249948d178e2604a7684fb0a31124e06e85cf018e033424984fb0d7f42cc35f449381ba173c06380cd2166124c2968be48927031c06e85cf264e174c78e8805100e1b4c39c86bf018a06a424946bf8a5a267228cc805100e03140d486d30e72124e2df9157070a04a40fe81fb052a36b2066c22d0cf60cb4795918128da132426380df218a4e3c1db9386818f08b433d81d501ba173c06383270926033482d918713ce4b6c50a4493a0b628aa066c0cd018e0c9c0ea80dd0b9e124c27d94d51235124e06380dd0b9e0754993905b230e42cc51b84ad1c161ffc8508a5e819b35cc063c1d501ba173c2e980c71456307c4ec80cd1622124c92d92830be2173c6328991264e173c6448bd700620b24944937f0d4a04742c788130a324f92249c5cf13b22c4499386bf0d05031e06e85cf1b16031c8c3891b20621ffc3fe90b5092645c44f344938b9e246c27d86630925031e116867b01ba173c33f89d9018e462c4a392db09f640c43fe925b0f6a2c7c6fe8b4a818f03742e785d30cfe36a4a4688b7116a2f1c4c084fb018e516a6d4c6630b9e4b6c6d484fb23224a0c4ce85f1095a42ec92789c6a177204c705d0b505922dec2c787f49b53198c3c8cf1d0d7f1ffc3fe90b5092742ec9968790818f3c7440387390ffa40cc3ff90b50cc642ec5bd8e0b06d246c43c880c7018607e42a086a5092612bc35f4d8b83aa36a40668d8a9b5303742e79181230d1e465bd858f2795075606e85cf0b8a0754660852f01ba17142e781d514a603742e285cf03aa31fc66080dd0f222a2e47c93228f2303742e285cf09e614ac65286630cfe48dc62641d581ba173c2e9867f03aa30e4a468c1f0f2214bc8c34791845a19ec545946d0be254e426441d581ba173c0ea82210f2219ec11692db1b5231bc4d4866323b60c9c50a93a91655476e33185cf1352174c5f890310352201440391570da61ce41c28363052a476c1908b2b018a16fc09481fd03f636b26d4c52f0f212e9e18f940a8f2303742e7822d0f2236a41939295148648e451547b58cb24d641f28ba689b7197c33d93870b720fbc2f884db0f6a385294ac613250536a63c880dd0b9e07546d48a4312362c745064da981ba173c11090a10ffa40cc94185f11b522fc48aa8bd6a50708b433d85b922f7195424a84c89b5308845c4c369206d1e460ea80dd0b9e08844ec8ccf19122d2c9f780c127d64b1231ac7ff0ffa09fe1ee93c88443088463784fb1351088628084f31321075633d822d065a3cac96d806b049a27b4a008d73058503760ea867f250608840ea867d01ba310c1168e8d04fe293485f89b30a06338c32f863517f606a4a2d4635845a0c9c50a94e084ff08b407e81d4844318d40ea80dd04fe175411087e30fd2554a110c2210c6b4a2c0ea422183aa175406e8a19045a03f633e8d17092a18d206ecee303a9033e196806b1712037407e80cf005107563c88221149a393c0ea867f21663132067c0cf1b5107561108ce322f6088463b81d5136613ec33d86630f22293494a822d064e4ea459a82cf142a38dc9778c9ca52b29348598e4ea2f708840ea89b317f61e445268c772976338a682c0d5005107561108d0504fe1e4452681d50d6645ec7274d0584421e445268d051c9f14b464e4d05844231dc8c08c4309ee08b43488e4f252a2cd478e87fd20663412110c5c904421e44524867f189a172496cc52d21663262110c5d50f22088496c517b8a9615ba110c663044219ec2ea87910cfe08b419392e122f6523450c897b2a9a4ea457d82cf142a4bbc71b8c26a5df1a447279380a2f70c9c116867b25b6285485992ef27124d1c27d917aa68f198c16493a722f54ca627d93a8a5df19ec5288915146613ec29e8e37212617c46da52e19ae608862ea879104424b665138c19216614b462f42218baa1e441108a1925c24b64aa952e18baa1e4433f952aa5b308b472786910cf60cb479592d19a0e42b459d80511dce398a94ac67b045a0cb479580dd25dd38de29e84ad062a0c641b180eb1c6d08863c890b30442281c2968bde84431e44859918113b2088427d891522f714b44cc4221a5b608b4331867b1e3a1ff440387af0e7245ec1b191db24c6132426383e526b2088418e52638cf612ac32a8659270e0c741f780eb09bd45ee8bd838514a206a44db51cd859e0c849b85181a5b608b433d832d00d63cac8e65171845a19ec16783210632067c8ed50bd8d3615ca795c2d7272523d65bd88f523611e463c8867f189a09fc5a38f2b18ee335482d8ce304fe45c464e853d217a26cc27d903121261ff42d087af23f145c69be89b322e223e459a5171a0621ff481984fb096a3412795c5c918ea336482d85c917ee3cac85ec1d1065a01aca684f2b935e13ec795479184fe416c3c889d9166a08b463b9171136613ec81887fd2066460464e90bd193a496e96d9190a2e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136e029928487230b6c15e862722e60d821bbd359045a0b5432b86530cf647c41bb917306460d84733862704950e1e1c8800a84ff15342a79026819b4be4576400b818e0334a5f800a828b068c8eb413b857a3fda07fc4a70d5e15ac0cb8d1a819b0c9c1609177038250040668d5f05823a1a066c045064e08b433d92db142a0e1c10d400b845a19ec00580cd027605148e6926101fe136c093414593b203f209dc0cd001608b4196813b01fa03fc91c812795f2174c59240ff95ea174c58540fd960a174c59c40cd801603f43c880cd13b22bac1168ae724da136a07ec00b01fa03fc4ec8b0881ff002c066879101fa03fc4ec893f2976277a07ec00b019a1e4407e80ff13b214bc4ed40ff93b249b448f40fd8b52033600580cd13b22cba066c00b019a09fc33d822d01fe27ac1678321234203f207fd2db0cf627643da852b16461a4425a93eb092a196a066d2db0cf608b41968f2b028a01ac12692dd019a4c62005c22d01fe002c0939261116a175c26d8bd10ba62eea2ebcbeb0ba62efa093c00b01fe049c2eb8bd112c62f3c5ea8501295614bc3ff8a010fca4a0c2f89093262e14cca4e92528baf049c32f800b01fe16a45f5896717de13eca7687ff0ffa1f942eb93a91409175e96d822d0cf64a0c3da85f11bfa424c98b8bdd0a6652722d4c22d09e6136a093c00b01fe19fc0638c0d12e62f6c5fa8bff2a2e1ffc29787e515162842005c0ff024e49842d485d7001631ac2e98c168017428440286d30cbe1c2c2e98975036a14bc0058a128e172c744c545d7a4c251b426480c127dd136e85087fd0f5e40cc32f889922aa14ec1b184da8b53049c2df85a918f6174c61145bfa40232fa2d4c0ff024e498478e88050da6198c2af81b5001604a42e9852f144104a62978a50801751b426480c1092a42e4094938f058a002c696455f936e174c4c2412781fe031c96d81270b7e157c2d48a250a5a42cc62e455f8a02157c33f91910a5638122dfc0ff024e031c27984fb0b52244c859852d132d16a696d919108c6089a13fc27f18e614044ca427f89e64bb2093c0ff018e049c85088070e7209fc1b191c7206d075615281d484ff428440286d30cbe08b448f827f0b5228944c480c5274e06a409182c51ac116a6a0c945a8abf14bc487427fa142201436987fd0f5e40cc32f8413018e167c30c855f0b5209fc400865f20661ebc2af822d0cf646746da83ef1dfa37f4075819909c2137c299864321964e9c518427fa1421ffc3fe865f134e15e413f45a98bae268c51e870b0352031437185bf025253ac2d4491fa50620062f88b888abf08b48aa853b09b717c48ce8db507de3bf407584e0824f03fc093836309b6505c2af83850efa200478e8995018a28ba26dc363018e136c4e18c7319963c7494187ff0be21f9448f93169387270c4ca81b50abe030429593eb18d1270e78e87ff100e1f9439c909913862a2e94185790be2176c48fc453044d136e65f91af136d049e96d80ff045a2a2c02e806926b23bf407584db282e2d2c78e88050da6049c4d6852f123d136e11692db151601a49ac8efd033200fc26d81a118e6432c2958c68951703fc545941716662d2e639852f145d2cce11686631e3a455c3ff82a5216a092c0fa8b7a95174b6c063822d0f6a4a0c01f84db18e614ac63483dd094612d42b4844a89b719ec3318f1d0ffa1ebc931865b092a4f5a07fc67f0cf608b41968f2b01fe1e443a888b51516174c5df8bbb09b651b45de8691167622dcabf4a8b8cfe1d44196822d0cf63cac5e884db28da2f7c3488b3b0dae22de06d9542916b2f2c2e98bfe8f23031c0a2832d045a4b6c0359401049a03346cd85e721665102377c4b524e91b5e5f5839d8a5e281a07fc145065a08b433f839d01fe51b43a98519291e1bbc50b819b0346432c36b8b331e811bbe91c852f1425146627e85d3242103fe1ce80ff02890e760a28363065a08b40359401049a0a940fa83830ef642d417180c101ad0e1e16a822586f20c520eac4a30c650516196822d186d04ee196822d0cf6146207fc32d045a3e646fb867b1e56043417c836301fe019c862938f270e0e740cf926503363c447d786ef1e7d03fe1169401049a0a940fa838681fb08b47cc92db082619ec2cf82f91f9e0c54189822526b243e4015806903261b6473b930b1eb9035e0ca8144819b19ec0ca80ff063204ec06b9358818f033494580c681bb0cb40358cfb032e504a066c67f018e03742e980cd0b9e08b477180fd0fc6442c3f4956e819b0334063867d01ba173c2e9867f045a0c9c7468a151dc630e4a46918b0cbe07544c09545295652843ff87fd03ea163ca9d93c883ab0c9c1169484819b075433f80dd0b9e174c0668c390a5e442a0eac0dd0b9e174c0668c39178e03742e9867f291a031c2e7908f163a2602066c391018f03742e285cf018e19fc62680cd116a294a066c0c701ba2a2c06e85cf018e17149938c7f019a26e427d8790819b03742e780c70b8a19fc62681d5065a01ac0668a530b8a173c45ad0b30a5a3292066c1d129a1031e33d80dd0b9e08b406680c7239a2c42063c0cd045a19ec06e85cf0ba619fc45a80c7064e22dca468981231613ec50a84db25de30b245bc0cd116a03742e780c7064e19ec11692db142a251c27d90b3163e136c5a540c7916a031c06e85cf0ba6) (q (ReplayFast.packedGroup 6 0x487c35885d30bce18c42f88ad30a5e2b045574ad394a20dc481b4ac18ece05947794a258ba61ac400589f5058214bc5124787828e01dc3c34abda10211bc9c54a1586da40d450a8d5895170db440b4a578be20ed24e8c37b25c63f3a0fbc2c713a220fc50381f7206a45946be930d20ee123c0508de0945f2ffc66f8ac1144f09649e8427f84fe2e92512c40117212856304902b100e1ce481a848f22ca51649864a1184160cdc975926505dd27f6005867f06ce17545838ba1157a40ac84294528e6302840e141c98ba604342cf800b21421ffc3fe90b50ece1d6c50281c925c640dc13f89fd068e49fc163830b1bae35fc398905f26ed09fe5ab8add04fe29ca0e4c33d039128162ea85d3001619fc5838ba128a62af24fec29915d9072616081c893e743142dc43d98b060f62142c28516850f661ec8d4293d716046f183b72499276e25f880093b3084ca1d49c39386172493549c39602173459e459d84261672005c00b0cbf17ac32f49bf8bd6345448480d30b2926261f184c7121212dc25c821492eb51b49c783db098d259e12c8ef31b96177a4b1c6b32079112e225891fa83611ca489c3270576456210ac215040e00a207dd02901f5243e83a84468b3b16642ce85858b0616141c348f986ba34722a5c54b0ae1165688785950caa193c324921a916b12cc71a408d811a00423b9c13d1dfe3b6474b8f210ee63d2a44cc3291a01200633e939e8f23245c0d481af13491c2e2f2865f87ce34fa2a1c53519890e76357947084ff428440387390ffe1d9c1b494a11ef246c20eec6af2705002e13f800a83ab2fdc2e68bc08363185c1da40d78ba64462063d41b248211ea005c543018e18640ea865f0cc2002c65f8beb073a23e459280d713461c2c63584fb20621ffc40387670e720da4a50945b236240dc3d281b10c060772385cd1701820da4185874f197240cc8d1439d83aa002c65f865f0b9a30cc2a18beb147a035c4d187bb297631aa06bc1d50016197c2e688b51865002e32f86610b9a07540058c4701ae26dc28086830ffe42d42978a5111f22ce42958ca101bb12d49ec40d783aa002c32f85cd188e0cb406e8c7b09e614bc528937d0aa227cc650400b8016075406b839d0e1613cca54439d81ae197c2e681d509a20e743dd8b1d21290e7606b800b03aa14bc40040d78016197c2e681d50a862f043dd8bd1073a035c47c8aec81af25a428085cd21062f02067c52f144d002e3c8832d0cbe17340ea800b019e036ca5484f3215a30642a8917906d201ac06b8fd0819f1e44005865f0b9a075444c84f31bb230640d780cf0a5a2c2c62f91f51c652266a5487908017002c06e8c8e8f23197c2e681d50a861e44063439d8a860e723c8c7911781200658e89148cbf07540058cd90016150c5fb8cb7163a26bc1b4889918ea037467d8c3f0a6613f49a1465787aa4d320eac8010cae17142a1800b018e243c5f68cc5134a075427d87bb18d9075632f8369206e1a0c2f888070e7207548d8490f9002195c2e2800b121e26f428087bb168e1a0c3ff891316820c84a05852f14ad244e85a93f11c15243e2e2800b121e140427987bb1319243ea5485c50a86002c4b5890f15de0c84a05852f1411243e280865f294252ac2c78634916b1e440634801818e195c3c8c4a30cb70f7465140cf81c2033c1ea8dce8caf002c2e285d30a862f0c61a8c4f0cae2c744be46578016174c2e28c350ba61714005854317860da444c8c8f1835150e2a1800b0c2d194e2f386388a87150c0634627a42632322ebc1930625055625d815488af09840f9408d811a115a2d4c69d273915a606680288abf0f94a1f454f8d3a3b1228fc4e70519136e32a858709920e1e0738d0486ef0c7426484c707ae45f218ec4b7205245f41f484ce844b162432a858701f745f426440cd937e1322005c67b018e08b40058e8d019a0c9c1608249280201149ac8224819b002c1c389d901f60c7409390bf06ee033458e80fc863b0c741c380fb13b2033407e865f21421ff481984db0be20da435244db876a031a1bbc9390ba6250218ec00b070e276407d90bf04fe49dc093427fa97e031a07dc0c700160c7407d422395a60e1207dc00b045a19ec07d8db504fe16ea07dc00b01f60e1c85f822d0be2088c1bb85331c2a204c85a854f204e0b1428f4377896650c2111c5bf0a02157a07dc0c705b603ec1118377076b1abc2f391ce86ef03ec0058387116a42843fe90330cbe08b4746867b0be21a9484983630a6600fc2598d1326b24bc486c84e884470e1c45a867b045a002c1bb8db5044616ea1bbc3870bae031c00590a10ffa40cc1168e8d0be2424c71e853313fa12ec1bb856881f7031c07d831d00150e463578400863b15346734223844614cc27193de81f7002c11680fb0b7636d433d827f8446138c0d1831c844708b49958655286103ee005822d0be203ec81b83630446042477e42238016197c1168e8d0cb20b149ac94cb217103ee1c3800b217e08b42df855f036a03ec13f92650346065c0ce8f271ed20d247a840fb8b3e08b40058e8d070e16fc85f855f036a03ec1c884da81f7134417c803f021206540cd8d4f1b1235ac1da80fb21c6088a26dc4b309b515a6259869109b715a46d843918016031c259822d1d1a19ec329865705ae0b549ac839109b613345948e670495) (ReplayFast.packedGroup 6 0x173606b806707ba1eec00585bf0b9a18fe859863f148614b4649463f89e614bc51545cd81ae002c34187ff216a17343198b97198e2cac1638579255d18ce295852f146e27e44f385ff9a52030474c45cda01e32ea2dfc6630cca2df22dbc64b0caa49c22cac64b252640a22a5c9b712aa0db44b4453f9e1604647374519809e133a27ec52f1359136e81484db01d200a41ea84ca89b71324a69917c897b0d14128449da2f2189a200d10704950e36a1b838c86cf17144c5434b98c214dc89840c78bce128c3dd83dd018e089a19ac2c112bd0b161f283d526b50a6625984e4852717945f1425b80fe44920eac4bd09c906c632c84e4835b07342a540d780ce128c1ee82272166243a033c1ad00ce19fc62689d901ad06b600581ad036219fc14941b7859654c20d8c0d7053206b403381b104b506b606b8067058a07542e685d300164e8c5ce863f035a13f40db42c580160d6c2f492eb04160af4811828f0496092419b8dd08533179c1f38d15251a03542ca40d781ae002c33f865f00290a4e9d1836684b7559c2e289cb1435035e03385d30b9a035c4e18b31274617344f185d31662096c9ee428787ce26fa06bc0670b9a175406b85d30cbe335206bc06703aa035c1ce85cd0ba6002c9d18b9d0cca2abc34187ff216a17342e9800b173a0af48d594f481af07549d181d501ae07742e685d300ce26bc28185cd0ba6019c0058b9d0d5e100416081ac81af07549d185cd0ba6019c0058aaf173a035c0d6852b193209fe2f387a084b71abc2f284a507ce100423d8d9b2519075638580670ba61734524852f036f06c406b41ad8b9a174c0338ab919a6289c0ea4067a48e019c00580fc824f50842c484da81fb19fc1b340678ba6175407e8067024e096c27b850326d6099c005932519b62e8447688eb18ee26cc3408d170fc6423ca4181b719c603048c387e9166a2fec1b69089227232743a790b5035a40cc3bd91530a7e4b3c1c1425b824e4dac093806701fa17542e9800b19b6096c5fd8ba111d623b41338a1519c5096e0058ba1264a0d5c35982bb036e547459a82c728ba2934ac5836323f631dc6bd8ce2824f03f42e985d500ce049c27b8503248e31dc4d987e3211e461c3f48e4e836f21dc4d94127a48e175407e85d313fa338a033d24701fa17542e9859f0016336c5d08abb09fa049c133806717f640ac40387390ffa1d6c332836527a2459c9e3838304b63b7c0db906a80cf03f42ea85d319c617542e9800b1742019c4d990430ffa40cc1b893a5009a3272033c5d50ba60aec27e800b1742199419a8b350d060b1c3ff87fd216a1d6c8d5833d04a20924033821d045640a418183630192077e09a84c8824f03f42ea85d319c6174c55d84fd0baa002c5d086650d061ffc3b38a0481fb049c1ce80fc82534eb49759185002103f6093936b024e03f4105812701fa0d6c2f482bd25d6284414791051ba2092a07ec12702520af400585d325c60dec0ef8519200a1a0c3ff90b504fe07d4101820d2052131c14385f1206e2e948e080fc850f18cc37685bb046a08dc7e484271cdd09fe00590050d06201c39c87ff0ece4b8c2f482870be240dc5ff8ba504fe0d7c7504287857a17a42ff86310c660a1c3499265220a16ec124824b29121024578864b25bd09fe0058bff0b7e294488e8ba483bf174c093800b02524b8c15e85e904ce19fc268868103be07d413f84fd155e2fac5c88a3d197e2c94164829322260574368427f8cfe002c34081df040612cc33c837b25c60a641a2827f1bde19949df868305161ff46e8875b049e0874165830285333f3c11a8e8d1481077e14391050492092c1a281371a2d0726650853518f504a60938129024e4e848cb812722ee4f0c11a82bf06ae1ac41be8203048609943de849f0022065424e84ef03be1b3c35e412986962d1404091052325049e92394bf0252049c55785d30b3e002c0e4827f0cca28bc34187ff0ece0a6436b427f96ae2e445d28b1d12a9072655781c90ba6002c971908f04fe28bc16290350be244449a288a1098e08449b085b6858b2a045fc8beb17a209548ad945284ff002c9718a73173e2e445d28b771142095412c82c527a6204a0e4c00b06f6174c971867f0b3e09fc3328a2f0d061ff48198ac104aa07241a289d095830a645f54129a97e04a236bca8128a62fe2094c129024e174c36b8ad30ba6002c5128b33158246548b2852f0b7d1b5e07086d71a2e1462599ca07147a47dc52846d78016174c512859f145e0a6436b4129a97e049c0944ad38a0613f44d141298016174c512812909fa14645928a3d197e345c16380c10a5a0b7c64681f7809a1d3a094c00b0ba628942cf812915da51ec8b280fc8253174c0fb81290b7d07de1a38665243e1a0c40387390ffa1d6c81981f70a5e05ac8b28bea958314bc5f54a2593ea14bc5c84127824e18fe98881950c7d049e0938a25297e2abe27e85030ba6146484789a2944b049ca5f84fd086a140c2e98519147a268c55784b3067a09847e38fad232e14b47318c8c824f22e409383590d62174c51292b7244128960938a250cca487c06082c106b21ac42f3903f0f7a18e4266846f219a37e2512c1270d620b0420085d30bce002c3d0921c824f1ac416084010ba628941608ac113c214bc0934ac18ba62b0465c852f14952b0633286830ffe))) (q (ReplayFast.packedGroup 6 0x23ae73b841b1fb9232e4c7897f09e2269a464c52d1959223691a8cc89013312462a48078ce60ce434448058d2237fa3ffcb7526b2370a025ce2507ce17ac7be925d0096132c10480848ffb129ca49464387ba190a3a0c4a5100514c6298874108b11fce69690c526c51fa69df95228f67055c01447a1a56a4dd418545758aea44ea3bac3712235086671283e70412086426546cf8f761fa43f146c981b6549235fc35f01b6545218ec209063a27da35ec5eb07ce27dc93c831c8d071a6c9c146818d2253c2332c1a90b99198e07180d316e9029614a80a48c871284263869b10120f142b546358a5e31b22cdc5ed041e166c9e092790b0635d2319c36d1b0d187ea26840c8177042c05d936c84430394a8182211b4517fe0b590688b0b342c2c28e2482531abc1bd81288b9b28340da8a4287f70fec8ca910917d516fe206859d8782131a2c9d0b32679163e1af95148aff198c8e2457d8cd247e22afc09b0fe50fae1ec83ea8a73129496a41cb8a9a072a270c0711d55137e34b8041008646ca12ec66904b913761a1813e895b0a5c30f41bd8ce206f2249c02f0ee90e06152948a823f047c1c0444da82a042c25c84cc87f7281c48a81b514790f8e8e5910113bd0e8e010808100a249721aad2bf070d0996132828c8443196411043479b4622340738659257e4d6a199c3dd0942131c23984b5121d0c3e29789d682030404263412586aa0ccc09284c7019a132406a83d70d790c069b092f085ef28ec295852d148d0a7e32c92df053d0b4e1c392dd05ed0a7e168838706464d6a110c2d105a60b9419192df0051076e1b894d6836734dc23e87b2824b0ccc1aa8659097212dc987410187ca0f541c3957481bb314480d40d784560b0c12440cfa6721f02033c1b30016019c09285cf019e17245ce80d70b9a2b746758b9127c22ddca4a87ff243a42d406e40d7801604942e780cf00ce17245ce81db00ce049406783dd29fe173c0058a24819f019c0678221019e019c0708d2e819f035c0d981250b9e019c06789bf053e0f7408089a3128214ac74c93ed1331040603381250b9e17240d980d7019e26fc1ee8665053e1a0c40286d30ffa1ebc8198413020214ac18080ef061e030474c812301da155c92c8b38861f03bc2958665099a34a425592211936232c46484dd1802137c1a38e990a7215fc2be83fb0076030c00d4301961617fc62f41018cca1a0c3fe8b2511ae236465c8c6b058e0d1c74c803b0186040214fd2fb25fd033e03387bb00ce124c06b81b3024a173c14f80cf09f604942e781b3019e1994005902b0ffa40cc1808a3d14962944183c5f522a90c062978cb9197e501c3e040cf819e31aa14fc9a30a5e245206bc0d7053e0e8c2e6429f80ce076eabc84a1215642cc1ee855f0b2a41d481040d780ce06cc09280d719d617242e792d90d0104063ad80ef1b0e0c1c0ed829f02021cb435d857d095e1b2a0d9c98900cd049603381250366088695485cc8367520c092c0d700ce002c1f1844d024a2e5c5d7895b0f422e84280857927c216fc1808ae10c6a1a0a092c44d07c6035c0338301024a4f8468b863323521b3c06085011d31049603383dd0cca035c1f182210d06201436987fd0f5e1d6c3ff87e5216a0c0422681251d320d1c92580c1180234a42c792b11975049606b82210cca019c20980ed128e2cac59a8b110a5617142bc80ef163e34a40608123024a06cc2ab84e109ba190c6c38307053e0c3c36484850bb50c0603383010927039488893d6889b0a1c18043e386020e8e675806686030c042e6806707c61672180c0d700ce002c1d1844d123627e45068a59149a1a0433285790b8a124c9f08a2b206203bc27d87ff0ffa201c3ec90330eb61ebc39c8301146e12b425083dd09be0fbc2234301908a341c1e58a5f0b260db48b28d7d261a150470783008927035c00589f91236290c28081b522ca297a226c0d700ce002c24990b30899124e03380d70746124c36786bf035226fc475903101de13ec40286d311e526fe3dd80668d7f2fec2e28c028927019c06b83a327c21afc2968493206203bc27d88050da642cc5f281a911e74b3469748a18216505425c84c88d7f019c06b86be8747173406b806700160e8c48d89f911e6297ca2b8a2a8747035c033800b21660e8c226c52d17150e8e03385cd089a23cc359833306aa035c45083a291e70ccc1aa8d171a261f8c06a83d50d790e8e36788eb01de13ec788819f03260e8a475cc770b8a31fa450c0d700ce4f8435f852d1142515c24948a1a16632ca226c0d7089a14bc31946cfa35a26ca226c0d7001611342978b96889b113406b80670a5e4f84667945718dd113606b852f1351100e201844c8d7b4d6c98746819142172472445cd80ce17342af83dd297118fe3598d648c6732ec2e28cc08b9b1a042e680d700ce002c31985cf0cbe1af2319c63f0f760f7431986cf16562acc0fa81fb1e0a32ea450ca530b8a29323d0c00b174217145d446cf8d9e18cc1a38b2a8d7b1af44f0852f16491af651287bb1a5e42cc0608e990d7a376231fc7bb0c7d1b3e5cb86cf0c651c2e05a8afe8daf0d5c15d88f28d9f2e5c2798b7c8b9b1734340c4a100cd1736033909f00ce1eec00585cd0b9e1a047238dd88d7b14bc9f4468187ba1a045928b911d363a62340c52b0a5e28cc4f085ff13e9) (q (ReplayFast.packedGroup 6 0x206a093c1f3024e06c42f783328363049402f833900ce3bec1bd81b103e61ad41ad9009207215445068e068363049c0f9820b06b6101433c929303aa06c44f141f380be07cc175828c83e7017c09381f30cb20b9416241f380be049c0f982e904c608ac26484cf07ca40a2131c4c9099e195425b84b907ca115c01441f380be049c17a81f3045608f41318403070d07ce17a826101aa039c86281f305cd0c062978ccc8363193420281b0851b34bc093426387aa0e1a093c05f0672313402f8127048608f4131828d05ea184c6da428d80be0cdc09394e700be049c13183371a2e1a746e8847908f651142db84cc84c7017c19b93b1024f55e422885d308de049c105835b051a098c93282f484c7017c22885d308de049c146820b06b636bc0338339024a039c262837b1df6098c1fe83010dd90a361ad820b08da0a32131d10513e9049e03381270b5a13242e9845100ce049c376805f067211bc2328125066e16141759415086608ac11c861306f63bec73288c904c62452093c05f0672049468b82e506f63bec1fe81268ba71f8c26385ad896e10242db445180ce017c19b8339024a16142d685d306f63bec1fe84508ba7017c19c812505ca38ac1db837b1df60ff409384088b5b049402f8339066e019c4e1858593ae315c50f8bc918b62dbc62985f52851132e115824a88a3345c2648e2b0c961964a4444338496389c2dd43558e0a2b2a131c2630bb238bc4d342ed938227142fa89c885cf279c1aa42d1931e247206bc4c91a2e192c97a405fa90251fc17383dd00be1d64168869d00be035c17682e700a21144a5f843288a348240368a5888670b9c028806d05ce049416885ad05da035c1ae8a59004e102c71584651cca27f2173c43305a20b9c02f443385a2017c06b835b06ba031c092806705a21a6c02f82ed06ba075c07380d51212035c1bd806d04a2296401384cb0dce042c2068a490f5a29043148e5b156610cc22894170c0628f2219cf6308663942265c37b099616b477d8a5089971f8c4a840d781ae0f7417882d106b6017c06b835d01ce021496b42e786b60d7407380850a71035e06b947f05a20bb402880d52a7608acaa540d785e20b4417680e72a7a08ac173405f81ae0f7402f40d785a21a6c347812506f6035c52542f380ce2b540338cf71826405c5dc40d781ae0bcc102821109950bce17980d785a20d6c176812501ae0b9e0739216836f1fac264405f80be41bc0db812506f6292a0dbc05f05a21a740928ab9036e36542d641b7836e0b44176947e836f0b4434e8e2300be2ae409282e7036e106e07093b085cf06dc0338efb06f60b9c20d42f3aa0a0bca20dc0e1282a14fc48a42f1a84a1332100c259157d017e168805f04220814176957480bf017c0dbc29f05e5017e2c285d305a204941bd835b06ba038407381d7282a183c03688071cb626fc20d931b00be3994232820105de232c89984f1036e264202fc1d71cb605642a882f11dfe11bc02f441b86f612a420d4807947625322c2c5d305a21a6c2c286e71899174e168869b0d3a201c7118ac1024a16b41bd80e112a23f3c77d85d325c52b0617382d08837103c20d42e785ce1a5ca1080e701aa431255dc9c1136a27247a3893295731aac4034ab39ff2109c74242019ff2400c2108e8483ff168c2d08f9e800b07fc0028200955f2fd41b28b9a942350ac1b8931286970d2c5084a81a42a508c806841f201529ce6708bfd19ca4cc466b4a5f9aae2c1a52cc231049904c609894c88a7f14fc7e74a53835606a45f94101a052040224ec49d194214ac65f405f9e8a3dac7418f1900be3b4a4c7c9ab035e25c248ac915131d17667fd8fb70bb2401a528cff108663a02526c6ab275d292e30780671df64edc7e949158baa174c4d942f1922a0bbe7ff8e8108423fd2169c91d0a5e26aa168c2f105de36bc32c82d1257e0b4a524c37b03ae521c72d89be94830e342e392e285e30814108951905e1017e016815f222a017a51ec79112d528ee0eb8a37a82a04f2517ccc90a763212515d13d0051243e9db8fea826304c42e485cf19b107260e4890e858b0b142664a278aa2289a2ebc5d70191289e5068fe6944b14ac6664a15997a189e2978a4e8393189c1a585c322f207221a5c34b195214d464146279422170c3134a1186963312506d22921a2466c29a8c8a940f14ac6534a058cf231324fec067244d13beac584ef0c26463a4e1c9c3087610bc21a8e8893c33ab47728ea4885b293c2968c9e883727f44f0841b085a3fca4fecfef1cf610847f649f9827e37424e1c9c3085610cc74949f58c2616ea4f3c659096e278e1c382f493c339f420a8e7e9193232452d49cb9396397a4c7c9c50ba226d24a8c9511e2920264c7880885e34d6c1784951a4c225424efcf9902323c02475cfa511d5275e07e898293a327442d185a51fbd27467c985a11f3923ce36388f293973e4c2108f969387403421c8e8a937f55ec486498fa0da263a4d3c93309f22a824b6cc79193e14f467248f392da23cc70f8e7492a3254427f84f1132525464d584f918e1245648a8e75083a39ca48ac4251e19243e487891485e30e1c17848eb91d63f620dbc98d125225442bd85f3036d263e89a8c5892b7264c63881ab1459246e0a68c94922b31bc667853d1db9243e9638eed1db923ce70084151ce1) (ReplayFast.packedGroup 6 0x35640282c501a9211e34c869d0751203698e86a6872f065c1cb480781c64a8c266478d911a1e3407340d587ba035411483790625201613f84b50d221fac59d8c4c900319dc3de42c583320b1206acd29096a45cc06980d500511fae22b934d07d2038c26747c3845a19ec03483e526e2093432c91b88f7b19649b8479b9692170c59f4791953207ec582478f83f62ac223cc6c7224211e23c6c57903f612d47318453059209648ff91288427084c6784301860230ea3c2ca2f19ed1dce34884b525a112fe25f8ac487c303042c7408181020f84a7247658192064c8b74731a6e21964066472985aa08a49b846578cae485a331d0ab294e34ba326c00507ba42ac69794e5260e5012321c3991a6d18de4098609a16a1d9c2db460787ba34bc0bf94608bef23cc23945d9834215c22e9c6470d3d0c861ac833d064116de185926927b516b61528390816f02dc16c447587ba16b21e2c4a107ba15ac26384cf0ae60f1488684748b5b0d5c359903b098d06b625281ac8b0b14ec511457f8f360c1212ed0330eb60972280c229252113ee273836089e705346c641c185820702277c02513b506b635981ac898313442bf4457896e4afa228d0c7162902fe97280be886700143c6441b8092546a202c37d0f21100e3598abc87ab01243c243978322432a0d8c48f03610e1e1ac8e4086b70d7c40243558d2212d49b14339991e0b9a190c1cf07510c4632a866309990ba607191b285cf345c68984b328ce200407442cf8652367a162c1a121950aae0e29402851b1e3c3aa408b81161f0a131ca11290e0fdc1c6423389de26c400842118d5e3902105c6b31c8108161dd8204820304046fa420583ce0e5a093c1af1ad9012e691804a8203040428084f31251040649684fb1539017e30e8270800b082c00282cf00be08b48ef867b26dd017e002929d00bd039e4ea852f1569035626084612675017eabc805e818f0fdc4c1405f818e0404002805f0bee0814093405f81ce0354002867d28d20b3c190869704c6017a080cd17018f0a341028211046603545158233051a084400294690202031c2f382ab094a02141aa847a855703840028321058a25445134233800a0a3419090af02021a6c11982cf203a4dc2146c00528d2040406382cf06420be40928d110bee039c070869b0d2e0a34324841b055654f418882e7227a0e1a173c0c702b2185c65584a5010a075c4a882e6855708a422b42139f56316a080c21305560814073810105d10cde250949285e338b434f42ab8426039c06a80e1000a0c8415580050bee0b141748643244d0ba64ec8c4c842700141908d1104265034178428d859e1ef49b882290519017e174805e866750f4672420184023372180c5c719850bd61808a5c85e700a48ae80b309d10ba633e82cf005208a40848318851b039c06a828c84671a7430b82330c610b9e2a8877285cb066c0d18524858b002c00242ab896a341c7318ee704520f74a9e428d8d2e00a4131c69d07ae18dca28420b864200120f9c1b503522912002c9d9024a001402f83390253019c77d400583e60494002812900ce098c00281f3024a0dec02f820b051a017c19c83371392049453081a90eca0bca105c05f03e604941bd800504160a362f386af11f20ff425282450c71082e146826300be0ce4033800503e61abc10589fb035214b45c69169260a295c944420b851a098c02f833900ce00140f986af0aa60aac52d8847109227541058a4e855706a41c28d6d01e61df40a685330e96535ca608bb318cd0a3602f83370672019c0f9800512ba19ac52b8aba84c707cc00281250252049402f833900ce2ff45428b5d059607cc0028c0b0af2096452b947c83e7049402f833900ce3bec0028337051a07cc668826304a64bac9ae41f3851a049402f833900ce3bec002833703e633245cc88e1197a26ac471866b0596082c55a92eb04a6246415788170ed21dac39b87670c12181c3a5872510361dec6c3880d21360e14287873084170b2c335945304b21da43b58737055e205c3a5872510360aac15386071b0e203484d850f038507ce146812500be0ce40338efb000a0cdc162820b06b60af42f492eb051e094c041806703e606d41c2877b0ece246429789fa858b049402f8339066e019c77d828d2af2019c2978a5b123a27ec4ea81b50eca514a146c12500be0ce40339579241d098e4e48bb9036a1d9481241f3923a257476494a283ab2abc1b48eda836302bc3e34151a5322f72098ca5301e206d4522412789664afc1c38d1681e325c45298a0e8163179c2518e4a800b2764092805f0672049c03393b71df600146798ced19c2303c5da8cf90af6437c3338d63102e204c3b394ad298612ac289945f1961001602f8339024e04c4093812500ce017c19c93b706f63bec30783370362082c7c4826705b6075400285c300ce4edc4dd8bab03e619ac94482530352548c52a400580ce3bec9db8a7319ba335c8cc89b517460014409857b21be4a243948767295a06a407c80f10a2602c40a841d5867204940ea41b180ce06c20f9cbab19d219ac54541b1836227146078bb519f207ccabc8a5c83e714b40d48bb3196106c60d894bd19e106c677d81d50362170c5d58ac705960ab48d88deb0ef61de43b3804d069e144465341b194e606c455f41d5980a170c5fe41b1a822)))) (q (q (ReplayFast.packedGroup 6 0x2bd40fa91c10e9e40cc61183710d491cb6a2983712095016602c80cf80ce308202ccc1d000a2bd42cf8da51776308c3d08c190af21b7460f85f50f7a07f486d8b61058e19ac1b6929f019e205c4098edf216a1f943fa872d21124c5c1d980ad00b11ef66118da51776001457a908d253a2d823d0cc231b4a2eec3398c1d000a2bd42c0936b24aa16e45448b61043a0b1c1b69077019e1d7460f90b5238207d40fd928f1831033e33580cf06051e6e92b864b20f2075c1a486868f032b5c0fd8a6e8eef06041b047718e721cd439b87a08e63316c1b48bc88dcb14ec6f34665945a29846f38a0e8c0f3e8c26a8f028bef0dc44e445cd986606d45e04405821a245c20281ab17d914662e681ab0cca2fc2029d3a303c6014c28c45d9881627820f1c1e3000a086a087c5d9021e2e322ecc27f176a17645b785d117462dbc2e592471755176608790b3171912f604194b1096a0864104918c893f07ec24f447b86f60042119c1fb0f89060e35983a6821f14ac5cc852d021e27ea0bbc1fb05921d22087c4bd02ee14040c181d3000a2b8c5ae81a7046625742a99223021e38cc5dc418382ee140411990bd02ee1404119818b030611ec34c8571833a15c20c1c17707ba0f9c7108b6f03062e8a280c0db0d0607440c74233894208cc2528bb516de0f9c2804233894a2ed42508b6f046617ac280c5d1174508ce4ae84a116de1f8c5bf84f902ee11e411994ff0d6e258c1a288ea846712849d884ce82ef05dc250846f08e208cc91d8dd082ef05dc4ae80db0d0634340e8819d031105de0bb84bd8bd6179c5d18ceb176a17445b7449f800a2b8a0bbc10d010629dc03b81771ba200144c480ff1a5e2b8c5d18bb52a2203040fd8b5d05c60ab41464177821a020c53b8177000a0d144b18bb104c2096424f4177810612f4303910d1a2e05da25ec56d034204f2119c46f247625742528467097a258c119829a897b11bc3f18083021a00141a28777221a28da087c10d000a2b8c1a28b9916ba030468b86e5021e34bc036877702ef2dbc14d85f707ce2e8c0bb8183a8de17445da41778d361e042ec8182821f04340028345173203040878187032612f42508e4a821f2d740868005068a2b8c0608501033205dc3989435021e3c42398cef502263d72280c501031d1b96060815b0786020c46d8501831a069ca528bb8897b01b471d4183830a060c6f8440184b224ca180c4b32492345c2638cbd01820f2c0028b2d0802291418081f50dc9100625e8005165a12cc26383cb1a2e03049248cbd08ae1eec3a9877117320b1c0028b2d0e622ad48db8cc88603115c25980cd097a00a40028d170182056c07483010fbe1cd42008b9926b21402200c00521122cb2180c4b3000a2cb426383cb249232f41808ab503f6355c66443018966033400284bd1a2e03a422b8029249232f43dd84e70bde34ec18082bd0456100409b8248897b001459684b3098e0f2c68b80c1249232f437281f503f62ad468b80d3148a034425980cd0f7601b425e86911236363225ecd1701a212cc06687bb09ce01b42f78771249232f434f80051a760af435884bc8ee312cc68b80cd08ae1eec33e93590ee2008c86c84ef0f1b0bcc11681a31df91dc60028b2d0966131c1e58d170182492465e80cd08ae1eec0748771156a1cc63988d3a8ee307ec3724731857a27b4a7a46e5a3c633222ebc7530b0b192c346445f88fa117a245d10321d61364245942f20fd136e70c8e9f09b633d408e8e4489b73a7c6bc8e38881b3be4a7d43979cfa107473f426386f6004422983fd04c61b920f9c8c90819031e00580c681e326144de83f71329031e06380f103e625445138745058a0b9418941f3818e19dc39486770e621faca3380e926b235da078c1f312a203c20f9c8010991031e00580c681e342b451340c7872e476415b822d045225442078fdd0fd625440eb8f5d01e2256c0f980c708090e5e116929d18990d2634d95131eed0ade32f8069864e0adc1cb8327056e0aaca6a834900d2198a1a4c2ab056e08b419394d50692519c1ee8dc086931324267864b09720f9439484da85570adc1558327069208ec1cb434986920c9c1bc85d686930adc1558379045201a432b8327019201a41149029032e064429290a506910aae15b8327055619ec11694010e520aec12687c304350aae15b82ab064e0e5e3a290aa855716141558229056e0e5c15d90a505820d240058a150f1a1e6a3b2cf2d1265161615582c1214a0c9c856800b0b091d1632587bc85570de415545858c1e1544506890e872f038c32b42ab864e0aac85280c9072e0d260059226856f0de415b86b3214a0c9c1a480c9058215bc0d0916f18990d260e682b7a14a16141bc832712a237447678349189a18641608fc1012e0ada2c2d0a512a20c9c73b8585189a18641608fc1013a0de415bcfc106fa0be47e780c9052a065c15b8fe70e8a1dc44e986171fd116161bc8349864e19ec3948fcf22de1d940cc82bb04be3cfc1a48fae85ef3ac417b85370b09201633e880481f7279407d44bf85ae12fa48cc67714d124262c089748d13184c92a40bd8cee1a2434c8db31c461a4c2c0822d1bc602f41db821491f3311c29b8c2691e7206c12a48e189662cec6a648cb86f2042418948c9a8ce51323c3c7550e9e0dac56482770f0e4f6a402c2d72735) (q (ReplayFast.packedGroup 6 0x4f54294428d831e0afc146839119850a360c79071140d063e0c78a550fb20a34653818f11590a360028b3f031e295456380d5175633a45ca89bb1b221d3c564945319e1063e287818f158e0de43a78ac9031e2b1c1468ce886f30e5c66b80d523862eaa0c7ccc30a56329c13f8ac701aa2eac6748cf1276e19ac39640d5831e0de406a8ac719e223246618547174e2cfc18587550e4a0d642958ca70d2209fc67483a719da564466b48c99986151c5d38b3f06161d3c56490330eaa1c943588cf10a56329c67493b704b2259c29988f681ab0de466185470a56329c25e832701a90de62a38ba7167e063c35981d319d20de456388af864e23321bcc5470616422c146418f831e330c8fa8a06831f03042a3835903a606240a38d5d06f2063a2a3c0050a8d22b62968a549013183c7d948018a5e14b4661820b194d151e2a38b3e8fbf43b486b454794aa151c4dd852d194e2e543ecc52f1985151e52a82db021a14bc2968cc3194e1acc8b482b68a1f001459f4397872e049459f439786b233a412c85eb0416329c678828d0ed61cdc392881b1c2233b49db8d030a1e23da146c2c904b23bcc1a6814706c60a320c7cb3f2b160a940e98359031e236c03b8ac719d209645418ef2851b562c67e81d306b2062412280c1031601dc15286b32b1a2b1c1cb8cd703f60a341714397874e11548e88546868319bc3338bb885df0bbc1a08396881b103478b47c5800a03b23e1c413081d1ef659585c316491e664a089430e1b170c4a346bf8bd253f2319c63315fa170c57d46338ba2172c598456b95d62cac1568a6687b72bbc4a181b5164d0e6e00f839a868310dc2128ff28677019c9db429f87de0a7c11d89d0853f168473c425d96ea350a0dfc50b0aa106de071902880b301640338c5681b3452c1854059837e097461c8059130203641ed8bc681b301644c081251602097461c833f0c6501661a08a1d00b222cc5e3405998b206dc12e8c390d7e03dc12a881b0e72204c85a856b16da0d0450e80591886036458091c32a922a5206cc341143a036414f833a8d7f0d048478a1c8ad70d0450e856b211e03da2b5c341143a36ec5808c5904ba30e40db80591886095440987d92476495c35f83cb189608cc54a4341aad609762b58bc704ba0d04837425d84ba28742b58bc7024a2c049908b6d058e06dc4c08d910e9e1d6c6c392b301ed15ae355856b1b7e2db22b5c25d143a15ac4c08c59246206fa2b5c6ab0ad6361407b456b8d56316438685330a7a15bc2b58db718591c3612e8a1d18b235f440d8771037d097635581b718b24c845b682cb061a03dc12e8bc704464e0c4c0422381de361c3cc874b0a661df4111425d867e53520dbcc59036e0dc45b641b798b20da48528bc680b34a740df81b71302016496580f680b31c345e3837b18b22db41b882cb036e260402c8fcf04ba1d3c3bc908926d203040d3813f01d60664a6e87991e7630e4299815d21fa2872386c1b720b226020dbc1b7037d0c0e33583032672426a373c2c706da4ab20dbc05918b20b2437386ab264243bc5b680f706e2361c3ae90b5211203040db46e780b230e4319c3db178e1ab41648c590e1a1b9c5b680f70c230dc486a43db8c22316202cc32f0c6603dc02c84b30cea1f8c1ed840b09c918ce02c8c5916da00145808343130203bc19f8bc71a321b5440d880922a501667308b6d00b20bfc0028b0116da07d48e0874f0eb60b1c62c80f7068636944c08633178d016633980051602316434c86ad0d56388c5e38c3903ea4234961875f0be214cc29d853701d60164a6c8c2c8e1b4c8461c8c59214a2f1c308c1b506b738cc154832b8182345c07b42a9a7c652420dfc005160103de1548019837e2eec07b8c19184600641958e3103ea0d6c5b091c10e9e2b24544945318390d6e00c91d900163082195c1bf17760064358870c84d30dc4a3e40198032308c0df8bbb1836307c2fd87bd04d22a2460e857b05920964a3e8371214a2d82134c7bd04d2006460d8c23183e17ec0df8bbb01ee30641ad94f30c22183c195814f06e22d821adc1bf17761ef435680f7183209a41ad8c150a56305a3decc1f184200642e48c1a84d3284c00c8c1b183e09a42e48c2084d306fc5dd833f20de09a2386c0f70e1a30623d0c2591b920c2a0dfc1bf184509a62978c16837f006494d80f718320b241b481bf26fe1a940fa881310361d9c39c8771267e46c45098253054a09a454485ed29f906fe00c8c1b0c06307207bcc2301ee06fc0fd9365183906fe00c8c1b0b86307c54480191836308c07b85c5184247642f4866d16c217c4846915303ea204c40d87670e721dc4750835f142503de00c8c1b177622f42e28c20819f0cfc8bb401981ee00646d28bba803303dc00c90db16c100660678c1f037e308c60c80590be2167c45788ad00320aa60028af48033454c40d8739102a1d2c40990b506da423416390891a320e0c1c281f903fa41dc49893bd01520aa438380190d7503de0df80cf183e30642e78c20819f033c3d082bd0f420e4460b852f14260d7c04189cf01ee36aa3d0c1bf1846306402c85f11512001457a81fb0f422d848468bbb00ce369461047a18016436c61041bf92124dac5449207183e06fc6108da517762d842c08d0b055a001457a81f523d6308a0dfcb6100b217c40df80051cc2) (ReplayFast.packedGroup 6 0x1c72f425d9f3201047cb841d008a09721ffc5610ab2078c7a64045808a010432d428383423c02022c7bb216601120ecc6c71f29011600d85511dfe3e6a020cdb90082115c0228f9303b20f7402884c508da0f9c82786ed20ca1a7c2738433049a0bec06882490d9a27ca0eccdb91f22131c683864b0cb212cc3459489288e397c0ec81a105050766325868b09663c041ff81d91e990ffe0cb82839f3602760338a0c808b3e6400d80451e9a02747c88417075a445c7cd819d03423ca478080af09ae0ffc07a409d808a3d347cc801b08ca3e541d882830856397c212809c885704b417d43d1884a0f42141c4651f2a01147a68f991e02108c26b83b10036445c9fa8f9b0f2a417c0ce8ee11e5101167cc801b008a11bc1ee84c508ca3ad47ca828320c604ac72f8f01084a135c1e8c797043d0a0e7cc801b05f6397c2128191032e064c4c290cb1f36414495e40459f32006c7c881970322064c7cd8f291e0213548308ddc8083010400d8f9908ae01147c887e30506104c1e884431cbe00cc215812b03423d347cd855b289e1b7c37b80670a1110ae7cc801b1e02050c0cb81911f363ca426a8ee107ff1c3c384842a87a33e6422b80451f2201043f182830826006c7c983ad07a23c0426b83ff1f36122c3db842b80ce141a1ffc1971b390f4600d812b06cf3d3404ed11701390a0e2048f93082e097607b814b89ae134c780809d83423e6a022c4570082034406f83dd098a11941f38f95008a04d40968f4d013a411482790650c4a27ca04ecf991f26108c7808f991f26135c1d8801b222e03dc3028f9b1c8613ac285905d0029010634d8db9013a3d340a582fb07ba01020a5cf9900363e442638d070c96195432c84b301721d140858f010296076472f8043088609743468f930b7a135c4c68367132507662098f990066513c36c86db22061bcc1e680170e3213542a88f9a82973e6400d8db9276252247c988eb0295027604e87bb03263c0400d8f992166065c7cd84d5130d02769d880458d3636e4020c62b0951006e2d38f4d085601147cb810d05f6027477493b10086110c0028f930502169c7a681731e523e441d6805b1f32010475a803900de195c0ec819703263e6c7808ddd015e006a140c0e9022302e4263409d808a3e5c08682fb20a501062d38f4d021a01040bf809d1cbe02966978dd08083010472f809d80aa01147cb846f1f22169c7a6810d1b7206440cb819503263ca47cd8f8f1e0201c40888ee905023e34233809d052a3e541d784870de23542020c10d1ba201040028662808b02941e88045021a1ba46e8864d229902961e887a71f26016c02285a71e9a04340eb8191032e06541be8f291f363e3c0388283229a18b413380a51f190a0e3d38f930b4e3d3408683d103263c040cb8f9b09b206447948071032a3e3c0eb847f00b601142488db91cbe272c04f81111dd244341418e8f1f1a12b414a8f9d228a185489f83fe87a301142d38f4d02fe3ba41e88f0102263e623d3c0450b4e3d3408686e91ba2110400283d5099d1cb63318dd08dd3169c7a6842b832610aa022c3d1008a10ae4ef8e5e808b01147c8810d008e1f821e8c5a700fb064c7a64063886e3e62022c42b1d6a011472f80390b4e3d3413580631ba61b6c8b6852f21f5011675a807d008a010c7ba8ee90b2200e41e885a71e9a1ba487d816309370644794407d8b4e3d3403e826b1d6a09047ba859100720f4404c86e90f52200487d43d18f120f4203eceb51f1a092431080990b4e3d3403e849b04d712040f1c1971f3501f601c80990f521e9c3c4916d00fa099c1358f8b03c616341e845a7919a169c774811d1f31169e086872d1cbe010c03683dd016604343f1819f0b4e042a46dc4c70fc61d14952455f89ae157a466cf99022e3c02464c6f70a0922b636f8d4a901b11f47ca48018a5e12623ecc43b1f311f060ce8f288e5b04847cc471188ca3e5231dc2590bea0d34a3e87370c76206c3e0463d84e2363c39f418d831a094c8b145f986161d3c56482c906be548ca7a8253054a0d4c8978147034e16ba2cbc365031d151e16483690cce180c2bd8d6328fa204c3b387f5256a12aca2f45198bea53d46d581f504a64ae440b85f90fcd143e2bc88170c7a51f225ed4f521da36aa1f5c369031d0f6633583711e8d08561ec821507d510162348528872f14644b74379880a28f2146c64f0b2d063e0c780c106161d3c85a8ac90ef654bc3d2418f81060d7c46d818d034e48920b0ccf10a1e035460282db051a0a941bc8b7b26661cd485a82530ef6063c66181611b562b1c156839119d90de614682db01aa30141bc8397158e3e1c1568cd7274633b21cbc71105190de616d8160851b0b6c06a8c0506d20e0c47a877b216a1d9c18587a50182094c0fa81612a463e1c7128cd6831f0354602881b292232041b494a32132295484789ba82c303546028369167e29543b8881b031e0c2c719874f159205849ed418f8182345c640880d0a7a42b4653414f86d2020c0a7877b216a1d9c185914f27b5053e9b491b1034e0a942d794f5028e4ee206ac18f051a17b41ab80d51002295206accf1051a4e8c06a8bab06e2063c14685ed296a183c0a78963198612f4503428d99ae0a34674857901aa2eac1658cf1276e19ac1b886a510261d9c3f287f5262e12ac2298513194e))) (q (ReplayFast.packedGroup 6 0x3ba40b7808e814f1194267409984de0a5c30e807881270664794408f80063ba404780ab1e5202a40cc8f00811f3e5c04c80031dd200d400d8d46811710a47cc40638006345a02ed0491d6901060508ac28067134c7cc402d80063ba400d8197033a3d34794815d0375003e0ad827c800f3e041cc845e8007001c0078f010006064c0d0856c800700b47c98003006601043f18408808300b47c980030b3900ce2508006801f003c0018110801f000c7c88f99085e03ac0168f930006003c6dc80411e52018c0198e5f0086001407487e3098e192c32c806b291100ce7a680031f223e6400780070aa6006c02e803302861b7c37a8b0f1d6a0124867834701d1018e03181e280f7010c09a800501d1018e0208f291f32001c2a9801b09aa512ca6f4041832206747cd8f9909aa00b47c980031f22001c2a9801b1e9a15b40208e5f0066232436f404188861f8c07b40338066513a016c0031f223e6400385530036105c0168f0109ae1f4c3db910309163b843e08f9a805b000c7c883ad1f32105c00d819306cd000e7cc801b00063e4c0168f9708de3ad40208f9500c6397c0a583d080c7018c0018f93005a3e5c7cc8007088a10ac78084d701ee1534276406380063e4c2118f98808300b42328f96805b000c0168f931f3210740a583dd01ed00b67c98f99083a11fc00385530036134428287b70e8643ac3d493f51f2a11a475a80990931000e0288f99000e0edc0208e5f088201b41ba80031f2e10d40e580f68007010472f8441076e0144036812d001e001c0168eb520c63d3400180e11b72411c407846d09f61592020c02d1d6a014400d8db900ba01047cb86ed209e19e426289f70116099c219824c808300b475a801b1f3210dc10f86e30dfa1b7c37a8093000e154c24c84811f3606747948b0f04d63d32016cf99003611bc7cb802d1cbe027c21b8643008100b62378f97076e01440168f99000e36e4220806d20c6497c35e84c5081610d48629363002900b61db8051000e154c00d8023014e02cc780802d1d6a11bc7cb801306ea03d438786fd0082397c1bb806c808311bc7cb8f99000e154c04f84370089004e00d84130882397c04f8012805b02cc78080b51e520edc7cc801b005a104c220843f1cbe3e5c10f80410db2057c8818f4d29be078a016c0b31e0202d479480a71f32001c2a9801b06ea03d488f905f0e461b7c5878f4d20c6397c21d821e801f006c0168f9100c63e5c0078eb502fe3d34003855302b6028c0dd87270dfa06146dc946f1f3210a424c84830c263e72031c02d1f22003c75a817f1e9a001c0ad85530036018c72f8033013606ec391916b00c210c47cc4063801e3ad40bc8f29030a01240ad80071f32018c221806d025a3c0405785531b72119c2388f950aca3e6c28d84d5090e1f1a031cf99005a3e440078eb502f23ca40c28049000e36e47c9841708ce12842388f9500da15940968f9b0a4e13b4269949a805b003c75a846f1f2e00b47c9847f001e3ad40bf8f4d000e154c00d815b01463e642b6841d002e0a0a016c00f1d6a0124016808f1cbd00b60078eb502fe3d3400385530036056c7cb80a303761c8c8b5802d1a950116234880d093100b60318f96801f056c0d98e5f038e3d340168f9700c6003a016c25d1e5205ec0e38f4d0366397c0228f91000e3e640ad802d012636e4236807b0aca1bac7cd86f5073d09760e38f4d0366397c0168093000e056c2a9801b0f722c3a0e3c1b3008a3e440ad800702e63ca40e381d983263c020e3c01b038e159c7cd8f9929be1c1c87b8e3f0a361c420e3ce5f1f2e0106016801b087201020d9c0070366071c7a641b38366001c03b81a70ada15cc34d819d0315005e0dd84d7002e1c7a0d9c0451f22036c17d4045800e011404c8093012a3e5c72f8f4d0942418a022cf990796056c0228f010366397c09688da836700e400d84310081011602284d51f3600e40ad80070aa6006c03d86eb0dea06ec095c1971e99011601c815b1a92056c00385530036417c37a8ee103763ca40b98f4c8083087c049831a802f43ac88183f9002e03d2009c46903663e52007c0a3003600b43ea40078182006c0208f971f3201140038f9300263c0421a812b1cbe027c0ec83b704ba25e407080db02862be450b81a706ea14143db86f722061b7c770821f001e41f40b8437589a2102212ec0411f2e0ffc7cc41d98256397c0208f971f3201140038f93086a3e441ff801b1f021b8c37e86df0dee141422f84d103b104ae0208f971f32011421a9063008601b4068812b1f323e5c7a6856104ba09047c6862100b21d640338c3a84bb3e447ba94730b2230ca095c0411f2e3e6402280071f2610d4021806d01a236e426283b7025609041db904d0812238482b8e61002904ae6dc824920ca4ed2009cf9900823e5c21a8f9900823e5c02280071f2606847cd8559003625e4096812b1cbe004c363412b9f2a3e6c5678c2503323602009cf9900823e5c21b80071f26011400d84d109c63e6c2ac89790a0a04ac37b88ad1e99001e7cc80411f2e12b412e84b309a23e640208f97083a0fbc0228f0109da13ac299867d000e397c831804300da3d34070856100262be461e8b6506ea0b1c18140078036001c2af905f1e9a3b8424d44ad87fe09742688f9900823e5c20e8045003625e4282812d0dee) (q (ReplayFast.packedGroup 6 0x25e04b81fb055a09dc05a816f05c502d685a877b02da41a204bc1fb0e7e0dac83d877f0bfe0b8a01ec1fb0af20b2412c8b7b22561d243aa874f007a0dac3928ac921c209c42ee85e10f4a025c0b182a309124542059d59103f6527a057c3dd09420cdc86787da81531ab40ea40199606316c00c830b0cd2451a053ccf906d2303a052c70b2159028e0fa81fb1e0a327a04dcb21147236445c6406180c229da04ac52b04fe267a049c52b135500d6002802d8cbe00b401a8939128e17444a04035806a024c49f90b310b5024e18692fd0942250c04989410bd63c141ef844b048641ba049c70d005b024c01a8f491272025401640939216024c49e402d8826024c49f809b1276179c01a80ed050e250401689cf281215447144093894a024c4a4809f928a065c92f409b9a7a02568ee8034812719fc01a404f809e0a02047c52d143d022e0028b028113013c0744085800a0d8203ed1410cc9018e56a83691509018624f8ba280bb115c2b44057982633440d78a6080ab505495280ba808b0d8c8a14041810a4972016c94b005a180c4a186dd006b019c4a44033a98a2512016c067129200cc49f802d129500ce2c692fd297e1e62017c2590a1d00b634b869b0a5e242c1ac93ab126e248412c83690a1d00861af8083031a548a00dc0270042086a00bc2a50be237a2007c57b0c06003a009c36d1bd1003e12c82cb04d100263308340800f3bec7ab40038036004c72f800f0826000c774802f001202bc7c8843f1f2e027c03086e30dfa029c7ca847d1f32001c7a684990ab2078a007c0170006003c68f4017801210241e0800f00061332007c009076e0dd40098e5f002e3e5c0078f0108de3ad43ec80031dd202a40098e5f0036087c36c910301e9005e0038f4d03b2006c0098e5f0872000c774802f013e018436c910326ed004e0098f971f3210d4004812d08820edc1ba806301ed004e0048003025a345c37640098012003e003807c80133e4c78094ef014e3e547c980090e0e17f4704800f1f36146c794800703223d32007c0070255002678080031dd2006c9bb4007800e3e440098003001e3c040049449002e3e5c7c9802d083a3e62016c0a71f2a0ec489f80171f2e00b4a834009802e00247cb855d0146000c774801b0e46024c0dd400f802e00247cb855d0146000c774801b001e447c3919086801f000c77480a9000e3e44009800900364ef483f84d122423e4a003c017011e3ad40048f970aba029c7ca84870036001c72f808b0796028c24c87ab0dea003c0dd40138012005c7cb855d0146029c7ca848700063ba420980131f2200f41d78c08802700cc7c98017011e3ad40048f970aba004a019c413014e3e541d88009002e3e5c2ae80a3090e12643d4802d227e541a016c0330011005e0968f99002e002400d855b005a06ec04a80e0805b1c848b6846f00060174774401780063ba40b480e08013069c0538f9500063ba47cd8f990012121423e8f931f2e00b400b8e5f005e513c36c9103015e3e4421f8783076e3c041ba93bc802f069c7cd80a71f2a00242428f9308fa3e5c0018443002e00d42718088806b000c77481a700363c0409f80a91ba2387475a402d9f32000c209843b1cbe005c2178f90802f02cc17d40099f323e6c0d380090876397c00b8f97011e02d475a40179f32002421d8e5f08263e6c0d38003015e057c7c84009806a3e740888f8f1f323e6c0018ee90012397c017809b289e1b6c36f916d0dea0114016819d1d6a15847948f9702ba047c2378f90801304447c78f991f36069c0538f9500063ba402a800900820a547c68241033a06847ba8f29027e02ac0ae801705f63e442c883af1a820f3c37d8702802f000c7748f9b00aa0674794815d015606847808f99034e006c7cb808f0ac2273475a80171f22052c7c940099f36069c00180570012016c7808f93014a023c75a814b02863e42052c05b1f26015c78084e300064fcc22180899b9e102202acf9b034e000c04a8eb5034204fc05240419f3600d47ce81111f1e3e640018ee9008205743e04041814e3e5403a86e10e3e45143c4801b0f3a01043cf85531f1a3e5c3668445026a3e42022c0031dd2006c0b4808f0ff201040dc82671f1a0df4713403582223e3c7cc8f9b034e029c7ca807500063ba400d85f1054602bc7c880451d6a00d404a8169011e06cc02a8e5f05f604fc9f98f9300b60ec4246880b053e1c7c0208f8c80ab015404441b380063ba40228eb502d202540578f9102223e3c1518f991f36029c7ca8075082606cc72f8055084a45147c984930f063c020d9c413008a3ad40478003015e3e447cc8f9b034e057e023806d027e4fcc2118f92808b02bc7c88f991f36069c02281b31cbe02d40af41b3886e057a022c1111f1e0a8c7cc80a71f2a01d40018ee9008a397c02a802f01360226044944e808b02bc7c881111f1e0a8c7cc8f9b034e000c0a58f9300b601140afc46f1f2d01160538f9500ea028c2b080450571052e220878313f1050e0538f95075e000c774803d00360f343c587010196024e0ae8092826b029c7ca83af00063ba401e83cc825b000c267411183463e6a070c46f1d69011637e8044816b3e640018413085210746e88f911f2602ce3c1813e811f000c7748169011d02be001923e814f029c75a8003245d029e00180a70006) (ReplayFast.packedGroup 6 0x5082087c21d047a08ec00280b901920d8c1d486b3018222f40878111050a2e62087c0b9047608f400280c906c6067c14f88bd021d0a7e060821d117a19ac0f182a30a760a7c58942a385960c0a14fc5330a6e13b4590800d0976131a144c0c1117a019c53b8a6b15aa0a1633581e28173010c0028285017207140744285a156418a080d3050982322a06ec8bd020203740f5c06715a102de00281eb016d0a0e267804303710a060c98d4484fb1adc22e84d70a8909aea6b86090eb909a6021866284bb38ac98d89c28487043407783f709f21f0c78d94151de10906077800e845f0014586421f8b86171c02c41d18d660f12020c45700960f9c2f580df1a0e01020c4d23b03a2140434180db08de06240ce8d0c841f12d42028d288413173c0b041e3858e1dbc844404980921cb2027c3e70096013ca1d41d98512129c83792fd048a113a0e5c0050689071e6d28dbf06f506ee2e8800e83730a042674013801e0e7400985c7125d004e1ce830d125219cc49a866907220ed415285f11ad2476449280131245003e007897e836723d40fd80a481c31604070400f801e02ce2c680a4801f06cc00b800f01663694067897d0b860162059c0170af22614002802d036620944118961016607f40fc81b900b202b44a7832f0376199c82b897c837706cc4118825000a00b44c280170af2258405981fd03f206e402c80ad129e0cbc0dd890d0a5e24644bc41bb930a25841b48005005a261400b8961037201642fa800f1bd20a9428c40ad8bea0db494f82c70cd6204c40d90b50fca1fd439c90890bb60ecc056838502d61b0a0dcc0b303ea26144b08005005a003c00b81b323b20af4336894f0be20db43359153102e204c40d8253216a1ce435f9089070a05ac48640b392c2003c4c28005005a06cc059805923b219b4a6d894e816726144b08005005a005c2fa937f0cd2481407b400f802e2614002802d124e07ec007936512c1003e002802d002e261400780b300b1003e4c281b31b4a25f48ec800f129d06ce033898281130bac044418d861600b20b7c1b5055102a635580a882db1624117416980ce2d220a5d46514b9050e2c68a5e827f179c3a0413597920ab454b40fd9876316c50f8bc9035e0aa2052c65f002f04fc09a8c4701fa2f041b482db014a050c8ec8b6706f619ac0a581690d52179c0b684a5002d05a605291d902d22d9a00bccab002e18e20b6c5e70d52174c69992a107fa137c036414b814a1aa450c83610a5e179c2e9814a828702943548c4701fa2f041b485e902862864296852f1c06309c619897b1c82129481690a916cd050e62380fd07d62f0207ec0a501fa033c09a40fd81fa04d6622800b002903f654780fd16ce3104623800f2a6503f68ec80a581fa3114052800b16cd03f60528b67026a42945e040a5826a2f0462382f901fa311435681430a6605b409a8bc105f203f462280a5143222cc4bd81430a66049457d8c472196051c1b894431a1e0caa052c1430a6604d45e0812502b605bcab290cb21a602920b7c1430a6604d45e082f901fa31143568c4702db309c47c853d1866530407b415da9ae03da0a1c1351782049457d81431432311c1b891e1102642d43b3830b01f203040a69576828704d45e0812515f6311c1ac81431866074c1b8863723c1050e09a8bc1024a2bec623837123c2204c85a830b01820be407e8c45026a2f040928afb058e311c4598d1712f6435407b4135826a2d9c00a814302ba05a6619816d02d203da0b6cc3306fa311c84b908f15f625ec2e6835a82d3377c4bd815f8686175a0aec01502862d9c1658c4706d21aac18680f72706088c4bd41439432050c61f86730a5e052e83c8c32827f001457d4135826a001409f4135801604d20a1cc4700b24cc440d80050ee22bea09fcc3315f6311c02c82c906d214bc50c818f151e18ec6204135a6423112096c3271145047e5c98cc506da2fb2088c12d017b047c0888b2b019e02f2088c0bd0222019c596858d0c32047c3de8da5164d047e0958b2b023e2c9c05e85ef26d62c942e88af9026a020c2c9413582562cac08f8b27017a4dac59285d115f242cc4ee412b825604b60338b2c8257047c36e8b26823f047c0058b2d017a476459587bd0b96427c57c411f965e2b6c57580bd023e454c4098767204a094c0958b2d0b9217145958285164904ae56d915310261d9c812825329d2167c05e812d068604ac1048285041e2cac52c85cb00d62be2096d153102a1d2c40987672986051c1b6866f017a00b46c392891612069c1f184e70b5d04ae43787bc823f53a45758adb165e19bc05e887110e617ec305860d0b460db413393c721221d2c3be94592361044643d8b2481eb019c59686a905fe22f40338b2d10de00b48ec8adb16122cbc575836d01ea2c5ca748d5a81eb019c5968b2f23b221bc5848adb1a1e00b2070c67313d6166205ec0e1165603b40338b2d01ea2b6c05e8da515d615ac37c8b2e817b03d456d80bd164a03845958a6701da2c9c2f983d9165d03d607080f5164e02f43de40f580ce436c59640bd80ce2cb407a811115b60cbc05e4111965e03b40708b2b00ce2cb407a8da50ad61be457540f5964e03845958067165a172c2288af881c3038459380670dba2cb2070c0ed00ce2cb453391d915b6003c59740bb86e218ea05ad59101d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb426c8ed482af020c134815706be01bc0398d27139e184a0abc0830122066c041825f02ae08fc472852b11a909a60ab918284bf020c1af819d032e062a11fc06f00e63b0475f86a11d71055e041835f0bde01943f784b5041a45cc0ab8029003a0a948d980c101ca08fc0f2811110d21b94436423f83ca220211ac8a706d2240a10ac89706d2230a106c18b032e432a105c73711e505ee355817b275601d403780730106349c8c28d3083db35c40cc80731aaa0dcc0ce8dda82f71aac03a806f00e605ec6b882611a4e37540c884670ae105ee08480050d5601bc03981ed10d21474426915f297e21f4553873f270605ec3a5802d10da43749908866840b213c0f7c66b26a105ee3558d170fc61ddc0c2817b0ae6119427041ed83ca0304a8441e7905218bc41641b9954e4b4c8344109917a0422098d0f51ae104260dc886311fa04c447781ef00e201d40378073024a21fc779876b06d61c9408482750aea17820dcc1ef03ce21240dc83570416056629688d2826307bc47e89590fda1cdc098815910c504c60f6813083df23f40dc86b30d2a1a74002887f20720e9c43181ed11dd05661ab81e703721acc038806f00e643941a8835310fe0d8c165889104160c7c3ee8d5d02b20e846cd82791d4d079e47e800510fe079c47789590fda1cdc87241e7a606218c47e81e706c606e403a806f00e6001443f81ed11de18bc48081ef0e761d3c13982a522b20c9c44890890182345c46086712246241a0f7c1b903da23bc317890100ea01cc38a8d03120d07b603780730e65079e0dc958b0576218c48381b92b160a9403a806f00e60b0448082730e761c5468188fc83c70014872887e8373078c0dc88bd0a56234a0f2cd0921c9078e45e88e2837322f40dc41c59b06340a0dcc69100ea01cc483810f1092001443f88fd21ca1dac3928d0312b2240414988ee8263001443f410f8a5e238a084c06f00e643841f388ee820f17ac874400d8d620032064c2c10d62194a004c2c1021a00246cb93148013032408680088193041c8bb82c104a2093c14d822b021234842d885ab021e03240c98e3b266e282a087c19f032a04f2084c847032a518a083c2c10212041c8f24109832a0b0463181078c2e153a081c8a10f863c6a06ec5e7059902e62978834816f0c2c0884025a4921f8c36780b70e0a009205bc6cf0bde1f8c05b846908ca200a05bc0b70a9a1f8c23787bb096615b40c98a0509d102de008847b0bde139c23b85650bde11dc3f184b3101e49f486c86930bde1eec259805d189a19e40f3810e804b0044273847b1d5d001e27387bb211e0094259880700da019400880b70396019c1bd8efb1cde3f3c003843b001d001e1bd8efb1f9e39bc29f81210326001a05bc025038a45fa032c0650d260bfa032c7e31a2e12cc33a84e5076e034c2738025100e00a45949540804b12cc0cc8d1701c6034c0bc8173004a19d43f184eb1c420edc00f802916521a6408740259a2e039406980e3211e1eec00884b300ca009433c90c500da0a6ca1082d903ca1fa2012c0250f7649246264065a11e00440e58d1702f20aec0b984e703360e9434c801d01a602da012c2bd1a2e17a40bc84e721e100768ea828e800f0dec00340118f76009400e80110212037405c867d09661f8c10286950d2608fc3b18c4c804b019400e80d50022042405c867d096600946e181e7040a162c9dd4065803a001419c40259abe0a6a00ec011041a02e40128d17003a1f8a012c011096647b40818065004a041c14d823502063a340324107846e0e4a032c64f0cfa00fc0328d528207101c01f81a3096600448f6867d0992080c17940118022035608184b30f761f8c26483e901a900463dd8d171a2600443f180d5817219f425984eb1b7a0edc205801d034600fa00ec4b31b861fcc24a801c802302e433e84b3020e1f8c0288011077600a40f79523000a0352008c6910e0a067c008410f83de147a084d09f1a2602e4259828d2406370c2c184ef0ffd037605c867d09660374081949906620c6434990c31a99037668b84b3019a1f8c00280d501ba1a441eb808308c64d4c71040dd865e02e433e87e30776370c68b84b3019a001406a80d3005207b408493cc81ab007407440b985aa0b5c05bc4b300b901265e48731160630ec023c1b50da100761ee801c804704c4168401f89ce40e200ec01f05ae001417381070cfa009400e80230f19010e48a800e803f008c012917c801b0714997400984761ac400680090b52007a004c009001a1ac400fc195047a0e82004c2fb001a08dc00490d7072a0d641c584c7062e3bdc267400d80120c9ca014009801208ac00640098086003400f8009117a011c6978c4c808f365c0364043801a008c10a400d8012133c0239574801308ec11e8005008602dc05c80090d620ea434b835903720e6c26282fb04624e346554009847608f405c80c9033e02dc0218005046e22f4004869b0d2e0d641ab81b90736012412f84c505f60034118938d0ae652bc06e80d51d65002611d823d0172211c002823700120a3c04180488013019c10e8237047a08ec00280b901920d8c1d482890d66067c02188bd001206e41cd8049098a003411894af1f0a03561348950801302e411d823d000a0874064836307521a4c05b80c1117a043c5a68bb903c6002408080d522f6) (q (ReplayFast.packedGroup 6 0x7e02986ab0066000441d813100e201d4695801f107103fe3b6809081f300cc000852f0a5620ea019c0010066212c0198053000204c429788e5215a03040f28a4d1101021e00288348067099c02981090066021c07c88a511f60da429788dd0c5e1a0407f88e901da380c437801281f300cc043810901f2043c0ac852f02ad056603880731a4a229a0abc07100e6349444e868110d1043e87280f98066021c03a80730ed61c944ac85e30f7e055c07c810e82af085c476852f0d022362087c00110fa02e443a862f022103e6029867301f214bc83c88d881f301c403985ed1c4607d48954087800201c403a80731086211404885e90ed61c944ac85e3107e1efc711821703ea44ac41a4033800201d403980330a5e210c0e280908067021c01940918002042403880731a4a20da043c07500e6340c3f6873700e2349402980010262042444e90e5149a21a2019c10900a601c403988a511ba34941b485490e6e22fc40d86690d4e14cc01940538002042403a8073115221240298901010e14bc47186cf120e230433488fd06d2448a043c00102b22122029c0011092043c31788ef11fa25643f6873703c5000608480011152001443f805310c601c403990e503ca44ac3b380c103ea1dec8e9405380020424454807100ea01bc039800510fe4394895876b03ea07ec1b5872511de2a9c480902f11ce23f2000c10902f6000419780870002014c038807500de3b2c79e817d02f251dc0f640878002014c0ab832f00e201d40378df31d963cf40cd8fcb06d20a4a000c15700a602441bd847b00e201d4037807300022194449836501f23d0c768876b02fa0dac3928aa712061aa46cc88f112b223fa000c05301220dec038807500de0da47a18ed102f205d47778f65000206747fe400180e201cc6928737103614cc00088890a56524444387f11109000603880731a4a1da43a5836902b619ac16580870002155c2bf409180e222ac44e888306e2469439b881b0a56426c8f7889b0a661fc444b405380e202442998053038e07bc44191a522b647820f7c005038e014c048853300e201cc10281ef10cd08160ab80910a66014c0e3820506f60674038806f00e64d441b4912b0cce19ac75481f503f61efc2358e231115081603880730409071e00281c703db055c428886900e201cc0f2912b03f603040fa8e25113d071e0ab81ed23b2071a0f6c05302ae024429991d900e201cc9a883690cce09e43df405382ae07b4048819d00de01cc47288ab10ca085411f825f0ef61cf43b38aa721ca08d4440805306ba0c9212fc8e500de01cc8ec8903055a2a9c1c4873b10622b246dd90e5110108fe038806f00e60d443b5836b154e4764481421590ca22ac6b8807100de01cc1bd889306ca03e4754876b08d60dac55389030d52415479281b5106201c41a18f3a83db02440ce807100e607b4455826906f6224c1b28f3083db02440ce807100e607b412f807100e60dec44183711e6107b6048819d00e201cc1b481a31e6102460ab807100de01cc048828903da376c75f817d042a227447281c71a4a1aa46cc876b11b21c944ac88dc842b01cc14481ed012201bc75f81751ea6376c0ab821511560a4c0da8fb910620dec1988fb0842b07b4039828900e208543349351047e0cbc7d8423f80e608fa10ac07303da0a24048806f1d7e05e410a8d17112d08fe1bd888306e23ee210ac15703da01cc038935106d2199c3df86dd04f107b60ab807100e6085411f81ed10b2214429d8d2510aa1dac392827323ba217a139c07500e6340c42e41ed842a07b43df815700e201bc03983510ed60dac3928273038e23744ac8275250e2362139c1ed0f7e085411f807100e60d443b3877b0ed61c9436e827284f301c403983510ece1dec9b48383036a495c13c427380ea01cc2ab8385114e340c452423f80e201cc47288ab06a21d9c3bd9218842b0a240488157047e085413988e50a6a23543488285052705f40bc829284e714ec3508272847f0a2404882a3053e08fa0f6c09103da0a7c048828903da0a8c0378073053608fe1b8823f06d2220a11fc06f00e608fa151c285053f05e468b4285915601bc039819b1d720d9411f889283db167c144809102ae01bc039941b050a09cc14f88c30a6a235429081ed1d76134c75e41ed8a6a23540be817902ea07b414982e500e63d3c2ad8fb6853f01c4039853b0cce4d0444b429380e201bc03988ab10ca0d9415c8892850b167ca0d82890122055c038806f00e60a4c0be817902ea07b414f82a30d420a144558865057351dc44090e522561dac0fd836b11e22a9c9288234854701cc7a784671f6a1574472860311b90a7e0cd8090852701bc0398ebb05260a6e0cd8eb8852701bc039821509b2066474e428982ae0982142c6a111560d944494279903a2084156882c8123055c1308090837301bc03981b8838f01c40378073038d024603880731e6e09e404841c7913a239442c88df1a4a29d4553409180e601c479c809111ca237435085f50c063cc446f87bf0d52071a048c07100e6024423385551e6509e603880731e6e02442f884671e6609cc2ac8f3484e701c403a8073113a239446e8d251b06177a134c07300e2097e1978f2e847f0cbc75b415780ea055c037808309c20664751825f1dae0d7c2f7847727764e147688065042a) (ReplayFast.packedGroup 6 0xe0c050829702b105ee163817b05ba0b7c8e181f50182389463a417b836a42d43bd8da7190505d619f800882e305c445e8bd282e3059c0fa81fb287631d20b3cc7f055a23d464140ad8222332431e8ab480030004056416380021e720acc0010385055e00086c4829b000472c413180021aea087c00106dd04261938008820f082c3d240ff94fe4a9c55240fb81f606ac0d48bdc81f725940d7899681f30b1c8db4021804242748e940b9995a0964779816704e9025604a8c3101721eec63440b981f2325c0338cb5117a2fa405c8b8f01f6377c4d040fb80ce32d404a8c3101f632cc2288ca124ae170c65440fb80ce32d404a8f49186103e60338cb5012a30c42288ca1000a2c8c05c8b8f25fa32a483c95090c960304263908907961d5438b85c3046632cc09d8aac8173019c94e8cb4812b019c65a80b910de32cc2e58094817302e407c800513420cfc6d280091952172c65940f997d203ec63489a101f2325c94e8ddf171d03e607d92fd264231a465483f7134203e45c780ef020503ee9248ca10cea428c2e88cb281f303e44d0850309fe13e465a8c97061a31a207cc0f9196a0d0c965906f18d213c464b40f981f2328427b8c692876344c10380fa81f3104c07c89a10a0613fc27c8cb5192e31a497e86750fc6413414c40f981720d0c82b886f1952170c65940b980ce32d204ad2571951024e6d0838104da3dea037c3bf078e170200fc005003d012e2968a5a8087297452d85f514c100f60378971008600cc4d580950079010e4e0804b136a15e44e289c9006626ac0378971000a00b402187bb2156264c2558307056e2054389895c80970bb44e289c9138201bc4b88005005a0f9c01e9303062224cc685840120e60b2431d85f712ba491c1938808807b0b4c019c001006601bc4b889c1000a00b4417804b2a4e24cc05c89b5007a024a05cc06f12e200cc02583590d660e9c3278d0a81270014016806f12e200cc0259527126627043b282e308021d543a782c906d62b2413888410699012e48e8033138200140168093126610044e4804b0eaa1d3c1b5872515924a04779816102ce398487089b48097012c002818c812717bc037897106ae012c48e86b308ea40e472090f5133e053469c8455074601b2025c91d00de25c435989c1000a00b441780c1009634bc4da807312660d5c2f7903b20723904191899f00da13ca019c005005a0b2403789710d66024c1ab903b017203044e08033136a07d467f40b980de25c4359809306ae001401681f5138200cc4da82e10eaa1c5c81d92f6812701bc4b880931172271202fc05f0f41024e0198619008601bc0e8897080e7000401e403383ea01cc04987550e9e0dac5648033000a00b416489c100de25c4499840104e23bcc9bc8275054a0d8c0b1958b1239024e0fa800516f600b2039c1f5000a00b489b806f12e201cc048c357051a060a039c9330fce270431789c524e601ca043ce130e0a4d22037c06f010e0d7c002802d029e2722037c091138a01bc4cf80b9136a18bc04940b99266001401681fb13824d944e4409181221864037899f0a5614b44d5891d19d6010a048c06f133e14b4143891c810f2d6c037c06f139101c6060802080df0014016806f126601c404389c527461d949b289c0810f24cc1b48005005a0b2431d89c080e301bc4998005005a24743b8881b00e2271404b9331136a01ce923816080e324740378369000a00b416480710eca4aaa038c005005a24743b8881b06fa18bc2f283ed1356008c904910f292238cc8dd8bb30052264c0608147097e2572037c005005a0fac03782bd123a14bc1c889aa80df001401689c500de24743b8881b266205849b582d30c9a010a037c369000a063c01640538c8e193c30980670b724edc36040338182086200fc01100d1000603380010212014c4108005003e2144434807300de00cc06292430cbe227a029c00100660424029852d1135014e084800100a621bc45390b30d7a22542e8889e8003007c0008071000a2132038c001003e00cc038852f10b101c60008033003e014c038806f010e20740d480c502e21c7483d8d912642213a043d4c700a50006019805300de01cc043800101222a9c39d90330a5e495c3df88e51f4e4a74444409180a60004043809110de237a048c52f0065000604380330122000429788268003021c002800101f202e408840f9806606a4043805300e201bc06281710e3a41ec6c8852f11be47644444091810e00cc0378073154e0dac3bf852f2ada209a043c0530122531c0439321103d021e029806f010e01cc04880f9154e531c97e87bf0e7640cc7d3883081f303e407f94c703cd03fe037807306fd03e607c888f10de207a07cd1d9205a20b2048c0870066014c038806f00e606a406281b9248605c438e907b1b2202448ec862f11150246990888e810f001428e803300a6531c01681a9037221f4317830d10ea076443586dd0b8e1efa03ad09d236100ce00080870002042441b801f1066014c0378073109600cc3548845154e1cec56480908067000408482db003e04c40839432803f00cc000801f11aa14b4425401f81f200cc00f80750a5a231a03ac01f00ea1fb439b852d0066042403880731a4a226a03ac053006603fc03a80730bc64bf43df40ff8a5a233a00fc00101f220f400f872b01fd))) (q (ReplayFast.packedGroup 6 0x2d605a8a6f16d6197ca0f8016816b2d9400a80010a5e27bc295835f28122d8a024c1b501e5011e0228c4f16d230d407a801700922f0c023852f1436001c07b92331026206c85a8739016a011461a852f2a92286a023c36d008a2a44297852b143630a400284b515fa1d4c16381fb008e003a07ac015117a0114627924901ee2da461a8bc32466206c39c80150a76533c50d836d01ea4264a4b800e81eb01146278c35249203dc29d801516d21ab45e1836d2466204c40a881b216a1d2c39c800515fa422468c909901e60304075800f019f069c26e40b5800a2bf2022c049008a000400a80b5019e0254296852b144230f4041835f000e1aac23c82e90a02457c07b806d050209f2067c015019e1aac25a8e63232e524a067c691002a30f42978a2126064e5c09a40b5816a00548ec80fc816b00140228b71160a2f2c54c82c7016a033c61e852b012a12d43a99487001e4ab46ef832a819f01140028b05014a00542e191c300b21d3c437875b061a003ca43815c816b28842968095215a341c32f80c10796005c8db8c54808b02d40678015000a2b5c8ec8045026902d632f83710596033c05a8667002a005c10f80f501ee00144378a63001e19b407785f1060a4ce46b140f5802e087c8ee8014819f02d400a80cf01ea197c354801710de003c0d582ff01ed06ae2bb8371058e199ca6b8d5b0eba1b5485a8767295a206c8e08d910f4a12c46b181f9053a180c12b40f5819e0dc416386670b3e01643ba8813102a42d43a5830b060a030407a9509002903d617c80151a2e03dc45e837b215a187c2a884c2819f02d407a80590356005433391d910de033c336800f169e521c2f892891ac6380c0d3881313de0d7c30441abaa5a005209ac21f002d02d605a80fd80b203d62e180a4808b00549908044816b02d400a800523b22b5c164801523b20014133865f002e1e0456b85770cce03d416e40b5816a197c00b821f0aee0014333801510de003c0ba8ae523860b1c07ac7550e9e1b2c38b84ab22c208ca05ac65f002e001400a836d0b860164437800f016a454c1de8813102a06d485a874b238603d4186815c816b005432f80170b860164354836d0cce00042f885a30c620a941c1877d0e964f1a045c649219100062f7808b002e0124000800515ca298c582836901fa016415683830ef61f9405a408b8d3a005434a925100b201240008699000a2b9453180ed04b20ab41578dbf15ad000604585ef00022a640248bcb03562dc407e8059290e1e8a07ec69d0d2a273c00a400180921a64000813501fa2d3a09ac0490002179c02c8bc50bea15e42f78a7b058e19ac8e187550e9e1c9481986cb0bb64a5c255851308a614cc2918bbc80031a5400a869d0002273c02c40018bde04d44298a930af217d40d58a6f058e00020d5c69901f906769988771103504d60fd812d855a23d207ecdbf0029037619780c680034a7c1b6908d01ba204c40d81fd03f242d439c942d0001037694f93391a3102ce1b68222811717ac00b4049917a0052022c1110a560f9c6838af6802b019c00a401986d216da00ac08b18b6005450f804900322f2402c8369031e2a5c09a81b2802b012402c8c5b00322f243b8881b266205843988e03007a14b461784b5227a03344fb822506aa005200cc045143e14b461784b513ee011450f852d185e316c25a81251606012402c8019152e005c0fd86410fce037200cc04900b2314c0928b03016630ec3598045143e316c2fa80fd002a004409686d706c6003c062801881fb02cc0488c3a816754d4022c125160601140598a970092016400b8c5b03f62dec3aa872501bb56446294045808a04940039303263e0aac00a408f800e03da022c1251606074c359804918a6023c62d8045115e2a5a022c2c900b2011431d408f98a6049458181d3009201641ac8b6f18b619ac1b886092b1101260248c2f272a001458180dd152e012461780fd17921cc40c7808e81fb037454b82bf0721037606e86b1009230bc295852d1876371450f40dd800a2c0c5e480b3002e316c0fd936518a503562f880dc8093022c07e8a970356005c0fd8c5b033a0b6c00a82c916f61d3c81981b9187609fc5e48049292200f406a80f68373067425a947483574e8c0ceca1f033a18bcab4419d943e0b6c07e8691033a14bc61d86af2af9067650f801505b61ac42978c3b22d227fc03440fd857a067407b8c5b03560e4407e41ab800a2c0c2f4835f0106053c5e482bf21e103f683880fc833b197c0088014831b02840ab40939b42024c2d98ec282f714bc088417189a63c8a0b3c40d02b207fc7d0416596f604420acc15902ca002c0b04165a53a05666418b79031a2f4c0028b0d02b2059c636806702c21aac2cb8a290ee2206c6be85330ade069c71981651ad9059e5bc806702c206345e9836d000a2c340ac81671afa4e9463e8aa9253e31fc29793971451059e0c68bd302b2204c40d90b50e7255248f98a2882b308bc0b88c75153e07ec0c68bd302ce320c0b88c7502fa00145868a9f03f647645bc8c7d0af206345e991c3216a1dec3a79033258614346d3855702b105c60be819d131a2a7c0bd800502e22c320bdc005161a06345e9862f23b231b40bd8b78833b0674a63817c833b18d47b98a28831b22f40bec06702c1056645d8c831afa0db46d39153091e) (q (ReplayFast.packedGroup 6 0x133c26d82fb1e3d03de04a801301c20d7c06a80a302de2dcc37380c12a2903ae27f800081c3033c04a837d002a2a9407f80e1056a03cc94e8a7081c3033c1be80ff012a345c0608e32819f0254067808914e20db416380150d56035417f8223153502ce16380b281ab0254067892b1336507c32f8998819f004c1af814f012902e62e88593000102d62e58000814b0a1c00940a3a53a0052044d321002901c61f0830a808b1d9c85a8b7b061607d4038401580ce0052019c66b06e2478400b91a50d4a06c418240158026005465880332746327a019c01301122e340518be7008a2aac2cb8032808b0114051c09501122e3416580151962179c00986b1207e32b42bc808f1556514c3b4812525822c82047c2bf0979022600a8cb10bce004c04483590d621a7c0478aab01060afc879408f8026022400a8cb106b232b435885e70d3e234412c808f16421f7c18f8dcc811f15e435881fb00e618f472e87a0811302545f3836900260114555818f00650116019809517ce07ec9b28cac802b005464f83e70026005464f8311002a350c64f4015812a174400280011642005455580a3195a527cac84015800a2c8404a801306be020c2f780150516548c15282bb03ea23d45f340158ba2000400a86190026184c88285bb20ea4d2421f93ba80670014590400f801e17e2009c04500ce02946588a39011200cc009808f0d7a327c04b8aab0c9a02be2e88000814b02540198013011e40b402280a5171627c4044834320ae06745c340a5811e004c355808900660254052805186da1d3c85a90330ef601446be40a5a112030426483430c9629a2048c0eb019d02260028013011e019ca638b20808b52fc0474033808a004c0478067298e2f9a009c09100262664047806700661aac4fb943b07ce192c25c84cf01121a2a009c08f00ce024401986ab008a2594002802d012a02944a980af133a004c0fd91eb211a0a9406a4013812202bc4ce8067011e00cc495813b002502be0028091011e02040dd40a58122019c0479321006502460478005021a0244000808180b20204331409b8cbe2e12048c09b012201140578be7035202940628e33012902be04d80a5011e154c657850327510296002809100ce2c8204dc09100ce28e2048c0910136197c519409b8122026c2e38a3481374bf404740918136023c04892fd264202549188b870b96171c5c5862f1709026e0478091018a011497e8be1061a4a745e6824316a50246002808f012218bc36e8b190b8e2c6a048c005163e001404786ab0d0e19cc2e58b1a811f00144ee89fd01224764057809b012a029451889f112220b1c1b686e721aa023a052c0a5015e011407d8095013627f4048923101e6477477f40af93fa21bc048409b808a280a048c045140600144ee8091008a14bc04a80671472026c1bd89f1015e4b2c48890b10dcd02be1b48a2305ee15446ef8fd10686244204dc0910a5e019c94e8a3881230014088804517ba28c464980911706002c94e8c94812302543b8881b253e3242047d0b11445011645e80450016023a022c08f000a01141ab922701220afc16781090079024691380450dae32c491386b3008a0d5c002808f0bde024464f869f0c9e170c00894b708ea4e3c0b04045808a32c45558a39000a2c84913862f193e07ec5bd87550e9e0dac56480b8808b489c02c80010c32023c0228689015d01160228000811f22f403392270136023c02c8000813722f4033808f00021934913408f811e019c45e809b015f174464f409b811e019c45e8005171a1af401e809b0e9e40cc92381610eea0252052c52f1705023e45e808f00ce32c2047c067117222f491340658cbe317a02cc0af1a5d011e3a790b520661dec8ba86a4808b172c2ea8160804316840ac40198852000200ac5c3041100060028015117a000200bc66906e21fda000c001002e0052000c0451786008400c801500021aac02280470c96197433b84c916d203041b690890e9e42d4819877b0d4e01463c98384808f000483c80148043005400092fd008a313a00cc015008a2bf400bd2fd0003000494e8014801f03040104001802a011c6d28001177e55fc0078287002d003e000800515ca2d3c5df8bcb2aa212d402687530e9e003c8e18d0f011e29ea000c00500022c145b88c3d0a5e288400c91c1216a14ac3bd8095096a1d4c0079585213100660008c3d160a14bc5108019002e2dc42cb87908033491c0234001808e005405280b50002285c00280bd2462495c0074001816a02941b68015008e19cc0008005017a00640328d170fc61b7454680d3053201441db805900521e8c90480168033029400a80b5000a02f416380e102b622c4023800101ee03d485a8019238246fc00b40f586da1d743bd881320ee361c1c18d7d22a60a84050854102c500660528015016a001405e80e1034e42d43b391c3151a0d7c00c40e1816a02941b68047002a0e143bd877d216a1d2c00280bd058e42248e08d1920ee03040fa821d01ea345c070801681eb00548e18a8d000e495c12080f6816b029407a800f036a0db402383850ef240cc079853b01ee02d402c929f0a6e14cc61591a71ad902d636e8014814b03d45b2800f036a02945b2955f000e0aa407b40a5816a016453782ad000a029456b878111e903d60239257002902d605a800515ad) (ReplayFast.packedGroup 6 0x206c05d86a681630df419984bb016232f49338147013e429ca2140b18c4e02b60aa8ce518f219a40588bfd000a2cdc1b482c901aa1a9c409881b0ece1ce41a78385034e02b206ac0b117fa0da40028b3701770ee48fa9442816300143488359279e339405880db0402337406a80bb17460ca467085f504c2184c7d940bb81622cdc1648abf01be1ac405d40df81622cdc1648abf070e179c05d40db81622afc1ac837d0d22033c6728ba3000a2cdc163946f017702ec67040b1824a01440588b370592339465e8ce107c20b7c3a78007206631e41838cdc8163056c35880b081ab03540aa82aa81ab09fc5d18ce1166e0b2455f8ce5017702ec66e40cf97fa244c5fe80cf12c6080419391b4819f1a545fe8359019e51bc67040cf800a2afc59b8cdd05920c9c6728cfd06c618ea05ed4430616051c3a793010a4902e61008bfd06d214b4527818f013d02c61e1947880eb01d495a40ada16a0c2c0608147014b083c0c3409f800a2cda04ecbb106e233da04dc7ad0892000202cc09b17ae197c5e8805923b22d445ed8bd5013a0e741da8a7d0be20f6204ec09b17ae197c5e88059000a2b9c04e80130d222f6c8ec8b510d522f3c297804d14021d3c82091c314f9027602c852b179e129404f409b8cbe2f44040c00b015d01660338bd8804f0004005c0050016009c855864b20f1002e01390ab0c96002c45e83dd00b20204343869b0d320dec3dd90b30aa2004c32a86510fd6026c11592931cae0274221919727761f3412581f5002a02f40548e0d0a2214547fe409d80160f743dd923b089a34bc725817f02f2069204dc0272156192c343869900160f743dd923b089a42cc2a888bd096e004c7a48dc1047a185404d8443123d026e1bd8167142207541c685351bd9020601385852155016601390ab0c961a340138343004e42ac32592bb1a5e42ac25c839b0836164a013c067004e0294013864d00b1009e67583dd099e0a1c1ee80e5001642cc04087eb004e0304300809a810342cc3dd855107ba48ec005809d1b2e0dec040409b80ce017c00a94e919922e6466680bb156902060e581291fa1017e67c8b4d19ca2b5402f8cf680ff39a47aa81151e0d002e00583dd013601fc035832d2476341c69780df01a20ddc263845724ba4d641148655219e09ec4f6824680ff001403f8081253a0296859922680ff026c3dd83dd014601fc251825b016202943488d29096a0b141e980d302f21ed401490cb0fe608a40d186170896439c18940a5a53a1eec67580a300fe089c506801308a6118c96d81610a5633248f48cd08147001415b407fa1660f742678ceb253a1ad43dd8551141a026c00980a3014a01fc069818500521a7c2e987290d720fd451282450c263f1471640a581364a7496d92e50c1e4edc0c282f08147164c04dd0b30135017e2bc830b0eaa0dac0fd805e813717bc94e8699078a019c2f5922b00ce4a7400980050bde1a641e285e707ba1eec512852b244e2ad4088923b03f60adc05682ad17e5010618e8040812b0f9c29580919a0e004a044d1ed086501460e986b306ae17bc9d5808322fe4dcc0cd926f04c900d62968012802b14ac009c0a500a200d40448be5002a21bc04a801323ba0052009c0a3006a01445a98965179a03bc009800109f2001457482c7002a024497e810307ee2f82048c0a3006a01445a9861117b90226028803517be004c0574051917a0052009c015002622f401a809117be47745f293e10b862f82009c01508a2005400988bd25fa1aac02887fd006a2f842e18be48027005445e80a3012a00d45e68bdd16a6004c43c8964802700540af801280a300d400a88bd17bd00d60028051006a0222048c4510029022632f8b18806b001401a406583163ea4145403580a200d40518ad8806b019401a809500a2001458f8a6501da0b2c05d4065806a01440098005163e020c2f780b8809317d40764035806a0434024901f0129012600a805106fa001409591dd009100d60288065006901262a9809500a2001401685b500910196437801480a300540328051292e004a032c01500ca0254044836d0cd60b1c02880130d56033c048809a819f005404a808906da0b1c0288deb25860c0c15281f5043a0d0c124409b8026423c00a9257069502462bb859f0b1a1aac354908f0ea612ac0e48d6e8113014404480150662175c009408980ca014400a834310de415c07d40658026014491d806507ce0382032c09500a2004c00a80650d564e0a032c36d058e004c02880db002a423c0328c5f093a32349f3809101e501960098f7300a3033c06a806500a206d404a81fb2721019606a8051012a0224163836d0dce435403240898146026a028c0890146026c044809501aa0054163836d01ee1aac0288223211201960608d1700c903de32f8c8c811303dc00a86ab019e07ec04a80fd0112476400a86dd21462e1c32585770992131c06083cb1b260b8a044c095019e005435580fd01124bf407d40fd80a2470a07dc58d026503de06781fb012a03dc0968c9281ef033c06a809503f60b6c00a801302b60594164874f20661d6c56491d900662e0a070c0a31709033e0708013000e005494e80cf01ee231462e801301c20d7c04a80d506fa2e0c0a882c701de361c3ae86d50e96015485a881b0efa42248a98383070a03040a681a7023a)))) (q (q (ReplayFast.packedGroup 6 0x5c02b8041000a070c02889fd096a007c0dd8023214e38ca032c01700ae01044fe800b000202940324057800a070c02889fd096a02043358371012a074c05e801103f6039c00481bb0a8e2ecc0be816b00ad010608a852f0081015e4fe800b000203849238017030e001402585570a5617bc0d781b30aa6008c2e385d102fa06e415e805706d2029402092c3287207d49e28106814b0cb4116867b1e561dca04ec0a50b420272052c1710612135480a409d8b46181a04bc52b027502462238a810001023e12e8000804f171c0134085a886044203bc1fb23c646f41e587550a720dac03b85ad04ed01c60d98eae80a303f429780de8013023c092835700a23abc36b803d001201c41c7814480e352dc01f4051811e41c44fe40338cbe004400b85e900a200ca033c051002101962e3817c80a3020c003835f001e03dc088819d06d21b941549491054a069c409876700c9003e1af814f0592003c07e81f50e92013629583cb012100ce04780070af204240b1819b00b219a429d80330362011440991e702fa01c4041835f0e9e4f2c29584ab002645cc34887ef041a2cec3d94033859214ec3348255020e35bc40a825309561f248ff4011806612d44fb80108067004402693030066004a008c01102ba013e0058001006b174400b40338a5a0592008c04d0066057c02883690022019c0b24011806a0144019815f009e059400280ed0ee2206c00884a50d5e42b42b980c123910046026803302be01440a880a529220554008814c809f0144019815f06d2019c026c04d009e05940058287160d013e002815b009a0574099803302be03b404b80170d7a013a026c04d010a0272052c1510066057c02894cf035a049c0e34085809a059401985e70a5a004c0428210809b0134009852b02a2077400580a50bce1abc09f8dc71ba21adc82a40a5801600040ee803d09f204fc6e3814d02fe345a026c133096a4e8c00b803302be0144005917300020da400280ed03f619045bd8e0d0ed21df43a78147014a013429480d30b8e0554230802902fa16241aa412780a200cc0af94cf0a6620440a3812680cf063c3e2401780ce005a02fc06700bd010e0338042807b019c01e410180ce0402053c067014d018603380608047019c01141d380ce0bd2031c06700c501f6033807c80af019c02b41d180ce084a0e7c06706010726033935e838f019c3c241c580ce4c220e1c06723f9039e03380e68377019c907414b80ce052a0dcc06721fd06ce03383c28363019c9ab41ad80ce44b20d5c06710c106a60338904834b019c643419d80ce2c4a0cdc06717e5062e0338c0e830f019c522418580ce29720bcc06713a905960338a5a82c7019c579416180ce2b8a0afc067181505760338cf282ab019c5d8415180ce33220a6c0671909050e0338b5c8277019c55a413580ce2a12099c067159904b60338ad48257019c666411580ce2e62084c0671825040e0338cf881ff019c64540fd80ce334207dc067177103de0338b4c81e7019c5da40e180ce283a06fc06714c1036e0338aa0818f019c535405180ce33da025c06713d1010603389fa8067019c02080130096019c02080130066014491e40418082019c0198007190a41c467984b50d2233dc041931f001645cc3f7803d00024d3468785cb17622cec0b0404180ce22340198691056100ce0338acd000a03b4020801703f62dec3aa8717018e004c859803329f2050a019c033013a031c0d68012818f019c019804a813b019c446403380ce00cc67986b1013a33242f380da813b019c04e803319e600140768acd0082005c0fd81d316f61e1c152958b03a6051204ec067006633cc1ac836325d20272019c067000a010400b803306c602742e181610cf60c9c1168cfd062a4cd422d82d5001622dc46580c68067019c02080170b860584033800501da2b34020801703f600cc0e981cf1992037c5d88e0d064e08b4051852b028e12cc402801322e614a4862846106a900ce033800501da2b34020801703f600cc06f8bb1064e2dec3c382a52805037e0338cc9000a03b45668041002e07ec67b852b002602560fb8b7a8067019c1ac815b000a03b45668041002e07ec1648cf70aa61acc3048b7b1c1a1d74409874f0f0e2b24152915906420c9c01e8bb10066144484d404180ce00140768041012a074c06f8bb1013a33dc1ac86091026543484d40df80ce02543178cf30082074c1ac800501da33dc07083630c12204c88d80de81c302548a18040812b019c04a8cc881bf1a240b040db870e0052020c04100ce296c00280ed059233dc01e80c505be1d3c29680132492013415b8bb081b3171c00040d580ce2b4456685f515a901260338b4d009205a2067c525002502e625a80128163176400040a5a7b60e140a381a7014902b6295809fa15a004a034d0cb0025005e67280ad016201a40678ba306e22ff40e983590d66027c16486090eba25dc01e801723f631e2034c09f05b602e4527803d018a0c2c3a780b117fa02b43598ce50a5a004c8b4804d00d22e8a05cca4f006a02b40588b9517f902c604f80b100260df467283330592035463c896d0cd21a9c409876701724cfa06ac37d066603540c78d170182080406c40d5816210b205dc7cb1b0d02b691580ad142902c61be8ce5066602c463c8669015a293c0028b370ee2) (q (ReplayFast.packedGroup 6 0xb622b84b3019a19d414c90a30016102c059934d092a00b2059c6750d0e0c3402e92cb001614cc25984c7000a428c0609249117a0dec059830f03ae02047b4802701a23d9a059c0a9016e1d3c85a90330ef602b40408384815b2fd484d8b5480bb492402e40a7a11e007a02ed29d003e345c06984b3014e0144005805d167604fa053c8b50a56073a011c877004501fe0b0836d02c5014e05380050316063c0b4404980460cf4a6a801e804702b47dd8023015a068cac540238d6647ec45e801f039a008c15d82c1054a001445e803d0166154c0ad83590022184c13094d5064e08e4122810100aa16ec0298183002e017c2bc800b08120eac024807f03920b2416f87550e9e1c9481986cb0bb61a8c24385170a61012602480d503f6035a011c023117a0b0430a833b0bd622f40828963003d041632790671bf5008e45e802281c34624a2940d78022012431e80d4817f02fc7b780e11ca902fe09380e71ca502ce06084cf080602b645e801e811b3b347df826f1f05009e0058025000219cc83c8027095102061fd80af072d009e01286dd000100961f380170102002c013800502d2005c1e58025038a005c023c2c90e920042016c22b0c2649ea012c46f005a0094280801e804b11bc23683d7005a000417d80470b1208ac101824d224e072c012938e808f11bc2368027000a005c0b483cb059200443a481f504ca0d7c00f402d8086009e00f83e90002009c11583d72699009e0168001004e192c32a84b325e5009e32f802d0002009c1db86ed20ca001c8478465094a11bc17d808d0112092c366927b1b6a27cc2c48495020a054c05f4027805a00042dd86250c46467c34f903d00021fec8bd80d70ea64e1ca1080d3030200f417d810b004d00b6000844507ca10fc2ca801f0cae1d4c949822b02da191c2dd86290c4a188c127903d0395009e0e5813c8027051c0094023801604fa000c00100160512000c0470946011c35482ff0cbe009c17c80b309220f2c002886f05f60534056812f0002262c4db854b005a25a44d182c70a760c0c9618deb043a3792000c00115da2ce40888d3d16160db4919807b01de06f440a40018cde0b1c000805918d631ec1b681b52122168c1de400180f600045ff8ddf197d000603e80ef058e053c5f588d706da48c468c8023037a1d8485a877d0e3602dc1c2811b0001053e07782c705f24b8c9f3412f82b2336465b8b31135e2fdc29d82c701de3c22056c0d902b20be413180ad180e26f46ef8cc4815b02b45f68111134a48c40778a3f0ebe41043c740ad80ca14ec05683790ac61f443e790b5206635f44b5812f1b222822056c53b05f241041c682551026206485a872f0ac60f6c16390d5238624ba023c0b30087002c2544027808e02b494e83e71742009c02140ada3b222f4056414d867e0cd2056c0b3008621bc0a686a905fe197c0568b57174a2ddc0b78954815b02b4021414d8cbe2e44056c4a301b1010e02380b3253a2e4c5d48bad0d520bfc0ac853b092221bc4ab804309ea2d64a8087cf0fae40cc39c9155071211b472e40478102002c02380b507ce4a745ce40478166002c05a80af07ce32dc05780b5000a2cc445e8cd917ee19ac1b6804721120304056412f800a2bba059c00b028a531c2528145117a41bc18680052a1241e433b812f15be197482780b302b205440a68bad029e26f20a6c0c1029a00b44ab89b921120db4023414d82b2413c03e814d01de2ea405783e7173905464b58b59029f01f4077814d9e36038472640b3828a22f4186800520f219dc35580b501b202ca0a5cc1119122edc1b2840c81670f9c4d98c7719c62cd45fd80b3174105161f3813f82fa036400b4001887a000209bc3f1000104ce1f98000825310540004127883e000208ac41d000103d6210800081db109400040e788720002070c4270001037e218800081a310d400040bd88460002052c4190001026624b8000812b10dc00040878876000203ec4f9000101ee1fb800080cb13c400040138a52004a02bc461002501463488012809700dc04c4043800a05d200ac04b02d2010c00a8111003e12940434015802a010e348804b02d2099c021801e809f012c0b44043818e4304019403580160004143803480470db43bd80f50709007e011804b030a179c021801f000a014445c839104220a9403e404b8cbe013a011c041009600142968013003e008c2f3821100a322e41c882bd06c1008e2968013004600f40218081034a040c68780f3000a0adc0a54023801600040218041003e115c02880130d2212d48568d071cca0ddc59d840901a211a4232863f245a008c1bd8129026e01ec6b3801f00a2004c85680d10d220ddc02084b51676399468384650c7e002c22b804308120004011807b1b8e1af400b85d10309014600f86bd002e002c000852d0ba252fc0c2404ba48e005a021c01f0d9e004c29680df2492005c008804b004a03840bc8369005e52fc021404b803e1b3c009852d00a2004492480170fc60f2c68b80c1024a012c16491b702f20ac4004804310ad014600f86cf08ae118a020c00b000205f432f85c7002d008e1bd812905dd007e00f920b13f9007e00b8051001600044fe84b5000a070c02b804100ca007c07381fb0c82171c3f3817d0cf61bbc01181c103a65644008402380a206ec0119390803f) (ReplayFast.packedGroup 6 0x113a017c69908f100a67f08029017a3f6a014c0290057415c0044003800639d401581931e1e04647f0402b800639d40178f5a800700240018f5b021a3f8408b811d1e1e3bac003929d2829000e004929d001241bc00a810d03ae064c787800302fe3bac0898fe08007002408681971fc6064c7878ecd006600ac01c803700da3f5c7c1940f088208dc7f090571fb6000c26a85a502b100ce00a8ecd021a06547e681d702b600cc001823704763e0c7df808d00960a5403c81491fc900ce00481951f9a065c7f181931e1e0bf43ac8fe120ae135430a934f281e2e02017c1211fc1007e6ef8c88803b002400e865f197e036436e8cc4803b0014667801d015e32fa00ec01d0222333c1f38311003e4c0c55b8599199607d431e401f802a2fd4156859b156d007600a8a4717ea007c00a81d7003900a6003931b0b7d007e0048ccf24ae02d4662401d802a002400e8007282e007c01184fd018a14bc6398cc5199e00a43ab90b50da61dec091906901de2adc5cd936b01b900a606280b68047008c4ca80651359008e03e802e803f0054a0b80070b3e008c00f802901e201ec017c0eb18e500a600a8007282e167c011801f005200bc729809509523dba017c2fb01a23dba014c2831eda037c729401f803e3dc2011c00703e5007e03d852f18e500760bd94bf0012002c0bd865f25fa007459e80d916690076004817b0cbe002c97e8632802f0cbc0044015917a0022009ccef180605bc0ac40119e263fac26a8fe8801f05cc0eb400da02240640768e948013197c00f8009001a008a004c0110012003400e8017000e001407b819d0392013c3348a57102d0026005800d001e00140178009000e03dc0b1819d02220724a48853b00ca204c40a87670e9a386c99f400f84420052006c00d001200d400982db0016004400780330051003e00b800f283e025a007c369059215e400380b9098e0f2c0bb81ab01b604ec03f87490cd2012415481071ade07e40fe80a1096212bc05781310e8e0aca006c0350026005c07e8011001e00340964035807600d409681a905b6005c008807300ee017a01ac03b0026001c01e80db00920a941c8803503d500f600b81fb007d00ee00586c9007a001c00983eb01fe01f42f7808308f200bc01d8e17218100ee00983eb006a040a009c15b001600bc004800700b2042401d80130d92011401e87b100fa15f40288071005300d40294013807600241648109000e0164005802f002e04d40c481fb007a0b7403e874f0eb62b243d781db0afa050c02880b922e601041e584cd01a604fc59d80290022015c0098ef28083002409a81fb008d00ee00482c90212001c02c800b005e005c0cd87510a7600ec09a81fb05ba1d543a7852b0e2e1ebc05c81f125cd00ee0058009000e1d44084805905b600bc02287b10afa0132017c01f005e00ec02085ef05b6005c0338009033614ac026c051275600cc35a404180b6132400f803b0d9201340048109000e03fc01e802f01820c2c3a7875b21ba03ec07180d307de002c0e8816d0cf600a4116804080b7001c00f803b0d92013407f8009021200f401782c907de005c255805b018206dc185874f0e6a1d6c32290dd02fa05b407d405b803e163c01d404d803e00ec01783ef0012001c00580450d920fac3ae803d00b2076c03d814302fa05b43f54041810612dc1eb8587079201bc29c8612807f4d94008403b8076002c017801703f60294023403b8012007c017815b002e001c031813501b604b4020813b031200f400580490cd2016c099813700761a9c35285330a7a0a5c034814722264834a2181f903fa028401f40499bce01d4299853d028e01a201dc813103642d43b3873916f60c2c3d2936903f200ec06182910319010602d82a90dca5244083816f0142204c85a876716f60c2c9ed803b0156002c06581330dfe52ca017c02f000a0054063402f800a005c02080f70012058c1b4804f0022295c017404181ee00240b18369000e067400b805b022214ac15486e504aa002c05082a7102604cc09b810f0fca04e422c8060803b002400280f706d2058a006c04d02ed0026024800d001214ac095803500b9003600f80b9098e0f2c002801d001a00241f38017002200d408181eb01e60714070401d803e0d5c2f780830fd60aec00e400d808208b40038899014500260209207002e179c00482c11a4200442f8801f0112003407e8363005d0026004813b0bce022600f852b00a22f8a03fc13b0a76036a030d55b002101762968186807f030c0ab402d8d8e12a4239402582b214f42a14023800a0052003c4b322c200b4003805d2492005c059800502c2018468b80c10111001e0168011000e00b40599249002e002c05781eb025a001406384b31a2e131ca5f80c1004a073c06481350dce007c847803c800f0014003802d2492005c00580af00ba12cc68b84c70182009407c8169297e032407b81cf007e01fc847803d06f60332003d249001600b400b80af014e035400384e70012008c0e940d5805a002c0538125249212cc26380250796345c0608017015e03240b481c50111029e016805d014e072a066c0eb1f9d02ce0168007003d02268f18010807f007c016cd170966033422b84c70cea4b2c14c80052146002c92488bd005a13a486c819f01d2001c9a682c300da413401f80890995))) (q (q (ReplayFast.packedGroup 5 0x22c00c801b2462170c637826b148500664d185c31351004e03184910012004c00d80492001004e248801500520684039802b00ba18540d1800900363f3c7ab93551e163f4c08b861b13510046004801500b61a6c039805d00c61244014801b0056004c00c80110346185430d8fd2803301540cf807f1ead0046039802b002a017424880290026056430d86150021004e0098cc08013018c02e801b005600240df801900fa00947f385611ebd0066031808b00d6002400a8063092200a402e8073037e00c403380770a6a13d47f3400980320d8c00a803f0c96016c0318491005201cc01984410042033c0cc804b001201b40188067011a13d4a85406d80c6022c035c5c300dd012e031802b00d5008600a805b00e6018c24880290056185400480211fba3fa42d0861b0025008603181a100e600ac30a805b003600242b08f591ec23bd426b8020803320ac01f401581a200ac00a931b024e3f7200ac02b002a3f64094840f1fb900560158019022a103c7ea400d812a003400a8074803701cc02e8043009601e4015801b011e103c032d4e70121006e015805d00f2016c0258197008a064c03986150d321a6c00d844f2692018ca0d8097046e08ec69a404b80f2017401580730096002c254808e809700fc32581de803701cc038804b03260014045801b007e192c0a0821b03c2077c127404b803600fc32581df04a1006e03c805d0056018c0398071000a022c30a8193032e00fc022895f032a064400d8249046207a4325805b0d364524036815b00960f54264404b8096024c0328fbc8037006c85b8411012d012e04980651efe3f4c0258ec68117016c34c808b007d004e00989b8812f012404b40958142027404a81151cf9028673f8ff301da3ffa04ece8101ea3fd204bc16700d601d404e8dec80030004058400d801a025c74881151d2d025e04a80f52025005629a853d0039004e00a801281030054040408d802a052a044c015015901fe00a8378801302a4004407d802a047a03dc009002a1e6a03cd40f001101de00a81d480eb005450840738eb20022038c015058501be00a92e280d700541c64067802a2532032c01514d9018e94e8008806300540184061a7ee002202fc6dd00110176837800880b71a3c00440598d0e002202bc6ab0011014e342800880a319cc004404f8d520022026c01500b1012600a837a808f00545f54045802a075a020c01512e500fe3468008807b0054543403b802a2fc201cc01516bd00de00a8c10806b0d0c004400f802a003a014c0350011000e004929d002a00a4001894d26cd00ce004940f006500a60048029006b503c0358033a0ae) (ReplayFast.packedGroup 4 0x1c0089121001e013c02b800100120054002800d017e4a4c3f580808023015c0278699005a026a007c057009e12a2000c007011e115c000400580ae013c0038005002a12a4009808e80072b7c001400d80a6000a002c003006a014402c8057008a003400284c9010601ea002c05100b2015c022817f22f60014006869b0d261a6402f861324e200441db800e8023000c02893370b7227b411c828e801f003c028805900c61a4c9648090801f014402c805700be010a006c003002e014402c8057002a011400680e500320042006c05100b2015c00a8195000e065c00784cf09924b9403d800b08123744237800c8033015c0cb800f034e03042958111016e01dc042874f1c6614448198088801f027c00780688023014402c805700be005403880190016004200cc007007a2adc53c8aa31bbe24d2008c19300ae001c00e80230952004c0088019009a010401c803701de026478f4019800e0ab44e3801f176d005601a80028027015c0228dd120c60d22008c01101a2021c73540119cda039c7e140098d324912001c00b001201840014009800e022c039805d0022004c00480470b8600ea004c063002a12440148009000a01cc045805d0022004c00c811100b61a6c00d8b9118d632ec16386210175006e03985c3199e2e5c002811100e6)) (q (ReplayFast.packedGroup 1 0x164325805109920014001808e800b000402c864b004e131a000c00b00ae013c00084a90009000600a80011ba2001c0174005800200540324001801e) (ReplayFast.packedGroup 0 0x58001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42202 : (runProg 6 (evenMask 217) (s42202,get4 s42202 0) p42202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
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
  have good : Claims4 f s42202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,Z7788,(R u1 Z4 1)⟩,⟨(R Z890 u20 20),Z4982,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1791,(R Z5643 u117 117),Z1791,Z1791⟩,⟨Z2834,Z6580,Z2834,Z2834⟩⟩,⟨⟨(R u102 Z292 102),(R Z4311 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1116,Z5241,Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z5809,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z3079 52),(R Z6852 u108 108),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u79 Z526 79),Z4723,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1362 u28 28),Z5360,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2261,Z5968,Z2261,Z2261⟩,⟨Z3417,(R Z7217 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z690,Z4846,Z690,Z690⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5480 u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R Z6280 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7525 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5001 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨(R u52 Z2897 52),Z6664,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4451,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2067 102),(R Z5827 u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3231,(R Z6907 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z564,Z4768,Z564,Z564⟩,⟨(R u84 Z1422 84),Z5395,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2339,Z6044,Z2339,Z2339⟩,⟨Z3470,(R Z7287 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4882 u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1654,Z5496,Z1654,Z1654⟩,⟨(R u52 Z2619 52),Z6352,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3666,Z7604,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z5038 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1848,(R Z5694 u117 117),Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z6744 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4615,Z440,Z440⟩,⟨(R u84 Z1226 84),(R Z5302 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z6981,Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),Z4793,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1439,(R Z5411 u127 127),Z1439,Z1439⟩,⟨Z2418,Z6124,Z2418,Z2418⟩,⟨Z3531,(R Z7359 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z784,(R Z4899 u117 117),Z784,Z784⟩,⟨(R u65 Z1700 65),Z5592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨Z3737,(R (R Z7693 u28 28) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,Z4245,Z163,Z163⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5056 u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u102 Z1902 102),Z5791,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3020 57),Z6818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4665,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5324,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2214,Z5860,Z2214,Z2214⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z656 46),Z4826,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1547 u93 93),Z5445,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2472,Z6212,Z2472,Z2472⟩,⟨Z3577,(R Z7452 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z840 65),Z4946,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1751 102),Z5627,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6500,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3800,(R (R Z7759 u28 28) u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7798,(R u1 Z9 1)⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5647 u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z303 7),Z4343,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1125,Z5249,Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z5815 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6858,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z538 79),Z4734,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1366 u28 28),Z5383,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2268 u42 42),Z5984,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3425,(R Z7244 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u110 110),Z4869,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5484 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7538,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4027,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z945 84),Z5024,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,Z5682,Z1829,Z1829⟩,⟨Z2914,(R Z6692 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),Z4463,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z5288 u117 117),Z1191,Z1191⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5831 u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3301 126),Z6923,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4775,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1426,(R Z5399 u117 117),Z1426,Z1426⟩,⟨(R Z2346 u110 110),Z6060,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3488,(R Z7322 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z770,Z4886,Z770,Z770⟩,⟨Z1658,Z5500,Z1658,Z1658⟩,⟨Z2651,Z6368,Z2651,Z2651⟩,⟨Z3691,(R Z7633 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5042,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1866 u108 108),(R Z5698 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2955 121),Z6753,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,Z4625,Z461,Z461⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5306 u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5848 u117 117),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3326,(R Z6994 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u29 Z605 29),Z4797,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u29 Z1461 29),Z5415,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2428,Z6160,Z2428,Z2428⟩,⟨Z3547,(R Z7388 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z790 79),(R Z4903 u127 127),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1706,Z5596,Z1706,Z1706⟩,⟨(R u52 Z2671 52),Z6448,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3753,(R Z7734 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4263,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,(R Z5204 u117 117),Z1077,Z1077⟩,⟨(R u102 Z1957 102),(R Z5795 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3030 57),Z6828,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z487,(R Z4679 u117 117),Z487,Z487⟩,⟨Z1326,Z5344,Z1326,Z1326⟩,⟨(R Z2238 u108 108),(R Z5864 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R Z7097 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z663,Z4832,Z663,Z663⟩,⟨(R u29 Z1557 29),Z5449,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2500,Z6232,Z2500,Z2500⟩,⟨Z3593,(R Z7457 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),Z4950,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5631 u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u126 Z2813 126),Z6516,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3806,(R (R Z7765 u28 28) u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7824,(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z4990 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5651 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6628,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4363,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1132 7),Z5253,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5819 u117 117),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6866,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,Z4743,Z548,Z548⟩,⟨Z1387,Z5387,Z1387,Z1387⟩,⟨(R u46 Z2299 46),Z6004,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3433,(R (R Z7253 u28 28) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4873,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨(R u52 Z2576 52),Z6316,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3644,(R Z7589 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4047 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5029,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1833,(R Z5686 u127 127),Z1833,Z1833⟩,⟨(R Z2926 u116 116),Z6719,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4485,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1204 u20 20),Z5293,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u57 Z2099 57),Z5835,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3305 126),(R Z6949 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z577,(R Z4780 u117 117),Z577,Z577⟩,⟨Z1430,Z5403,Z1430,Z1430⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6080,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3503,Z7334,Z3503,Z3503⟩⟩,⟨⟨Z775,(R Z4890 u117 117),Z775,Z775⟩,⟨(R u1 Z1672 1),(R Z5504 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6392,Z2657,Z2657⟩,⟨Z3718,(R Z7649 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5046 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5702 u117 117),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2959 121),Z6784,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4641,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1270 121),Z5310,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5852 u127 127),Z2189,Z2189⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R Z621 u15 15),Z4804,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5434,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6180,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3564,(R Z7430 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z797,Z4931,Z797,Z797⟩,⟨(R (R Z1738 u38 38) u42 42),Z5619,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u52 Z2678 52),Z6464,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3759,(R Z7738 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4285,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5214,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1966 102),Z5800,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z3034 57),(R Z6840 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,(R Z4691 u127 127),Z509,Z509⟩,⟨(R Z1337 u122 122),(R Z5348 u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2247,(R Z5868 u127 127),Z2247,Z2247⟩,⟨Z3384,(R Z7154 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z673 u30 30),Z4836,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u29 Z1566 29),(R Z5453 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2504 u110 110),Z6248,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3606,(R Z7470 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z856 65),Z4958,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z5635,Z1767,Z1767⟩,⟨Z2825,(R Z6544 u28 28),Z2825,Z2825⟩,⟨Z3830,(R Z7772 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R Z7843 u108 108),(R u1 Z17 1)⟩,⟨Z909,Z4996,Z909,Z909⟩,⟨(R u52 Z1821 52),Z5674,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2878,Z6644,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),Z4437,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5257 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),Z5823,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3201 126),Z6901,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z555,(R Z4747 u117 117),Z555,Z555⟩,⟨Z1391,Z5391,Z1391,Z1391⟩,⟨Z2308,Z6020,Z2308,Z2308⟩,⟨Z3445,Z7262,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4877,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1649,Z5492,Z1649,Z1649⟩,⟨(R (R Z2610 u116 116) u122 122),Z6332,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3651,(R (R Z7593 u28 28) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4087,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z5034,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1837 52),Z5690,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2930 u116 116),Z6733,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),Z5298,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5839 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩,⟨⟨Z589,Z4787,Z589,Z589⟩,⟨(R u84 Z1435 84),(R Z5407 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,Z6108,Z2406,Z2406⟩,⟨Z3522,Z7342,Z3522,Z3522⟩⟩,⟨⟨(R Z779 u15 15),Z4895,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5508 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z6412 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3727,Z7657,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u29 Z1032 29),(R Z5051 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1893 u38 38),(R Z5706 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨(R Z1282 u93 93),Z5319,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2207,(R Z5856 u127 127),Z2207,Z2207⟩,⟨Z3351,(R Z7031 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4809 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u126 Z1542 126),Z5438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,(R Z6196 u28 28),Z2459,Z2459⟩,⟨Z3570,(R Z7446 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z811,Z4940,Z811,Z811⟩,⟨(R u102 Z1744 102),Z5623,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2735,(R Z6480 u108 108),Z2735,Z2735⟩,⟨Z3776,(R (R Z7744 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z268,(R Z4297 u117 117),Z268,Z268⟩,⟨Z1103,(R Z5221 u127 127),Z1103,Z1103⟩,⟨(R (R u102 Z1975 102) u110 110),Z5805,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3058 121),(R Z6847 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4707 u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1341,Z5356,Z1341,Z1341⟩,⟨Z2251,(R Z5872 u127 127),Z2251,Z2251⟩,⟨Z3390,Z7203,Z3390,Z3390⟩⟩,⟨⟨Z683,Z4842,Z683,Z683⟩,⟨(R u79 Z1585 79),Z5476,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7508 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z873,Z4963,Z873,Z873⟩,⟨Z1787,(R Z5639 u117 117),Z1787,Z1787⟩,⟨Z2829,(R Z6560 u28 28),Z2829,Z2829⟩,⟨Z3841,Z7781,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,Z7790,(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z4983,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,Z5644,Z1794,Z1794⟩,⟨Z2836,Z6584,Z2836,Z2836⟩⟩,⟨⟨(R u102 Z293 102),Z4319,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1118,(R Z5243 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5810 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6853,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z529,(R Z4727 u127 127),Z529,Z529⟩,⟨(R Z1363 u28 28),Z5361,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,Z5972,Z2262,Z2262⟩,⟨Z3420,Z7220,Z3420,Z3420⟩⟩,⟨⟨Z692,Z4847,Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z5021,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5679 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2907,Z6672,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z343 7),(R Z4453 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5284 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2068 102),(R Z5828 u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6911,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4769,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1423,(R Z5396 u127 127),Z1423,Z1423⟩,⟨(R Z2342 u110 110),Z6048,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3471,(R Z7289 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4883,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1655,Z5497,Z1655,Z1655⟩,⟨(R u52 Z2620 52),Z6356,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3670,(R Z7614 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4107 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),Z5039,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5695,Z1851,Z1851⟩,⟨(R u57 Z2947 57),Z6745,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z443,(R Z4619 u127 127),Z443,Z443⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5303 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z6982 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z597 u108 108),Z4794,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5412 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2423 u15 15),Z6128,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3534,Z7364,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4900 u117 117) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1701 65),Z5593,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2667 52),Z6432,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3739,(R Z7723 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4247,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5196,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5792 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),(R Z6819 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4667,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5325,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2233,(R Z5861 u127 127),Z2233,Z2233⟩,⟨Z3359,(R Z7064 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z657,Z4829,Z657,Z657⟩,⟨Z1553,Z5446,Z1553,Z1553⟩,⟨(R Z2479 u64 64),Z6216,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,Z7453,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),Z4947,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),(R Z5628 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2745 u61 61),Z6504,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3801,(R Z7760 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R Z7799 u108 108),(R u1 Z10 1)⟩,⟨(R u84 Z901 84),(R Z4987 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5648 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2842,Z6604,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),Z4347,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1126,Z5250,Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z5816 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6859 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z543 u67 67),Z4735,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1372,Z5384,Z1372,Z1372⟩,⟨Z2295,Z5988,Z2295,Z2295⟩,⟨Z3427,(R Z7248 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u110 110),Z4870,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1635,Z5485,Z1635,Z1635⟩,⟨(R Z2556 u117 117),Z6304,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3637,(R Z7568 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z4031,Z35,Z35⟩,⟨(R u84 Z947 84),Z5026,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u52 Z1830 52),(R Z5683 u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2920,(R Z6700 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z392 1),(R Z4467 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5290,Z1196,Z1196⟩,⟨Z2083,(R Z5832 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z573,Z4776,Z573,Z573⟩,⟨Z1427,Z5400,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6064 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z7325,Z3498,Z3498⟩⟩,⟨⟨Z771,Z4887,Z771,Z771⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨Z2652,Z6372,Z2652,Z2652⟩,⟨Z3692,(R Z7639 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4119 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5043 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1867 u116 116),Z5699,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4627,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5307 u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R Z5849 u117 117) u127 127),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3327,(R Z6995 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z606,(R Z4798 u127 127),Z606,Z606⟩,⟨(R u29 Z1464 29),(R Z5416 u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u79 Z2431 79),Z6168,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3548,(R Z7392 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u79 Z791 79),Z4925,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,(R Z5597 u127 127),Z1712,Z1712⟩,⟨(R u52 Z2672 52),Z6452,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3754,(R Z7735 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4267,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨(R u102 Z1960 102),Z5796,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3031 57),Z6834,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,Z4681,Z493,Z493⟩,⟨Z1328,Z5345,Z1328,Z1328⟩,⟨(R Z2239 u108 108),(R (R Z5865 u117 117) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3376,(R Z7132 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u46 Z665 46),Z4833,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,(R Z5450 u117 117),Z1558,Z1558⟩,⟨(R (R Z2501 u108 108) u110 110),Z6236,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3594,Z7458,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R Z4951 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1757 102),Z5632,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6524,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3808,(R Z7767 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R Z7827 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z4993,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R Z5652 u127 127),Z1818,Z1818⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6632,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4367 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5254 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z5820,Z2035,Z2035⟩,⟨(R u126 Z3195 126),(R Z6874 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z550,Z4744,Z550,Z550⟩,⟨Z1388,Z5388,Z1388,Z1388⟩,⟨(R u46 Z2300 46),Z6008,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3437,(R Z7256 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4874,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1643,Z5489,Z1643,Z1643⟩,⟨(R (R Z2585 u54 54) u58 58),Z6320,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z5030,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1834 52),Z5687,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2927 u116 116),Z6720,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4495,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5295,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5836 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3306 126),(R Z6955 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z580,Z4782,Z580,Z580⟩,⟨(R u84 Z1431 84),(R Z5404 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6092,Z2401,Z2401⟩,⟨Z3505,Z7338,Z3505,Z3505⟩⟩,⟨⟨Z776,Z4891,Z776,Z776⟩,⟨(R u1 Z1677 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2658,Z6400,Z2658,Z2658⟩,⟨Z3719,(R Z7651 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4205,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5048,Z1023,Z1023⟩,⟨Z1871,(R Z5703 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6786,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4643,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1271 121),(R Z5311 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5853 u117 117),Z2194,Z2194⟩,⟨Z3337,Z7006,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z626 79),Z4805,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5435,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3566,Z7431,Z3566,Z3566⟩⟩,⟨⟨Z800,Z4934,Z800,Z800⟩,⟨(R u102 Z1739 102),Z5620,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2680 52),Z6468,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3762,(R Z7740 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4287,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5216,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5801 u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z3046 121),(R Z6841 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4695 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1338 u122 122),Z5350,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2248,(R Z5869 u117 117),Z2248,Z2248⟩,⟨Z3385,(R Z7178 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z679,(R Z4837 u127 127),Z679,Z679⟩,⟨(R u29 Z1568 29),Z5473,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6252,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3609,(R Z7479 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z859,Z4959,Z859,Z859⟩,⟨Z1770,Z5636,Z1770,Z1770⟩,⟨Z2826,(R Z6548 u28 28),Z2826,Z2826⟩,⟨Z3833,Z7777,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R Z7845 u108 108),(R u1 Z18 1)⟩,⟨Z915,Z4997,Z915,Z915⟩,⟨Z1822,Z5675,Z1822,Z1822⟩,⟨(R u52 Z2884 52),Z6652,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4439,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5277,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u38 38),(R Z5824 u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3203 126),Z6903,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z557,Z4748,Z557,Z557⟩,⟨Z1392,Z5392,Z1392,Z1392⟩,⟨Z2310,Z6028,Z2310,Z2310⟩,⟨Z3446,(R Z7274 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4879 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1650,(R Z5493 u127 127),Z1650,Z1650⟩,⟨(R Z2611 u122 122),(R Z6336 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3656,(R Z7594 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R Z5035 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1838 52),Z5691,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4601,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z5299 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩,⟨⟨Z593,Z4790,Z593,Z593⟩,⟨Z1436,(R Z5408 u117 117),Z1436,Z1436⟩,⟨Z2407,Z6112,Z2407,Z2407⟩,⟨Z3527,(R Z7353 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z780 u15 15),Z4896,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1694 65),Z5589,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z6416,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3729,Z7672,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1038 29),(R Z5052 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1894 u38 38),(R Z5707 u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6795,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u106 Z479 106),Z4655,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1288,Z5320,Z1288,Z1288⟩,⟨Z2210,(R Z5857 u117 117),Z2210,Z2210⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩,⟨⟨Z652,Z4810,Z652,Z652⟩,⟨(R u126 Z1544 126),(R Z5439 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2461,Z6200,Z2461,Z2461⟩,⟨Z3572,(R Z7448 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),Z4943,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R Z5624 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6484,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,(R Z7749 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4299 u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5806 u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4711 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨Z2252,Z5956,Z2252,Z2252⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩,⟨⟨Z684,Z4843,Z684,Z684⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5477 u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7512 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z882,Z4964,Z882,Z882⟩,⟨Z1788,Z5640,Z1788,Z1788⟩,⟨Z2830,(R Z6568 u28 28),Z2830,Z2830⟩,⟨Z3854,(R Z7783 u108 108),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7791 u108 108),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z4984,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1799,Z5645,Z1799,Z1799⟩,⟨Z2837,(R Z6588 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4335,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1123,Z5245,Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R Z5812 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3104,Z6855,Z3104,Z3104⟩⟩,⟨⟨(R u79 Z532 79),(R Z4729 u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1364 u28 28),(R Z5362 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u42 42),Z5976,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3422,Z7227,Z3422,Z3422⟩⟩,⟨⟨Z695,(R Z4848 u127 127),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6292,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R (R Z7527 u28 28) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5022,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,Z5680,Z1827,Z1827⟩,⟨Z2912,Z6680,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z344 7),(R Z4455 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R u102 Z2070 102),Z5829,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6919,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4771,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1424,Z5397,Z1424,Z1424⟩,⟨(R Z2344 u110 110),Z6052,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z754 79),Z4884,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1656,(R Z5498 u127 127),Z1656,Z1656⟩,⟨(R u52 Z2623 52),Z6360,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3689,Z7615,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),Z5040,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z452,Z4621,Z452,Z452⟩,⟨Z1235,Z5304,Z1235,Z1235⟩,⟨(R u106 Z2171 106),(R Z5846 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3324,(R Z6988 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z598 u108 108),(R Z4795 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1443,(R Z5413 u117 117),Z1443,Z1443⟩,⟨(R Z2425 u15 15),Z6136,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3545,Z7367,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z787 79),Z4901,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u65 Z1703 65),(R Z5594 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),(R Z6436 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3742,Z7724,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4251 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5200,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u102 Z1951 102),Z5793,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3022 57),Z6822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4671 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1317,Z5340,Z1317,Z1317⟩,⟨(R Z2236 u108 108),(R Z5862 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,(R Z7072 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u46 Z659 46),Z4830,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u29 Z1554 29),Z5447,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2488,(R Z6220 u108 108),Z2488,Z2488⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R Z4948 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1753 106),Z5629,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2809 126),Z6508,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3803,(R Z7762 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R Z7808 u108 108),(R u1 Z11 1)⟩,⟨(R u84 Z902 84),Z4988,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u67 67),(R (R Z5649 u117 117) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2843,Z6608,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z310 7),Z4351,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1127,Z5251,Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5817,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6864,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z546,Z4739,Z546,Z546⟩,⟨Z1373,Z5385,Z1373,Z1373⟩,⟨(R u46 Z2296 46),(R Z5992 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3428,(R Z7251 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),Z4871,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1637,Z5486,Z1637,Z1637⟩,⟨Z2560,Z6308,Z2560,Z2560⟩,⟨Z3641,(R Z7578 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4039,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5027,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,Z5684,Z1831,Z1831⟩,⟨Z2924,Z6708,Z2924,Z2924⟩⟩,⟨⟨(R u1 Z396 1),Z4477,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,(R Z5291 u127 127),Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R Z5833 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3303 126),(R Z6928 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z574,Z4777,Z574,Z574⟩,⟨(R u84 Z1428 84),Z5401,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6068,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3500,(R Z7328 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z772,(R Z4888 u127 127),Z772,Z772⟩,⟨(R u1 Z1663 1),(R Z5502 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z6376,Z2655,Z2655⟩,⟨Z3696,(R Z7647 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5044,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5700,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6760 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z467,Z4631,Z467,Z467⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5308 u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5850,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3328,(R Z6996 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u29 Z609 29),Z4800,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5417 u127 127),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u79 Z2434 79),Z6172,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3550,(R Z7413 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z794 79),Z4928,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5617,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2674 52),(R Z6456 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3756,(R Z7736 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4279,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1082,Z5209,Z1082,Z1082⟩,⟨(R u102 Z1962 102),Z5797,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z3032 57),(R Z6835 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z497,Z4683,Z497,Z497⟩,⟨Z1331,Z5346,Z1331,Z1331⟩,⟨(R Z2240 u108 108),Z5866,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3378,(R (R Z7133 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u46 Z667 46),(R Z4834 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1560,Z5451,Z1560,Z1560⟩,⟨(R (R Z2502 u108 108) u110 110),Z6240,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3595,Z7461,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),Z4953,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1758 106),Z5633,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2816 126),Z6532,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3809,Z7769,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R Z7829 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z4994,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z5672,Z1819,Z1819⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6636,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4423,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5255,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,Z5821,Z2036,Z2036⟩,⟨(R u126 Z3197 126),Z6875,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z551,Z4745,Z551,Z551⟩,⟨Z1389,(R Z5389 u127 127),Z1389,Z1389⟩,⟨(R u46 Z2304 46),Z6012,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,Z7258,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4875 u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1644,(R Z5490 u117 117),Z1644,Z1644⟩,⟨(R (R Z2607 u116 116) u122 122),Z6324,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3647,(R Z7591 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4059,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z5031,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1835 52),Z5688,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2928,Z6731,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z418 65),Z4501,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,Z5296,Z1206,Z1206⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5837 u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3315 u127 127),(R Z6961 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z583,(R Z4783 u127 127),Z583,Z583⟩,⟨Z1432,Z5405,Z1432,Z1432⟩,⟨Z2402,Z6100,Z2402,Z2402⟩,⟨Z3517,(R Z7339 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z777,Z4892,Z777,Z777⟩,⟨(R u1 Z1678 1),Z5506,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,Z6404,Z2659,Z2659⟩,⟨Z3722,Z7655,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4219,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u29 Z1025 29),Z5049,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1885,(R (R Z5704 u117 117) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6788,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4647 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1276 121),(R Z5312 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z5854,Z2196,Z2196⟩,⟨Z3339,Z7016,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z629 79),Z4807,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1539 126),Z5436,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2456 46),Z6188,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3568,Z7433,Z3568,Z3568⟩⟩,⟨⟨Z803,Z4935,Z803,Z803⟩,⟨(R u106 Z1740 106),(R Z5621 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2683 52),Z6472,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3763,(R Z7741 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4291,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5218 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5802,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z3047 121),(R Z6843 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4699,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1339 u122 122),Z5354,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2249,(R (R Z5870 u117 117) u127 127),Z2249,Z2249⟩,⟨Z3386,(R Z7192 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z680,Z4840,Z680,Z680⟩,⟨Z1571,Z5474,Z1571,Z1571⟩,⟨Z2507,(R Z6256 u28 28),Z2507,Z2507⟩,⟨Z3610,(R Z7491 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z864,Z4960,Z864,Z864⟩,⟨Z1771,(R Z5637 u127 127),Z1771,Z1771⟩,⟨Z2827,(R Z6552 u28 28),Z2827,Z2827⟩,⟨Z3835,(R Z7778 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z4999,Z917,Z917⟩,⟨Z1823,(R Z5676 u117 117),Z1823,Z1823⟩,⟨(R u52 Z2885 52),Z6656,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4443,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5278,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u38 38),Z5825,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3208 126),Z6905,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z559,Z4749,Z559,Z559⟩,⟨Z1393,(R Z5393 u117 117),Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z6036,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z7277,Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4880,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1652,Z5494,Z1652,Z1652⟩,⟨(R (R Z2612 u116 116) u122 122),Z6340,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3661,(R Z7596 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),Z5036,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1840,(R Z5692 u127 127),Z1840,Z1840⟩,⟨(R u57 Z2941 57),Z6741,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4603,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5300,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R Z6978 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z594 u108 108),Z4791,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),Z5409,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2413,Z6116,Z2413,Z2413⟩,⟨Z3528,(R Z7356 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z782 u15 15),(R Z4897 u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u65 Z1695 65),Z5590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z6420,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3732,(R Z7688 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,(R Z4239 u117 117),Z141,Z141⟩,⟨Z1046,Z5054,Z1046,Z1046⟩,⟨(R Z1895 u38 38),Z5789,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3018,(R Z6802 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z480,(R Z4659 u117 117),Z480,Z480⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5321,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z5858 u117 117),Z2212,Z2212⟩,⟨Z3353,(R Z7043 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z653,Z4811,Z653,Z653⟩,⟨(R u126 Z1545 126),Z5441,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2463,Z6204,Z2463,Z2463⟩,⟨Z3574,(R (R Z7449 u28 28) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),Z4944,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5625,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6492,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,(R (R Z7750 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4303,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z5238,Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z5807 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6849,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z522,(R Z4715 u117 117),Z522,Z522⟩,⟨Z1358,Z5358,Z1358,Z1358⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨Z3413,(R Z7205 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z686,Z4844,Z686,Z686⟩,⟨Z1606,Z5478,Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z6272,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,(R Z7518 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z884,(R Z4965 u127 127),Z884,Z884⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨Z2831,Z6572,Z2831,Z2831⟩,⟨Z3858,Z7784,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7793 u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z4985,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,(R Z5646 u127 127),Z1805,Z1805⟩,⟨Z2839,Z6592,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z302 7),Z4339,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R Z5246 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z5814,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6856,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z535,(R Z4731 u127 127),Z535,Z535⟩,⟨(R Z1365 u28 28),Z5382,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2266 u42 42),Z5980,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3424,Z7237,Z3424,Z3424⟩⟩,⟨⟨(R Z700 u110 110),Z4868,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5483,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6296,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7530 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5023,Z943,Z943⟩,⟨(R u52 Z1828 52),Z5681,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2913,Z6688,Z2913,Z2913⟩⟩,⟨⟨Z387,Z4459,Z387,Z387⟩,⟨Z1184,Z5286,Z1184,Z1184⟩,⟨Z2073,Z5830,Z2073,Z2073⟩,⟨(R (R Z3234 u61 61) u64 64),Z6920,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4772,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1425 84),Z5398,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2345 u110 110),Z6056,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3475,(R Z7303 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z758,(R Z4885 u117 117),Z758,Z758⟩,⟨Z1657,(R Z5499 u117 117),Z1657,Z1657⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩,⟨Z3690,Z7631,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z5041 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5697 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2954 121),Z6750,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z454,Z4623,Z454,Z454⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5847 u117 117),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3325,(R Z6992 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4796,Z599,Z599⟩,⟨(R u29 Z1458 29),(R (R Z5414 u117 117) u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R Z2427 u15 15),Z6152,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3546,Z7387,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z788 79),(R Z4902 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1704 65),Z5595,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2669 52),Z6440,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3752,(R Z7729 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4255,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,Z5201,Z1076,Z1076⟩,⟨(R u102 Z1954 102),Z5794,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3029 57),(R Z6825 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4675,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1320,Z5343,Z1320,Z1320⟩,⟨(R Z2237 u108 108),(R Z5863 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,(R Z7078 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u46 Z661 46),Z4831,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2489,Z6224,Z2489,Z2489⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),Z4949,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5630,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6512,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3805,(R (R Z7763 u28 28) u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R Z7823 u108 108),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z4989,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5650,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6620,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z313 7),Z4359,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1128,Z5252,Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5818,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6865 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z547,Z4742,Z547,Z547⟩,⟨Z1384,(R Z5386 u117 117),Z1384,Z1384⟩,⟨(R u46 Z2297 46),Z5996,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3430,(R Z7252 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z704 u110 110),(R Z4872 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1638,(R Z5487 u127 127),Z1638,Z1638⟩,⟨(R u52 Z2564 52),(R Z6312 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3642,(R Z7588 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5028 u127 127),Z958,Z958⟩,⟨(R u52 Z1832 52),Z5685,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2925 u116 116),Z6717,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4479,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z5292,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2097 57),(R (R Z5834 u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3304 126),(R Z6942 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z575,Z4779,Z575,Z575⟩,⟨(R u84 Z1429 84),(R Z5402 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6076,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3501,(R Z7333 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z774,Z4889,Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5503 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6380,Z2656,Z2656⟩,⟨Z3716,(R (R Z7648 u28 28) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5045,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5701 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2958 121),(R Z6783 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z469,(R Z4635 u117 117),Z469,Z469⟩,⟨(R u121 Z1265 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5851 u127 127),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3331,(R (R Z6997 u28 28) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u29 Z618 29),Z4801,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5431,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u79 Z2440 79),Z6176,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3563,Z7425,Z3563,Z3563⟩⟩,⟨⟨Z796,Z4929,Z796,Z796⟩,⟨(R Z1736 u42 42),Z5618,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2677 52),Z6460,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3758,(R (R Z7737 u28 28) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4283,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5210,Z1088,Z1088⟩,⟨(R u102 Z1963 102),Z5799,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4687,Z503,Z503⟩,⟨(R Z1336 u122 122),Z5347,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2241,(R Z5867 u127 127),Z2241,Z2241⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩,⟨⟨(R u46 Z670 46),Z4835,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u29 Z1564 29),Z5452,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6244,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3596,Z7469,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),Z4954,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5634 u117 117),Z1765,Z1765⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6536 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3823,Z7771,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,Z7831,(R u1 Z16 1)⟩,⟨Z908,Z4995,Z908,Z908⟩,⟨Z1820,Z5673,Z1820,Z1820⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6640 u108 108),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4435,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5256,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z5822 u127 127),Z2047,Z2047⟩,⟨(R u126 Z3199 126),(R Z6878 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z553,Z4746,Z553,Z553⟩,⟨Z1390,Z5390,Z1390,Z1390⟩,⟨Z2306,(R Z6016 u108 108),Z2306,Z2306⟩,⟨Z3443,(R Z7261 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4876,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1646,Z5491,Z1646,Z1646⟩,⟨(R (R Z2608 u116 116) u122 122),Z6328,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3649,(R Z7592 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4071,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z5033,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,(R Z5689 u117 117),Z1836,Z1836⟩,⟨(R Z2929 u116 116),Z6732,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4503,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z5297 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5838,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z586,Z4786,Z586,Z586⟩,⟨(R u84 Z1434 84),Z5406,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,Z6104,Z2404,Z2404⟩,⟨Z3519,Z7340,Z3519,Z3519⟩⟩,⟨⟨Z778,(R Z4893 u127 127),Z778,Z778⟩,⟨(R u65 Z1689 65),(R Z5507 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z6408,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3725,(R Z7656 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4221,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R Z5050 u127 127),Z1027,Z1027⟩,⟨Z1888,Z5705,Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z6789 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,Z4649,Z477,Z477⟩,⟨(R u121 Z1277 121),Z5315,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨Z3341,Z7024,Z3341,Z3341⟩⟩,⟨⟨Z632,Z4808,Z632,Z632⟩,⟨(R u126 Z1541 126),Z5437,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2458 46),Z6192,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3569,(R Z7444 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z810 u72 72),Z4939,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5622,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6476,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3764,(R Z7743 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z247,Z4295,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z5220,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5804,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3048 121),(R (R Z6844 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z516 u15 15),Z4703,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1340 u122 122),Z5355,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2250,(R (R Z5871 u117 117) u127 127),Z2250,Z2250⟩,⟨Z3388,(R Z7198 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z681,Z4841,Z681,Z681⟩,⟨(R Z1578 u15 15),Z5475,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7502 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z869,Z4961,Z869,Z869⟩,⟨Z1773,Z5638,Z1773,Z1773⟩,⟨Z2828,(R (R Z6556 u28 28) u108 108),Z2828,Z2828⟩,⟨Z3837,Z7779,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),Z5000,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1824 52),Z5677,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2888,(R Z6660 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4447,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z5826,Z2055,Z2055⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6906,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z561,(R Z4750 u127 127),Z561,Z561⟩,⟨Z1421,Z5394,Z1421,Z1421⟩,⟨Z2332,Z6040,Z2332,Z2332⟩,⟨Z3469,(R Z7283 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4881,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1653,(R Z5495 u117 117),Z1653,Z1653⟩,⟨Z2613,Z6348,Z2613,Z2613⟩,⟨Z3663,Z7598,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),Z5037,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨(R u57 Z2945 57),Z6742,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R Z4607 u117 117),Z436,Z436⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨(R u121 Z2125 121),(R Z5842 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨(R Z595 u108 108),Z4792,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1438 84),Z5410,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2415,Z6120,Z2415,Z2415⟩,⟨Z3530,(R (R Z7358 u28 28) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R Z783 u15 15),(R Z4898 u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u65 Z1698 65),Z5591,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),Z6424,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3735,(R Z7692 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4243,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5055 u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1897,Z5790,Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R Z6808 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z481 106),Z4663,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5323 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2213,(R (R Z5859 u117 117) u127 127),Z2213,Z2213⟩,⟨Z3355,(R Z7049 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z4812 u127 127),Z654,Z654⟩,⟨(R u126 Z1546 126),(R Z5442 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2467 46),Z6208,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3575,(R Z7450 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),Z4945,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1750 102),Z5626,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6496 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,(R Z7753 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4307,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z5808,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6851,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4719 u117 117) u127 127),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1361,(R Z5359 u117 117),Z1361,Z1361⟩,⟨Z2260,Z5964,Z2260,Z2260⟩,⟨Z3415,(R Z7211 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z689,(R Z4845 u117 117),Z689,Z689⟩,⟨Z1614,Z5479,Z1614,Z1614⟩,⟨(R u57 Z2525 57),Z6276,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3617,(R Z7522 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z886 u20 20),Z4979,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1790,(R Z5642 u127 127),Z1790,Z1790⟩,⟨Z2833,Z6576,Z2833,Z2833⟩,⟨Z3859,(R Z7787 u108 108),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42202 ok42202)
