import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s28897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495612427) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 1117009263874195540) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 7969714090555602108424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681))) (node (node (lf 79791760605869320014209030) (lf 1144034160575987736) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 69823216705591) (lf 1130525561388253192) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 7453205258689818394636) (lf 140202833862863) (lf 140202833862863)) (lf 3490121)) (node (node (lf 84023517546408279848181766) (lf 123157516910646) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 127007486189767) (lf 1130496975293464602) (lf 127007486189767) (lf 127007486189767)) (node (lf 2040037) (lf 828747003898052630) (lf 2040037) (lf 2040037)) (lf 3375485)) (node (node (lf 6509830169) (lf 9371783759039157452854) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 16845832302) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 7453232291282698944544) (lf 8523817079) (lf 8523817079)) (lf 14228217940))) (node (node (node (lf 1335429) (lf 1144037459715145824) (lf 1335429) (lf 1335429)) (node (lf 12550824099) (lf 1144039658134208598) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 855785093397463048) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 8191264200311683235902) (lf 3326231) (lf 3326231))) (node (node (lf 3020038157) (lf 16643981352) (lf 3020038157) (lf 3020038157)) (node (lf 1564861) (lf 1130514566540247052) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600452128) (lf 5682272796012252938260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3539285)) (node (node (lf 48930482233353) (lf 119860189937736) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933703852041) (lf 1130507970812559392) (lf 48933703852041) (lf 48933703852041)) (node (lf 137454725906602) (lf 7453232285785140805654) (lf 137454725906602) (lf 137454725906602)) (lf 126452897726475)) (node (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 5839151171) (lf 1103500669249847366) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929)) (lf 15704342539))) (node (node (node (lf 4630585349) (lf 15033171992) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091735) (lf 9371999957110039068772) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029609626) (lf 909801896888844296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522857)) (node (node (lf 5435957261) (lf 12482723884) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 1130507970007253012) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 7453205263087864905748) (lf 15772475619) (lf 15772475619)) (lf 3391845)) (node (node (lf 8043618172539877081226) (lf 15033172054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12175256455500754599946) (lf 1130514568150859812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110621361574202983892762670) (lf 7969903249436533407766) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 136347495104523)) (node (node (lf 30239724216359) (lf 9371927876426256826426) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510599237781) (lf 5534689829625983565832) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007725) (lf 8191246171619522560036) (lf 1007725) (lf 1007725)) (lf 1035927978913873974))) (node (node (node (lf 1105927) (lf 1035937872303685656) (lf 1105927) (lf 1105927)) (node (lf 34638576115739) (lf 1130491476527284232) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 666609716033650700) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 12013756563) (lf 1008908577555300396) (lf 12013756563) (lf 12013756563)) (node (lf 14295834821) (lf 1130494776001740822) (lf 14295834821) (lf 14295834821)) (node (lf 61029808365639) (lf 909828289731313684) (lf 61029808365639) (lf 61029808365639)) (lf 3309935)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (node (lf 120959836651660) (lf 1130525563401519142) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023635) (lf 882806692369694746) (lf 2023635) (lf 2023635)) (lf 360459)) (node (node (lf 1333088032240467976) (lf 1008916274136924232) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1777753) (lf 828744803935240200) (lf 1777753) (lf 1777753)) (node (lf 140204511772862) (lf 101166210727974) (lf 140204511772862) (lf 140204511772862)) (lf 1008916276754251848)))) (node (node (node (node (lf 548869) (lf 1053962166686400519) (lf 548869) (lf 548869)) (node (lf 11068532857727317475340) (lf 9150593983432754987092) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426767385) (lf 7305649318299359805448) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 909834889216999492) (lf 3162383) (lf 3162383))) (node (node (lf 13422895238) (lf 360488) (lf 13422895238) (lf 13422895238)) (node (lf 11732696719070832476190) (lf 1130484879725854732) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621479630) (lf 738667312084975628) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293515)) (node (node (lf 100065692762246) (lf 136351656640566) (lf 100065692762246) (lf 100065692762246)) (node (lf 1035941177416278150) (lf 1103490770692259866) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136354878750920) (lf 828750302432985110) (lf 136354878750920) (lf 136354878750920)) (lf 3473789)) (node (node (lf 15033704606) (lf 8486403093894271664182) (lf 15033704606) (lf 15033704606)) (node (lf 53331750412361) (lf 138001460625470) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 891813892027105312) (lf 8523800679) (lf 8523800679)) (lf 14630838362))) (node (node (node (lf 1597575) (lf 1117019160485757030) (lf 1597575) (lf 1597575)) (node (lf 34638307680295) (lf 8634085152666482901082) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 101164197216264) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 999906875724660804) (lf 3277083) (lf 3277083))) (node (node (lf 385041) (lf 1144014369366392872) (lf 385041) (lf 385041)) (node (lf 1564833) (lf 137998105427980) (lf 1564833) (lf 1564833)) (node (lf 123709890961569) (lf 7305586274501646270484) (lf 123709890961569) (lf 123709890961569)) (lf 3490135)) (node (node (lf 3959676955) (lf 128656283091016) (lf 3959676955) (lf 3959676955)) (node (lf 13490512069) (lf 1130514567882424352) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 7453250300183650320406) (lf 7315742765) (lf 7315742765)) (lf 1138712)) (node (node (lf 15235113123) (lf 8043681238323460374586) (lf 15235113123) (lf 15235113123)) (node (lf 14698586323) (lf 138002265931850) (lf 14698586323) (lf 14698586323)) (node (lf 206716307144792) (lf 7969759141945038684196) (lf 206716307144792) (lf 206716307144792)) (lf 17046757502))) (node (node (node (lf 4630683653) (lf 16643981336) (lf 4630683653) (lf 4630683653)) (node (lf 105015642742935) (lf 134704670924888) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 972852293685411848) (lf 6510321755) (lf 6510321755)) (lf 3260715)) (node (node (lf 1204243) (lf 14630469676) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 81371712847892) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 828752501322055700) (lf 1876069) (lf 1876069)) (lf 3539301)) (node (node (lf 2214764557) (lf 16643981398) (lf 2214764557) (lf 2214764557)) (node (lf 14698537163) (lf 134701181157412) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899)) (lf 1138728)) (node (node (lf 88858040197222780681601030) (lf 8634112156672061128762) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9003002017000365523092) (lf 828743704423596040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8191327236412815376420) (lf 2007261) (lf 2007261)) (lf 102263910219834))) (node (node (node (lf 581639) (lf 981901273039798296) (lf 581639) (lf 581639)) (node (lf 11585104749883086422042) (lf 1130496974085505032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701911) (lf 5903633720499123699724) (lf 69825498701911) (lf 69825498701911)) (lf 3350935)) (node (node (lf 5704458261) (lf 981894675969933356) (lf 5704458261) (lf 5704458261)) (node (lf 8412670170696942895236) (lf 1103489670912180246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 7305793440084505690132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (node (lf 14765555852) (lf 1130511270018580522) (lf 14765555852) (lf 14765555852)) (node (lf 2056371) (lf 999900282681540634) (lf 2056371) (lf 2056371)) (lf 119856096297004)) (node (node (lf 32438747504683) (lf 8412697192288196706376) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106603545) (lf 675614716265152520) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 891803991053746214) (lf 3187075) (lf 3187075)) (lf 1008922874092453972)))) (node (node (node (node (lf 548875) (lf 1144034161448697946) (lf 548875) (lf 548875)) (node (lf 4228243495) (lf 1026940568519524438) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026697) (lf 7231871349203642138632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293455) (lf 972886383511928902) (lf 3293455) (lf 3293455))) (node (node (lf 221195) (lf 13422362664) (lf 221195) (lf 221195)) (node (lf 12819325087) (lf 1130493675819008012) (lf 12819325087) (lf 12819325087)) (node (lf 1144037465621381278) (lf 7453250294686092181516) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244369)) (node (node (lf 13745439023113) (lf 123157785346106) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166964805) (lf 1130522264061280282) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 7969714098252183502870) (lf 61030076801099) (lf 61030076801099)) (lf 3383707)) (node (node (lf 3422855203) (lf 1035927976699150390) (lf 3422855203) (lf 3422855203)) (node (lf 1513262256791076880) (lf 134703328395332) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647)) (lf 15301927012))) (node (node (node (lf 1335443) (lf 136347495235608) (lf 1335443) (lf 1335443)) (node (lf 65425170161703) (lf 8634112174264247173210) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357895706) (lf 7453340364479616499720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244321)) (node (node (lf 1302667) (lf 116554004594728) (lf 1302667) (lf 1302667)) (node (lf 1515681) (lf 1103469879568367636) (lf 1515681) (lf 1515681)) (node (lf 123709823844512) (lf 8191029990041315360788) (lf 123709823844512) (lf 123709823844512)) (lf 3440987)) (node (node (lf 50031738740763) (lf 119860995244116) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490512009) (lf 137999447605280) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833839) (lf 972878684648833046) (lf 61030076833839) (lf 61030076833839)) (lf 9060401176)) (node (node (lf 24741763391493) (lf 981886979388653626) (lf 24741763391493) (lf 24741763391493)) (node (lf 1744981) (lf 138003205521488) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 101166076264484) (lf 1040507) (lf 1040507)) (lf 954863185889493046))) (node (node (node (lf 11074084997) (lf 981886979388424216) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 1103463281693196296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 6051198665889813790732) (lf 794717) (lf 794717)) (lf 3408183)) (node (node (lf 3422740499) (lf 15704342572) (lf 3422740499) (lf 3422740499)) (node (lf 15235375299) (lf 972858891627593748) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 738671710131486740) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457383)) (node (node (lf 1302559) (lf 126458467762266) (lf 1302559) (lf 1302559)) (node (lf 15772377291) (lf 134702523793446) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 7453205266386399789082) (lf 679987) (lf 679987)) (lf 116557292929064)) (node (node (lf 88859811120685952352403462) (lf 954873077937373256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106488855) (lf 666607517010395144) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 7453250308979743342630) (lf 2089087) (lf 2089087)) (lf 1035930178205564986))) (node (node (node (lf 1630343) (lf 1117009263874179096) (lf 1630343) (lf 1630343)) (node (lf 9224227824150620029082) (lf 1130507969201946632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 828747003226963980) (lf 69825364451415) (lf 69825364451415)) (lf 3227973)) (node (node (lf 14228299922) (lf 125351037157420) (lf 14228299922) (lf 14228299922)) (node (lf 56630151028807) (lf 137998776270870) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 8191246162823429537812) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 12819095707) (lf 136355146301546) (lf 12819095707) (lf 12819095707)) (node (lf 6376005711) (lf 1130525563669954602) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 909811792493494298) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12214951990)) (node (node (lf 90068884478223274941366282) (lf 9150593976835685220424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426882121) (lf 7453178234893030866952) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 972868784883367974) (lf 3318163) (lf 3318163)) (lf 119856096297046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053965467167572064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 1026943867054456918) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 7969741112153366380552) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211543) (lf 122058139484240) (lf 3211543) (lf 3211543))) (node (node (lf 1269899) (lf 15033172008) (lf 1269899) (lf 1269899)) (node (lf 140200551866551) (lf 1130507969470382092) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 7453367388276404027404) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 48929945346057) (lf 136351925076026) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166964745) (lf 1130494776672829472) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609002) (lf 7969732112650693017622) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9059893259)) (node (node (lf 11208532131) (lf 9371927874227233570870) (lf 11208532131) (lf 11208532131)) (node (lf 6107603027) (lf 138001863524420) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 909815091028377632) (lf 16712130743) (lf 16712130743)) (lf 15435874315))) (node (node (node (lf 1089541) (lf 13422362648) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503578646) (lf 9371972933313251541088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 7969876220142187741192) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 1695903) (lf 1053962166686400552) (lf 1695903) (lf 1695903)) (node (lf 5033730115) (lf 1130494775867523092) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 7969687075554907602964) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 837756402512576650) (lf 128657088397396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14564270217) (lf 1103486373316771876) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291503) (lf 7969876227838769135638) (lf 69826438291503) (lf 69826438291503)) (lf 123154631229464)) (node (node (lf 125355399856260) (lf 8265123232001670463546) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089211) (lf 7453367401470543560740) (lf 2089211) (lf 2089211)) (lf 1008906381149601846))) (node (node (node (lf 13221601413) (lf 109956934729752) (lf 13221601413) (lf 13221601413)) (node (lf 9076653868811560468630) (lf 1130485978969063432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 7010429357724455305228) (lf 1810651) (lf 1810651)) (lf 3440955)) (node (node (lf 14161191059) (lf 1008906378532012076) (lf 14161191059) (lf 14161191059)) (node (lf 11953868501719538221060) (lf 1130488178931875862) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789605) (lf 747678907372978196) (lf 15369789605) (lf 15369789605)) (lf 3457387)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (node (lf 13624713357) (lf 1130511269750145062) (lf 13624713357) (lf 13624713357)) (node (lf 2007251) (lf 828753601236353050) (lf 2007251) (lf 2007251)) (lf 126453166161960)) (node (node (lf 126456052375686) (lf 8486457146985404858440) (lf 126456052375686) (lf 126456052375686)) (node (lf 65427317907479) (lf 5682272789415183171592) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902529086) (lf 909828290939273254) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1116994971498381370))) (node (node (node (lf 40134926082057) (lf 128649974693912) (lf 40134926082057) (lf 40134926082057)) (node (lf 1548475) (lf 134699301863432) (lf 1548475) (lf 1548475)) (node (lf 105785658223678075989245982) (lf 7969687071156861091852) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260743)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (node (lf 98530627489893313900199942) (lf 1130491477735243802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023753) (lf 999880487445594132) (lf 15504023753) (lf 15504023753)) (lf 3506553)) (node (node (lf 14966841503) (lf 837769592020877366) (lf 14966841503) (lf 14966841503)) (node (lf 7449731147) (lf 138002266783818) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7969732118148251156512) (lf 2040053) (lf 2040053)) (lf 13422362635)) (node (node (lf 128654337392778) (lf 1008922871206690900) (lf 128654337392778) (lf 128654337392778)) (node (lf 66526963769429) (lf 7231844327605877866504) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 7453367404769078444074) (lf 3383707) (lf 3383707)) (lf 125353654517846))))) (node (node (node (node (node (lf 90117) (lf 139646433148939) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 1144030862041071700) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769417) (lf 8191075019440519381000) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 909831590682116158) (lf 3293449) (lf 3293449))) (node (node (lf 9195012228) (lf 1026943867054456856) (lf 9195012228) (lf 9195012228)) (node (lf 69823216672815) (lf 134699302109192) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862815) (lf 7969714092754625363980) (lf 140202833862815) (lf 140202833862815)) (lf 3162443)) (node (node (lf 84023517546408279781031942) (lf 125356540198966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 927851487757353094) (lf 138001058578458) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1876169) (lf 7453178242589612261398) (lf 1876169) (lf 1876169)) (lf 3391869)) (node (node (lf 6509830161) (lf 7822320307239519846454) (lf 6509830161) (lf 6509830161)) (node (lf 14966972619) (lf 1130511271360757822) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7969741125347505913888) (lf 8121147495) (lf 8121147495)) (lf 1106006))) (node (node (node (lf 1597573) (lf 1144037459983581280) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 1144040757645852758) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189211) (lf 882806691161735176) (lf 52233044189211) (lf 52233044189211)) (node (lf 3424537) (lf 891820483728162884) (lf 3424537) (lf 3424537))) (node (node (lf 3020005381) (lf 17046683688) (lf 3020005381) (lf 3020005381)) (node (lf 12819341473) (lf 134699570298892) (lf 12819341473) (lf 12819341473)) (node (lf 123710025212121) (lf 5903633724897170210836) (lf 123710025212121) (lf 123710025212121)) (lf 3359063)) (node (node (lf 10330573011789929414664) (lf 123158724870216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12101460469257547055112) (lf 1130511269347491872) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 137454725709994) (lf 7969741119849947774998) (lf 137454725709994) (lf 137454725709994)) (lf 9060024344)) (node (node (lf 12013854883) (lf 8634103147273783115830) (lf 12013854883) (lf 12013854883)) (node (lf 5839151123) (lf 1130525565549002822) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583256) (lf 7453232293481722200100) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15704612970))) (node (node (node (lf 2483134469) (lf 15301640216) (lf 2483134469) (lf 2483134469)) (node (lf 101717107859607) (lf 137999850315814) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224362949183415074970) (lf 8191264170624869285896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162411)) (node (node (lf 2214731785) (lf 13422362668) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 1130511268542185492) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 720657309608706068) (lf 15772442819) (lf 15772442819)) (lf 3424613)) (node (node (lf 2214813717) (lf 15301640278) (lf 2214813717) (lf 2214813717)) (node (lf 12175328513094792527882) (lf 1103500666968145956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007735) (lf 8191264178321450680342) (lf 1007735) (lf 1007735)) (lf 139647305891864)) (node (node (lf 56628003282983) (lf 9371954898024021098554) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311307415701) (lf 5903624711100845686792) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 7969903257133114802212) (lf 893021) (lf 893021)) (lf 1053942377691824182))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 34638576050203) (lf 1103472077786349576) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 7969660049559096819724) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 14161240211) (lf 1053944574500093996) (lf 14161240211) (lf 14161240211)) (node (lf 15369576645) (lf 1130496975025029142) (lf 15369576645) (lf 15369576645)) (node (lf 65428391780423) (lf 101165002522644) (lf 65428391780423) (lf 65428391780423)) (lf 3342703)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (node (lf 13557596300) (lf 137999850258470) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 891813891624452122) (lf 2023603) (lf 2023603)) (lf 1138732)) (node (node (lf 162730472685576) (lf 1026930672914841672) (lf 162730472685576) (lf 162730472685576)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443547838) (lf 7453340380972290916390) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1144024265575612488)))) (node (node (node (node (lf 548871) (lf 1053962168901124186) (lf 548871) (lf 548871)) (node (lf 3154468903) (lf 8486529211176512684116) (lf 3154468903) (lf 3154468903)) (node (lf 103971162662587912732344344) (lf 738665111048454152) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 107764488208452) (lf 3211535) (lf 3211535))) (node (node (lf 13422895236) (lf 119852807585832) (lf 13422895236) (lf 13422895236)) (node (lf 11732696719070564040734) (lf 1130485979237498892) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1008928926708908190) (lf 828753600296828940) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 100066162565254) (lf 139650191573046) (lf 100066162565254) (lf 100066162565254)) (node (lf 1035941177349128326) (lf 1130512368456482842) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 7305631311597431685142) (lf 1925227) (lf 1925227)) (lf 3506557)) (node (node (lf 1335331) (lf 8486457137089800208438) (lf 1335331) (lf 1335331)) (node (lf 53331750363153) (lf 1130525565012131902) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 909828290536620064) (lf 8523800663) (lf 8523800663)) (lf 14630469643))) (node (node (node (lf 1204363) (lf 1144040757645852683) (lf 1204363) (lf 1204363)) (node (lf 34638307680279) (lf 9150593986731289870426) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 972878683709308936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 972886377069412422) (lf 3391773) (lf 3391773))) (node (node (lf 647185) (lf 981886979388424232) (lf 647185) (lf 647185)) (node (lf 1548473) (lf 1103464382010146836) (lf 1548473) (lf 1548473)) (node (lf 123709958095064) (lf 7453160227091591118868) (lf 123709958095064) (lf 123709958095064)) (lf 3277145)) (node (node (lf 3959644179) (lf 136352864600136) (lf 3959644179) (lf 3959644179)) (node (lf 110514274869385) (lf 137999447359520) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 891813891356016662) (lf 7315693613) (lf 7315693613)) (lf 100064618266648)) (node (node (lf 1351717) (lf 8486403096093294919738) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 1130525565817438282) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 855785095276511268) (lf 16711884985) (lf 16711884985)) (lf 17046683659))) (node (node (node (lf 4630814725) (lf 17046683672) (lf 4630814725) (lf 4630814725)) (node (lf 135802505322663) (lf 1103458883646619656) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869909) (lf 5534689831825006821388) (lf 6241869909) (lf 6241869909)) (lf 3391789)) (node (node (lf 1543675923) (lf 15033172012) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 81372115501076) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 7010501419716539875348) (lf 59930162274341) (lf 59930162274341)) (lf 3359079)) (node (node (lf 1279072873855795220) (lf 17046683734) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15772278987) (lf 137999716040740) (lf 15772278987) (lf 15772278987)) (node (lf 1007715) (lf 828750302701420570) (lf 1007715) (lf 1007715)) (lf 100064618266664)) (node (node (lf 88859811084653856798556166) (lf 9371981919621785370682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002018649834291348) (lf 7231790284410349322248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 972867686848200740) (lf 2007229) (lf 2007229)) (lf 981886982677020730))) (node (node (node (lf 1122439) (lf 1008922871206674456) (lf 1122439) (lf 1122439)) (node (lf 105016045559963) (lf 134702523547656) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 7453160222693544607756) (lf 69825498701903) (lf 69825498701903)) (lf 3547567)) (node (node (lf 10182981044251920580612) (lf 1053952271081603116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 882786896194338836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424627)) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (node (lf 1695823) (lf 1130512369530224682) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7453340374375221149722) (lf 1859795) (lf 1859795)) (lf 123154631229484)) (node (node (lf 32438613270563) (lf 8634058121173113978952) (lf 32438613270563) (lf 32438613270563)) (node (lf 53332287348809) (lf 7969669054559328321544) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139)) (lf 1035944471588290644)))) (node (node (node (node (lf 286739) (lf 1026943869403299936) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 1053962166686400598) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930377) (lf 7305658325498614562824) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 999907981276201030) (lf 3326223) (lf 3326223))) (node (node (lf 352267) (lf 14227767336) (lf 352267) (lf 352267)) (node (lf 17114325179) (lf 1130494775330652172) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530023070) (lf 909828289194442764) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293521)) (node (node (lf 48929945346069) (lf 125356808634426) (lf 48929945346069) (lf 48929945346069)) (node (lf 40136939708425) (lf 1130525562596212762) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 8191075027137100775446) (lf 61030076801067) (lf 61030076801067)) (lf 3408255)) (node (node (lf 2886000675) (lf 1116992771199778870) (lf 2886000675) (lf 2886000675)) (node (lf 12396644407632502259728) (lf 138001863278660) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 891800692518862880) (lf 7986667575) (lf 7986667575)) (lf 15301640203))) (node (node (node (lf 1597587) (lf 360472) (lf 1597587) (lf 1597587)) (node (lf 65425170161687) (lf 9371981937213971415130) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584816600607743361050) (lf 7969849198544423469064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277089)) (node (node (lf 1695883) (lf 1008922871206674472) (lf 1695883) (lf 1695883)) (node (lf 104466222612640) (lf 1130491477332590612) (lf 104466222612640) (lf 104466222612640)) (node (lf 1859683) (lf 828747003763834900) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 123159530176596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14564270277) (lf 1130496975964553252) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 999900282413105174) (lf 69826438324303) (lf 69826438324303)) (lf 9328836632)) (node (node (lf 55528357437477) (lf 1053944574500323386) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734814781461) (lf 138003608223824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 972878685588357156) (lf 1007723) (lf 1007723)) (lf 100064618528822))) (node (node (node (lf 13221568645) (lf 1053944574500093976) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 666607519896076296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 6124985642184786214924) (lf 761941) (lf 761941)) (lf 3522871)) (node (node (lf 10134659219) (lf 16643981356) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1130522263658627092) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 828753600833699860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 2214846491) (lf 128657491050586) (lf 2214846491) (lf 2214846491)) (node (lf 129207314800843) (lf 101166210834470) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395718072385586) (lf 7969714100451206758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060401192)) (node (node (lf 100066766635142) (lf 8043735289215570313288) (lf 100066766635142) (lf 100066766635142)) (node (lf 52232641470487) (lf 7969660047360073564168) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826975227967) (lf 855785095410728998) (lf 69826975227967) (lf 69826975227967)) (lf 1053944574500093959))) (node (node (node (lf 1122313) (lf 119852807929880) (lf 1122313) (lf 1122313)) (node (lf 9224227824150619963546) (lf 1103490769484300296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 7010456379322219577356) (lf 69825364451407) (lf 69825364451407)) (lf 3162439)) (node (node (lf 116558232961156) (lf 1008926169741606956) (lf 116558232961156) (lf 116558232961156)) (node (lf 56630687899719) (lf 1130522263792844822) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 909808493958610964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633)) (node (node (lf 14966579355) (lf 139653681234026) (lf 14966579355) (lf 14966579355)) (node (lf 7449747535) (lf 138000118693930) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 8191264180520473935898) (lf 991349) (lf 991349)) (lf 12483354682)) (node (node (lf 90068884532267569981440010) (lf 9150611991234194735176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106505241) (lf 6051252706886319079432) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 8191327237512327004198) (lf 3350935) (lf 3350935)) (lf 123154362794070)))) (node (node (node (node (lf 1106053) (lf 1053965467436007520) (lf 1106053) (lf 1106053)) (node (lf 12550856883) (lf 1053965465221333078) (lf 12550856883) (lf 12550856883)) (node (lf 136354006204616) (lf 8191102041038283653128) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227927) (lf 999917876880851032) (lf 3227927) (lf 3227927))) (node (node (lf 1400971) (lf 15301640232) (lf 1400971) (lf 1400971)) (node (lf 140200551833759) (lf 1130511268005314572) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332287299617) (lf 7453376395475658784780) (lf 53332287299617) (lf 53332287299617)) (lf 3424597)) (node (node (lf 18143619751945) (lf 139650460008506) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933703852101) (lf 1130496975696117792) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 8191093041535610290198) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 100064618266635)) (node (node (lf 11476967587) (lf 8486511180285328752694) (lf 11476967587) (lf 11476967587)) (node (lf 5704933443) (lf 1130514570432561222) (lf 5704933443) (lf 5704933443)) (node (lf 17114783975) (lf 8191264183819008819232) (lf 17114783975) (lf 17114783975)) (lf 15436177510))) (node (node (node (lf 872488965) (lf 14227767320) (lf 872488965) (lf 872488965)) (node (lf 11437512780695877238806) (lf 9150621011627589025888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 891787498379329544) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 113260301992070) (lf 1144034160575987752) (lf 113260301992070) (lf 113260301992070)) (node (lf 5033746499) (lf 1130496974890811412) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 828750302298767380) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 981871590588432522) (lf 136353669906516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 972888033719779464) (lf 1130507971080994852) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503516619794991923246) (lf 7969885235038023893014) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 125353386082328)) (node (node (lf 125355399856260) (lf 8412697184591615311930) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400632852) (lf 5534653800828964536328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 7453376408669798318116) (lf 2056427) (lf 2056427)) (lf 1008906381418037302))) (node (node (node (lf 11074183301) (lf 981894675969933336) (lf 11074183301) (lf 11074183301)) (node (lf 16711622839) (lf 1103466580228128776) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 7231790286609372577804) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 10403111059) (lf 1026920777309929516) (lf 10403111059) (lf 10403111059)) (node (lf 11953940559313576148996) (lf 1103469879702585366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 7453250299084138692628) (lf 15369543845) (lf 15369543845)) (lf 3211631)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (node (lf 14832722061) (lf 1130512369261789222) (lf 14832722061) (lf 14832722061)) (node (lf 2007219) (lf 7453232287984164061210) (lf 2007219) (lf 2007219)) (lf 128652189450280)) (node (node (lf 1035927981061849222) (lf 8634031099575349706824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426780905495) (lf 5903633718300100444168) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902398014) (lf 101166210482214) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1144016569262653498))) (node (node (node (lf 79790579942186610048679940) (lf 136347495612440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1564735) (lf 137997836746760) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 828750301761896460) (lf 123710025195727) (lf 123710025195727)) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 116560447045686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217785703672605851654) (lf 1130493676758532122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040039) (lf 81371243085844) (lf 2040039) (lf 2040039)) (lf 3539321)) (node (node (lf 8191210140627843104918) (lf 8043618185729653817398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6375989319) (lf 16845832272) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 738678307201253408) (lf 2007269) (lf 2007269)) (lf 13422911560)) (node (node (lf 128655344099466) (lf 1026937269984608340) (lf 128655344099466) (lf 128655344099466)) (node (lf 53332287332377) (lf 7305631303900850290696) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 909820588586516522) (lf 3178761) (lf 3178761)) (lf 126452897726550))))) (node (node (node (node (node (lf 155653) (lf 139647305891926) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 8265123246295321624660) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287234073) (lf 6272631650169745866760) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 999903583229689918) (lf 3326217) (lf 3326217))) (node (node (lf 109960357789828) (lf 1053965465221333016) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823216672799) (lf 137997836992520) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 6125057699778824273932) (lf 140202699612367) (lf 140202699612367)) (lf 3195211)) (node (node (lf 819742003734659206) (lf 126456051843126) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8486430125394151096454) (lf 1130507970409906202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 6051252714582900473878) (lf 16711983305) (lf 16711983305)) (lf 3416479)) (node (node (lf 10625756950164884619280) (lf 900819986804178998) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14966972615) (lf 1130512370872401982) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 8191102054232423186464) (lf 8121147479) (lf 8121147479)) (lf 704523))) (node (node (node (lf 1204359) (lf 1053967666459263076) (lf 1204359) (lf 1204359)) (node (lf 837769598262853778) (lf 1144050653250650198) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 891813890416492552) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 7969885260326791331908) (lf 3522841) (lf 3522841))) (node (node (lf 9887652990688889487364) (lf 981884780365135912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564857) (lf 137998105182220) (lf 1564857) (lf 1564857)) (node (lf 123710025212065) (lf 828744804740546580) (lf 123710025212065) (lf 123710025212065)) (lf 3408215)) (node (node (lf 10330573015638421454856) (lf 125357748158536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12101460473106039078920) (lf 1103490771094913056) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1126029114627145898) (lf 8191102048734865047574) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 9060057112)) (node (node (lf 15235080355) (lf 8634112154473037873206) (lf 15235080355) (lf 15235080355)) (node (lf 6107586627) (lf 134703462858822) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 8191102056431446442020) (lf 206716307161204) (lf 206716307161204)) (lf 16644104312))) (node (node (node (lf 4630618117) (lf 15435874328) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669479) (lf 138000118751274) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 972852292208951304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179)) (node (node (lf 5435957257) (lf 14227767340) (lf 5435957257) (lf 5435957257)) (node (lf 14161584323) (lf 1130512368053829652) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7969714097152671875092) (lf 15772442787) (lf 15772442787)) (lf 3457381)) (node (node (lf 2214813709) (lf 15435874390) (lf 2214813709) (lf 2214813709)) (node (lf 12175328519692063694858) (lf 1103503965503078436) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974947) (lf 909809595483504662) (lf 974947) (lf 974947)) (lf 1105960)) (node (node (lf 56628540153895) (lf 8634103149472806371386) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834406084) (lf 6051198663690790535176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 972867685371740196) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1144014370239397942))) (node (node (node (lf 188423) (lf 1144024264971190296) (lf 188423) (lf 188423)) (node (lf 11585104751532957909034) (lf 1130493675550572552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (lf 3309887)) (node (node (lf 7748434236364146507923) (lf 954873077803057196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15369674949) (lf 138001058545686) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 999900282278887444) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 6375858207) (lf 128658162139236) (lf 6375858207) (lf 6375858207)) (node (lf 14765605004) (lf 138001058709546) (lf 14765605004) (lf 14765605004)) (node (lf 2056419) (lf 909828290133966874) (lf 2056419) (lf 2056419)) (lf 102263909990444)) (node (node (lf 162730472669192) (lf 1117002666804428872) (lf 162730472669192) (lf 162730472669192)) (node (lf 48934106603593) (lf 7305586267904576503816) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204511576254) (lf 7305793449980110340134) (lf 140204511576254) (lf 140204511576254)) (lf 116557561380948)))) (node (node (node (node (lf 155659) (lf 1117012562409111563) (lf 155659) (lf 155659)) (node (lf 4228243499) (lf 8634103163766457532500) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493385) (lf 7969732104954111623176) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 999906881764573252) (lf 3244303) (lf 3244303))) (node (node (lf 1138699) (lf 12214255656) (lf 1138699) (lf 1138699)) (node (lf 96114251522628260181950494) (lf 1130488178260787212) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479582) (lf 7453232280287582666764) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178833)) (node (node (lf 819742003734659206) (lf 109963645616186) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1646665) (lf 1130514567479771162) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 7453205264187376533526) (lf 61030211084363) (lf 61030211084363)) (lf 3539325)) (node (node (lf 2617548835) (lf 1008906378532274230) (lf 2617548835) (lf 2617548835)) (node (lf 12396644407632502259728) (lf 138001460871230) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 7305766425083811184672) (lf 8523800631) (lf 8523800631)) (lf 14630871130))) (node (node (node (lf 1335435) (lf 1117021359777448042) (lf 1335435) (lf 1335435)) (node (lf 30239992635415) (lf 9371954915616207143002) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 999900281473581064) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3440925) (lf 8191327255104513048646) (lf 3440925) (lf 3440925))) (node (node (lf 385035) (lf 1053944574500093992) (lf 385035) (lf 385035)) (node (lf 12685090977) (lf 1130485979774369812) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714764448) (lf 675621313334919188) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359067)) (node (node (lf 6107127827) (lf 139651399532616) (lf 6107127827) (lf 6107127827)) (node (lf 14564270279) (lf 1103500666699710496) (lf 14564270279) (lf 14564270279)) (node (lf 69826438324327) (lf 909828289865531414) (lf 69826438324327) (lf 69826438324327)) (lf 102263909990424)) (node (node (lf 24741763391523) (lf 8633977048683239768122) (lf 24741763391523) (lf 24741763391523)) (node (lf 14295916691) (lf 138002266177610) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 891813892295540772) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 837769595577647158))) (node (node (node (lf 9463472261) (lf 954865381221548056) (lf 9463472261) (lf 9463472261)) (node (lf 135801968320663) (lf 1130480481410842632) (lf 135801968320663) (lf 135801968320663)) (node (lf 761947) (lf 5682263784414951669772) (lf 761947) (lf 761947)) (lf 3522861)) (node (node (lf 1812111379) (lf 15301640236) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 137998642053140) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 7453223277486374420500) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408231)) (node (node (lf 1279072873855795212) (lf 123159932829786) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 14698504387) (lf 1130496976098770982) (lf 14698504387) (lf 14698504387)) (node (lf 1007699) (lf 7010483408616565243930) (lf 1007699) (lf 1007699)) (lf 102263909990440)) (node (node (lf 88859811120682653817520134) (lf 9150639005135377612858) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232775721031) (lf 7305577260705321746440) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 999889284612472868) (lf 1810621) (lf 1810621)) (lf 1008908580441292858))) (node (node (node (lf 1237127) (lf 1026937269984591896) (lf 1237127) (lf 1237127)) (node (lf 105015911211163) (lf 138001058430984) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 675616915288408076) (lf 69825498701855) (lf 69825498701855)) (lf 3178821)) (node (node (lf 10000416900) (lf 116554004594732) (lf 10000416900) (lf 10000416900)) (node (lf 47833655337027) (lf 1130512368188047382) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007367) (lf 891794095449096212) (lf 15504007367) (lf 15504007367)) (lf 3252619)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 5436465227) (lf 1130514568553513002) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763)) (lf 136348770959404)) (node (node (lf 58827831877675) (lf 9150566955237920948296) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769431) (lf 8191029983444245594120) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 909818389563260966) (lf 3227907) (lf 3227907)) (lf 1053958870366240852)))) (node (node (node (node (lf 548883) (lf 1026943869671735392) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 1117012562409111638) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454554312) (lf 7453232278088559411208) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195157) (lf 111063023091786) (lf 3195157) (lf 3195157))) (node (node (lf 614411) (lf 704552) (lf 614411) (lf 614411)) (node (lf 17114325175) (lf 1130496974353940492) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 101164465651724) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 18143619768329) (lf 126456320278586) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933703852103) (lf 137999044952090) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 828752501456273430) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 3422871587) (lf 8265123229802647207990) (lf 3422871587) (lf 3422871587)) (node (lf 1728595) (lf 1130522266879852612) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 7969885240535582031904) (lf 17114800375) (lf 17114800375)) (lf 15301959780))) (node (node (node (lf 1597603) (lf 12214255640) (lf 1597603) (lf 1597603)) (node (lf 65424633159703) (lf 9371999951612480929882) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 7305793433487435923464) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 1302663) (lf 123151745466408) (lf 1302663) (lf 1302663)) (node (lf 1597507) (lf 1103472078591655956) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7010456383720266088468) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 120409073901723) (lf 125358553464916) (lf 120409073901723) (lf 120409073901723)) (node (lf 119310502109321) (lf 134702523777060) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 7453340372176197894166) (lf 69826438324271) (lf 69826438324271)) (lf 119856096296984)) (node (node (lf 11074289796) (lf 1116994970223034426) (lf 11074289796) (lf 11074289796)) (node (lf 51133264076869) (lf 16845226064) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 855774094523088932) (lf 1007707) (lf 1007707)) (lf 100064886964278))) (node (node (node (lf 10000375941) (lf 1144016568389681176) (lf 10000375941) (lf 10000375941)) (node (lf 9076626847213796245654) (lf 1130484879457419272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 6272559594774731063308) (lf 15101305051) (lf 15101305051)) (lf 3359035)) (node (node (lf 10403094675) (lf 17046683692) (lf 10403094675) (lf 10403094675)) (node (lf 46734143692867) (lf 1130525562193559572) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134604257418382180388) (lf 7305658332095684329492) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391851)) (node (node (lf 2214846487) (lf 136354072559706) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 138001058676774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023669) (lf 828752501724708890) (lf 2023669) (lf 2023669)) (lf 123154362794024)) (node (node (lf 126455045701766) (lf 8265096218100487585864) (lf 126455045701766) (lf 126455045701766)) (node (lf 47834326425623) (lf 8191020976244990836744) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 882806693175001126) (lf 69826438225983) (lf 69826438225983)) (lf 1053944576446644282))) (node (node (node (lf 22541666230281) (lf 123151745466392) (lf 22541666230281) (lf 22541666230281)) (node (lf 9224218816401005428890) (lf 1130512367248523272) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 7305604284502109274124) (lf 69825364418639) (lf 69825364418639)) (lf 3211591)) (node (node (lf 14228299908) (lf 1144039658134208556) (lf 14228299908) (lf 14228299908)) (node (lf 56630687883331) (lf 1130525562327777302) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892581) (lf 8191264177221939052564) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (node (lf 5302214727) (lf 138001461477438) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 7010501426313609642016) (lf 958565) (lf 958565)) (lf 12483387450)) (node (node (lf 129205167022243) (lf 9372062992111659581512) (lf 129205167022243) (lf 129205167022243)) (node (lf 66526426882073) (lf 6125039683181291503624) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795)) (lf 123151745466379)))) (node (node (node (node (lf 1138821) (lf 1117015861950873696) (lf 1138821) (lf 1138821)) (node (lf 12282388643) (lf 1117015860944044118) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007624) (lf 828755799051681800) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277079) (lf 118759604731992) (lf 3277079) (lf 3277079))) (node (node (lf 1663115) (lf 15435874344) (lf 1663115) (lf 1663115)) (node (lf 1144019321196298398) (lf 1103490769752735756) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12986944728738600517712) (lf 891789697402585100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473749)) (node (node (lf 48930482233365) (lf 116561655005256) (lf 48930482233365) (lf 48930482233365)) (node (lf 44535120437257) (lf 134702523744288) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 828753600967917590) (lf 129207851638955) (lf 129207851638955)) (lf 9060401163)) (node (node (lf 12013838499) (lf 9150593966940080570422) (lf 12013838499) (lf 12013838499)) (node (lf 5704933395) (lf 134703462613062) (lf 5704933395) (lf 5704933395)) (node (lf 17114783927) (lf 972865486348484640) (lf 17114783927) (lf 17114783927)) (lf 15704342535))) (node (node (node (lf 1409359877) (lf 704536) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 9371981940512506298464) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 7969885227341442498568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408169)) (node (node (lf 1140957193) (lf 1117015860944044072) (lf 1140957193) (lf 1140957193)) (node (lf 5570617411) (lf 134702523645972) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 7010483405318030360596) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 981886983952621706) (lf 139652204838996) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1663051) (lf 1103490771363348516) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 8191246163922941165590) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 126452897726488)) (node (node (lf 15302172804) (lf 8486484160886587736122) (lf 15302172804) (lf 15302172804)) (node (lf 102762974726248130400518164) (lf 7305541231908302716936) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056411) (lf 891802891542118436) (lf 2056411) (lf 2056411)) (lf 1026920777309929483))) (node (node (node (lf 13221666949) (lf 1008916274136809496) (lf 13221666949) (lf 13221666949)) (node (lf 16644513974) (lf 1130488177992351752) (lf 16644513974) (lf 16644513974)) (node (lf 1843421) (lf 7305577262904345001996) (lf 1843421) (lf 1843421)) (lf 3522875)) (node (node (lf 12013723795) (lf 1053942375476805676) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 1130491477466808342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099004218327990436) (lf 882806691967041556) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244399)) (node (node (lf 4228112411) (lf 128657893703776) (lf 4228112411) (lf 4228112411)) (node (lf 14832672909) (lf 1130514568285077542) (lf 14832672909) (lf 14832672909)) (node (lf 2056439) (lf 828755800259641370) (lf 2056439) (lf 2056439)) (lf 136348502523944)) (node (node (lf 22542605918217) (lf 9150539933640156676168) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151174) (lf 6051207670890045292552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310257855) (lf 972878685722574886) (lf 140204310257855) (lf 140204310257855)) (lf 109960223178824))) (node (node (node (lf 79791760533807327459983364) (lf 139646433148952) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576148527) (lf 1103500665089097736) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 7010483400919983849484) (lf 140202833862875) (lf 140202833862875)) (lf 3342663)) (node (node (lf 84023517438318590189256710) (lf 12214517814) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768226848774) (lf 1130494776270176282) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892553) (lf 8191327227616722354196) (lf 1892553) (lf 1892553)) (lf 3187075)) (node (node (lf 1318945) (lf 8486340043499488362550) (lf 1318945) (lf 1318945)) (node (lf 7449731143) (lf 134704671424600) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 828753601639006240) (lf 2007253) (lf 2007253)) (lf 14228185172)) (node (node (lf 1053944578863022218) (lf 1035944469373567060) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426865737) (lf 7453205256490795139080) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7969903260431649685546) (lf 3211529) (lf 3211529)) (lf 128652189450326))))) (node (node (node (node (node (lf 286725) (lf 1008926172627337306) (lf 286725) (lf 286725)) (node (lf 1351139264859291684) (lf 8412697198885266473044) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 66526963769369) (lf 828752500516749320) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 891820490707484740) (lf 3326221) (lf 3326221))) (node (node (lf 109960357789828) (lf 1117015860944044056) (lf 109960357789828) (lf 109960357789828)) (node (lf 11732412989545260630046) (lf 1103463281961631756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612319) (lf 7453223273088327909388) (lf 140202699612319) (lf 140202699612319)) (lf 3244363)) (node (node (lf 86871553228934) (lf 128655075131446) (lf 86871553228934) (lf 86871553228934)) (node (lf 1035937878814244998) (lf 1130511268944838682) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040009) (lf 6272613643467817746454) (lf 2040009) (lf 2040009)) (lf 3441021)) (node (node (lf 15100813471) (lf 8043681236124437119030) (lf 15100813471) (lf 15100813471)) (node (lf 122059683872966) (lf 1130514569895690302) (lf 122059683872966) (lf 122059683872966)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447)) (lf 1138774))) (node (node (node (lf 1335431) (lf 1117018060974129252) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 8412724223781565628506) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 909828288926007304) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 972885277557784644) (lf 3195163) (lf 3195163))) (node (node (lf 9463480452) (lf 1116992771199516712) (lf 9463480452) (lf 9463480452)) (node (lf 12819308705) (lf 1130525561656688652) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179297) (lf 7231799298206673846292) (lf 123710025179297) (lf 123710025179297)) (lf 3424599)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (node (lf 119310502125765) (lf 1130512368859136032) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742821) (lf 828755799991205910) (lf 7315742821) (lf 7315742821)) (lf 1105944)) (node (node (lf 12013887651) (lf 9371981917422762115126) (lf 12013887651) (lf 12013887651)) (node (lf 6107586579) (lf 138001997742150) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 7453250307880231714852) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16643981323))) (node (node (node (lf 2483200005) (lf 15704342552) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669463) (lf 138002266234954) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 8191327221019652587528) (lf 1810525) (lf 1810525)) (lf 3244331)) (node (node (lf 5436088337) (lf 704556) (lf 5436088337) (lf 5436088337)) (node (lf 15235326147) (lf 1130514567077117972) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 8191075026037589147668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506533)) (node (node (lf 1812111373) (lf 15704342614) (lf 1812111373) (lf 1812111373)) (node (lf 99740291233317385788735498) (lf 1130525563267301412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 972859988790345750) (lf 974931) (lf 974931)) (lf 327691)) (node (node (lf 56628540203047) (lf 9371972912422530613306) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002018649834406036) (lf 6124985639985762959368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 999889283538616356) (lf 2056413) (lf 2056413)) (lf 954865384912748602))) (node (node (node (lf 319495) (lf 116554004594712) (lf 319495) (lf 319495)) (node (lf 11585104751532957909018) (lf 1130494775062216712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 666609718046916620) (lf 53332690001999) (lf 53332690001999)) (lf 3326271)) (node (node (lf 1220629) (lf 109956934729772) (lf 1220629) (lf 1220629)) (node (lf 125908377182341) (lf 1130507970141470742) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 7453340371076686266388) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (node (lf 120959836651660) (lf 1130507971483648042) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056403) (lf 101165405175834) (lf 2056403) (lf 2056403)) (lf 9328836652)) (node (node (lf 1400875) (lf 1144024264971305032) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 7453160220494521352200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 882796791798988838) (lf 3162371) (lf 3162371)) (lf 981901276328181844)))) (node (node (node (node (lf 286731) (lf 1117012563684425818) (lf 286731) (lf 286731)) (node (lf 7449468971) (lf 9372062998708729348180) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 828753600028393480) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 108863999836230) (lf 3260687) (lf 3260687))) (node (node (lf 106507) (lf 12482723880) (lf 106507) (lf 106507)) (node (lf 12819325111) (lf 1130491476795719692) (lf 12819325111) (lf 12819325111)) (node (lf 9371954918371161129118) (lf 828755799320117260) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211601)) (node (node (lf 18143619768341) (lf 119859250413626) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120453701) (lf 137999044706330) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 720658409120333846) (lf 61030211084331) (lf 61030211084331)) (lf 3359103)) (node (node (lf 2885984291) (lf 1026920777310191670) (lf 2885984291) (lf 2885984291)) (node (lf 1513254010252492816) (lf 1103490773510832196) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 7453340377673756033056) (lf 7986798679) (lf 7986798679)) (lf 15033491552))) (node (node (node (lf 1597579) (lf 327704) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 9371972930014716657754) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 101164197462024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178785) (lf 999917870841004112) (lf 3178785) (lf 3178785))) (node (node (lf 81605370723245044590002182) (lf 1144016568389681192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1548449) (lf 1130488178797658132) (lf 1548449) (lf 1548449)) (node (lf 123709958095008) (lf 7969669061156398088212) (lf 123709958095008) (lf 123709958095008)) (lf 3391835)) (node (node (lf 6107389979) (lf 14227783764) (lf 6107389979) (lf 6107389979)) (node (lf 119310502125705) (lf 1130525562998865952) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833871) (lf 101165136740374) (lf 61030076833871) (lf 61030076833871)) (lf 109960223064088)) (node (node (lf 55528088969251) (lf 954865381355978810) (lf 55528088969251) (lf 55528088969251)) (node (lf 981901281160872082) (lf 134704670638160) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056315) (lf 909828290805055524) (lf 2056315) (lf 2056315)) (lf 900819990092513334))) (node (node (node (lf 10000343173) (lf 102260353220632) (lf 10000343173) (lf 10000343173)) (node (lf 7010591510958326464662) (lf 666607519493423112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 5903624713299868942348) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 1812127763) (lf 15435874348) (lf 1812127763) (lf 1812127763)) (node (lf 14161633475) (lf 1103500665894404116) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 738671708118220820) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424615)) (node (node (lf 1279072873453092876) (lf 125358956118106) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15772246211) (lf 101166210785318) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091)) (lf 109960223064104)) (node (node (lf 88859811120685952419553286) (lf 9371999934020294885434) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232775720983) (lf 7453151213295266594824) (lf 52232775720983) (lf 52232775720983)) (node (lf 137455329837244) (lf 828755801064947750) (lf 137455329837244) (lf 137455329837244)) (lf 1026922978950807610))) (node (node (node (lf 1368199) (lf 1053958868151468056) (lf 1368199) (lf 1368199)) (node (lf 9224227824150620029098) (lf 1103486371437723656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 7969669056758351577100) (lf 52232909938767) (lf 52232909938767)) (lf 3195205)) (node (node (lf 116558232961156) (lf 1008922871206674476) (lf 116558232961156) (lf 116558232961156)) (node (lf 47834058006599) (lf 1130514567211335702) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007335) (lf 7969885233938512265236) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 138000118448170) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7453376403172240179226) (lf 1728691) (lf 1728691)) (lf 12214919222)) (node (node (lf 90067113590792198824411146) (lf 8412724213885960978504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348761) (lf 828747002958528520) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 8191264187117543702566) (lf 3252619) (lf 3252619)) (lf 1117009265149542484)))) (node (node (node (node (lf 548899) (lf 1035951068658057312) (lf 548899) (lf 548899)) (node (lf 1466419) (lf 1144034160575987798) (lf 1466419) (lf 1466419)) (node (lf 123159866671304) (lf 747672310303211528) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162391) (lf 118759604551760) (lf 3162391) (lf 3162391))) (node (node (lf 1155211) (lf 14630469672) (lf 1155211) (lf 1155211)) (node (lf 17114325151) (lf 138001058463756) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 7453340366678639755276) (lf 53332690018385) (lf 53332690018385)) (lf 3375445)) (node (node (lf 48930482233367) (lf 128655343566906) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120453641) (lf 1130493677161185312) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 7453223278585886048278) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506559)) (node (node (lf 6644097059) (lf 8486484158687564480566) (lf 6644097059) (lf 6644097059)) (node (lf 5839167571) (lf 1130525565414785092) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 8191246169420499304480) (lf 16712130791) (lf 16712130791)) (lf 15436144742))) (node (node (node (lf 7158066364012550996100) (lf 12482723864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503578662) (lf 9372063002007264231514) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 882780299124572168) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 1695879) (lf 136347495612456) (lf 1695879) (lf 1695879)) (node (lf 4765294659) (lf 1130493676355878932) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7453178241490100633620) (lf 7181475939) (lf 7181475939)) (lf 3408225)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 13490495625) (lf 138001058660388) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 882787995705966614) (lf 69826438291535) (lf 69826438291535)) (lf 123154362794008)) (node (node (lf 15302172834) (lf 1144016568389910586) (lf 15302172834) (lf 15302172834)) (node (lf 48933972254741) (lf 138003608354910) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 8191210142822503530532) (lf 1007675) (lf 1007675)) (lf 981884783653765174))) (node (node (node (lf 11074117765) (lf 954873077803057176) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651826838) (lf 1103464381204840456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 828743704692031500) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 12013707411) (lf 900819985864507436) (lf 12013707411) (lf 12013707411)) (node (lf 55531042054213) (lf 137998642298900) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 7453232284685629177876) (lf 15369789637) (lf 15369789637)) (lf 3441003)) (node (node (lf 4228128799) (lf 139652607492186) (lf 4228128799) (lf 4228128799)) (node (lf 14832722117) (lf 1130507971215212582) (lf 14832722117) (lf 14832722117)) (node (lf 2007267) (lf 7453223280784909303834) (lf 2007267) (lf 2007267)) (lf 126452897726504)) (node (node (lf 1035927981061849222) (lf 8412670170690432434248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232641372183) (lf 666607519023661064) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 891813892429758502) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1053944576715079738))) (node (node (node (lf 40134926016521) (lf 125351037157400) (lf 40134926016521) (lf 40134926016521)) (node (lf 9224227823600260169882) (lf 1130514566271811592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424664121374) (lf 7453178237092054122508) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227975)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 137998776516630) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999717) (lf 972858889278717972) (lf 16711999717) (lf 16711999717)) (lf 3473785)) (node (node (lf 14966579351) (lf 7379535399074901999670) (lf 14966579351) (lf 14966579351)) (node (lf 6375989323) (lf 138001998348358) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 7453223284083444187168) (lf 958549) (lf 958549)) (lf 13422878792)) (node (node (lf 102266058326154) (lf 981901273039814740) (lf 102266058326154) (lf 102266058326154)) (node (lf 53332287332425) (lf 828750301493461000) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 7453340383171314171946) (lf 3547567) (lf 3547567)) (lf 123154631229526)))) (node (node (node (node (lf 1204357) (lf 1117015862219309152) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 1053967664244621398) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554312) (lf 7453250292487068925960) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293463) (lf 909831583702794302) (lf 3293463) (lf 3293463))) (node (node (lf 1155085) (lf 15704342568) (lf 1155085) (lf 1155085)) (node (lf 12819341497) (lf 1130512367516958732) (lf 12819341497) (lf 12819341497)) (node (lf 12986944728738600517664) (lf 909804095912099852) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490133)) (node (node (lf 48929945329673) (lf 13422477384) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166948361) (lf 138001058627616) (lf 48933166948361) (lf 48933166948361)) (node (lf 137454725906634) (lf 7305658333195195957270) (lf 137454725906634) (lf 137454725906634)) (lf 119856096296967)) (node (node (lf 15235063971) (lf 9371954895824997842998) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 138001997496390) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 8191327234213792120864) (lf 16577781943) (lf 16577781943)) (lf 15704580202))) (node (node (node (lf 2483101701) (lf 14630469656) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091751) (lf 9372063005305799114848) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 8191246156226359771144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457321)) (node (node (lf 2214731789) (lf 12214255660) (lf 2214731789) (lf 2214731789)) (node (lf 6644359235) (lf 138001058529300) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 981886983751221386) (lf 14630469718) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 58829979607107) (lf 1130512369127571492) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 909809593470238742) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 136348502523928)) (node (node (lf 1368103) (lf 8634058113476532584506) (lf 1368103) (lf 1368103)) (node (lf 121510599237829) (lf 7453115184498247565320) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 7969885242734605287460) (lf 2056379) (lf 2056379)) (lf 1026920779927552054))) (node (node (node (lf 13221798021) (lf 1026930672914726936) (lf 13221798021) (lf 13221798021)) (node (lf 1531963) (lf 1103469878763061256) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 7453151215494289850380) (lf 1810645) (lf 1810645)) (lf 3211583)) (node (node (lf 14161207443) (lf 981886979388424236) (lf 14161207443) (lf 14161207443)) (node (lf 14295802051) (lf 1130493676490096662) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 891813891221798932) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (node (lf 14765605060) (lf 137999850012710) (lf 14765605060) (lf 14765605060)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651)) (lf 1105964)) (node (node (lf 162730472685604) (lf 9371900862525073948744) (lf 162730472685604) (lf 162730472685604)) (node (lf 103367511432038939215151126) (lf 6124994647185017716744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204511772894) (lf 999900283486847014) (lf 140204511772894) (lf 140204511772894)) (lf 981894679258415176))) (node (node (node (lf 79791760605864921497911300) (lf 1026940568519524376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638576148511) (lf 1130522262853320712) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679)) (lf 3457353)) (node (node (lf 84023517546404981246148614) (lf 119858981978166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217821735768159698950) (lf 765696606900404250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999689) (lf 6125012669280108625942) (lf 16711999689) (lf 16711999689)) (lf 3219847)) (node (node (lf 6509830175) (lf 8633913996089433210934) (lf 6509830175) (lf 6509830175)) (node (lf 7449862223) (lf 138003608961118) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7305658338692754096160) (lf 2023543) (lf 2023543)) (lf 14227767307)) (node (node (lf 1053944578863022218) (lf 1053958868151484500) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972287513) (lf 720650712538939400) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 8191264189316566958122) (lf 3227913) (lf 3227913)) (lf 136348502523990))))))
set_option maxRecDepth 524288 in
private def p28897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171437887050e0518fe372863e827b3e8409e85b90b763eac14089729da302bc768807c9f5b020c7bec01f027d214e04c8f7c8fab01b40698108827b214c09e8ad91f5a2c4c0bb85bf0b761f540854fad8b7a16ec2df89bf1f5a397a09ec8530b7616fc3eb85bd037a04f409f8167003e035456e8aad0292029c54545a78ae60e64200844b0b4d17d62fa869e90a716fc2dd897f10a603e44d94fa18b7e3e842dd89169f5b11c44d94fab8b76241a7d0c5bb1f42241a7d4c5810b493e9e27881d89f471c4c357c7050d5d3e867d085af1f4e3a947d187129f4f16f42dd89531f4b11c44a34fa38e0a195c7bd4fa18b7616e44b94f9f9e46191a379c6f50de53e7630880ae9f372c140de8ae69f3306f458146998e0a1a627cbc5bb113d3e560ff8b669f27019c2dd85bf1daa072479d8b009f230a9458145db8b1611a42ed4f8f970e0de45c64f8d81323e2e2dd8f898b7e07ea7c3c17105393e160b38ed8837b05bc0de4f8381323e062de85bf1ef93dfe04c85bd0b7e00f45608f7d81aa04fa7bdc2190502099a7bcc7110e1e3ab2784cb010a2a2c3272ace5514b93bd60328b7116d63bd40b18f089eb70dec1bb8f5a9eef16e42df817504820a727bac0b11d993d8e7b18f751512050c5464f75829205145574edb80da05d476d4f519ea22b640a98adc9ee7054458d815302aa2c040de8ae29e373c6c7b8c0670c1e18e4057853703a13dbe0578ef90c89190e37e86429edb16f42dd8b6d1cfa2daa7b5c19309ca07427b4c6ed0c6d3d9e5718abb14d23d9608880fa9ec72a3c559814715f13d860ba82411eb93d7e37685fe9ebb01b40854f5b96ba39f45ad4f5980ca02bc79081028cab1c4432a4f578b7a16ec7aace7d173d3d4e2498b709ea305540ad8af89e9f013c72e4f4d8b7e16e42b4855d02d60a9c12a829c9e972d742728b9a9e9316f42dd8afd161a139473e8b0a9c9f154c2e28e4f0dcd3d1e3048643015e04c40f945f98bf2176a7a2cb9f0cf62eca774c5531dd21afa79cc6ff0c893c7e78f86369e33019c79c467b870a3cd22f4c03b0be201fc0e585fb002e17a433982fa8c6b0de41be8b9a8be719f405785f30c2517c631a863b0bd217c42fd867b1e3117be2f78f438c1a02ba7a0c0af0c1218342f485ef0bf619dc78ccf1900fd3cfe37686769e7b019c0348b5a9e77062c0ff4f398326072a79bc2bb07ae0bfa79ac5bd0b72124a799c4e505f53cc601881fe9e5f145415d8429068d06f604c81bc9e5b39f45d14f2b8c3603ea77ac0c9019e3bd45804f2980f6001407d4f27809e020a792cf21015d3c7678e80ae9e471bb430d4f218c363c7e376860c9e3b183c78dce7301f53c6600482fa9e2f02440498b009e2b14b44674f13812e3b32788c6fd0c2d3c3e03780829e1b01ec785c0af1da33b442fd4f0987ae040a783c6df0c513c1626f82fe9e07013419a4f0182b603ea77fc6fd0c693bf61c184929df71bf43394ef98dfe182a77bced10c5d3b3e7678145012e2aa2763c5690aba01b403782551d8d3bd60b88eba9de7015c0534ef181a60412777c61d0dbe18e2776c0fb00f63bae30b86fd0bf5185637f86149dd31c443734ee78b7e16ec772c09b03f53b8e0638bb49cdf02747374ee18be218ea76fc04d01053b7638986d58e0a1b5276dc24102093b4e31d80af0be218420dec5bf0b7a3b4a0dbc1b7004206f276cc5bf0b7a3b5e04c813c9dab064c0e44ed381b60502768c6fd0c113b3e0a1814515ae2aa4766c055014d3b2e2de85bb06f60ddc764cba71cfa2eb2763c5bf0b7202d414e4ec58332074a761c2a517013b061e180f29c87390c7184ebf80e20b041834ebd804600d40da45f98e1e17e4380c7010b893aee2df85bd1d7302640a04eb7870a124a329c57d05c2117c1e245f78bee194a0d2c1a3034a15c22d3c3bb0d3e169c2fac5f50df13ad62be85ce9d6711440c0849e9d63160c7184eaf825e052a756c5811d413aae2f4868d071d3aa62c782f307b93a9e2cc857904b616b2752c58d0bb5193e388864e9d471a6438286b69d4316c42ed4e9f88b2173a375c6eb0aa53a76316869b8dea1a6a74dc5b90b2a178274cc07907e62faa356c7110d593a5e35687110ddd3a5621785530d621bd43754e9387ba1a5e34b86a38e221a8a748c5bf04e209cc11081f89d1f00c401984c69d1b164c1f780f907bd3a2e22f82e506bd3a2622c835106bd3a1e24e8e858de61bd435c4e838aee0f941cb83b89d030e147334e7f852609c273ec09d07020b241aa4e7b81a603b213ac5bf04e939e605c81889cef01c41814e758cf239ce36f861c833f171436186f50e0d06760ce819f0ae139c60388381060539be1c183549cdb16ac20f4e6b88ba0d92734ccfd19620f446784e6782da122a732c16903110cd60358082810b01ac19a80849cc711741b44e618af216542d64e5f8b7216ec2df89ce9cbb01ac0434e5b80d6396619b80869caf1bf43464e5594ee10a4540448d82da062425285ce8913123405c84889ca7161c20385a69ca310b42e286ad1c9f1c443804e4d834207da725c5730b4a133c724c6f10d831c143604e4788ba173a722c449085d390e3778e418e221c3a71fc5730b0a0fd42d34e3d81c604ea71dc5730b0e169a71cc3ab075a00da71bc1a103b538d622485b508c60e7c2164e33838a077a718c5730b45) (q (ReplayFast.packedGroup 6 0xa1c1318eed952a3bcc5994ecb8a5e16ec05885bf03f63c5c0a8806316222c040c98b0f162a0dcc28a80af1e9218347b481d096b32ae4297811502a2018c57e8b571f962d6430d8a930dda19847f18b4d041a2d2e1318286957314bc5a58afd16b22ae45494b598a5e051457e4ab982863dd455c4b4b845e22a45578b4b007600fc54c8ef316752d2e2978b05019e02440be80f702f6045406180b9016a02c403185c70b7a16e42dd807d0bf61bf42f38019056a0d542448b8709620ae415d8b83170a0c9c1814aaf816216ec2df818b03263e52454cb89061a02e405a8317063a2e147dd8b828feb2dcc7eb8b4a8a5f02c42de85bb0b7e05cc29787f516b22d823faceed02ce05cc7ec88a90fea3fbc55747f58b8e024c04a8b1b1eda0f5c2578b6f09321fd2557cfd902ce05c40a88063155e2d9c58d80c31f2e3b2c0574f979fb23c12765ceed02ce3f6458d8ecb1fa92abe7768167037a3f6c7cb8115155d3f6e7ed8ecb1dda05c40a880b100c616f42df813f019203ec30e86df0c1e02bc7fec20d1ff7083c5c64fdb82ce400a454cfd91d963bb40b3817302e205440318b8b165e2dc40618093041a22a40578fd58c1a1bb430d9000915305cc05c80b10b7a16ec2df8f8311522eaa7c1c379176d3b2e7658173044e14bc5b08fd916e2049c58880b9016a02c42de85bb03a600d41aa8bb71eb714545d54ecb8a5e02c42de85bb0b7e3e0c5accb591d962d325acc52f1eb605c45ab8fdb024e2c440a8806301260834057860d0dda19dc5ac8fbf96ba14545b14b598a5e3d6c77680b90162018c2de85bb1cfa0d545ad82b505860f5c17c831316b13d6e2de85bb1eb53c1610a8b7283b702e405a80b10b7a16ec5c38e7d06aa2e1401a82b507ae3c140ed4f83844e02d405885bd0b7e3f540e94f3b86260bea794c4df03a93c7e24c83929ddb06f42978ae11fb22b8c0938b11017202c42de85bb0b7e2bdc28a8aef11530d54019813e8a5f06f405885bd0b7e14bc7fd8ffd151518e605885bb0b7e3b540e48f3b1635180e03186030d6a18ec0e48013000e3bb2297c63902ce05cc0a880b100c616ec2df852f1f7e084478f88a9165e045430186b50c763b540e48f3b16e1180e03186030c3e3ca278fc52f1f7e084431c816702a2018c06180bd151e3e0c7f18ab3163604440658ed51dde03ea454c52f0c7206f40b885690aba06fc12c85b91ffe402c45441cf9e3e073a805c639037a05c42b4855d037e09640b381730b8e11c423284af13193ffe2978639037a05c42b4855d037e09642de88a49f7f18e40b8816702a202c403185bd0b7e3dfc59080c3022a01ec2fd86fd0c2e3efa4cfcb291cfa2c9a297c16703ba400c31c81bd02e215a42ae81bf04b23ffc2979005133e3e34599499f82ce05cc2e385b91fae2dc45b98b6f095e175424c899ea013183c803c6df0cc5401658d8fd7162d400e06180c5165514be1088639024e2c440b3817302a2018c29786df0c3a198c1459001165e1754598500182a202c403185bd0b7e04547df4fff8c72049c588816702e605c40a880b100c616f42df8b211676030c08a8fd716ce14bc36f861d1f7f3efc07d463982ce05cc0b8815100c63ffc117863916422e2c0ee81c10186045459d8fd716ce024c5c68b8906fe126477bc0af1dee06127ffc1bd1ff62a2c05885bd0b7e3ff609f81bd02ce2b7406a814915593fee0de817315ea3e040b88ae70422059c56e80c302a2018c7fd80af0c121bf42fd8f83155a00f408d807b03ba3bcc56f4ffb8126023c5718ff99fc62a2a7c0c5bd0b760ddc1bd8aef1cfa2bb231cc16702e202c403185bd0b7616fc1178f7f1642030c08a807b0bf61bf430486170c72082c5b38ecb9faa07fa31cc17102ce2c8408a80c302e62e2c0a880630b7a16ec31c8ac1019603f41eb8b851cfa2e1c04a8377015d18e60588f808a5f082c0c980930c1e18e405781d10a5e3b2c5db4ff78b7216fc7c34ef9803202bc77c85ea9feb034c7f54ff380b639ea7f8c5d516293fbe1bf8eca9fd33fa458a4fd783363f5a7f6c06d02113fae0368177020d3fa61318b729fcb01b40698fe48ce31bb43384edb81a63b6a7f3c06d1fcb05a4083467d8cd219f27f1c0971f15015e02b8fe1833606d27efc6ff1fbb182c0574e57815e0e4c72b86089fb7030c7c28b189fb3026c7db4a97828a3bcc54b4fd78b7616fc0fec09b03f93e5e0888f969fab00c409f4fd3854a09627e8c03b007a2adc7798a889f9f05145494fcd828a2a2a7e5c0cf01f53f2613181ee9f8f11241cf8463085d3f162318a389d8b01bc7624fc39f52077c7e0c63f0ded3ea62b98fa89efb02642de85bf1ef92c4652e8f8516213ede2dd85bf1f6d3efe064813e8caf1c1432b4fbd8dbe19227cbc11b15b92c4652e85bb108e06f4588811b022a3e0c5564b11837a2b740888aaf9f062aca52ecb11155e29747c8c06b1e4d297652e8f911f2d3ee633b82fa9f2f04f42b4855d0b763e5c56c825305622be408a88469f2f2c4455780d31f2e3ef457e81dd1f713ef609e82431605181e34a86690c0d3eee16083029f732bec7dac05b01d93bce04b8ef2962316ec5818fb514ba01ac42382b115f2022408e833916213ede0d081fe9f6b2c0c2dd884702360ac457c4fb3908e03a449c4fb1892a12227d7caf50baa2bda7d5c5a51f43) (ReplayFast.packedGroup 6 0x16f42dd8b8703b639f41138b8507ae3d62795c6ed1e553cce08a8fca8c6b18d45d3837517593cb65c5817715cd2e5e30480ae95d713d40db497984c626e223ac5bd0b760ddc1bd8b871cfa2e12084c47502ea04242ffc5ff042608545ab45ff96c608445c6410988ea05a40848b310a5e3b3c58a410992f211d40ba85ff0a5e16f42dd810916c22e2c5898aeb16e2098c5cb837906fa3bb67968baa972f2bac5b881930a5e2c4c0488151017202c403185bd0b7602bc305860d0dfe1bb4322867703e614545d58e7d06aa2e8c15a82c309ca2d6679d8b9695d714bc589809102a202e405a80b100c616f42dd85bf03fe00d40c5819b06aa2d1c5d581dd007e0de44ca80af09be13943048ba30dfa18e2084c37f12f214bc0a880b90162018c2de85bb02122c4457e8aeb1e2e2c0478480af0a2a39f41aa860d1e922c2c15a82c30dda2c1c33b8f3a95d714bc0a880b9016a02c403185bb0b7e07fc7f18fd7006a062c5468afb011e00ec0ee80af132a182426f84e50dfa2c2c31cc5fb1f2904261bf897908ea05a40a880b50162018c2dd85bf012202bc30686ed0c6e2bac5ac8b19163640140ff81dd006218e4113810896b30dfc4bc815100c60244057860d0dda19dc5758b590c1e1b7c35986090dfa17ec23a81751dda3d342ea8f3308522db47f1814515413d365b38fe3028a2a62799c97902a211dc24c8b6f1fc63f5c0c0814515722a42776cb4d1fc63f3a769c5bd0b722d9c5b685d5085228ca5acc0b90162018c2de85bb0b7e0cf41aa8035056a0b0c0ff8b69169a2d647b64aeb92f22baa5acc4e51e752bae05880b90b7a16ec23a817502d20dfc0a88063012202bc30586ff0d0a183c36f866315d60d5415a8e7d0c1a1bb433b8b5916322cac59383171e652d6623a85bb0b7a05d41bf815100c60244057860b0dfe1a1430786df0cc62bac73e86090dfa1a345ac85d504c60a225accb89170a126457cc31707192bae048837f02a208c45c3842915b314541a242318b7a16bc2dc85bb0b7e175413189c1051a273c21484270846144c2878b5d148e08a611882291c9d185e2de85bb0b7e185c5904a8f8a2a26fa4bcc47502d2400a30bcb2904c6145421489be88eb17fc23a852f02a202c403185bb0b7e2b645708af5012225e47c0861715c607fc01a819b15be077457b8213151e265405e8ff8951f02e405a84df09ca0c2c57649959da6072a30bc47515ee11d4570820b0bfe2bd47c0852f15b202440a880630b7a16e42dd861715de10a428a8a350baa2b9c7a68add018602bc30586ff0d0a0d1230bc9790a5e2b6404880b90162018c2de85bb1cfa0d54576803300460ad416184e515d6010418982fb0ce619d437e86ff0cda17ac16c8019076203340778aac8bff11d429785690aba16e42dd85bf02f205dc12c8ae715b22b842ff81dd15be3f5c571826315ee185c0e289810a5a25fa30bc47502ee2b842ff852f15b205e457381dd15be3f5c571826312f20244108816d15ba030c0a880630b7216fc5478617132a272a547caf70b7a15942ae85bb0b7e07cc4e4864509e61bfc73e860b15de0de4057499582ee11d457085ff15ee14bc56c817915ce077456f8fd715c60244108816d15ba030c0a880b90162018c2de85bb0a2a14cc57780af1cfa0d543068af115da0ad437683171f71185e2de85650aba16ec57b84f30a2a39f457745ff88ea05dc57089790a5e2b64048817915ce08440b68add0186054403185bd0b76185c0e58af709ca2bb473e8aef06f202bc30586ff0c8a17fc57182630a2a07ca4bcc0b10b7616fc0c5819303fe2b8a30bc17708ea05b456e80c30a5e2b640488ae102f22b9c108815100c618ec35a8611015e18dc37686610c8e17fc571819304c60a240f9853315ed17fe297817715b205b456e8fe31f9911d60a880630ad2157407b85ff0c2e3eec13d8211045e096457c8b5908ea02f44bc816d0c722a3c31b8fe30dda2c6c3308b4a92f309ec07b852f02f63e4c067822f042202c403185bb0b7e25e413189950392062c0c681ff1dd926560a885bd0c7618dc35a86ed0c3e1984081828b08d211c40c3899488eb08bc57c8b59019e0244108827b01ee14bc0a880631fe205ec7c98fdb031a072431d86370d6a1bb4308861f0cc202bc081847505153fc60a8822f04222be45ac809100c605b431c863b0d6a18440578b31133f16f42dd837906fa267a7c9c27b0a5e3ffc0bd4f71a01202ba5acc2110a5e05440588b591f2618dc37686611fe20a2a57cc52f1ee22be41588b029ee30774117821102a216e42df80912002400c802819304c6260414386630dbe3dc4598500183ba08bc0b68fdb1fff0ac45bf4fdb92f2098c1588fd596ca3f5c59b49798b7a16fc4bc897a9f773eec2ff8b2105622dd27ddc0f70bfe3d341528b1e9f2f05b40bc8b209f2b0c14186807e8dd31c1437485529d9712541c94b59962605b457c49798b7216fc4c0847112f1185e2ff8b1905622d522ffc6170bfe18c61528b548bff05e408a80c302a20a945bf8b59166e2ae42ff86ed0c62061424c8b7a96b314bc54b8b029573018c0ee803f00f5185e08a80c30a5e05440318ab916b22c147e58617028a1bf44548a990bf601f4779803f16752d660a88ab916b2045406180b100c616ec2df82110c0607740fd8ecb1f96186c0a286ed0cc2))) (q (q (ReplayFast.packedGroup 6 0x2cc255dc1db02860514561837306f23d5c55d4acd861a0c0a561c61d06da2ed254dcf6d06f22dca096c12d02f204247ec8a9b155b3c145664a9b825a05dc0ed852f02123f6478b815100c616f42dd80af0c12182c37e86ff0c5e189c322868502f6267c73e8a9b16623e5c5948a9f867e3e0254dc17702a216f42dc8143028a2a6c08a8489092a061254dd00d1559267e5938143028a2b147ba8a9e82f714bc0848fd91e2e054403180af0c1a1bb430d81db016a2dac58d8ae3022a3f2c1138fa6825b2a6c29781091fb23c5c0ed8aa702a2018c287899f02f63b0c10780af0c1a1bb430d85bd0b7610a40968e7d1652050c0a28abb958e3dd4550412d825a04bc0a885c70b7216fc5938aed1646118c23884af1385267e0ed899f154f16f42dd8fef17463e0c23a499f82123f640ed850f02ea185c106852f1e2e054403180af0c1e1b7c331899f15372cbc0a1814515aa3dd4553499f8c2e083413184290c3a1754144461d8b7a16ec76446178b7a16ec5c28b8b1cfa10a45c3450f9eda10a45b841db8a5e04247ec8f1702a2018c7dc81db162a2c0430b820f015d076e28781091fb216f42dd85bf03b618744df899f02f22d9c5c68abb151714545c3499f8b7a2b740ed85bb0b7e18744df85b913822b0c297817b1d8614b44de8a9b09fa033c4d4831715e1187656e8ac31f7204b44cf81790c3a2a2a56ecac30a1e04247ec85bd0b7605f40b58fb116ce2e3455d8ae707ae2e1c28a842914252b367fd8b668c3b04247ec852f02a202e405880630b7a16ec0bd8ec3041e2c6c5718b7107ae10a45918b6d0c3a0d5436f82b5058619e417c831316d12b0e2878fb90a5e04247ec8f1702a2018c07b81751e5a2d9c5c6820f015e182c37f868515763cbc5c34abb8a5e04247ec8f171f720544031850f171a2d9c10780af017202d405885bd0b762aa61aa8f2905862e0a0edc50f0a5e04247ec8f1700c616f42dd812f02562a6c0be816902d63ec45738b67171a0f5c1078a130a2a076a54dc99f02f2267c761817502123f642de85b90b762a2c1078ae316e20f5c5098535142d2a2e4cf817502120a947dc852f1fb23c5c0a88063015e1834376861b163e2b9459183d716fd267e2878b21028605145608f751531143e7dc852f02123f6478b815100c63c14057860b0c1e1bfc36f86270d66185c287816902da267c23ccf170b7a16e42df8479138204cc0678fae88f33fa41318ae316e217541eb8478933f14bc0848fd91e2e3ee40a880631e0a02bc30b850f02da05a4097899f15362a2c05c80b10b8e16f42dd80a7004601641aa835e951716e42df8fdb15523cec5454ab38baa0a3254dc5b90b7e027c0a38fdb15ae3cec556499f821214bc7ec8f171f7205440318f05015e185c2878187016a04242978fd91e2e3ee40a88f052002267c1868319062e2ec45c983c3082d267e29781091fb23c5c7dc815100c63c14057860f0dbe198c30686ed0cee02d47f884df05120bf4238899e8c2f3ee4084852f017202d405885bd0b763f3c1aa8f2905862c1a287c52f02123f6478b8fb902a2018c78280af0c161bfc31380b50162143c30b8f631522098c8008133019a2b0c02c80a695232c6c0a18aba8c2f143c29781091fb23c5c7dc815100c63c14057860b0dfe191431380b10c2e098c8058133159a005454d80a720120c5c55246178a5e04247ec8f171f7205440318f05015e182437e868d0bf62dbc58d8317028a2a547798b33007e0e340c0807c8a1f14bc0848fd91e2e3ee40a880631e0a02bc30586ff0c8a04bc8058acd0a1e00fc7e88f751521143e29781091fb23c5c7dc815100c63c1405786090dfa17ec2e38617092a12bc0bb8af90a1e2cac56e8ab3062e044403e450f8286143c5564af98b8e185c2578177092a04247ec852f1e2e3c147dc815100c602bc30586ff0c8a04bc8058acd0c121bf4346900d0a1e2be4595450f8a5e04247ec8f171f7205440318f05015e182437e862f022a0612119c50f0a2608ca30bc5bd0b72122430b500d9eea2a2a591c063022a03f2566c14516362c5c0c7820103dd185e297812f04f605ec30b8143028a2c8c2dc85bf159a2b5c56a84990baa270a591c0d301da2a6e0848fd91e0a3ee42978f1702a202d402e805520022a6a30bc1091fb23c1413d8fb90a5e3c5c0a880b9016a02c42de85bb16622c6c59790010c2e2c8c1618354a017042429780b503323bcc0ea8f6300b613d40dd50098a5e04247ec8f171f7205440318f05015e183c36f86630c1a1bb433b80b51ffd400603180af0c1e1b7c331860d0dda19dc18982b71fff0bec7fcc4df1fe3076411382869fb72b540a38aa69f9f04247ec852f1f9b2c447ddcf0916290d1e28a83469e0b08347824f298c1a1bb433b82b5006a018c1898f2905f53ee61be836f1769267e03185bd0b720bec15d8489133d395e24c8e568ce73aac3394fb19f2e2e2c0b58b2e9f2b3ec41c94f939ebe1a427c0c51506850cfe1068263002a005c099833f03e53d0601a81d29e770f5c2ea89b696b3018c7a043d986f20f624cfc0b90162018c2de85bb175639f41aa8ba3056a0b0c5ac43d98b7a16ec4cf837f1e7508ce119822b1c9d0f4e2ea80cf08521444286813308ee11e4130845107b20f4c7274f3b86fa05b477644759cfa2eaa0edc15108ea02bc30686ed0cee) (ReplayFast.packedGroup 6 0x3fbc03180af0c1e1b7c33186090dfa1a3403785bb0b7a39f45d38bb50a6a0a341138a8b1d93137c0ec4a8b80c626ce057860d0dda19dc30486fd0d1a2a2a2f7c5ef1366272e06180c517120aa459549b39fde02440af84270bde2e341078063015e183437686370c121bf4346855d0b7616f40f78e7d0aca13cc2e385b90b7e26cc5bc812f13963b24289cb8505522c9c25785129d930c5c2728f1f16ae0aa458c4b798b7616f473e853515872e141528b76936726cc5cf46318c622d5a4dbc227053926ce107810900c616e42df8b5f1712064c272829d044e07422f7c55d0b7616f40f78e7d0aca13cc213815f012216e42df8263041a26cc2ea89cb0bde031476445ef8baa3fbc03180af0c12183c37e86df0d1a198c14685d50b7216fc2dd855d0b7a39f42b284f313963fbc2f784e5136e2d7a2f7c5b90b7e17bc5ad49b78b7216fc18b8b79072526ce5618b63041a15742dd85bd1cfa15942798fef00c602bc304860f0dfa1b7c34686630b7616f473e8ba71fde26cc5da8535862e14d24d9c5b90b7e272c14685ef838a22ba29ac4650719109e2dd8fef02be024408485b90b7e109c5c685ef1fb2143c5b3829d0fb6089c1248ae3019e0f5c7ac812f136614d44db45ef8bde07bc2dd809d1f113b265af84e5173d2e367618b8c8bdf109c2dd85bd03de39f47f7815f0122018c5b98b4d16ce084c3ed85ef0c3604242dc85bf053a089c77a8ae31eee2d925bcc463136d109e3ed84271fb2143c523cfd916de0c5c7f7809102be018c7828aa08fb702f4062863996de3f8c55244278b7607bc04e85bf084e07ec2ea8fef0122057c13d85ff00c602bc30886b50dc2143c5a684e50a7d109e04e85bb0b7e07ec5b94423815e1844118c6b50dc214fa0f7c429175203145d68423084e3fbc0af80910212018c2dc85bf046218e45b6820f015e182c306860f0dfe1bb436f86450c36198c0f7806f0fb62e1c14e822704920aa457c8f3316511f6e5d685b90b7e098c2ea87db0175270e5d485c70b7216fc2578b290a2712644e141ef83de08a65bc8b8683df2d740c9820f148e057c04885af04c617540f781f3051a14a428982288c73018c2dd85bf01363edc0ff8b5d004e00d40c5819b04262d0405781dd007e18244ca86fd09be18e47a5423188522ea40628bad1fde057c0488063016e0e1c1758ec916da083c057860f0dbe198c118861716f30a945bc423188522eb4107815f04c6175414682271f4e057c10782309d9302dc0598429175a3fbc0af80910212018c2dc85bb0b7e3edc0ff8b5d0062062c0cd8213168202bc0ee860d0dda18dc0e48227020a0a7457c822f170d2b761b6806305762b72755c06315bb0c5c17d4abb854a2dfa550c0af1d561822096c0630b7616fc7db81ff16c2066c108812d168d2a6e05d82a51d8d2a2e1b880c50a5f018c18b839308c60bf20edc5c706c905ee0598143028a2b1c7668aa0825b02bc0ee803f0c1a3d7c03f41098a5e04b40628b0f025a03142de85bb0b7e05ec0b5816d03b63d5c54d810915162e2c5d58bb704c62a3a545c109153604b406281db1eae05ec0b585bd0b7216ec2df8abb137e270456e85d515152b760968ac3818a2ed255dc17b02d604b4062810904c62e22084c109025a0314553cfd916dd2a6e0ed812d018a3d5c5d4817b085204b4062816d1765267e5db83d715ed22a62de85b916ce2b8c5b88b7307ae175450b41db82f605b40b4816b025a03140848fd916de2bc45c48263176a2ecc2dc85bf1e7505ee801812d8a5e16f42dd81db025a2c2c73e8fce825b076c29781091fb23c5c0a88063025a05ec0b4816b02da0f6455380af0c16183c37f86df0c4e191434286b30b7616f44548e7d133e220454d80cf0266098c56e488195ee22045c6499f8b7a16bc2dc85bb148a2d9c7b68ae316e22dcc2ea83d3146922a65768b6b170a22060678263026505ee55d8179025a076c2de85b90b7616fc0bd8881115239f47c78263138226fc2998ac291532e9c31a83731ead22060bd810903b62aec0bc83d902ee04b42978fd91e2e054403185bd0b7602bc304860b0dfa1bfc2fd86270c8a1a14440899f1cfa2a6c067813304c62c845c388a9022a0d1c004807c95372b9c577833f068d05ee08481db157605e41ec81771fb22a6c0bd4abb82123f6455d83d91d86083c72fc2a516c92aee08481db154e04b42978fd91e2e054403180af15760a940ba8ec31d92397c58f85bb0b7a39f429781091fb23c5c0a88063015e182c37f86850c121bf42fd812d15ca0454767834716f13b3e05c80b500c60ad40048303061a01f2764c1db16ed397e0848bb19fb22d9255dc60f0dbe1acc30586ff0d0a3c5c55d4b9386823db255dc1510b7a16ec309888115762e145c1ce7d15bb2b645c34abb8b7a16e42dd85bf04c6267c4e089bf1cfa17547ad48819d9e2cc2309c5bd0b722d9c58d8b7116e6175423b8181110108ce30980ae825b076c29781091fb23c5c0a880b9016a02c403185bd0b7604b40b4816b02da185c1ec850f154e02bc305860f0dfe1b7c31386450d0a198c55d8e7d15ba2be413185af089a2a7c5d58a47084e175472f823305192be657a842915dd2b765db84290c392aee7ec850f04c616f42dd8ba7174610a42ea8b9b051a0d541138f4087b33ff47ec8f0516cd04b60968abb07b2)) (q (ReplayFast.packedGroup 6 0xf4c58c810b15c12b7e30486fd0d1a0dac1c74ac38c161bfc342836b02f602441a0861c952740140c08392952305ec2de85b90b7e2e8c5ad8ba70baa27041318b6b1fae2cfc0ee88ba939b07ec5b5499f82ba02440318009067e01fc5b581dd1fae2cfa096c17b0122018c2de85650aba16e4175836f062e04b42ff84f3139a2e2c5ab8b8d02be13940578a330c12183437e86ed0d1a19dc1c98469133d27362ff836f0122018c0ae88ae93972d347f18a92938b175451949798b8e12bc0bd85bd0b7e2edc5988105093225e24cfc2eb05f20bf415a82bb0b463d2c5d6412d862e0dbc175817b0122018c2de85650aba16e40968b8b16ae057c5c685ff09e613940578a330c12183437e86ed0d1a19dc1c9846905f911e633a86ff0d0a0d020f7ca991fc62d9a096c31706de0244084806302ba17fc057860b0dfe189c4e2812d021602dc0bd810903dd04b6048815d00c602bc30786df0d66182c37f8627016605ec09385bb0b7e11e44cf812d1fae07fc1eb8adf03163bd457049c58c1a1bb433b860b0dfe189c30486fd0d1a17ec0ae831706de05ec048810900c60be417e8009002a01f40998263071a041424a818109ca062458c410b816e15a42ae810b056209424dbcfe306c926b605b81ef820e057405980910b7616fc01880c901a607fc0998263152105ee0bd89cb03dd08a60578f2101f907be0f785bd0b72042411484928e1f049c2dc85bf02a63d445908249053918c61548b888b4716f42dd848f813a0d52114c17b03de0e14561817b1d9205ec0f78383045226dc318817b03de2e34247820f062e0dac05b84610122018c2dc85bb0b7e0aec28a89cf135a2de44e484e30a06141c4e281d5139a15d40c58ead03e63d1c38786470dfa1c44376868d0dde19dc1c985a307da0be25bcc5bf0b760c5c27e89ac936f0dac048817b03de2e34247820f00c604c405786090dfa1a343fa463182f607bc2478383136e08a40f7855d070a1594279817b171a16ec2df85151392139431849b782f607bc5c6848f041e0e0c1b580910212018c2dc85bf026202bc30686ed0cee18dc318819309ca2b740e889b7170d123e0bd848f1fb2397c5b3448f82f607bc5c6838306d602cc04880631dfa3cbc2478fe316ce2d34154821316f23dcc2f94f2f8b8e027c1b24efd8b7616fc5cac1fb16d9123e7738a9482f707bc084817b018a123c32f4b278cf62c9a552c22f135714544bf465f88c23d122f7c385173d123e0f7817b018602f40628aa5012e18e4131810900e616f42b2855d0b7216fc175865f091e22b42f78bb509e62cac5af8359094e13945ca833b135522b603780ba8cbf07bc1c1865e8bdf2ea45da85150bdd197e0bd80c5017a02ac054815d00c602dc5da8ba9154a0aec7f18b6f04c614542f78a9f0dfe19d432f8fff0b7616fc03b88ac953f189c3228685153d17be17585650aba16ec2df85ef16bd2e5618c8313172905ee2de81ef0b72042477e817a9e530c741c641c9813a16f42dd8355005202ea0bdc1ef021216f42dc817b06d6124a0bdc1c9041a05740f780910212018c2de85b9015e182c37f86270c8a1a140bd8f2f153e3ca2797c17b03de04242de85b91d9b3b2c249442782ba02442134ecb870a2e9a0bdc1ef021216f42dc849303920834048815d00c602bc30586ff0c4e19143428ecd153e2ea418b809102ba018c05786090dfa1a340bd8b291d9639e254fc15d01222a7a766c1c9041a02440ae8063015e182437e868d03de2ed43fac5bd0b723cea0e4c1ef039216f42dc81091df907260f781090fea072410a815d03de024408480630b7a16e405786090dfa1a347978fd91d9a3d067ec85bd0b723d027abc1091e693d065b78f3b862e3e52797c1c903de3b9c7674f299d6e2e6a77ac06309ca07744ca4ecf842a02440ae8063015e18343768677021216f42dc8b6d169a2de4766ceb716d52de62728add16dd07260f7810903921fd633d863483932dcc04d8fb704f617fc0ae809100c602bc082c60d0dda18dc5b9809b1f6e2d8c13d85ff0212018c2dd85bf0fea07740c681ff0392009c0188227045e041457b4513845e180a213c0cf045e3d620f7c1ef084e144c3ed8abb17151f6e5bc809102ba16ec2de8e7d1d9a2edc5d1837d041e018c05786090dfa1a341c78bb28a2707bc5db85bb0b7a109c73e8ba306fa02445b887db0a262e2c0ae8ece9d9b16ec2de8e7d1d9a2e8a767c5bb0b7a39f45d1809d025a3b3618b8bb2884f07bc2138b79818a2eca42acb61176e15942ae85bb0b7e2e8c2f7c4f30a6b13944e4442783de2eac2138b8b03de2aea289c0910212018c2dc85bb0b7e026c7db8b6103fe0a74109818b0336089c5a381dd039218ec35a8611015e054c1548b2e884f07bc5db83790122018c0ae8215015e182c37f86270c8a1a142138fd9153e2dc2213c1ef176e0de4048815d00c60854057860b0dfe19145b08ee716e21454131819303e507be0f784270bde14d44e58fef0122057c21381ef0bde14d45c6820f00c602bc30486fd0d1a04bc76485bb0b7a39f42e385b90b7e2de442a85129d932e245bdc2a516f522be05786090dfa1a3442ac317071d14d60af809104c614d40628bb50baa16e42df88af00ea215229ac20d1fde018c05786110d6a1b8430786df0cc601bc29a85d5051a089c764853e8a6b) (ReplayFast.packedGroup 6 0xf644cf8b8b0cf62e124cfcfd902f604242de85b9092618be2de85bb0b7e2e8c5b88bb71cfa098c5478baa87b30244031810513520f64057860b0dfe1a147ec817b0b7a16ec4cf862e93530cfc0828fd902f60244084806313522ab4057860b0dfe1a144de8b67171a0d1c0e48b86937b182c37f8685020a3f6408485bd0b72124c3edc17b01222edc5b887db068e2eaa4d4c33f020a3f64037817b0122018c2de85bb155a02bc30586ff0d0a267c5b38b8d068e2e1c04e8aa8933f0cfc0828fd900de05ec09381090b7a16e42df80bb0f9620442ea8fe89103025c04e8364867f04147ec81090b7216fc19f827b05520a74152870f044e0924761809100c62d9410780af0c1a1bb430d8ae51f96045458f434785760d1a322c105054a2ec223ac5bd0b7216fc4e089b908d226c219fc33f08ea05741818385170911d619f81051fb22ab40bd809100c616f42dd80af0c161bfc34284750c5f2d9c5c28b83171911d60828fd9155a024403180af0c1e1b7c359833f02f604242de85b90b7616fc51a84750c3a098c4df89c10a2a14b44de84f117460e0c5cd461d96e20e145b544759fb216f42dc85bf0baa270423b8263092a12640c48b1a867f0414084847502ba056c19f8ae688eb04147ec8aad02f6024403180af08ea182c37f86850c3a2e2c1c18b8705760d0230ec1051fb22ab40488063015e183c36f86630c1a1bb433b860b0dfe189c23a806f02f618441318133002a3fe475546119fb22dc430486fd0d1a3d0223ac317020a05ec048810900c602bc30686ed0cee11d45c68611067f0cfc5ba46118b7a16e42dd8ae707ae284c17e852d142d11d60488063015e182c37f8627062e0414037817b0b7a16e42df847504c6270480089a9026617545cc80c9019a2b5c02e82e101dd11d65238104867f01bc12181d300620432181c15d02be2e2a082c109020a0c0c19f8ec31fde0df47a2433f86d60dbc79a888086070c0c5bd81048607041408482a9067e11d40a98b27060511d619f81051d860a945aa8109054a11d433d8b7688eb11e408485b90b7e0a7411382a90b8e12bc23a8aba88f30a941548b1e88eb02440318213015e182437e868d0c5e05ec2de85b90b7612645168a29030a14b40e780791e3d0cfe08282a505520cfc0a98b1e867f041476182a516aa04242dc81050b7e0a7411382a505520244031821309ca073c0ee8b1f152e2cda0e7c1cf015d0c0e0af8153165d04b61058ed4820b04b45c4817b021216f42dc810506d6124c2de85bb1fde2edc1be837908ea2b0a082c105025a3d5c0bd85bd0aca15742dd85bf01660e141c18bb50bde2d7c5d484f309ca28c428a81fb1d9d04160968b5f025a0cfc2ff847905d604145d9807102f604242de85b90c2104160ae809100c602bc30586ff0d0a1914313817b020a0c0c30e4479825a05ec2de85650aba16e42df84f315862ed427289bd1466098c2ea8ee716e10cfe096817b0b7a16e42dd85bf01662ecc5da85d51382098c0fd8b6e86070cfc1a0412d825a0c0c1b58f5686070c0c5ab812d021216f42dc8479092525e6346839288f305ec048838507062e145c68b8709ca0aec23c8adc8feb1bfc342430386060f4e1b7837306da1872181c12d021216f42dc830309250d1604d80ba86070574096809100c60e142ff80af0c121bf434683030fea2d6a181c09102ba018c057860b0dfe1a141c18385016605ec2dd85bf06060c5c7658b9b068a14544e643038122057403180af0c161bfc34286450c4e182437e85fb0aba15941c284f3070602dc0bd83031736267c1a043038122057403180af0c161bfc313817b021216f42df830304c604cc4de80c9019e13940838af6860702440ae8063015e18343768677020a3b3c2728fd716b22b740ee8b40825b05ec04880630b7a16ec09683d311020c0c5c58b57170a057c0388e7d170e17fc05786090c161bf437f85fb0d0a0d0415a8acd152122062de85bb06e20db4776430387a604b40bd81090b7a16e42ff8ac300e20c0c5b08b630c23175440880ba860716ec2de8e7d0122057403180af0c161bfc342817b0b7216fc4bc83030c22098c4e08a4302ba02440bd860b0dfe189c1318133019201c408481071101184630586ff0d0a05ec048861086070c3403882b5060525e62dd85bd1cfa182c37f868502f602442dc85bf15262b6413189c112f2290e1a38a4292f325e456fc2b117012b6630586ff0d0a05ec0488ee717252a4e30586ff0c4e182437e868d0bf605740bd809100c6002400a807d00fe04cc0ee82631faa0ac45494ac38b7a16e42df8ba3174e17544e082631dce2daa1e9c12d02f6024403185bd0b7602cc1b583d317162e140af8e7d170e17fc5c680af0c161bfc3428f8b15b22d9a548c5bb0b7a39f403185c7001201fc0ee8b3b1de60d921e9c36b025a05ec04880630b7a16e42dd85bf02ba17fc057860b0dfe1a145488e7d146a0f4c3088263068e2704521c5d5175518462e38341136e3db21e9c12d00c605ec1b5809102ba17fc0578a351522042430586ff0c4e183c36f86b30b7616f473e83d315be0c3430886b50dc218343768637016e0ad400a801702660c1c26f81d1050214fa51ac60b0dfe1914313815d01221874082833f15850f4e0ae836b012216f42d785b90b76290c5b08b5d16c6175451a84770932)))) (q (q (q (ReplayFast.packedGroup 6 0x14c04541098c161bfc313810916cd0cfe0608edf152905060a0820d04162d5a0a0c70f16cd042621489ac820b042476c8141067e04242dc85bf053a08fc0828b0286ab3fdc1528254867f050408281090ad215742dc85bf053a0a947cc8254856b26a457b4141820a2c4408480630b7a16ec2df82b5160a3e6c5c6809902823dfc01980d51582044419f8093041e14545c38e7d06aa2e141b583830c8a2e245c5831702c63b4219fc479056b042419f82b51fb23b64297809d11590ad619f8105021216f42dd85bf056a0f6404e8e7d06aa2c2c019814087b3042476c8ee70a5d0ad619f81090b7a16e4249855d0aca0bac27985ff067e041408480630b7a16e42dd83d90bd20cf404e835500660ad41618ebb160e2c545898f4906260df42ea82fb105619dc376860d0c8a02ba2f4c1090bd23b642f945e9820a0f642ff81091db203141758635020a2c5457e8b0d09ca05ea297c1051f990cfe0828b110b7a16ec297861b07b217a47ec8f050c622ed45b78515067d18c605b8fd90be606f42de85bf016604240a080310192186c1b581d3044e19145d98af116de0f5c0498f588be7041458745e9820a14bc30d83d9016604242de85bb0b7e17fc2f48b0f037a050401880c901aa07fc7aa86450be5186e0598105162204242de85bb0b7e2ed41c18b0f1752050428a803103fe2dba2f4c55d0aca0bac279852f020a16e45da8b0f16be2ecc27281bd0baa2bc41eb8a228a5f0dac05b80b3020a042403185bd0b7616fc062852f0c620f6430d8fd91e0a17a40de81410062032406a81d50cbe0cf473e8f6d15da2b140498111015e074c30682271e55197e27883868c370414297863107b217fc30d46318166041458881091d9619ec1c186310a2a2e6a30dc0c506d602cc08480630b7a16ec2df85e9037a050401880c901aa07fc2f9833d1cfa3db45ad8aed158a024c11781111e3917ce1b581051622018c2f98093015e1834376861b0cbe14545ae8aef133e2b1a32fc06315ee2b5c4cf8b628be70dac059806300e617cc5a68ae3012a08bc0578f211ecd17a60598105162216f42dd85bf16162c5473e81fb1e1114be05b80b3020a2c4408485bd0b7616fc2f481bd028200c406a81ff1e0a197c0ea84df0a5e0e0c4d98317018a0dac059806302f617cc5778ac7012600f40888ed08a5f17a40de865f016e16f42df80b30212050401881d503a6089c26f85bb03fe3c1418b80c506d6041403183d9115204141ec85bf0b7602cc2de81090bd2050401881ff1e0a035406481bd018a0dac0318803012602bc304860d0dfa1bb434686770c3614bc57a8f6515a9200e2df85bb016616f408485e9028200c40ff8f05018a0dac08283d9037a16e45b98b7115c617541eb88031515197e2df85bb016616f40848141006207fc06a80c9037a041458885690aba096432f8383115e26ce0b08af715de26a628a8ae2915f3c14062836b020a2c4403188af0fb6024c057860d0dda186c7df806309ca2bdc56b899f845e3d92457c2eb0aba159427980c506d602cc03185b902f62eb45ae85f315de2b1c0c98093115d197e0de85690aba09642df85bb016616f40848141006207fc78280d501920c5c062836b020a018c1ec899f0cbe22a645480931541267e08283d905d615742b284f31e0a018c2dc8bb716e22d8457a8ad5012613940c988af845e044478d89a68cbf3c1406280630cbe1f6c04988ae8fb72dcc2728b4c8cbf0bac2ae856509e63c1406280630cbe024c4d9465f8b722dcc5a68ae30baa08bc4d345e9862e03141b581051622018c58a82150bd23f6478b8f090706197a2f4c105162a085418b82eb018a0dac58885bd0aca15742dc84f315fa13942f48f0907062c4c3ed89c48bd304140318fd71fc62bec54681dd0bd11f6e0828b1515fa1394175855d0aca13cc10a80c506d6018c2dc83d91626175441589b28e1f08445a6465f87b22a82322c1050212031476c8b0e8c733bec2fd4479820a04242de85bb0b7e2c145b3809908f118c608281090b7a16ec2df8b0b08f22daa2f9c105021216f42dd85bf161a2db423ccf3102810f660b0816515ea06f4589417b80c602542f98adc820b05ec08280c308f10f4e5ab8b8d0b7a15942ae85bb09e62e142728a3082f7041406280bd02f616f42df8b890c72098c455810502f616f42df807510a10cfe5cf8e7d175107262ea84e51465041608481051fb20cfc1b583d307b218c45c68379039118c67f7817b0212197c31743d987a60dac1ba81c983922ea219fc10502120cfc1ec815d0c621c3a1ecc33f020a3f64048810900c616e42df83d905520a7411382491d862dbc10780af0c1a1bb430d806316563ccc57843d987b20cfc0828fd902f617bc5c4899f16de18445da45ef8bde2dbc5da8b890c5e18462de85b90b7e098c2ea89c087b30cfc5bd833f020a3f6404880630c222ab40578b8907b226f2308c33f020a3f6404880630c8a2ab40578b890c161bfc342833f020a3f640bd80910c221f6c1c18bb5068e2ea2322c33f17120f6619f817b0b7a16e42df83d904c627042ea8bb487b30cfc5538104867f041408485bd0b720cfc1ec815d0e1e0aa4249830287b30f6419f8645054a3d5c5bf464587b2191408482a9067e05ec2e385bd0b76118425784751536202c0f6876887b30cfc08281091352) (ReplayFast.packedGroup 6 0x21c19c80f6856b3b8c59842619fb20f6458d41ef80863f6478b814103920574556806f03de098c0848261070a0ad419884f100460c12130c5bb0b7e18d405780690fa614545d341098c1e1b7c331826302ba01bc5a58ff1044e042401081d283df3f64556806f16e62dbc1bc81ef16d6143c27881d483df16f42dc8069015e182437e868d1f2a3f64037830d061e021c0298b68839305747ec8aad020a16ec2df8a8514d20de428a82630fa62a7c37f860b021602ba0a0c0431fb23c5c03781050b7a16ec181814114e22e1c5b38b2117160ddc2148b8d155a145440482eb170a0d1c34286ff0c1602bc05f8edf153105060218fd9028217bc5b64141808609841818fd91e2e07fc0f781c9165e031c1b6814083df2ecc0f78b6e8283171c2578f050b7616fc0a081c9176e2dc41318515031e1f4c212cf6f03e507262e384af0b7a16e421481ef16e6072458d41418b7a16fc5998b47162e098c214814087a705dc33d438780d6014404341fb8856109472741db9e4e3d8a084c4fd010d020e30780ae808716ec2df81090162010c0fd85e8808704240418043020a076c53841ff80a20cd2041c043021202c408285690aba16ec2df85ff070e29dc5ae808304b22bbc11783d316da143c0ff43d396ba019c5d6809102a216e42dd85bf04c6064c4c0897f0baa14cc2968bab03a205b431d86b5067e3e721c3c5bf021216ec05881fb021215a42ae808304b2010c28881db816a076c02682b484c304145428e55150229843088a691fc6051452641ef8852184430641c98baa126451640f789621222041c1090b7602d405885bf02d203dc7f181ff0042020c0828a4d028a29820a0c499137103de08481770b8e05a425780b50ba6041472a8a8114d2098c23a4043812204240a88f3d0c6a17fc0a08b8716ae2e345c28aaf0576139407b8ae7019e072428a8b6703de3f5c59d8043003217ac37f860b0cea02bc79b80bf1f6107262ae8b57171a2e14272856509e616ec2df838681ef2e3407b81691e5a2c8421483d30a2a3d320a0c55d0212159427980b10ad216ec2df814116ba2eb47a581c904b22bbc117897d04c62e520e4cba90b8e16e40b48177165212bc5d584990baa28f20a0c1090bfe15742b284f30c6a3cf404881510ad2050412c81c902da076c04f8fe308f2098429a8613139514d6117853504c62b8a130c5bb0b7e098413189aa8a23041453482630b5d11e62ae856509e618d404881050b8e16fc5428b6315ee2ed45d38b311fd208bc06780c712fa3d641798977066e0d7a0e4c1410b8e14444db84788283042405885bb0b7e05a40bb81c90c3a050423cc47916e1143e0138021056b0cc40434141828207fa0e4c55d0aca13cc08285bd0b72299c5428a751caa0724540410982123f8c0ed4141804e04c60108082821315942ae85bb0b7e04242f4815d06062e1c5ab8b67171a19ec28a84f3170a0f4c27281311391042678b85bd0b7204242f4850f0c360ad45c38b8d0a2a2dd4158814109260bae17586170c4d05061c28140856b15a42ae82590b7a16e42df8263056a2d745778bad045e26042ea8eb717550ad613182eb0ad2157412c85bd0b7616fc318862f0c8a26fc15a8515045e2d8a322c2eb0c6216f42dc84930c8918be175838502821914317861115bd19162148af9045e2d82318c2630b7a16e42dd85bf12f625fc21485151d9a2eda30dc50f0bd215742b285bb0b7e13cc318861b170d18c62ae856509e6143c2f48569021209642df82630c622d745778bad1e9608bc4be46318a1e17a42b4855d0212096428886311e6914d62dd85bf045e2bb457b82b50a6918c613186310b5d184e5af8613163118c605b85f38b8e174e1b2835f009a39622d7c1050b7616fc5338a59154a2a12288c2630ad2157412c861d0c6210a42f98bb68a1f17a42b4855d021209642de85b916ce2db45a68ae316e608bc13082eb1d6e16f42dc8b710a1e17544cc426196e629142de85650aba16bc2dc85bb0b7e2dac27987db12fa265c4d389a504c210ac21285d30a22143472746318b7a16fc4bd89b10562214407c8ae4821304242f4462797162c842e385bd0b7612bc5c48499145118365db85c70c19187613185b90b7616fc30e8515139e175442a461d8b8e2edc214860d895e18345da45e99f762972084c1090a5e17a230dcb57170a2e342728515070f0f4c09789c882830e1c1758141170e17be5d58bad04c617544e141418b8e12bc1b581410bde2e2c5b08bb7165e2ecc0338613818e3f7c54f45ef8b7a16ec21485ef0c1a2c845c684990a2a28a2306c5bd0b7e098c30889b909322cc22f9c51510a917a608285bd0aca15742dd85bf14ce29c453b8a8504c614544df8e550cf613cc29a8a748a5f01b4083801f01050cfe5d480c71651042e0828a61018e29ea084c06d02823c5c0828a6916da2d340338b7306f20424085833f0b7a16e430786df0d663d4c5b68b7306f22c045b385d5085211dc24a8e64867f02bc19f8b6e88f32dcc2b2855d16d613cc3ed8ed282132db45b98379169a019c58081411e2e2c6c08484790b7a16e4249860f0dbe1acc5b9837916e210a4309410996362db45b98379169a019c0a0810908f302bc1ecc0c716dd04265b98379169a019c0828a690c1a1bb433b81090c3a0aec3ed8b6f05f60c341878b690117)) (q (ReplayFast.packedGroup 6 0x1cb6401820b0326024c033872d105620246188bbf04c6025c0f986471e723c8c7ee830b06d62f9c03680bb02ee310c1b88c409013082c0c98f031012325a396c8030416064c04980670e5a30c45df826302ba025c0f986471e723c8c7ee830b06d62f9c07bc06d01ed1cb6401820b0326024c033806b1e06325c131815d03e6191c79c8f231fba0c2c1b58c6b02d202ec39682af04e521460ae815b1a6920ae0ae81531b1d20261aa82630d0a07cc63586471e460c2a401c8031ab632340a287db1b0104c6158860d044e11bc09848039ab61f6c6c081431e26335a3edc2b11bb111d66ad8f031f2211d2148c29101751f4e15b82f88e230e14145470f870a0c22386c4bd0a491c2e1608709870a39da383c14319c11c1622f83c68e070ca473b46ff9dde074237ec6550e011bd61e185ab08351bb62bc85ce8dd70f5c08146e799261b960a38ce08dc7009c0da46e188be173a36fcf5f00fd1b6e16083048db3136c17446d382ea3d72163c2c105d10b1616382c50ae11b46309866f09391b3e0a28d8e8d97034c08346c5865a0c22305c1150c15095e186841c849f093c2b1825685d7059417546c380ce26520e7c067039d17e62d885f882f70dd40bd45f180d217c235ec0931f911aee0628f288d6b0dc478f44278422109a359c0691ed5021e0aa80868d57055459146a98b6e3dea353c05b03691a7e2d88ea48d2b16fc73f407f80c601fa03dc06300f501f6031807c8103018c040451b8b66146a28cc5b30a31145e2d98516886316d4218442d8b6a10b2268c57509a1134e2ba84d2814b023c05241f1812607c2099c09102650bee03482fa868702541a142f980d20be217fc06905fd0bf603482fc839b019c0e641d180ce07420e5c0670395040e032810281fb019407e40ff80ca03fa080c065020103ee03280fa868302541a043bd8aee0ef21ddc577077507ce04981f28b4b15cc2d245d78b62175a132c5b704c910ce2da8432885f16d4217468b8b6a3912134c5b704d1099e2db82668b5315cc2d443b98aee0ee22ecc5b10bb113562ba84d4899b15d426644cf8aea133a342c06d1e4d1a0e37a86ea8d031bd4367467f8dea1a9a311c6f50c4519ee37a86c28c231c14308464b8e0a192a315c7050c55006637680188cef1bf45cb45e78dfa179a335c6fd0d051976335865c8c9b19ac32646418cd61902312c66b0c4919be35e86ba8cd31af435446658d7a1a7a331c6bd0d01197e37286d88c8b1b94368463b8dca19fa31bc6e50d89154e38885528c6b1c4436946338e221b2a318c6690dc518be33486948c531ad437046278dbe1aca30ec6df0d55186e36f86328bd71bfc2f546178dfe19ba2e2c70d0b89184e38585c48c231c0c2e2460f8e1217122f6c7070b89154e3738552803317b400c45eb8bd600622f3c5e700311836131815d041a0a1a096c0670259182e06780651e0118262da8fc68bb716c42ed41d380de074a290c5bb0a41075e03781d683ab01bc0ea41d980de07620fbc09b03ed07e604d81f88bff026c72645e58b7217922f0c5b90bc109c62df82708bbf16e42ef45e38b72178a1e3c57d078d10fe2de843e888316f422044438b7a110a21ec5bd08790c160388304821b01b4086408980d60222083c06d020d13762bd84dc879715f41e543c58afa0f121e4c57d0791148e2dd85228a4b16ec292451f8b76147a2d6c5790b5909de2df827684e716fc139426f8b7e09ba2f9c0991c7904ee04c813a8273026409c413f813204fa222c5bd08890c1e0388306861301c418440af867a02ba2f7c2c91ce1021602980848bd301bc71b45d3820a29fa2e3c10514ed16be0828a748ad30414532455d820a298229ac10514b114ce0828a548a2301b476f450f80ce01ec01c80ec88f32f3c0a38bbe88eb32340a38cd688df05a40368ef08857130c01b40a7812e029a1ecc1691eb90f4e069835586aa05140a18c5e86ab32040a38cc0868f0514686433f866a01446ab430b82ba019c1178fca86071a341c841db8122076a175c2eb1eb2040c239861f037a0a32175c47108de3dc414642b582da129c0c4428b80e20c2a0edc13303b607ca130c5ab083907be73c849083b73ef431441bd8d6a199209ec21100ce05745a58ed50c6e1bb433041319bb204261178d2c815f010c2b4855d015e06f41aa40af8212010c057813105523b1c0ed413180863b1c76f410b8cd21a2a084c1c9015f0a9402140878196043c07d404380863e140438043015e04145388f7d1e1d02be021808700de02bc0e98127027a04c40438fd9020a29dc5348515150902be043806f008604240438043020a29dc54281051fb229a41bc820d037a29640328a6102ae025408580af0c1e1b7c331820d020a29840ab82270516175454081731db107260828a6c8283126c1c64087808606f42b4855d04b2021c0358109813216f42df8fac810f049c09e810514ee2a1428a8f8d14d1010e0218fd9010e17a2055c16d0955021e0438043015601bc787802103aa13f404440f782d202ea055c105056229b2043c08700860414538806f0be5021e0a080870156041453b8043175a3f645b6815d155a3c5c5d4833f06e6042405740ab80ca01a457783d31735021e0a080431fb23c5c0e481ef04c202ac7ec8aad00de171c2de85b9056a145454f86ff0db614ec26f81d50042) (ReplayFast.packedGroup 6 0xc2c6cc40bf821204b40be80c7017e3c0c620412d821211d45fe8f03017d042609e807b040204240ed8d511ae2359408d8cb7022a340c76d8d6b02ae034c7f58d730416019c049812c83b70424100813d03b601ea175c4c50855076e0ed835502ea0baa1aac1db08e61b2c175c2eb022a0a9469642eb854a362a0edc4730416019c049882b03b60d54069817705d6387c6c78e21025b0dc424c8f9d0cee3b84346812d00f20e4a175c46f05d50d56415819300ce180c2128355022a191a1aac1930416098c0f98649200e144468641db8d96076a175c20b0326098c0f98649200e18320edc82b0416064c03380930c06098c212849306aa033c08a822f03b60bac6cd44938c0620ac24946039b1e045469a44938416064c0338263084a07cc1b586491e0e401c3068289045e174468681211a82124c2488421094604cc22180c9028a0ea4077805518d511ce03381930416180c15284728c07338408d8d8a88e7190c41586db04c6109436781f302ee192480382890c06033408d81db08e6366a301c60319e51b6e673811b1b1d1b3e0368263084a07cc1b58649200e1834113810d005602ea321c6431a1a046c6554643822204546604109901204f408482a90c85191e69f83731a89190e105819305622154701410985520ac437382b11c06064c105826303e61924803815d050e089c0848169021a007c053460386e233d21aacd3f06e2350a100c13d08ea0d545f88bfd04022fc46138c410c060a94618460382a6064c033842506e2310c3018ff517cd180e0c9820b04c607cc32490070a2308bc30643559f220d546a88cb71e0625fa1aacf0306a911d609e820b032611d47c88bf10552215461844758562309c1588d6505623c0c373413d80f6356c23a8c1500c61f6c6c080c3023604546ec8cd71a42034c76d8feb1bc637bc09e83711bd90b3616682cb0ae104f66c08153084a063c6d18ef302791096049820d04c61092054c45d06bd01ee03d80a90a22307c0628dfa8a2302a403d8f03192203046fd40a980f602a406280c31b3201ec05480c5061511e615785ce86170ac470a40a980f602a45f88f0318ee03046b840a980f602a41858f91115d0c2e18584790552144205fc603017e031c64f4603990203046cc4511992602fc6c54479854e0d52185cf0305520802054c07b01520c2c23c8f91177e02fc5fe4479861601ec7818bfd018e3102096c12d08df089c7f6430b81520ac47c88c268153200c03d80a906160d547818200861711e4158830b19261444613430b8e5a064c6188be704c60c2c7cf81f284032f3c0a18bfc80f701ec10082a51be9080603d8df500f6357c401820108de07746d38ef30c0511be6af846f0c0732440a282b11b0d11be6fb82111abe05742898d290562361c0a18cdb07a7015473d4347865e3972100c07b183e07c66af8f9119b63c0c0a38c9080f701ec4be81f1054a080464942f786520c12100c2a912f507c615482a51b163c4c383407b80f635ac0f88157101235420f8c2f700f6200c1a38d6b101207c40ee8d5704020cfe02d86a705e300c407642019aa20cfc63b41f198ee082c0c982f10a2607c468182011aae35941588d5102923fcc65b43479ad611bc1e986030bf62ae41a346038416064c77f8643025a09fc0f9446f87a6082c04980671de6355c55c85fb014e3bfc33b80231e32137c2378d708a1f0aac2e7446f86d60dbc1458d6e87a707741a3cef31aad04c61138f5c82530c8403e86050c5e0e4a03dc2f7100601ec0ee81290262380c64b82b10d9d04c640182f700f60774094820b0326098c0f986471e460c2c098813d86aa04f47f98c87028a35da09ec34718d504c6401820b0326098c0f98649200e0bdc03d81dd025204c415886e6825304a47798d7702863c4c66641299de60ac46d7407b85ee200c1058193027a05740948c97007601ea094c15d0416064c7898ce7007a01ee03d85fb0c8604a40f942f18416024c03386471e723d7c7b48fdd00f6020478c836b008200ec18682f109be326436d8c9a827b200c17b8603027a11bc1e986cf192d0f4e105819304c60f4c0f983550c8e3d7c287446f88de363c0a18f1319cd11be10581930126019c13181f30c8e3ce47798f5f1ed23f7455c807b01023c641b58041061a0bc426f8db90db636ea09ec2b110a2380c09e8227192611bc372485185623bcc701820b0326098c0f98daf0c8e3d7c55c460390a2082c0c986031a6a098c09e81f30212191c1588f5f1a1a2ae40a28d171de631aa301c20b0c0608bc70182b11b1e050c67381451e26325a17bc2f7115225f24bfc14918ed25f61528d64915322a4457c2a5184d22a645788a892ef007c19a48af92ee22ba4bdc1451b1522be04f88ae92ef0a9c7c886e4915322a478188af9f220d52454c2a70e5b3c0c64942f790061cb46b58bf1101235447818c7705ee340c0a48685196d0bde7818c771012354417b833f829232da17bc22f1e0631dc4048d5102ae013c19f820b0326024c033820103e2191c79c8f231ed23f7408081d105ee35bc1988e5c90130ac46b2472d90061cb423c809f0416064c0a2835517fa363c13181f30c8e3c8c18586851a1911e604f820b0326051c4048c3108f2215613181f30c92401c098480990123e4467348098416064c13181f30c92401c158813119c1))) (q (q (ReplayFast.packedGroup 6 0x122c04c876b0ed204bc2318d688cbb1ca453283618cba16b422c836081df00ac00e802d0a0a06e407787810e9233221b0c09d012e1bf419983608dfb027404b802f003a14041748366844b08942b8465d816602c404e80990ac2165424884448b8b271424f427d8a0e105a101c27d04061eec2a4c45d1101080e54587290ec609f42a48a6504061e6c40342038ae6025c04d802d0132113409782190b6e35746388d010406171432e8267045e074c6ac454991021d8c13e845d088e08642c385730b6e027404d87e908b2201c1cc812f0942206c3868525102a12cc2958e4e89430864294877a84ff19941dc427d8ec615cc2db84510a9209f43df87b10e02299435687b7025e18243da427d8a9211443b185730b6e1ca4545827d0a561844378827f1c760fb43f2427f95161ca43b185490ae611442db827d0a56184437885c50cba0864532827f04ce04bc71d83ed0fe109fe532827b04fe04bc250427f84f6299413f84a19502125405980b1094109fe140827b14ca2a2c39487630a9209fc22885730b6e09f429587010d5a125405980b1013a026c30488050916178c2af852484ff15cc22885b704fa14ac38086ad0432161c24a827f14ca1bf44058a7f0c121ff237ec52b043202cc05881ed149a1bf413d812f1502128624585e484ff16dc2958701013a02643f681ed096e1bf42a9812f072a11bc3f3427d8b0e11442b985b7013a025c046809b01321f0c30986110cde1bc47298e3107da09f43fe870d0ff109f610c845103da29346ae8d27191e37d413f827d01420514521836d06ee12823e1c09d012e026c29487c30e1a1fb422f82e506cd1f0e53388248a9311443b185730b6e027404d83f90a921f0c2c38e310de21844294852b0a4620923e1c3f908a215cc3df86110de238c42c287b48a930fe4228809d01361c342b985b714ee1efc3e186110de238c42bf85490b0229343e2827b0bc129de04e809b0e1a15cc2db8e3b0de229dc3084a97997632cc0a28c568eeb11543ba4a95831206046a54a93881a0f123e4ce3b07da1f22546c09d013614a429587d70e1a1f3a3cdc45b11011e563148f9c8f1b0ab42e747878af6173a394c72904b91d263a481b30f291dee0f686fc8eeb027404c847d08811d0e1cc83ba8e5300b40e98a8b0e861dc400e83350e5229943ba87490f1a04bc3bd80f90f0d1dee04c8cff17b2071403c879b09fe1dea532c09d0132115c54647438f021d0c3b847818e5203a43c047438f021dd4015801d01da2a2c3a18a64951f06046624a658e5202643c68787025e03e465047438056007407680b1013a026422c8441088611841ca8a8f08fa0a74549874305020ac45324a938d2e1e1a547c02b003a03b40588189151e1ce434b87f695230e5c1f483ba951f1ca41fd81810b56331234bc4530b2603e41f480e907be1a5c1dd4a8d8752110a545c0b10056043237ec5b7013602641348aff0df9196e32f865a950b183c31b84cc9503204414087b68c87190c28c4a7f825e202a53dc5b70c2129de3b185290f45299e04e809b0a4529362db8a4c94cb025c04c8a6514cd1bee2c386fa94cb299465e814718f9299e5338d4c8df708e471885f78bee1bea3dfc09d013614a429587bf0f8529d6232842e8f7f1c343df4a718bea0eea373c6e70bd929b64be83b894d315cc71886f10d8218442a584ce94cf32d40a48c7294cb050c0a28c5894c3051c6414a598342075252ac5450a9e0f72526c52903da1c0432a8264834f069c0d48570948f1abc35b849e948b06640ea45e780ce06342f342f785820bda521c0cf045128f60b8826d027117662c485d8946b05ac05d4a3382da02ea518c51f03f128b60cd81f694530aa47004a179ef21bba509ce490b4907c60f882f8939f318c08c8c4a939b3e8c21749cb86420c7469c49c99f260e3a4e2c66f0c25270e28a853c9383032c0678c4c937b17ac2fe422980ca08a24dcc4db037526de2cf8570936707540108e5c936305bc06d810c92ff0e044bf49ad82aa3c940804547889e127435b86b90d321bcc1dd85471c6126ae28c827b03ce09ba4d4c28f043609ba301c27b0c05269625a84ce933f0e5c1f183ba933318cc35f499788b60f1207ac0d5027103c607a801f01e126561d4865293030ea41e2497f85920c124bec6650c2525ee2328449093d22be22b83a9078d22a61d483c890ab16ec2e74851897a20ae1a8851e9013183c32f851a90070b9426e46598d3619623edc4bd0a3d1cb613d82708863119421847078cca1be471846f58122025426283990d621b9e34d83ba8dcb160471846db8c2e1a3a367c2d30999191e1d4843c898b112c262426b84d6173a321c65f0c1d18e614985e08c1b3e8471845f38c1217cc358460382fa0aca2f9c6f31c61144625b851a898b0e64219449384da3e1a23ac01f036911ce2e6835e88df1164221442b85820c9c73b428d84c60a32212c48f0586398a1c9c05b03750d5617d863900fd0c2e260851e8403010418982fb03e318e403e41db804a04ea09ec4390be504b60298e5a8213058411780fa817f04e476b80e3087901ee03d80bf1ba207c460f81091b0e046c09081151bea336c6fe8d291db637dc1088d5f02a602440338dfb01a63fac6ff80c306e21264119862f071a0c3418e86f51bf104261588df4817f042405f80c3018a) (ReplayFast.packedGroup 6 0x333a3eec06f19b207743a7875d0f2b16a43ca86f88a8f0c64186831319d601bc66c874f0db2333c0ee85468fb31d3c3e047d19c1e1d461898e0a8db300a400d86d88a8f1d742a387508f9b136c3b647c98f92353c0a38c7e8f9305240a18c748ed702d40c4876b06420c343a7841d0fb21c9a3e3c07100da342c0888cbe8f8b16042eb476b8e9e1dac3e0c40307d61ffa3b5c07106aa01ac3d98c3c86ab0c3c18b8315061a01ac1aa876b18711c8615d834086ab0c343a787c5082a0d520edc0b503b50d56014801b061a1f1417484f5062e0c541c4838b0e9e1f943e6806b00de30640368beb0ba21f443f5872110521f042d481550df219bc1aa47c5862a02dc05a87b30fca122c3df88ae8f8301bc0358c1900c231243e8821308451efe012801b01d91ece186876b8e9e10723afc73d18490d56227849e800f005c00383548e9f09f4393472f808201f416d86170bf90236295808c8e5701c43958317063a33a2395c07100d62f341878bca8e2f01b403587be84fb09f4036872f0b5601bc3a7824f04f61dac1f0872b016e02d420884910ebe1f843ee87e30bb61c5c3d7c66f1d651d7e3cd806b062e30b23a7c72f0b561cac13e874f0ebe0c5c18e807100da34ac70381110786337a3afc72f04fa10442d587af0fba03e43f080b500da06240c08d088e9f1cbc2d5806f00d6303c397827d08221d7c3d7874f0fb91d7e39785ab00e201ac3d9874f09f61f041798c248e9f03e439785ab00da01ac5f0427d84fa1cba39ec317063a381a397c7e70e9e1cbc280873c8e9f1414393873d8e9e1f1c3af801b004e1f140dd87c905621cf23e4c1dd05621f223a7c7e70e9d1f1e3af806b188e1f1c753806f00d630640368beb054a30cc117876e8fcf1d7c39587e50f8e1f341528e9a8fcb01c40358c47062e38b23ecc07100da0c5c69d81151b291f5e1cb83b88e9f141c3a74201856e08023e8c07100d631242728c3c8f9b02dc05a84908f9301b40358d19181a04546bc475f8a0e1d2a39ec06f00da01ac60c8d23022a360a395c7cd0ebe01bc036806b0e561cf460c8d230e4e04541588d828e7b1e0c39383ef0f1d1cae3e6825b0e561d2c27f873d0f911d2e3a587d10fe610143ee47d187de0fcc3f0474b8e6e1cbc1f587308e571d7c0358c450f9a1d7c0368d4704b6006c013874b03ba371415881bb1b3a13dc08a872a8eaf0bcc3ab473d8e560fbc3dc8817038a1d52395c7230e7a1caa3e7c07100da01ac6238bed07a230fa3d9c7530f66071427d87fa8f9b1d7c03587c7185a1d7c3e3806d00e2386c7098d3306320f443e5c5070fb91f263fd87b3038a1d4a3e3c0b7016a1f1a3e2c0b7016a01b43e287c902321f1c69947c9816e02d470d87c78b5a165424847c5816e02d403585ad0b2a124461647bf8f761efc5e4806d00d61f0e0878be08f7f01b43dd806b17ed1eee3dd8115023632923ddccbb02223422081c1d11dde040a3dbc025003603ca3dac1111a5d1eb6036806b17da1ed4601475f8ebe02dc05a84910f591ed60878bd48f6302d40c447ad8b5638623cdc0711c251e56337878188a212723b8c115023632b23afc5ab0ee11cf60e2873c8cbb197439344a189421d7a3b8c5010ee11dee39e872f05e61cc23b8c06b185201bc6ed806d1a5e006c013876b0e9607740dc8db08e971c8c3a980f90e951db600d802703751dae037806d052a093a3b4c339011117c619a802103a500263008679062e0be4004807c839717c40e5476782de041a3b2c2b706220be23b1c18d0426072a3a6c38d0dbf1b7c3484749809a397239cc59d0bc110e621c8eb88d130d0c29d86290d111cd60b2821515651cce03281631f391ca601080ec8e3f082c0e842e78f2a14ea02dc2e700b6137232fc60f0cbe145a386c27913511bf642180e912691976074877c89431e440d98744805b01bc0ea802d0175119e37886c109990ece22685b5043204bc74a43678b7e09e42e743618b36177a14ec2d7040712dc26641eb8b3a0a542f141e982d60d120afc54f0766134a095c35106cd03be2248465085902ce364864103bd01ee6e78dd90a2a378200ec07b003a1f642b987ad0eca2a342a487cd0f9202cc37886110b66299c3eb40b3889e11243e38a650f9502c62b9840308a2183200ec07b0eca1eb4394801d005a1c3427d87d10a021f3c0dc874d036607146d040a388a603a4548407b8a9201ec04e809708be0d9203dc20300f61fbc40f844f0eda1dc404e809706ca1164407812f0942299c41640a18b361782046c1b309a901ee03d808d0e52028453280a2814301ec04687290142028e05980b101321fc424586fc81431ca41b0407b813a0264230807b08b2110203dc08d0e5202843f8870d013a026404d807b085202c404c87f7152a1cca050c7f10ece026c04c81ed025e3572046c729016602c404c865d091602342ca829d014235a4702812f15010286050880708d22042050c46308e2208a046c0b30162197424587710e522a2c01780990b5a03bc2088e7703121d2439a80f91a02057c04e8097011a026c097812b0ed21c7c40384670302341c6348d0d1a1607a40f580a101460aec77c47358e6a118c39c4749813235a43a4812f0e691d2607c8d328dfb04bc6b440ef8e52197437e80ef013a025c017801d0a020ba41b1470d805a074a37ec0b30162)) (q (ReplayFast.packedGroup 6 0x12c20e0c2b100c1021e0358185021e300405a8189030a0184035810f180229f42e9845d0f1901860c2806b00c2021c0e08111022630aa0e0c08703b601b40358be1063234c2043c18500c201ac0ed806d010e2f8418b87b4810f061407380610e2e076c186806b02221e0c1eb8c2d094e09f420e406180d6171c0368be103b61d0c03085c700d6076c614830f18460c0c1f0806f181e01c40368c2d094e0d543a7881d010e1ee4127827b072620842ee8c2f04aa13942b684f3102d021e3a7881d00d630b40368be100de303c038822f046a30841c98e3110421bc42ee86c1185e139440b84d709e501862e3806b1852076c1b7818500da2f840308bf70e32055406385530bce3c8c0438ef700d601bc60781c10e45179e035806d17c205540378c0f00c200947a182110416050c610872b1839171e2e380bd03b60c5c00d80a71929171e0ed831700e201bc2e387d11bb62ae43e68db08b8f186c2f3818503b60c5c18682ef016a00941ab8359192a051c2e38d668bcf06140ed831700da34bc065806f1bb60c0c2fd803d061a385404a82bb0bce36c436c83bf0ea60d923abc1630e370f5c07e461b83b60c4c18b8e0a8b8f0d9c09c41db8eae186c0c2806d00e234ac08880cb03b6171c70780c50ed6129c38d476b8eae186c0c2806d00e234ac08880cb03b6383c062876b0e37384c0b18371055201b40388d2b00de375c030824f1c020844117871b1e391dae3ab807103b601b46958e0f00de375c230876b0eda09ec117824f0f711db60388a288b8f186c03885c70eaf0ac40edc61b030a01c40ed8d890eae01c4592806b0b5e143c1ae8d91063a364a3abc07100da342c065806f1afe039c3e380b5004a1f2409c825f054a36340b08211045e042430f81bd050d154e24a875683b70614038801b0292076c0538c9c83b7061405a80250c360c743b6813b0292076c038806b0b5e154c54e8e9e8aa7076c30d87b3016a009409d845900e201ac2d783590aa6173a3d9c0b5004a04ec22c807100d616bc186835f05de173a3b6c14300e201ac2d78b090f92358c3b68d6c83b70614038806b0b5e172c2e687b3095e050c0ed850f1ac5076e0ed8753087639aa3d9c7b300e217342e5806b0b5e143a3d9c61b030a046c0388e0f0eae1cda3b8c14903091b8e00d86e28eaf12643b5461b80d601c430d8c250eae0ab43b8475780d601c40c2875717f51dc6035807114e616bc723475780e201ac0a48bbd0ea7006c053461b8c3606123a5c56b0791186e035807100da2f94186874b187a10743a78c3b0c361ec45fd461b821e126439b422d80e201ac5fc8bff061e2fea0c2c185045a1efc30d472b947a2fba331c06d00d62f8c1878be88c3701ac3958bd0830b186c18e818500e21efc676461b830a08b403887bf19d106163318079062e0c4c0c2822d00da186c69b4663830a08b418986630e870f5c398466380da1efc6534533861a13d43bd80790eae1d4a116c663004a006c760822d0e86117418682ef00d614cc2874743845a1d0c331476d86ba143a3a1c06b0a660c34177850f077e39b238ec3bf0b9d08b6331871d045a338a38ec71d00d6198c18b822d17911c763318071045a337a2d1c2f31bd50a9e2c28e30805302dc01485a3054e010a331c7bf00e2198c38e8cef064233b238ec319062e33da331c07100d6198c5e6461b87ae1d4a181c0710606171e2e38319062e385a2e3ce110642383a2a9cb9d063a2e3a1d1c1930d850e861058f188727285c7d4430380e201ac6128c2b062a30a2177c029003615f42bd82e8857f19dc18140af816e01bc03580290b4602bc2e342bd88961d0a0c2c7bf030908b61e187b6832f13d41744185832e0614038806b179a0e4c15e4197830a01c40358bcd19da0c8418e80c50e560c340358071179a01b46548cf119de129c65f811519be16ac0378cd50e7e106c38c806105ca1cc439d85851c621bc437786c10d4629541ee84d107420e8c01f818d137a2ae20c2c197072606141898317045a33aa15ec73700f21d52116c22d0f9a333a116c06f19b207743aa4185832e0c6418b839300da33e46718cf70b56129c66180c30ee22b24565806f19b201b465680610e621c6439f82f307aa0f6c1778e310dde06540c2821319f5065e0358bd507260c340cb874f0e9610745e9419780d601bc5e3806d17822f24030876d178605543d98bd317a21cac1b7830f018e16ac11682f307aa0f6c0cb82bd030a023c04a8bb906b22f3a15ec06b00de2f1c1098bd6830b05540418f9d0c363b840c2419780d62f4c5e485ab14a601bc5e38a4f031a065c0ca8bc50d7e1bbc26d84d11c62209a0c2c15503a203e40c24195832e06542a9422d80d6294c0378bc700da2f0452780610e3a1ffc116806b17ad08b627282131e863cfc17f8015057e0af47ac8235045a1f6671887c18aa61bba3d9c1170f2b0f44398476d894e198e5e9831517a1135e16984b309ae130440988190a4e13321c9c06b092a0e4c3a786630f7e095c5e9475d8cf23cfc7398f43001a03f2331c4950fb1151e25b8527099d0c962d483250cc61be21c9c7b30ed61db418c87950eda0c6418985470ed61d3c03780271c4e1d7426d83928ebb1d746e281dd1be11db63a787c10ed601c471545478ed6151c0388cec8a8f1dac189831919d6151c17287dd0eda) (ReplayFast.packedGroup 6 0x1ecc29584510ea60fb449747e58cde19a4332858b072e11a43f2482d905a12aa4cfc503105b140420d4829902e13d44ad48278a02234a411c3e707fa27822acc4590ab215ec1b347198aee1c623f6c57714d91c6622787ec8ab31cdc2ac88d10e3225ca3bbce83128d1c664b2852b08a615dc2f686f308b21c643bb89708e33114c38c882309fa24a2411c57707fa1d4a38cc96b0fd63ac22acc7371046156429384530aee11642df833d0e32197c2f6867b104e13f413c86ed1051209e41387778af20d9a38cc4530a4e15dc22c8349013a0cf43aa865f0bda079c379867b12fa13f414e877704f220b438c497d8f220f841fc84ab10391e467588e3b1209156622c8349013a1e441b38559087e20b609a80ba90530a74495482792ea14b44b6482388b2208c229833d104b15dc3aa81e70e19208e39b84530aee16fc4b488cd0a5209e437689670b02183420088429043197c2f6867b104213f42bb880f053a208c0d988909047234c28388c29043207c410852d12da141c14e8926904325bc30d88a2903f3c5446a481d92c214b44ad481b8b06169240cc3fd124d0b4601a802305a1205e25c852d0a2d0d5613c821b051e09c2168c2d105860d5240ac3e71281204e2b18694877b25f41de481188d21712407c5b3096e149c405c19f099d202629387528cbf16cc25b85270cbd1dc63d087710f25201e37886af1c69201640289ef0812220a402c403080e217a3fec46914211fee06a80ec8ff315cc2ba89668fef117c17080ed07911c962c287248a23149c28847f3824e1312079c033004603ca3dac7b50e291fc612987ef82de036c09d47ed87f218323c6c5b10f191fae1f389468fd303e474c47e7873203ba3eec39901de16043ee47e587720f74187849c8fc716542ef439388ca0e4a3f0ce971d61169e07485a68fbb3a5c2d247d19d0a16a23e6ca171c61139e17984e68f93066c26e47c78b0a252a3dcc2d71d051ede33286f90dc91ed63798fa88f6715cc2bb893a8f2b059c05d478d8c221bc47d4478180ca26b23a9c5b10ea51dee01487768ee315d43aa476d834207f23b5c5950bc51d9e1f688668eab16cc29384b710111d4e2c0860c8e9b3e842d447478b02161c48547438b6e16cc48b473b87ee0fe449547378b6216cc4b9472b8de61b92392c3ed0c191c8e062874c8d130de434440eb809203aa004c0c500110a36106828c82f703140bd429d8a4e0a72095c45902551a5e1cb86968863112421846bd841a1af235ac0c70d691ace10786b28b8f116c54944678346171a02fc05f08cd0bbe1b682ee89af05cc26b471f81b61d9a38ec44f133d1bd622586f48d2b09e434a40438b7a16fc09f80330b763b5c05c848f02e2010a21cc1730871076e27781da827b05cc09e400789ca001a38cc43f0ade09d238bc38508551b6e2fa8e3e8db31034255466383661d1a31ec2950e71186e0d9852b1349179e0d9852b03c22694360863c81d70edc07541bb8062007c0dd45c7847a075a2a9c19903ad072e775807c800f001c0e5453383261c7a0e0c1c114c2354a251c45b078d10e6071843888cf136c0cd81b887b711541aec3a9087d03d60b980f4864b113475743038b02171a177c2b9068109860d081f8845b130c1a7851e83b7157c2ab85650ad606940ea418580b2029a022c31b008a03041b782b7030a1d9433a8f3f0c2e1a4416c83fb0719061618d804501820fa41f782d90db60e32082c091019e056c77c408d87d20fbc1fa8a08810f008c73b40618b0612d423385a4805301b40ed802900c2021c18c83171a8d021e036806b17d60c545f4406180da01ac014853500c2076c186808d05de04140c28a57010e1c747364185862e02d403681891a1d0416177802903b606141818317020a01b41304105820a0d740434105861a0c4c082822c85df018401482ee860701ac014806d0ee21d4c5dd42ef8b9a172c036806b0a6a143a130c14918d908b6036806b0a6a173a082c06d05de2ba2046c45d0052076c036830d010e0bbc03585350a1e0182043c06d0cc60c4c18b8d3680530984043806103b600a41898317011a0c341818105045a38a4251850e84c3021c0ed8029030a0444186832484af117c1e4422d830a00a4088874303b500a60468087030a0184130810f04ae16ac014830d083615f422d878d0459095e2d5825684c3021c0ed830d04c20c962f3841c84c3021c03082610b561cfa130c08d010e076c0c280e7061a01c403785a10ef6106c22d83c90ac215ac279408d810e0f84030818505a6154c2d58261021e1cfc1928261030a021c03085ab021e1cfc1f081db0e620f6c71886f10d821c8c16985330e760234392455d88960e641dc402980d600a42ae45e78e861d3a2e3ce430bad154e0c28261021e018418685530e6e117417780af0a1d0986186808700c20984186806108ba171c17780290f19171e18682ef08ba01ac2ae850e89af10ec09d4355836a1372181c2ef1721021e043845d00c20ac425841c18292050c63c4087830a021c08881db0e8607040438185022209f63a7873e8383076c043831706320c4c713806f1be20614073830d016e02d40e083d707b638bc718848b0df222bc33786d91b8a07743c087548383061404381110e61021e0c2808703b6044c3ca4087810e07040358c01188a154c39b823588ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc05a84911a4a01ac60d8727022a1ec46c24aef95e21e5c2cf876f0b421f3412e8aee95e313941814aef80da08bc6994aed8f1e1e943c1874f0b2a11a43d44a7194e238c23a5c74b09b90a360ae828c8a2f149c28b45198a4e1462552c45f15492ba62dc87869043114c41042038a4e080a4c0c45713011d760328f1c8d5701943ae41f1863a010403e4009822a002418b8e730d56005400281f08d8f15d436343bd8aee0ef2573c45d095d2b9622e84ac95c7120c2574ae18b72173a56fc34908792b6624085de864b11341cc80e907763a741924ad7852e02ea56ac4650d3d283e29085ff09e503962b0856301c927d651289f507ca283a566c56d0abe094a3e1c1671d711b4623486d08f771eec5fb87c317912b2e0f385209593026404d8274958f05e41384475806211d2562c5730ea52ae655c8cc517a604546574ac38a7a18c43334ac1819603f255cca2b17d6046c6884a2b821e044460049f793ee234a50ac9ad142a11a45154ab38b3e00dc2b84875883612c2111c875044528ee12a80df0ae127de48c81ed12e100de10e821f006d23b66ee8db303ba30aa473c39f08e23aa206bc0d701b215c245ec21f04a121be45e81c514751d562d28fa90ea91ed63da87c490d321a41f3840110e50ed62c08575100e0ed43c647eb8fd621ba434c86907ea27da1ffcab915660ffc1f489e490cf0ff4204886690df27fc1fa886e91cb23941fe83e711cd239647683f111c92aee1f283ff10792ae6500887107e62772559c86307ca21ea557cf9106752ab66d48dc30a2a372a28bc4b70a2d2aa603c8c0c95032a043804a1989021792441ca1907ea220a553c3ed080e21da392c5730e492a96170835e85bf0b7c1e44683896e149c3414a9f818e2a823e6c5810f9917ce1f685f295371b5419e8510939b162c1cf8471139a3a82523c44907de291c71a4519896e14623c8c5b30f212a660e284e8952b0e0c2454a93859a0a2a407c575101d17ce2c285f2952311843f14a8d81be3fb2545c33d05a60d7a540c6ad085d29fe230827b0ed529de1308a75847e09ba509ca13088529b60188035075d298630887130bad27be14989ee8e0f16143838e8294af11842f14a5388c20d82527ce871c6126de2bd84bb136d29361cc8a74813f079c04f820890470d241af4221844209ba39dc8230e7621d4438808d1401208e52788231499293e4fc8a0907e22752526c9f107ca28724d3c5810b0e160c4d34a4387d6252251ec3ed123d28a61c187e2943716d42d98952942f161c2c288fc94270e0c2484a119422255c231894a942311a4232893e940b281442083f51281281620383ed10791d362b9874c93c3026404d827290eb101c1f6840310b1088e11183f508122782111c85d07e221d2110c221044600da4f7c2710ac618e2409c81313570a4c2f145d9897214b44d585d8938b11c43e249bd88d23aca442ca1b07ea221210bc825042d10b61cf842c8ffb11943fe49ad88e2119450e497d83f209d2413c451089a2532412c57d08be0d9a3aac5830b0a288a306c5730c191cb61f085a88e2b3924718442588a2257a135c4650d621c542188ead024e1cb210bc21712721d5410b826b067a1f8421284fb10491d5610b826b067a1f843aa857b06ce117427a8824897f12fc0fc4825926224f44628933126e14a441248098a5218423aac7e1042e09ac19e89310f6624ec49e89350a4e1094499844908ca1d5449b84fd123a100c404482588ca1d52410c44d08a2281240ece870dc9206628b8edd0f89201e2938a1304051fce71a892e8eab205c76e8754842f1f8410b46c78a56184213fc27f0d8d1f8614985e48f93201c7184791833e080a25fc4bf0f911d5629685890bad1cae2388a188d0706cc725421784d60cf410b868309ea1404212850312e6254c4b8895d12d61cec3f087e68d07085c13584530aee0cf44a9873712e6259446883990a561c043568fa50859109613c809d08ba10941b384af0172156c1548e9104de197e09d803103f11316074884a884b123c01180a70849085e22982170cbe13142d98577067a2082262c26b042e114c32f85b30aee0cf438086ad0c6a26b428084c48cbf14a4413882c898b13d44ba881712d9085e229826b067a09e43958819096e16cc2bb87550cbe20942f6870103ce19ec356829d042e160426284fd0d0624843f98274898b15dc2d985ed0de625f43c8845d07f2207210bc5770e021ab44ab890b073213142c38e4f024e085c13a481984d6114c39585b30aee0cf42f687010de61ab431a89ad09ea140c4de86e5102e20624dec96f125a0ff4758472b867a14a441688d50af60d9c22e89bd11961ac41fc872a8d0715dc10b8683073213f449049bd91921f9c46549ad88a6253c4b48399085a11c44a14559883612aa135c55908b209aa319c6330ddd26a625a85831c9509ae2df85e50bbe15842aa826b087d20b629385291199156622c89a90a0620b42ac44e7897214b42734559935214044d485590a06231439b8939127a24cc49d891d0a52160405849a98ab2116419e89a9137a231449c893d126a26b429485470d7e13ec31a8817126d26f625583e1127a231449c893512761b9437886c10a8e26b60d988929353156419e893d135224e449a89330aea114432f852d09f624da4d4c559127a231449a89331276) (ReplayFast.packedGroup 6 0x2c8c31786208073076c1b780c5062e04f459f8039007e01046288c5b033226e209ec06915122a1c2fd8f5f1df60bec26f8a5903aa076462a81a3049209342b88c59041a05940ae8c65027a313259fc317018a0dbc0348b3f0e3e3134048810d09be0bec6338f3f0eca092462c821502ba3d0a3b2c1d300623fb2086ca4503b20504628404b80960adc063836f00d21a443178f3f06ba1d9417d8c4b079a137c6328a5902ee3154049818f041e006411980c916ca04325b3c3310111040e0b08065045e003c7a18f591ed2004c0e8400f801a003c0814b6582aa055c625824918b12d8e62f86fb18b92d5e08a8b5696c30dc472b49b3866213c44d9406b80d602ea106c093041a3d0a0a0c1dd18ae090c629405380a62d84632812d18b6031c1b68769066a318c00f81410d223cfc1ae8feb18952d86063836d09320e343488f3f05460f345afc76918c52d7638f8c4c80a70c3c62d8053061a39725adc2a518ad2d5e0868c4a969b0dcc6334b4b89fa07525a3c2b118ad2d0615b8c5a967f031403f4b3b8486315a167c383059d2cde11f8c5696670cac04543a381260e8a003c317000d2cc61b98c608a27312c4e78512965f0dbc6304b2b82a23d72594cb2918720c5c7134b29861e0c4c6224b258b662c9254bc409080621aa3d6c7ad152d047e08c811f0242328a593c83301d22312592c5b50b6e26fa36fc0c50dbe176a080c15507a20402591c36f02812c86065875c963f1a3c3fa83428d67089c35949c986da272258dc9c900f904a60628128858f01641634b1985860ba24e1c20f1385005600a82f887770e5c1f383ba8f630e6407483ba838307043d84b17881a12c2564c27915912c561cf842e888711542214b13850217e2588c3c305d1026e04d809904f209ca3a5c45f05ca1d2a38ac71504052c3e2288610961b15e42be841a961710ec73340ff819603fa0e6c18d03ba0732584c36f071d2c1e44c89590366232a582c16115812c0e25a8a84960303140f847918a4e1e42163c57b0afa0b1a57fc40110ed0656024819495fb167c12c4afb83ea06e254cc59115312be60b3818894770a4c74d443d8366151a167c2cf086e123a12ac25104aa05d451d810681eb11bc07a843c95ef302c18c8dbc95eb117c17283c48bef0a042c382370bee3ea2563c173158d08de0e2823695e315f42de84570b9d2bb623287c49527115409d4a698b02201a52bc29d07fa1c524c2c7d7072e3a4a132c281043209923d7c4c10a411eb64c287ad0f5d035606a80d9087d26160a487ae800f0df400347ff82ae031c11947cf95ae178a3e5c45f07951efe2bb84530c211ede0118e5c8f63318c65c814519891ebe63d814318e11eb60a38d4a8f5306cc4b347a5920606cc45f4797807e01f2036c797024201b23cbcc0d022e2f720d2c1d903aa09140d240cf819e03f206bc0d701d91e3e22d8eb48f13108409d4783834e07da3bec2a10b9d1dce01d807c8edf161c2c289848e9f0864133473f82ee3d72398c841107a11a442547278342074a37fc01f1cb91bee1c082c905151bae0ed8a4509b9050618a81408a830dfc2a046d986a211ba328c45508fa10fa2fac5f5054d176e1b6838e8baf116c36c4593872e0f9c3db83ba89ff15d453485450a86202a26bc5830a5a175a248c45f06d1119e0c4845d08f10f56233828b152600d412281d686bb0dbc1e8876485470dd415d82f883533b940fb81a90a3d09f606d84d684770a8c2e7423982c61baa0cac2b7062202de1db82d8816b12f4290406f88ae0d72014c0290f0501b608a8d18805300a413e82270f1e01bc036877b0e4e0fbc07c8d231a62097427f87b0805309f42c9802904761e3c05a874f08c21c9c07c877b08221df405b86510d3203a438e40b58e4e10641f0827d005202d43d2878f01f238fc11d857d0df219bc1ea40b78bc626ac13d8773043208e205ac78f016e02d422b83c109161e240c4846303290f561b3877304321bec759827b14ad09f613e84610e9e1e3c39383ef0f5e1e9213ec02903d61dba014c78f00520f8413e8783054e1be433787a908d23acc393427d8f061e3c3d287a908d21d3a0cac06d0f5a0654663811519610656088811b1a2500a63df80b7016a12443c7807100de01b43d485b1005215cc2c0827d0dca1bbc720873108d2176c3e78e2d1be635247348aed04220f5457880cb02c2044407d81950dfd1cc613e87bf016a01b4035873103122ae213ec79700531e3c3d4873f005211a41f7827c8e7f1ea43df80b7016a124439f80298ffe00a43e5473f8f1e01c403684690e9e1f3c6a48e6902221cfa3cbc7970f1d1ebe71f87af0df12bbe19e851e95db01bc0368df3045e35223cdc12f0c111e5e1f684070e611d1622b836684771e0c3c7823b0f362bb42bf859b0f2e16743b784610e8a0fb471886ef0c9e179413d82930ee608de10c823684771e6c2ce876f0f0601c4037806d15de08ec68f80f90e4d08ee3c78aed0f362bbc2ce876f0f060fb42bf8e310dde193c57a855107aa08ea57ac7830afe2bb43c783ed0f3616743b78e310dde1a8c746872695df16743b7859b0f631e5c3a2c1c50e891e6e3c78783016e02d4038806d00d612443d484690f6234f461f87270f3604541588d968f631e3c3c187a908d202dc05a849115da0fb4577878f0f061ea4234806f00da)) (q (ReplayFast.packedGroup 6 0x24099859f1eb904ce26f8c6701b631340ae827b027a314c033809101be037409080c90066007c0188a89150e15c426084bb03f2315413b819304c605d435e81f30a2a317c598808307463c1c09981b90842314473781b318ca178c2ea89c682eb024409080c90c923ce47838fdd02660df41bc842118ba39f462f413d967604f2090c12118cd05be01881d48243048401881d3042a316459b8120827b00c40e9412198a6084c633410d82ca2cac1208c5881fb018c24b8371020219dc34686ba801b0dcc62f80fd0a2a0ae458f4005806a0a2c37d830706d60e1462f8c6718ca001462981a118aa145419683310652318c5dc8c5b092e0ae458f86ba800b0e14632836b061a0cb4198832918c62ee462d84970572010435d87230d1e07743fa8c510686066c28a8c54800705840328101022a000c00285fb1ebe3c4407d800d021900160808a89150e07c462d82c500fa0c3418b8c5d09e20c1a001c16100ca0404001800501f63c8c086cc6706e608547a1410980ce315404985fb0cee01ae62c8161189605745ae404b98ba0c3403584df09ca314c19c8a4518c6314402586b480d7317415b836f061a0bec79f86910d6900e604e8009070601ac04e838318ce2d1c6278c5d18b60c340048bb9007213944568c5280730adc1b780690202080417d81150cfa315c62580390e7e1c7c6298241189a084c62c80910ffd03f60808c5f015b0db41c640878186048403e4013802602060b2807f96b63162009c31702020df4034820f0126020c33b82331ce617ec33e8013010213946298a4503b23144113803f00fe043462583d7002a08e2040c093041e0df4009806902023e7477082330cfa0c5c0048b5905fa312c0868c530d663d72009c069020208cc33e831700122a2426f8b5905fa312c0838f5d043e037c0a089b703763142004c0811772004c186800918ba02e40434081802631840048c5d01720c8418e842b18c5004e6308b4d18c205445a38c4f02122ee40098c5902ea05c40bc8c4b1382319404080ad18c60f3c07e81c70c4102b6084813c8103002462e811718c60cbc044401398c204040408109177202b45a38c4f049a314c03381510422004c625817716c23192009c24d18a6019c6308101015a05441088f431ed2002462e822f03a2004c1ed875d0207045c63140ad98c204040048c5d049a314c05c8095012202b462f8c4d059205bc0b88173189631646328103079e39dc1978c6282132d1c6278c610202093462981a30122000c0068c4d02de05c46258c59022a072c08441c78c5e1ad20d1cc6718c204040048c5d049a314c033815101720a341098f431ebe07c462d82c10e050406063835c8103137c0048c5d01022ee4198800918ba02e4184408189be002462e8c61049a314c0338151010204044bf8c5f012a2a82040c24d18a608440e381c318b2144c04081a28203137c0048c5d0172040416182f718b50b0e1618c61049a314c0338151008207c423b85fb038a3c4433b8091001a313407d816f18950406004832d18b90026630824d18a6019c0a88009189605d40b7817702d231646268c65189e084404880c702022ee418b8b608203040404442cb861e1f4a080cc610012312c0b78c4d012205441268c5300ce05a462780c702ea3164108817718ca0c345b0400998c20dbc1268c5302a204046318b47189e031c00483d718ca05e40b98c59189a2704108822f01221d7408a813d8ed22ee2004cc61168e313c1b780c700122ee45af810186ba3184063813d022e0934629810105960f52040ceeb0101144e0b58175189e0454625442b8856316a23bc2c3049a314c03381511e1a0244626816f02e2144c62c43d5845e31621aecb47189d0b2e0a8817502e205e462589c10e3631920d1c16b02ea05c462781a31895093612686ab18ad09361658c4b168e313c1ea85f1044e319c62589b318ba093426f81d500420d7472e442789e20752165cc6718962ee414682ca87b702e41978087810e39721eac11716bd09360968c5b044e2d1c6278c6106fa0adc063830f049a0bec62c867902e205e473989c1047231921aecb47189e0ce409689b318c6316c62e8c61020239d41ae42cb98ae0ac415283d5189d0a3614682c398c6273c0908169189d0a36161828d189d0b0e08a8c4b18ae0b0c3558c52858702e459881151896315c2d582cb18ba030c0a8806302ea316410a816f189a024404186271f3a18a47a18f3f02ee31942ea84270a82142c161830d06662d0417d42c398ca31340a880b9083a106c24a83db08ee10a462f848f05860eac12b42cb865a10ac73b841d08360b2c22d83c8884f137c27286c518b90a36598806302d2059c0b6816b189631346328c59051a314c30582150baa02440a880b90466109c31883d70a7e317426f86c48d57090c3b2428d822a313c032828d0c17031463042fd87ae0bf2146c16b18b208540b68c650baa0dfc0b38c4d012205440418233200e18c429f84df03b22964113828d18a90f565dc80c318b2054403183d5044e3b1439381d918a231542788c5d18ce0df41068f5f0f2e0c5c63043d59772030c62c80b915122a1c62b8c67049a317427883d4849b054410a837d049a0f5c6328173189a2704048875c849b1aac3c080930493004462a82ff09be29620d1c60b1899066611381d2827b) (ReplayFast.packedGroup 6 0x4161a8852282070fe4306410184da10e207ec5b70c1903965498ae081c7117c37640e1929e225c464861b12a103262a58e4a811b098457e40238066008c076408181d224c2035c08d00d6100420389f880ff02741c18a3280e3118c523406b811a287404683fb1401014e029888710e20f8c43d405f82e62a52029c053102a21aa029c3f90ecd012e594831d187900e613c8138805f166438f8252805b0ea42c088af07920f84169871480570b843e5401383da0992007c56d0abe0942006c37102ca19da004c04f068d001e1a5830a800b129c0084003800631840038c5309e20012003cc61169a319c009800300e200240038c5f013a02ea003c00d000e31541058c61020200ac5dc8063001e315c152806a8027001c62a820b00562ee462b8c610202000c006806306d60e141c08c6518be319c007810d02c6312a007c51501260b9a003c02b1772001c62b81dd18a23184080800300e2018c004834500be0e141c082b1054a316c6328c5f18ce313c62c831d012a084c0ab8b60800f3184080800300e200340048c57001e0d14003836b070a0e046288c6518be319c0c680950ec6084c77080130d85003e62b8c610202000c038800d00562ee4031800918aa024c10583a11dc2003c05d836b070a3e746328013821a1ccc625400f98aa02743ac8c5f09da149463385150eb5001e630800300e200ac5dc8009068a017c1c08c5b18be0104009400398ba00340158bb918c2040418b836f0006003c62f40038006002404e88ad18a6318462e802b1772319c109800703ba314437180ba8007000c62e400f8ce62b72003c02b177204040034003801a319c0158bb918c20c5c080836b00c6003c004802f18a600b46288c5705620a946278c590006055c3938b5718aa1e5c7af820c805f00ac5dc831706d6084c62b82b1054a313c62c815702f6317c1c18c650d6a17541188692805b2bac5224013863a1b7a006c01318a6137c0158bb90012319c630821309ca3174038802d061a0cb41948c6318b6010401783450176315401c809d001a0aa424d8c4e805f0e141c08c6518be0254017402d82020024598802b1772018c016897f070a317c632809516b631642ea8165010608cc8038631051214f44e1825f0a163b9462a403980562ee4186832d18c2318c08083730212021c1ae402f8652316c1968c6300562ee404080fc805b01c405d802f0609004e63084df14b231540048c67041e00b401c8c5d00562ee41b581db0202004c63283830a4a317c15d851500562ee45228c51007e07540c581d914b2018c5448a870e1a227c0a08c4b18ae04140d28439189900e60028c608057319c044812d18b631845a38c4f06623174025805318ca00e462f4005800a109a001c227048608fc122823d1896000c62c4017897a1372007c10318ba2cbc085807f1896003c0aa8161189e0aa462c400f98ae04f403f8c4b0192314c1178c670192314c0818c5d00fe312c032812109ca003c7a18f3f1ed2074400b818d05f63144630831703fe2ee2007c00f18ca00940158009012a317c1c180ba8193039462680e30066007c012802b00622a2454381d303aa13bc559401187062c2a007c031001e314c0cc800f18a604c403f8c4b02c6040c62e83d701ca313407180e1024203240188a89150e08e4310867d02163d6404980950022315462f82ff04da137c3b681d70a3a092c2b8413198b2040c62e80c900fe312c09882390c4219f4791800f18a6058c1eb80650242042c7ac820d049104c6007813118a5003e03f8c4b02ea040c62e8c6709ca01fc625816307ae0484064810b001e3d62072cc67021601fc62580e518a605d40818c5d06fa01fc625815b0242024403282330cfa3e7477080e518a61394064875d039e074400b818d05f631441868079070e2ee2072c16f0062039459b81d281cb042c26f84ef0262040c62e8c6706fa01fc09380e51896056c048806502420324019801f004a00ac0188a89150e08cc7ac867d07ae0f446328c6303a61da4630821f1566094c5dc8e390b562b7420d8c5f066600e2081c07f189604cc0818c5302eb315c117813d854a3162081c4f100660a2c03f8c4b02420324019836b070a0e046328c5f18c2058c04a8101027a08a41838103189504f6630810100fe312c032836b070a31940b181210702317c04a86770bf604cc01980f9079e0c1c6318327065e316c0f88bb8826701fc6258065024200cc099836b070a0e046328c5f18c2058c04a8101046618bc09e8307061a176a09ec133070a319403f8c4b06d6058c6308101019204841c08c5f012a3d641e78c630eba01947ce8ee1003e137c1808e5d1772045462b8c4f09e216ac629841d083614cc0e684a9075a3154628805f0791040e0818bb9065a273a081cb47065e040c6274133804a00ac00480ba826300c40cc40dd89be1bea03fc07f01ba042e0808c6081bb319c09980db189a0244090815d027a314c03381750466042c7ce86291dc200cc06e8c650262139462e86fb060e317c1948c6108520bbc62d41318baa04f46298121006200242a0850b03f23154098853281bb05d4019871118ba315c39f813d18a6139403380db189a0244090815d1f3a3b8406f80dd003e00c45448a87044e091c29981d10ae231540c681f918a212f457d8a2c82eb0df41bc8b628267))) (q (q (ReplayFast.packedGroup 6 0x115423e8558836b006c175414b81d2052a09bc01b026e06d4240848303b906d62da82b70b6627ac09b81b5051a158c2af86950627017c28f428d8c7206d2145c28d05150ade00d8137090e12140eec1b50526026c05d41378fc206d2072c9ab0aaa09e44098137026a03920dac5b7121906362da8e5082df0c4c6f340af856e0b62014c3970319006e00d877a804f0e5c0b740259b92311c0ee8df2803700a422e801b004a03b401381b5015e140c25083470cba2ad42878cc8868f02bc2be8479068d0e462098ea685d30dc4174438988ae22a217cc36f05f10df607c8d1086bb0f9c2fa845306b90de62cb85ac86d70e5c3ec4365889a29ea1aec3e70fad0d1e22d8b168623209c13d860c860b0cf471a430384322402180c73f0da61daa17ac4b505e90bf63a48362813302643ca42e794220b9c4a640a5814a0e4217dc12f1399029630380a480d7103422d83ca80a701ac02942f787ce0fe445a40ab815612c217ac6370c761914268832303ba13aa174c03f03ba1c8a173c96108e2250216fc72b14710b56232846313cd0b362be86e085970a4c164c27904dd0b1645181b311a90b0e4a583e712790a9e22a847b08810a3611189f107de218a145c22310f627942028a1c850b0eb4076428395ea15ac401427b8b6a16dc48742778aea1e42133c6570d5e099c2a8868a84c712e454c4261822e2f02126c4c51279092e0f387ae8493020441f4247909203a449d42458e92022c1b442418bd202d211fc39f08e20f7211eca15146d08e622587b083e30f940f84237818e2c8a119c3750e41074622d81d084630dbc165422f88be0b7a115c0bd0ee508a622b8646843f149c1da4213822628aa108c1b907fd083e13c89ee83ff116441141f3889629320efc5ef06c9017e21d805e82b703b4078805d1301033e0ad80ce839710ec737416582ca1754211404b80962ca418c8315062230da025c04b03960c7c18d8c3a8397388c1908c348097012c712419f8ebe383a099c45d05c60d7a068c4070fa23aca021c07512ba04cc4b980d112ca077c27a896b0b12140428189711252100c71886f10d32010c0cf86ea808704cc4b980d112ca13d44b585890a0225c403a895d0a0624a42018e310de21a640ef8043033f0b4c17287771271010e03a895d026625cc0ef80d112ca14044b885031252100c0cf84f512d6162471886f10d5e010c25f870d122e072c22c845f12a624e40978a4c839715ec3c3850f06d20a84779800f09b9067e068896509ea03444b2896b033e14044b8419f913e241c09989730b1a17dc2d289170de21bbc37c8e410cde241c0cf80d112ca15ec1b3807512ba04cc4b981cb08ca083a0e5c69901a225942bd8367026625cc03a895d03be1e743d081ff093e12743e282850506060c1b985031fba116441289290fea254c49c87dd03961572099c0d112ca01d44ae84f512d6140431e8971120e227c2c181c50b4a1bdc37786450c9e1a8c0f98929080608442f2894708c20bcc099421184f60a4c11b891683e70344281896481a303440cfc1f3128d03462ba81df033e25c4068897311a214ac3a940d1833e25c4108836112d63ac437886c101a22342108c79f0f46084c10888d08427286c243848501750846295819f12e2251c2c281df0c19067e4a3807512ba211c0c0819f0aea077c51d873712e611a42e2852b11a1067e27d896b0e86227c2ba81df11a214ac0cf861a841f11644a9420d88d22c4a105c7c11d610806295860c83ff1f344b941f380ea25741f7884683df05b40f741f1889e1f920efc07508a225720e8c40f078d073e226812f150107362f7835e83970b541a141af8ae61e3207dc45301d21b6c1dd40d18c36227a03bc365030a0d7a03ac07701a224e403a8ae708ba010c1588479108e03c40748abc81a301d457380430afa119a021c5bf0b7a010c52e8917025e254a03bc075030e2b9a03ac075039e251a03ac1f1039a25c40e586ef0d46390437b863f0de215cc230889f00ee07cc23f84831436254c4b98947073e160475683dd07be0df403a4077913e07c40e6897103961bbc3518e410dee18fc378857308c20dac23d8481128e286c4a989730b0a0e7c75683dd07be01d60b082150f3a1e8403b896b09c2139417a86e903c6077c068822b007e064477c85eb00ea186407d407782c208543ce87a109be13f427a853b1252259436e86311ed208cc03b81e503c606bc11781d083e71e7c3d180ba83e307344b884610f3e1e8c18189730906120405d41db867a02a20e7c1cd12e20fd442341cd89f6251c0e6840f12720e5c209892907c211844b58ea90d4a1b0434c850112ca12d416b87b90b8613320e6c507125213ec4b58947061a0bcc387889f061a211c1f98079011230f20e5c2a7128d012e0258e2a838f0ba402c8e6a82b305640ab87cc837715d42bb89d6837306e41f88866837306e41fa840113a106e642b83e710b103ce1e180f28347017458841a1878603c20ccc3c101e1064e6be8d1d022a303a0c6c5770dcd05ee2328eb282ef161c0bac5731f5505be2db82190dd1058e1cb858514e1055601184c71d1e1ca20a0c3a906a203d41e4413d88060e24235881c8273166c56c41338b1e295427540f380ba03cc1744131859a39da090c93701d22112086c5ed0a961332085ca15147d042601a822d03f9) (ReplayFast.packedGroup 6 0x196229fc4510a7d1a7e2ce82531fd6178a34ac41f0e762ae20b5c16b0bc505c676b817102e6178a349cf1306d11a2e25986ce864b16842cb83248ce7151432c433b86760d7a31bc3331d1112762c1858709391246170849084df07e4137460f8ad620aa261c05d00aa398a137c26f02e209d21dec97f0a3d0d3e7318b1900ed057e30783bd0fda18dc0af4109898604241a7465d8b62298232dc4b50cb315d440546558b6a16dc4dd45259f8a28ba1a7c34f0a4908f6509843e82172854085823d08c62892328c4db0a11193e4bf87da8c93351c4e58bea8c4f20c431388a68c671c9c05a45238a46303a145c28b044618ca08ccddd02323472323c7af016a1422291cdd7062e376a0dac5210a4602740da42c9854a07e41644643981a371418b8dbe8c6b36b418b8db082df00ec0b74607889618320b7cc1718220c3c609403b80760c7418b8de4807705bc6f44003807a00ec001419f833e181c3a88c288c67290c44383f3143918a638787e28c4f03e445b412380f2048a305c87b03022872303c73d061e308a2fac6330b4917c63a582e508be171677983688b33116c1e585d7155e02ac75b459788120fc443b4591889a255a2c7c453089a24c22c6c4531279145e36086d504062a2c28b457188a627ea086c5a50de21bcc360810c8ab31d2460745518a521d322a0c4b90a5a2a6229fc44d144d13ae25c84ea86771bec19d44f38b6613ca239c5b905c211cc1664533838a13ae17984ea8a3b14a42894519883a0a0a28ac82f036620ca289c4510e9911ce2e38473059e175a279c529161d13c6226883e874711541d143bb85260eea11fc58b047d03262a180c8845f0eac11744ef8b66190a017c25b005d04362ba810c81931704064414188b20502276cee70f0508864f08220880313b41f38401109d13b642683f5135d138620483f110f108a611483f107fa280a266c45111b1131e1f084b100a513165538882897f3fb43ea83ad0945073e1cf8471039d12ee48083f911f507a60f482b2895316142c3898e894f0b841b441558ffa0552250c5870b062682225c583089512764cd83f913150e8e0c383a282cb0dfc0b2447788ee236c29388dc88ef14a429589a288cf14a452044658b6614a42f6444b8b0a161c4c844418b0a160c4a2442b88a6114449942f785ee10aa1d1c47f095d0b7e1d18aff13f503f629580fc82ab0b7c51340d782aa035a0d4c1a90a4510ee1d4845701e9023610d828f011910e62d0841c811b0d5438687ef011910ae45883ed1165109e4168042884716042248465149d0ffe20489e687bb0f6c41d83f5125d0f6e1f3840110790ed610d828f0fe20d521d9c5b70d8d0bee22682fa87470fd41f3886c86271c7c12c42a78b6216cc520426785022b54232812f04ce1c4a146c1f312f6050c15e4229851a277a037c2811c82195434f84610e9e049c03740fb854e0c2a03ac075045203ea175c2ad096108a62ca820b8bc215f42dc845f0ef9069e0d381fc840317842f285630abe0c4c1384075925601d413c83dc80eb249403a83a3076a142203ac573026e01d4100829503d60284230892308a2184c308866f0de20a2c7598eb110c1080603a89251246114447c88c3026e161c175820080eb2494486820b00ea07ac1ed83fe80eb03ec46188f904320ecc03a822912410ed62cd834789820d1c18543b386222482105c20b0a920ffa105c90d124a23e43b7820b073e247a105c573026e0ed410c8573026e0ecc1058926845307b41d4847d0ca208a4093833d04d2196c288420b896a082a1ffc59d03d62b6424180ba87bb0f7407d43fb88a205d21f2c45112450f762dc82cc87b711f43ef415b8d7e18d428c40d581aa056a1eac44d12410f060f6851080db01b41e08d79023234121e3c1b312490f060368bf287770a5400e8238876724ac1a2c83907ea247a192c9f310be0fd44f142eb947a248a14bc9a9124d0a4650c80ba81cb11f407240fb81f6247204cc1b30c361b243208e328037006c04c407f803601fa110c01b044108e600d8ad683d3006c1484037803600da0eec01b03d106ee00d83448207006c51a40bb803602ea07dc0fb020606ec14c8e9a837703ec3f18461123e20e434b88f881f720e449580fb123d040e48e89250206243411c81bb03ba13ec175891f052e249a175c4171d4d0a5e2c78397112212d409b88c311f2186c10c8ee883bb1dd414b41038472040c4eb831113b6149c0ee89d508a20baa081c23906220774492892b08a6010c2938923123e04dc2c2810286230d440d4810485d727544ee81370e4a2742153c5ef09e502fe05f8440852f006c22c859508fa1dac14b87cf145202fc153423983760c4431e84fb121a08e44e989d713062764175832484732434188863d124220e448f83e904710c9625a859115220eca188c91d042206ec09b832510420c444f489ed11d214ac2f686f30c7a38ec4c34311925606ec486832510420e6449283110c7a0eea188c587118614ac18843bb826e235c29586c7039e1bc42308eb107750c96490890d08ba20e4192817d10e90eee1b085df0b3a26221daca53039d0e8e295852711d50e862608a0e847323e448f823914fe1a5a11cc12f047219643a743478bde283a175c39f13a10ade36c835104da148a09bc1370b6224b20e3c1c71d110a361f389e683bb)) (q (ReplayFast.packedGroup 6 0x9e425e870d03ea086c5648355051e0acc0b380bb146201fc1a9824e8c8722843d488d2858b0b144b4446788ce23d2138c27904e1183e22f80f084e3086c36782708c07190c57b8321062a30222b6c3f31551000e001807c834b157c2b681a5159917ce28185d7870e04b426e45c78c5e0dea288c511112117062cf834684c3309c616842917dd052e5138a0710fe06040a5415584c2055451045a78b0205d21f6c3ed0f9116461698e888aaf17bc75f835e8a9b15ec723454b881a00aa292c6f10d5e03ba114c22913e913b61b686ba86f70c3c58440159e223bec1eb837b002a1d5a0ceca6d033909860aa8524842725dc7f6411f9572047c1308213023a2f6a130c11f04c22f0a245c3e907de22ca137c26f027625f221bc7b7060d09562b082548537338c66e830f19bd0a662bd859d0bc202d42ef87db05360a642768383086e122a289c8f10a52287a277c4b909dd06361cf818c876b0a3c127c24f0b3e0ed2288c1b3118513fe38e8ea30d7d134e234858b0b62204430185f8899b225c0d988c882bf15d416b815e897700c410e869e890321c40c08a08805f086c147802f06a911de011822e817f11ec1a480be87ef103c75343a3881a00ac261828484ab15ac2b7825486d716c4368427f87ee162417984691309057e0af854b0a9a09fc269431187ee0e5c2348ea8847b115c11e42cf88be0d7a164c6ab0a3d08f61d4823c856f114c41d41cf8b6220dc41e81cf107d0a461a581a8850b194c142802a838f0d440e3427b890a2b7a10cc52b0cb107ce09781f2841704bc21841e985e60fc411f4177862220ac2b5855f056e178207ec5b512ad03d62d0850880d70b842eb85c700d60b3c7898362806b03f44128a17006a149c0bb80fd03d2117c29385b302ea169440388270de20b4c1d486d504ae144419e80f483d316cc1fd85f3119505de10c80fd806a16cc29381e9085605dc25d8513120100d607e88250086086401a8311041609ec41385610abe15fc29081f7004200c43fb82231c621bc436388c1119204bc1b54035806a25843a388d50dd6114429581748433209400e8035142e04fc10c422d855e08d210cc8d50a561bac0ba81a30b2103f601a80fd03d2010c215820112c224f41fc85a90de2086446a85c10d8d08664b083f909fd07a62a48035142e04fc0d18957058624f471886f10d32093415e40fd806a07a4021842b045a161c07e831104f619cc10c852b093903f64b0891b11aa24f41fc80fc845b22fc25d88f7120214ac2db851283d3068c0f4413f827e061c154829083d3163c50b827b02ea14ac41988c50b4e232209fcae708ba2b8c07dc481017501be1708598806b03ec01a806f059213240f4822d027e0d3e21381ae80df00d407d806f059320941648fa90de216c42ba842b0c2101be7d486f10dde16c42ba81e9045a0b243df8611099a01bc22888ee85931324213422d9f521bc432b85b10aea14ac5878043002624020f4cfa90de216c42ba81e911c623842938b0e83d33ea437885b10aea14ac5878910806b03ec22e8549034601dc01a8fa90de2195c2ba84c9045a07a41b2812f0d5211da0f4c0431192004c47f4035842e0d9c0f48e6f0ab600d4164422d9f521bc432b85810ba216c4116844d0d8e06bc29388e2845b237c4df86830da507a610b827900fe0e0c0f441a38746152422e8077069202ea077caef01dd04fe226845111e503ee09f84c1105613f407d8fa90de21a642d888270d8e230c45f88c90e0e1c3c4628825118104fe07d8fa90de216c42ba813f0c223ea437886c1104e10ac41588250d16050209fc52b01f63ea437c866f0de21abc34c88bf11961c4441288c507f204fc14688c8827f183c22c8fa90de2195c36c882b024e155c3548367118103ee22e85bb1f521bc42d88575099203ec308871b09fa13043d7830b0e2608b4415834b03ee06ec0108031030e02ac053813f06d20d3c0d1857d0a1e1eb238dc5b11f521bc42ba80fb0c221b04264844d01c2117438ac35100ed1c4e2dd8279059a20ac2c7470f9f521bc432b8acb04c903ee22e85bb0992152438787af061613f41168727069602ec0c380ab15ce05cc07d855506ce143c0fb8021014e0da40d187ac8e1f14ac2d088bf0e2220943874711919e22242fb88c08e1f11741b38b2704ba03c455e470785ae1b122ccc40d0b311516019813a8a870a6439c410d8ae604342a28543150913fe56282c509fd1c0e44a88c70c362512375c57d0b6a16dc4ab874512351b9e1698b02841b162c1064165842a0592016c4570059035622b80d5115d1ace593852b0df906960d282588be707b4488436b9196231c2f988c8843322fc46088cf118e231410c84b50ae60f9c1b546738d6617fc3d74407910a0fb420388788193032433981748b3326042cc435386a6085a189c3fd0e0d09c610d831304e10ffe1ff83f507e221921ffc3ff10f91b8e07885b31f662b42127c70d06aa29643f7824e8dc322f47f5824e8dbf0ccc25846dd866612aa36dc1c51909080613c82930401029606080a48da7229445c88bb1116004c45546cf94b229d2362c3fd0ab91b0e22a843e8d7f0fbc4de4267944a26d413389928d7b3c0c1b146b588b22b82359c59b09fa03ee26080fa8d570d2c05d415b82b6151a24ec49d0e991a962dc81a6893b12740ba46598366) (ReplayFast.packedGroup 6 0xc1bd8dd4800b0bc40048cd306fe004400d8d1d000a377c0048cd30196000c6ea800d1bb60134042c0af1bad0136187836f0eae0f5c310867d0fa5000e008800919a600341ac8c8b02aa375c6ed80c10292051c6be8d59010a303c29180030bf6006c68e8015000a377a00dc0db1fcd0046004801119160d646ea8cd3003635640668ddb014e00246698ddd001a01346078b010bfa1854075401b813a006c6ef8383025305cc05d407f8ce21a4411b401b8022322c78181288023002466983af002204a403f401180220e040048cd3028e006c6ac401181120c346eb8ddd0012334c0068ddb0182051c6ac817d1a3a065c0088ddf092e064a0cbc00d092a064c03fc07f1bbd064e1b7801512f105f60b3827d1cca036c54984aa825337740048cd3181e00f400681291bb5055619385ee80370024669801b075d046600482b282170524645405d87ae0b2202cc05d1666376c02e82c1065217bc6ec8e77070a377c04a8de11d7e137c60780c500c605946e9810b191601640cb410b8012334c0a482a91af9017602e8dd5092a376c006810b181e02f40578dd882170cbc2f780a8817b2c047c984ec815f0cb42f7405d846a37546ed8495001a02bc198805d1a3a37546ed8ddd0636002466983b70bde27441e78ddf094a0d7a02ec05d02d214bc6ea8ddb092a0034057cc0f1602042c302862f09da376427e86fa80bb35f40048cd30e3e0d6a004cddb1f22303c0048dd503260462020c041010d00266ed805d1bae06846ee800d062a00243488f5f017a37641ac8c8b045602ba004c05d1bae06846ee831506de002424a8f91181e03141c640bd8342377418a8f3f02aa0a8a02ec05d017a0cac60740bd9bb605f4645800d03423774190822b0c0a18bc05e8009092a064c1c6417d834237740068ddb06c6303c0628321039a1a447af879702f90d8e02e832b865639720e6cddb034237740048495018a0c8405641a1801211740d080f1081a0f0c0e641a180123e446078495001a375c6ed852306de03141c686911ebe08ac7898c8a8233002424a800d023102b61ac80ac83330cac38540ad815a37620becef31b41046658086050c5e1aea004c0f1001a376c0048ddd02fa068442e81991bae04641608ddb001237740be84970e12377a08cc363181e376c0048ddd02fa06646eb8dd513020464085c00d1602181431784ed02150d8e0be8f4e83430c6c1908dd5181e017472e4199801237746ed831502fa055448f417d801237746ed82e11baa26040cc8dd702aa05f20ccc00d0662303c58086050c5e04646f083730d7505f600482e1130237541868ddd1bb60ec4006817d1bae0cc46078b010c02187408c840a82fb0b846ea830d001237746ed83b1001a08c433c861d0816126c24b8d7d1bbe05b60b6818882bb1bec552412986e2125c0944155879a0f446ef8ff51a39046624d84971afa3a046ef40099bb60ec41e18dd502320024057cf91181d0026004800d00822c042fe8617015e0cb46eb41199bb60f0c6ea8009076200347a78c0f00822c042fe8617015e0b646eb82b9021717bc6ec4009861e0c746eb8009181d03b6085803502a900360068dda808b03c407680d907890036022800d02fa35f40c38f03181e3c4c0538cd3003e04440838d1c808b0034781817d1afa06240b48d1d001a303c0888f1319a500360ae80451a3a00346ea8c0f023204440d08cd282bb00340968dd4808b05f46be8fe519a6322c38f837e801b0034186831d0112303a006cc8b05a601141b1817d1afa0aa46e98193181e018c060838f0d1a06640c381930182023c05d8de1042a19dc006816102ba377c68e8d5908f61fba0ccc17d1afa0abc5a88c0f16aa062457c81691ab204640a38cd30332173a1b1c09d06c50116645808906720cc46ee80451bad064e1b98de082fb05f460781931a3a043c7c88cd283271c7c0c983d39ab2050c66942f19e06322a0c9c17d0d0a303a0bec07302fa064c1e98c8b0e3e0bc21e9c07302fa046c66983d303250ebe0a48d7c86ff051c6ac435b828635621a9c5c70c090d2e2ed8dd885e305146ac42c98e3e3472159c14919a509c675e8475075d02ce059861a84d72bbc3f3424f8dfa00d412341f5807a04a20a5c3f31d5104d618684371d7e0c1c0198fed0c9103761f483e31081008601082f0805f1084244400f86aa049c38681f504362b2414782790b7618f4025800f067a0acc16480bb003604d401782cd15ce208406e8b07058a3ea437886f30c5609ac266814a81bb03c40db85bb049e0374665824d0d6606ba127cb491af633442e7814906b63222017c2b30e1a0d5413c828f001e086c56480bb026a18f4164804b036e07d401785bb0c86093c06e8dcd04e21e3c085427181e2091c668424f967236ac1588e4704e1037612f850b044e093c06e42c9959209e456380ba849f08541bf87350baa2b0a06ec21504be16ec2858227168a173c21a87ef1a36058414386670c6203741b98dc681bb085429d80dd049d0ace1a5800e84e335d46db8db50932257a127c2150a7a14ec2ea84df1b8207542728da4801f1c340fa830b03aa0a3c28f855f04e2003a025c4bd0a3e0d5410d8ac9056605cc2dd82790f0e093c281808909ea193c13c85bb059a03c41ab8355086a1fbc01782b115ce107c34a804b10710ace25e82c8849f)))) (q (q (q (ReplayFast.packedGroup 6 0x6e4248581106601044248fa90de21b0441980eb00362112075c833006a3ea4378800f106e0ecc260882b09e1037e007803481b7398c781833a819f3f4c12e40cd8a5206ba065c0430a5a25d2062c2d11cdd02de28080cb016e03342818f130e960312066c5031cc60b9406280cb819602de22e80b681970ac4065812d055e07242a640cb855e13742b2854c818b106c11a40bd85ca0b8428440b789b61712057c459016e04140578217069a072c05e83668187190c59a40c18a2a210a05ec5cb0ab609d205bc2790b7a116405783510b9e156c10b8ac7069206ea057c45900ed02b63ea8a8d04ad02762c58469072e0f8c2d88577102200a41b586130cba17e40ab80c70cd20dcc10a8b2107bd021e25f8c6e810b03a447d407f8732149203ec807008500ae20684c3005501ee2c283ed067a3a2a032c0550ff50166024884b0a4e0164296884509f621242c081af100e295c169883b08a21134420883f1cc63c4c016405d8092212a02cc5cd0b960d9c419883703da14540ad404d8086210c024884b0a5a162402686cd09ce20f2026c6c10a2e0a7422f883a809318f441a804909f63a6c422882f03b207141528004809318f441a8849006a210c27a882f03b209744228047838a0012020c0430d0620ba01ec5011085006e30d882e802b160c2fa84e8801b26c439f8a8d087d002644a81b3118d0016006801b181e0014186800919a600f46ed80c500fa18143178003069500166ed80031bb200146ea82b90012334c00d8c0f007a0034062831d160202f439785fb0bfa1254264866b00ba01d417782d51bbd001600a82c11cee3afc6ed8de1002a0e146ef801b181e031426f8063000a35f40018dd9012a0aa40b28dd28037005459980150662000c17e4015800a35f40088169031200540028d7d002205a45a88b551eba095400484a31bba00146be81690006334c7ae871f06aa3a9c6ac8443048e21a40978400802b00146be801102d2000c6ec800919a600347f3801b003e037c15a81891ab2377c22283350852148c42d840d049100466eb80051afa347400883d707a2377c15a8ddc8023375c0018dd905760dd468e804105fe005430c87f5068612e4119861f037a0a8c18680110012334c0658069012a2d3c5a98de100f614c4271850d0a5a0e1c6d080470bd6064402481fb1ab1012603480031bb202540048cd301960aec02385eb031600146be83750fea0d0c285823308420c340248dd302c20a2412f86ff0f85012613681fc802b000c6ec8dd71a3a0104151830d05760dd4008800919a6032c03480051afa02540068ac101fe1d5c0678b0502a2089c6ef8d591ba60e1c6d08047002a0d0c3438019031e373c0ee849304da121476b401580062d4428580148083002466980cb0006376415d8375001a2d4433a86790fea39cc1a180ff0eae033c582850b044e377c6ac8dd3002b01ec080849304da17743524011981e148c0048cd3007a000c6ec8dd706ea00346ed80c51635001608c8c8b000a06146ea40058022046464580051bb612640018dd9001a02f42ac4011800a376c24c80c7000637641bb800919a6003418680111bae00546ea8049057202f41c68c0f0d220cbc33880b71bb9005600883291bad004618680031bb20aec0028ddb0932031c1bb838d0d22004479f82f880230014004804c800b000c6ec800506da376a002cde100b200146ef80150022376a00ac0151ba608540ab80051bba000c6ec80950012334c0208c0f00c600f40618f0b010d01060208dd5002a374c10a80051bba377c0cc8dd700d2376c0018dd9012a031c24d87ff0c5e02b2020c0151ba608540ab80051bba000c6ec80950012334c1db8041181e01fc0328d1d0292322c04280031bb20ae40048cd300920b64336866b068210840a187ef1ab101fe0018dd9012a00146ee80151ba6055c10a8041181e0024669807f02160216186874880ff00146ee80151ba601fc0638dda80ff000c6ec809502ae085415c800919a60edc0248f430ce20b62020c063063e030c7858040802b00146ee800919a600346ed849b002a07d460740158232322c0028ddd1bb6377c0048cd3002a375c0428dd500fe0652042c3370232021200ac09702f20e1405d40119bba0c3418d83151baa1c2c6eb40059bbe001400880150232148c042c749191500566ef8ddb000a375c006800919a60054607803d018601f4302862f000637641ba838e802b0054008808a80b300240858cd2802b000c6ec80051bae0dd415d80111baa005402c868f1bb6031c2ed40598c2e1fd40048cd30092000c6ec80590681017630b87f505de016616d8421099201d424440118666004200ac003015100466ea80051bae00346ed80c70672303c1a98b00800b000c6ec800d0e2e37546ed80c7000a0c341978c0f13922c02002c3851cee00241178059082d000e0018dd7015e0042001c0051afa376c0018dd5010a356404881530182017400a809d017605e46e982151bc10306187836f00d22a7a042c015013a04a402ecddb00063754187836f000a35f4063800919a6377c24c838d02861a446ac8f3f00ba08c200acddb00063754187836f000a35f4063800919a600341c183491bbe12641c681430d1a356400a87ef1a39013602e83d2800b00446ed8085001a000c6ea8005181e2c04302862f018a) (ReplayFast.packedGroup 6 0x3c40268ea7010a224c44680f90d2e32bc23083d915c9021601e804d07d2224a026c89509f60132027c0f1009e0a12026c507009901f6158811e809b00f448f89451d4e01e402688fd038a022475381d9183204740898bf507b22f7a026c91f00f22514753804d011201f401081d7010a071447e4085923e3064202805880fb01e45e98405131a07140ec8bc6809b247c03c8ea7128a23f40e288c70bce02dc4a1402d809a14040428943112a3a9c47e8e61129616b42af8379118e0024381802d0a561b24021864d00fa1482042c507009a02141bc8ea70202223444880e7007904062838501009a0de4753803d01b606dc0ec804711f21e942b640e781f20bcc1f981351a761f5467740db8a0e0222026c37902420de407381011d4e241406d8937113a0c342d6856103a23a9c044804d007904862838926820301640738e6106f225bc06d89371d4e24142d685610ca62bd4493896307d615d4467852b08a2134c10682791229039e1bc894481b70de44a28ea706f216b42b080851cc225bc48283b1007a03c407c869707d232bc230846908e226c402c86c312a1021606d808506f2048206dc5ad01ce036a042c5ad01ce158438280ff010a0de475381d9000a071444940ff81d200f2042c0e70b5a1584382808481b7158438240859d4e021401e40ab816e06da037ca05016e036c05583dd0b2e01bc1a240db8156036c26285030445036e05580db025102ae1ee80ab080e13841a2806f015613841a2840701b711cc1ee40ab940a149c2d983dd01b602ac1f081af04ee05d4169857f132e0eac07f859907fd03fe56c848f0151036e1f0810107c2168406d89950516012409540db88b20f842d080530422012416180ff05be0b8c27c80da81ff16cc05580fe82570f841d48981132a2bd4169834507fe29a42cb41018fd613844ca8344815702ac2c780ab0232040422683f107ea01ac42d4101815604640958409020104ae035891e8157010c05583e1025604cc2c0880705a626040dc4133823201241f085a10452260416987c7100d04ae08c80ab025302dc19240ab87c2265408c80490b1a04a405583e70256046409980b709fa282a099c119088e170c1f0852d097212ac16f846102660cf440c412b823202dc50640ab8252010c08c8585088e0f8440382d30a9202ac0ff80ba8253046402485c307c226540938571025216047d486f10daa04ac10f880705a602a427e833d102e27f2095c45313fd04a62298a02824f02dc08cc45100b103ee08c85950b3a09742a5830d08ba12540ec810b000a03ec36e8e631de6093c5e48ce319920ba467240fb8a92120c07d411995b2117444080bb090605ac571410b9e0604b473141058a8e010a059c1b301650406226887281ff149c2d340eb81d2224a072c58507d9038e09686bc81bb116413d40bf87ce058a046c00f01190186437899c80bb18d460340598006257c280895900b2256c46588990c361b243208b070a0e248c0f280791081016600184fb12bd00b630d89990a81000e46580bf12b6000c4ac852b005a010c02c85b30b060372016c02d0006256401a88cb0a5602fc4ad85830a8624442db817500c216444134003805a02fc4ad805d016a080431e87db0bd2240444c81c500060aac05a8ae90fb60d5c516801680bb02fc4ad8043097200b42c1850300ba248c02d8e310dee191431e8901113214cc4a0405d808600b405f895b0b06232c28180e300ba1bc41118e3081c7248c01680bf12b6168431e88251202226475e85530e76250420a8307038a168a02ec6d50cae12e429485b30b0615cc488863d060607b413486e90a36049c0978395067a11bc4a6402d92c216c405f895b0b06232c01689590a5601840ba82d30856209c057814100b100b64b085b1017e256c2c188cb00ba038c021802d0a52037606e817481c725844ad85830a06248c2d286ef0d463a244a689410446239a05fc4f512b200d431e84f5160e226446589590a5625842c08fa90d061bc4021864b0f5e01f60f3820680b3232c02185290b660164215882712b2010c25b88cb122207b42948457075202fc36b851b067a10ec1e4894105a6161403e40bf80861bcc33d820305a61cb44c0402d9196010c48881ed12c202fc2c0842b104e038c4ac802d0b4a10ec54d86f081c7232c05f842b104e0ea44b080430a5217c457a843b07c20cf437286f10daa20a206ec0af104d02fe0218529035e258202ec2d305c60b94491842b12660c4c4a0405b87c2168428182830e7501660ba8585128101363ea87e880931dd423e804904721792024c0b901ca115405f404585060b9426c83cb00b6011201ec0490037212c01e805d1076006c424850710720b5c41e8abb0b1613ec422882f05e60bd434e82b70f7100f601e88490036210c05b84f5108a1d543778e411082006c421884b107a1cc403d84d7107e01064288042807b00f42838839009a2104228884b0b6215d402c804309f6211441280dd1066010429586e681bb15d40e7852b106501662ba85071072149c02c80e315e216fc0e7404d88be15f405b88430036212420784fb108a0134116885480bb210c05b805d0a0e212400d85031085017641d883d01ba10ac420883903e21be402e86e51091017627d884504fe0b5c01e401b8b42006c02e404182560ea41c480650db1)) (q (ReplayFast.packedGroup 6 0x742328042803b16544a4855f1056147c18289548033010c07e8263117d000e024806f00060134592801d004e01f431e858f09ea112c718874d00321bc203ec45f0e9600e61728692804f007423a80271f6a17c2013c04d003a009c2bd80030c7a136401c404d804e18e2024c0fb003900e623a85b9033a09c41124027803a02dc00e80fb0ac6009c13c820f059607e40188039158e1f82013c57f00de38c4378801d018a10ac2ce859b00062c9400c849c803b18f400e802714ce04fa00ec035004e012400185d1003a0c3405d81a9067a25640728942804f01f400185d1003a0c3405d85b50ae6009c04e86f100b211242138610804f000c03e804d0092174400e830d017600d4250806f1c62016437886af004e244a03ec04d01260072026c4fd0039012614980a1052609e40018049041e01f432f804c80fb000c024806f041e174400e830d017616d40b3817303d62b9c01a853f084e181a024c293013601f2013c79b1285007607a859b0c7a0284149801d017e04e4001863d006a14fc07a80a10526195400e859b017e001c40280dc8007009c0018a650121000e024842b015e000c0bb806f0e8618f406ec0350952109c30640bf84721782013c5e50bbe158406e83ba8033112c2b9804301fa14a425c88bf1182231c01388c48007031402485a108320314024842b0b42006442886e3020a000c08588c5017e231a085c51d008504162158b270aa23eca081ce331f82206a080c909038a228207fc12d06d103f602188cf0a52049c02185b300de1d32062c2e5016e03144c085030a021072062c5b9018a179415082cc818b03ec06282ce81f702dc25e80b5040203f417280b5097a02dc10080fb01fb28b426e40fb816e14044cf87db0a061cec25e85f3016a13d414c85e90df616e42bd865106ae143c70e8e11000a23b4272889c81df027437885730c2206bc07e409d813a16a42d285830b0a3ea451184fd07fd0276077809d0b5103be2d482230b4a13f4220409d8b3a2b641f0806f14ce17840818234808b011404e40e7808a0afa041c045010501d628884c900ea04dc4968fa90de2039c46186c701de0c2c1a883d481df14ac14b40e78d820412071c4fb099a174405d8951119214ac4d286c90c82225c0f28079007903562d5800c811f096c14a808e8193103c00640bb92ae02ec06480750a0e2552064c9210a0a255205dc9210a0602544a7804f119102562a4813e812703ec23980f0811f16542f184bb03aa1b8201cc13b0072023a048c485090e02ea047c5550d69011e4c98047116d013676b813b003e013200cc04900a500562d486f10d5e1a6404780150031023e23585370f69021e228817f08da127a033c06700c6078a00cc0451e86021c49880ef074a0e9c00c4087808a0ee41ce839b1df100562d486ef1c821bc434c81c30a720054576854f077224c203ec13f04010116022807d012201f40478587010d023e022808e81233ea431e87aa811f169403e4087808a01f401a87bd09ea206c3cc40458de201143c9864b011e024c3b0852b0cc60822022c0b70de201643158091011e1144022814c810b003c021407d80fa1e9c006840f0efe0214316869b007a028c3c2408588a6024404780ff029d01f603e8059010a1d0402c818100fa0164042880d012a01c440040858f1602140068091007a1dfc20887850ef20e7c23186090d6219fc0a584fb0f31021600683e101fe1bd203ec7a700fa116438a407d80b21404228809501261dc2036c5290085017e1768688809f14ac02781b302320434169811900b2017c17b874d0b6a16dc44b80af111d017e02f88970b6a1c9444a405f93020f843a685b31d12010a027c52b02320322026c2210a8a09ca022c181007900b63be81a4805712d410c402581821bf459381b301d5008655e8abf0b9d0036006810b004200b401e8ea7001a1174073807c80433a9c016804d001a11740738087007a00ac7c880f11e260a0c01282ad094e00840364025801a021c22e8f9101e20a0c753804d01ce00f4015857910aa01ac01085691c8d00863d287e9078e230a006c021009e0034010816d1e06013401e805907de038c02f81c0804301340168ea7001a1cfc01e805907de15e42e98021023e0ab424640218c1e008402280f0804306dc0268ea7001a1cfc02c803d00560214087400d80421164753800d0b7a016406a80f10dda0134016803d07de0a7c156876b020211a41268a8e80430134016803d00b200ac75380250faa03c401086a70506013c158810f87de01b43d2818106f9013e0278f4e804b013401e805907de3a9c0128f030426021408082e70b2a26ac0b881c0820333f46a4810f1b3d0096026802d007a01641f7802b1d4e01f47b08fed0ed600c423a82e703a60092073c3d90e7e12b2043c45d009a3a9c0db847509ee14147f68557070e021c2e9853507a216ba043c02d08ba0bac2a64085856200b2015c04d007a021404383ef07e62244142802b00b1021e753888d1d4e00b4026808501ce040401e80f9010e0ab457982cc810f32bc688811f03020524781808700b10406546870481cf3a9c016804d007a02143ea80210d4e0a0c07380f91a320ac46888181160e116c25840e79d4e2232042c085009a00f424580eb01e23a9c01e888d00b203e40c08caf07b23312042c03d01d6) (ReplayFast.packedGroup 6 0xe2201cc09d0dde390402c807b15da252a01bc01f10a900b61708503005a0e242488e8900d616f403280371eea08f201bc01f00aa167427e80d6805b1244789801f08be00b42488aa508ee123c05c809705c200e401b83c90ac2159c3be850f04a500b601d845f05c200b402883c8805b007c248803b08be16ec02a81b50a421ebc06c80d3005901462b58520809b140c0db403b8076007c22f82e1079216ec00785ff0a1e095201dcf13092100de2b7803700aa095a01cc6cb020e0eb41e4402788b2006a00cc01309ea004c01d8039000600ac05b80270ae6269c71886f10dee191402c8043009613cc40f8018809713cc444403b802613d402580170c9e00e400181ab005602dc013844b1c621bdc31f863300b20134451896f1216071401d81e0809b004c01c804b1d12006c01580b7004e13d42258e31097a01fc026801309ea012c00b864f0b4200e4744801b005602dc013844b1c621be433786f10d5e24cc211897b061e0c7432387db1fc2015c19e8051177a0514218404d802613d402580391d12006c01580b7004e112c71886f10d5e1a642ae89330fb60cf43f9404b8056004c05b8039004e13d4001844b1c621bc434c82d3009a006c2ae893d002600e401580b7004e10ac25e84f5089638c437b863f0df219bc169804d0de21a6400d855d126624dc357806d118a00543ed8359067a136c319843112f6012c0a286da802b006c00181ad0362019c49e897b010e060c00a406d80361574449404d90a2004a01cc01308be00e42f8404b816e10ac47d831311f900fe00f8366802700ac00f80351206012c001896911363ea43788657119a11741b38913002600fc021404b800625a444d8fa90de21a6402c84030df219bc35785b10b0e02c4213803f122602bc412801b051a24d201fc5f7007e258a024c19f005500fe7d486f10cae092c132403182be00aa010c19b08ea09ba00dc0210062006c4aa809d0de21b0402c803f0092010c05b80e10b3e13f41a340498036255400189571192008402c8581016e253c3418896807f2324018801b12aa02743778e410de21b5400189570436021413c808d0a5217644a84021892a006c4aa800305ce034401e401b803600c4010802b00b2003401e825b09f6225c0478079142212243b48c2c803700c41c8802b001a103c12d84fb011e225c00d80f100f202045e48b67025a0a6a018c01f0062255401a894f119223fc01f8931016e016400189570b62161c38c8529008612f444b84f512a217dc0e2890f06ce012400b81ab1f8501261ab851e807f000c4ab882509ea243c4a885f7112d00c600683e1004200ac018840f11fe00f4498893f0492028c07c86a1112e18940914031927e00c44ab80e30a02253a018c021005600341f0805911fe00f40c086bf01f21ae4311812500f2225a010c30d017600342088413007a24c402c8049127d007e0188021003e15ec2bc857d036e012c531864311ca106c53e4031803e00fc2f785c90062077a01fc021003e00ac2bd85790afa01b45ce83211742105424a81b7174a2cf40268373007e0292036c01f005615e42be831700f900862bd81b7003e01b4010804d003e15ec2bc802b0afa292c53c8a631506190c1b98003058a29ac0398a7300d20c541588a7d054a297c20a8a6f018e056424a821501cd013600f802b0b920134551831703be2a72026c01f0b9201d4026801f005615e42be8b9d00fb0c6420d8bae80eb007c01585790afa0c5c190807308362e82039c01f0b9201362f78031858e0d7a010c021003e17242bd85790afa00c415884b108561cec5248b43040a1d34321403180ea007c2be81b916f90086586801f803e1724440401f8aaa156c00f807d05620aa4026825104a6041c0188b4a803f007c048857d01e215542ad802100e60a9412c871f0126012c52f814314b5012e2e4804a812717242bc857d14a21da42638ace812315f40788579004201cc1218091007a091c5588a5115561da408b8ace812300840df857d01e2172404e86f70c7e078c01e80eb00962942039c5c914d6012e78180fe804315e412e804c803f007c01e857d01e217242e5857900962ac4010811504ba090c555404b8af615e42be824f0222046c0258b1c803f00f4039857d01e215e4048801f0832014c596811b159d02462aa855b0af2033c3dd401f8b9212bc36f8feb003e029c731407d817215542ad82b1055203dc129804c80eb15ec2bc81b7018501362e4857b0b9615e42be80f1009901b62e48244809b093c010404b84862b6a024c0e909fd00ae02484fb124e0124280804b026e2494448802b1185012e461804b11f201241f2845307ee2472025c891009202642808924809324ac02580b707ca24ac0248573026e01b404e86f1009a1842036c92b009204dc47c858702ea013603688c2809324ac024804b80ea2492024c92b0092027437886af009602dc02c80fb125a1f6c486833d06a2082c4904049925603ec02488f90b0e02dc25e84f51122169402c891d125a249c03f85f7124202bc4864049897a200c0d588f909ea22440818926804f0ff454b401d803a16542ce859b000625b405b896711a6040405988a0803b000c21585950f661654469859d0b3625b408088a1129215fc00e867b0d02186c4b380fb0a06010c275892a803b165446980590d62))) (q (q (ReplayFast.packedGroup 6 0x10403580410112012c00685ab039101ae035804a8083032405b845b002201dc2f780410022032405b845b048a01a40db856900a101061228069036e36b4603802b1b6100e670c84291acd00560398038802701040098463002901e62d887010d5a09aa015c317005501d618e802a80e301e4015401b86a2006a033c47f0035018622a801a80ab16f400d4045889e0112007c061001214ac000885100120184002800b0a56000427a806d00aa00fc007824100e213d4281802b097a1f6c2f9897f06ae05ba030c0430a52002202ac01b001214ac00080b700b20154281802b0d5e1adc033803c80af113400d81a300c1001631e8004803b010c0008069101d0016002801d0602015a02ec1b7005603cc09687bb0182017202bc00d0b5601d42838629005614042dc8e9b0ed2067c0db83bf01e6017406080570f7500760028507001a025420b400580ea076403a806d00e2001403e801d00f501f603a8011018a142203dc2a50bc101d605082a109fa13ec0508361012a16e4166829307760a44772838309ea010c20a873b036e01a455640018002259a02ac00100a901ce000826680e30004080406f8002032a036c00112d901a6000864280c700044fb40618002109202fc0010901016e000860a809f0004313404b8002091a020c001135900e60008a1c806b00044a440218002246200cc0011211005e000893a802b00045124013800228fa005c00112e9002600088d2800f000445040038752006a000c0010012250c0038011000624d44b484530b260f9c2d886b30e99001e000800701e900060058007000212f407d80b700b21d5437886f70df21a6431f866f0026005c281880300b60b4c015842b004200d400c8039126e214400a40398d8a20ac00d4035927a3a0c4a540218016004c28184bd000e0ef405b88030b42105401585d70c05006600580130a0602dc02c84bd0056200c07d80070eaa1bbc35188cf118a0c444634013809e002c007800b145a02d2003c00709ea13f400940078016001c10e87af043607da003c4fd0016001c2dd859f00c2167c00783a08017002c27a804b0042010400c40218072008400180410036017c04e86f10d5e00d402c40398036017c02580410016000c01c80430a5a03f2010c05f0096002c10d870d04f20d5414783b514ee1fbc12c855f0042200a025c04b00bf013c005404b8016027437886f9008210ac00185730086012c06688c500b2140c01581f1118d012e021873710122352020c0b7001500660058011075210e457a400b8006010401580130016006c00c845100e9002e04e86f300120a9c2b9844d0016119c2f6400b80de00240d785130dde390437886af0016017a00cc003069e0062020c0110006012c213809d0de2002415380408097000c0378009095238c437882a7084e01063df8934803300244b4400b88e210b428689c48003000c451806d0002140c015400180da3ea437c866f0dde390437b863b0de21abc34c807108a2006412f8009080604f4043804f015e089c00d842307262bb41c58215050e1984803867101060a340318001001601a416e8322803301040088019013a1bc403682e500e215cc025804302821f6c00d8895067a0392020c88f0012226c00188a300e2224c1fc85730dca1bc435781f30036012c020407180b202dc036c0091135013e2818018806f0e2400d403592361e6c4a5400980f601cc01a800309920024295804f010a010c22e8109006e08b40d7806d00fe113400d406d80da18dc0e3400980e6010c06f803500fa231400885c1006a01ec06f807d118a01fc00d8011005601c404e86ef0d46233c0f4800880ff16841a88141061602f203ec03500e201ec2d8809d0de21efc265835d118d01c606f84c9006a01ec04e86f10d5e1b042d088c100e212cc26084cf09a2170c169807d118a3a2400d8399025e07cc21981db00b101f6008850880e3037c46085bb099206dc038845f105601f400d8853025e01446aa4071899200d404e86f10d82231403f82d305ae00ac27e8e89119e006c4d286b300e101fe01a809d0de21a6436084d509a2170c2a784b50772233c1fe84fd005501f606f88c100f601cc01a809d0de21abc360882b00361134097807d05a613442a7842f08e2231a03ec0110056117c1e588c707c2017a03dc00311aa013c01a8073013a1bc4295864b0d82000c26482c5008611744d284d512de0b4c1b4809f0f5d01ce01a809d0de21b0400184c90a8e0b1401a809d0de21b0410182d30daa01ec027843d08ba02a401f807280f7160403d8035013a1bc429386ef1c821b5403e82790436176404688ce80fb160403d801b006a027437885270ae60d94460407b8a4e16cc1fd807583460162039c33d0782223a038c69907b60af202fc6ef0d46390437886af138a11c402f82151d5901b62c780ee80bf0e7c11f8ea900be10b2035c4130019019e202817a80cb383470484291ac1007e00f81a680c3007c0984057803e08ea028c01f0a1d011e00f8e468077007c23c402d803e173a008c5070a060044001802d0746004401a84a9007614fc262801b05c2117c0768e3100a21bc2008c03d005a0b8405683a30076006c552833d09fa05744b6825d03b200440238061030201c202ac05912321e6c4a440518d5e0d7c19e842d128500ee24882e11e26) (ReplayFast.packedGroup 4 0x1ac433d85468027002c010801905020bea004c017001e13d400888250012167c1a38057003900260048017001e13d4000852b0ff22094013804306160cf400d8057002a004c0c64027802e13d4034800100ae203a00bc017067e009a00bc017016e003c2818518804f003c00b874b001e005c05b84db0a0610743e540178a120044007c0f1009600c400b80050832014c0078ad3055a07bc0168cfd0026009a007c42b001e10640298cc515a2017c014805a806302dc00b81b700d2009422e80f1156e014200bc057002e00d413c8005001601143d9800f036e02dc02c805309a5005e02280ab008a005c02681ab006213d400040178f660014007806d00ca005c030406580da001400585b1008a06ac007865b0001005e00b800500161ecc00780b70fb612f402c807900350136026804480c3010c031806f09dd0116002800b00c2016400b842b001e01940108045006901960308059000a002c21587b3001e09e402984d30069018605b8069004a03c466440458aee16dc309866501460112018c017001e1cec0184045841a011202ec05d0e3e1eb201cc03900ca01d4130404780360c2a01cc0391c2901060c3806100ce12ba01fc061007d0096020806b008202dc0258025036e011c2e6824501aa13ec6d88c070aae00ac6d64047808e)) (q (ReplayFast.packedGroup 3 0x342d58005030a0004002800d0822022c27d8ebf0a0207241df83c300760172002c00101b60004003803709f600342d584110192001401780490bde0c2418380b900661e2401c40078002003420884fb00460c1c2d580488007141c000c0050012000c000803e8007003c000800300aa002400b800b0026167c00f800f0022001c05b8069036e00f400780151f22022c01b401580e2018c60240138012003c000803d004a09740208f5d016e06dc0348cc91a2a3e440278c07002201c2005c001008e005a000c00f104a00d400b800109fa0d1c2cf80128003002402b80b7000200d4021806900160084238812f162a) (ReplayFast.packedGroup 1 0x10006001400680f1082e009422e824501aa13ec6718557179200ac66f40058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28897 : (runProg 6 (evenMask 217) (s28897,get4 s28897 0) p28897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h76 h78 h84 h90 h96 h102 h104 h107 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u116 := (R (R u120 (R (R (R Z2925 u104 104) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120) u128 128)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s28897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4615 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,(R Z5759 u107 107),Z1082,Z1082⟩,⟨Z2258,Z6789,Z2258,Z2258⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z166,(R Z4882 u76 76),Z166,Z166⟩,⟨Z1566,Z6020,Z1566,Z1566⟩,⟨Z2435,Z6940,Z2435,Z2435⟩,Z3658⟩,⟨⟨Z518,(R (R Z5320 u26 26) u90 90),Z518,Z518⟩,⟨Z1797,Z6248,Z1797,Z1797⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7178 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3873⟩,⟨⟨(R u14 Z771 14),Z5430,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u71 Z2016 71),(R (R Z6568 u28 28) u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z7417,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1279 121),(R Z5806 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6839 u28 28),Z2295,Z2295⟩,⟨Z3430,Z7784,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u96 (R u88 Z1634 88) 96),Z6080,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩,⟨(R Z2478 u64 64),Z7037,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3715⟩,⟨⟨Z564,(R (R Z5355 u26 26) u90 90),Z564,Z564⟩,⟨Z1836,Z6316,Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u119 119),Z7221,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,Z3955⟩,⟨⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2097 57),Z6638,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩,(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1373,Z5859,Z1373,Z1373⟩,⟨Z2345,(R Z6869 u104 104),Z2345,Z2345⟩,Z3515⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1689 65),Z6136,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z7076,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩,⟨⟨Z651,(R (R (R Z5383 u26 26) u90 90) u107 107),Z651,Z651⟩,⟨(R Z1893 u38 38),Z6380,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2851,Z7279,Z2851,Z2851⟩,(R Z4043 u76 76)⟩,⟨⟨Z922,Z5565,Z922,Z922⟩,⟨Z2175,Z6731,Z2175,Z2175⟩,⟨(R u62 Z3181 62),Z7549,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4350⟩⟩,⟨⟨⟨Z88,(R Z4844 u76 76),Z88,Z88⟩,⟨Z1459,Z5972,Z1459,Z1459⟩,⟨Z2401,(R Z6896 u104 104),Z2401,Z2401⟩,Z3609⟩,⟨⟨(R u65 Z430 65),(R Z5228 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u102 Z1749 102),Z6184,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2625,(R Z7131 u28 28),Z2625,Z2625⟩,Z3824⟩,⟨⟨(R u7 Z722 7),(R (R Z5402 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6440,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2956 121),(R Z7354 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4191 u26 26) u86 86) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5673 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2242,(R Z6754 u28 28),Z2242,Z2242⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7596 u28 28) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1101 u30 30),Z5772,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2262,Z6799,Z2262,Z2262⟩,⟨Z3382,(R Z7742 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1577 u32 32),Z6032,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2448 u107 107),(R Z6958 u119 119),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3668⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5325 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1816 u107 107),Z6266,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7192 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3877⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u78 78),Z5449,(R (R (R Z806 u72 72) u76 76) u78 78),(R (R (R Z806 u72 72) u76 76) u78 78)⟩,⟨Z2035,(R Z6584 u104 104),Z2035,Z2035⟩,⟨(R u57 Z3029 57),(R Z7446 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4702,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1352,Z5819,Z1352,Z1352⟩,⟨Z2310,(R (R Z6843 u28 28) u104 104),Z2310,Z2310⟩,⟨Z3446,(R Z7809 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z305 7),(R Z5101 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 (R u88 Z1640 88) 96),(R Z6100 u119 119),(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨Z2493,Z7046,Z2493,Z2493⟩,Z3722⟩,⟨⟨(R u14 Z602 14),(R (R Z5359 u26 26) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u116 Z1847 116),Z6328,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2781 62),Z7232,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5524,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2115 121),(R Z6656 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7508,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4310 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1384,Z5939,Z1384,Z1384⟩,⟨(R u62 Z2351 62),(R Z6880 u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3522⟩,⟨⟨Z387,(R (R (R Z5200 u26 26) u86 86) u90 90),Z387,Z387⟩,⟨(R u65 Z1698 65),(R Z6149 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7085 u28 28),Z2560,Z2560⟩,Z3783⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u102 Z1899 102),(R Z6398 u119 119),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z938,Z5577,Z938,Z938⟩,⟨Z2187,(R Z6738 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z7561,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1472 u30 30),Z5984,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2407,Z6902,Z2407,Z2407⟩,Z3613⟩,⟨⟨(R u14 Z453 14),(R Z5250 u86 86),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1762,Z6202,Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z7145,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩,⟨⟨(R u71 Z736 71),(R (R Z5407 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6464,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z7359 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4224 u86 86)⟩,⟨⟨Z1025,Z5681,Z1025,Z1025⟩,⟨Z2246,(R Z6759 u104 104),Z2246,Z2246⟩,⟨Z3318,(R Z7613 u104 104),Z3318,Z3318⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4648,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1146 7),(R Z5790 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2282,Z6810,Z2282,Z2282⟩,⟨Z3388,(R Z7750 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1582 96),Z6048,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2452 u107 107),Z6976,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3691⟩,⟨⟨Z548,(R (R Z5333 u26 26) u90 90),Z548,Z548⟩,⟨Z1820,Z6280,Z1820,Z1820⟩,⟨Z2731,Z7198,Z2731,Z2731⟩,Z3881⟩,⟨⟨(R u1 Z819 1),(R Z5476 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6610 u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4766 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1359,Z5828,Z1359,Z1359⟩,⟨Z2319,Z6850,Z2319,Z2319⟩,Z3471⟩,⟨⟨(R u71 Z324 71),(R (R Z5148 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6110,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7050,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3737⟩,⟨⟨Z615,(R (R Z5374 u26 26) u90 90),Z615,Z615⟩,⟨(R u116 Z1854 116),(R Z6348 u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2838,(R Z7253 u28 28),Z2838,Z2838⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z876,(R Z5551 u107 107),Z876,Z876⟩,⟨Z2136,(R Z6676 u104 104),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7526 u28 28) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4818 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6887,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3574⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1704 65),Z6155,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),(R Z7094 u119 119),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3789⟩,⟨⟨Z705,(R (R Z5392 u26 26) u90 90),Z705,Z705⟩,⟨(R u102 Z1905 102),(R Z6410 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),Z7301,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4150 u84 84)⟩,⟨⟨Z943,(R Z5663 u107 107),Z943,Z943⟩,⟨Z2198,(R Z6743 u104 104),Z2198,Z2198⟩,⟨Z3211,Z7572,Z3211,Z3211⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1496,Z5996,Z1496,Z1496⟩,⟨Z2413,(R Z6922 u28 28),Z2413,Z2413⟩,Z3635⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5279 u86 86) u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1771,(R Z6216 u104 104),Z1771,Z1771⟩,⟨(R u116 Z2649 116),Z7155,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3859⟩,⟨⟨(R u71 Z745 71),(R (R Z5413 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1986 7),Z6484,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z7383 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z1046,Z5691,Z1046,Z1046⟩,⟨Z2250,Z6773,Z2250,Z2250⟩,⟨Z3326,(R Z7623 u104 104),Z3326,Z3326⟩,(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R Z5796 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6814,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3424,(R (R Z7760 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1592,Z6068,Z1592,Z1592⟩,⟨Z2463,Z7010,Z2463,Z2463⟩,Z3708⟩,⟨⟨Z555,(R (R Z5338 u26 26) u90 90),Z555,Z555⟩,⟨Z1827,Z6300,Z1827,Z1827⟩,⟨Z2741,Z7211,Z2741,Z2741⟩,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5487,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2089 57),(R Z6628 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z7474 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4787 u26 26) u76 76) u90 90),Z35,Z35⟩,⟨(R Z1364 u28 28),Z5842,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z6859,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u71 Z331 71),(R Z5168 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1666 1),Z6120,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7064,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨(R Z646 u78 78),(R (R Z5378 u26 26) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u116 Z1864 116),Z6366,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2843,Z7268,Z2843,Z2843⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5559,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2157,Z6713,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7540,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4840 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1393,Z5964,Z1393,Z1393⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6892,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3593⟩,⟨⟨(R u65 Z422 65),(R Z5215 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1734 u38 38),Z6172,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2590 116),(R Z7102 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3806⟩,⟨⟨(R u7 Z714 7),(R (R Z5397 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1957 102),Z6420,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2952 121),(R Z7322 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4172 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5667,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2208,Z6748,Z2208,Z2208⟩,⟨(R Z3233 u64 64),(R Z7591 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4416⟩⟩,⟨⟨⟨Z161,(R (R Z4872 u76 76) u107 107),Z161,Z161⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6010 u104 104),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2427,Z6928,Z2427,Z2427⟩,Z3647⟩,⟨⟨Z503,(R (R Z5315 u26 26) u90 90),Z503,Z503⟩,⟨Z1787,Z6236,Z1787,Z1787⟩,⟨(R u116 Z2695 116),(R Z7164 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3863⟩,⟨⟨(R u71 Z751 71),(R Z5422 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1993 7),(R Z6548 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7407,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4267 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z5754 u107 107),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2254,Z6785,Z2254,Z2254⟩,⟨Z3341,Z7661,Z3341,Z3341⟩,(R Z4600 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4619 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1086,(R Z5760 u107 107),Z1086,Z1086⟩,⟨Z2259,Z6790,Z2259,Z2259⟩,⟨Z3357,(R Z7735 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4883 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1571,(R Z6026 u119 119),Z1571,Z1571⟩,⟨Z2437,Z6942,Z2437,Z2437⟩,Z3661⟩,⟨⟨Z519,(R (R Z5321 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1813 u107 107),(R Z6256 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7182,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3874⟩,⟨⟨(R u14 Z773 14),Z5444,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u71 Z2018 71),Z6572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7419,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1280 121),(R Z5810 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2299,(R Z6840 u28 28),Z2299,Z2299⟩,⟨Z3434,(R Z7798 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u14 Z264 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u96 Z1635 96),(R Z6082 u104 104),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2481,Z7038,Z2481,Z2481⟩,Z3716⟩,⟨⟨(R Z570 u28 28),(R (R Z5356 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1842 u52 52),Z6320,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2769 u118 118) u119 119),Z7223,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5495,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2099 57),Z6644,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7495,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4300 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1375,Z5902,Z1375,Z1375⟩,⟨Z2346,Z6871,Z2346,Z2346⟩,Z3517⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5196 u26 26) u86 86) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),Z6140,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7077 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3778⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1894 u38 38),Z6386,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2938 57),Z7280,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4048 u76 76)⟩,⟨⟨Z924,Z5571,Z924,Z924⟩,⟨Z2177,Z6733,Z2177,Z2177⟩,⟨(R u62 Z3191 62),Z7553,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1461,Z5974,Z1461,Z1461⟩,⟨Z2402,Z6897,Z2402,Z2402⟩,Z3610⟩,⟨⟨(R u65 Z431 65),(R Z5231 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1750 102),Z6188,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2630,(R (R Z7132 u28 28) u104 104),Z2630,Z2630⟩,Z3825⟩,⟨⟨(R u7 Z723 7),(R (R Z5403 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6448 u119 119),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7355 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5674 u107 107),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,⟨(R Z3260 u128 128),Z7599,(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4636,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1141 7),Z5774,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2264,(R Z6801 u104 104),Z2264,Z2264⟩,⟨Z3384,(R (R Z7743 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5065 u84 84) u86 86),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1578 u32 32),Z6036,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2449 u107 107),(R Z6961 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3670⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5326 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1817 u107 107),Z6268,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2719,Z7195,Z2719,Z2719⟩,Z3878⟩,⟨⟨Z811,Z5468,Z811,Z811⟩,⟨Z2048,Z6592,Z2048,Z2048⟩,⟨(R u57 Z3030 57),(R Z7447 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,Z5821,Z1353,Z1353⟩,⟨Z2313,(R Z6844 u28 28),Z2313,Z2313⟩,⟨Z3452,(R Z7823 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z306 7),(R Z5107 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6102,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7047,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3729⟩,⟨⟨(R u14 Z605 14),(R (R Z5361 u26 26) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1848,(R Z6332 u104 104),Z1848,Z1848⟩,⟨(R u62 Z2790 62),(R Z7250 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3990 u76 76)⟩,⟨⟨Z864,Z5527,Z864,Z864⟩,⟨(R u121 Z2117 121),Z6664,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),(R Z7522 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1385,Z5954,Z1385,Z1385⟩,⟨(R u62 Z2354 62),Z6884,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3528⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R Z6151 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z7086,Z2579,Z2579⟩,Z3784⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R Z5389 u26 26) u90 90) u107 107),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u102 Z1900 102),(R Z6400 u119 119),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2942 57),(R Z7297 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4130 u84 84)⟩,⟨⟨Z940,Z5580,Z940,Z940⟩,⟨Z2188,Z6740,Z2188,Z2188⟩,⟨(R u126 Z3206 126),(R Z7563 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1476,(R Z5990 u28 28),Z1476,Z1476⟩,⟨Z2409,Z6911,Z2409,Z2409⟩,Z3620⟩,⟨⟨(R Z464 u26 26),(R Z5254 u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z7147 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3837⟩,⟨⟨(R u71 Z739 71),(R (R Z5408 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1977,Z6468,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7364,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4228 u86 86)⟩,⟨⟨Z1028,Z5683,Z1028,Z1028⟩,⟨Z2247,Z6760,Z2247,Z2247⟩,⟨Z3319,Z7614,Z3319,Z3319⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4650,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),(R Z5792 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2285,Z6811,Z2285,Z2285⟩,⟨Z3390,(R Z7751 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1583 96),Z6052,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2453 u107 107),(R Z6995 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3694⟩,⟨⟨Z550,(R (R Z5334 u26 26) u90 90),Z550,Z550⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,⟨Z2732,Z7199,Z2732,Z2732⟩,Z3882⟩,⟨⟨(R u1 Z823 1),(R Z5479 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2055 u56 56),(R Z6612 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),(R Z7469 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z5831,Z1360,Z1360⟩,⟨Z2320,Z6852,Z2320,Z2320⟩,Z3472⟩,⟨⟨(R u71 Z326 71),(R Z5150 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6112,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2507,(R Z7058 u28 28),Z2507,Z2507⟩,Z3754⟩,⟨⟨Z625,(R (R Z5375 u26 26) u90 90),Z625,Z625⟩,⟨(R u116 Z1858 116),Z6356,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2839,(R Z7254 u28 28),Z2839,Z2839⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z877,(R Z5555 u107 107),Z877,Z877⟩,⟨Z2145,(R Z6680 u104 104),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4822 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,Z5959,Z1390,Z1390⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6888,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3579⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨Z2585,(R Z7097 u28 28),Z2585,Z2585⟩,Z3801⟩,⟨⟨(R u7 Z707 7),(R (R Z5393 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1911,(R Z6411 u28 28),Z1911,Z1911⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5664,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2202,Z6744,Z2202,Z2202⟩,⟨Z3229,(R Z7588 u28 28),Z3229,Z3229⟩,Z4405⟩⟩,⟨⟨⟨Z141,(R (R Z4868 u76 76) u107 107),Z141,Z141⟩,⟨Z1497,Z6002,Z1497,Z1497⟩,⟨Z2415,Z6923,Z2415,Z2415⟩,Z3642⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5285 u86 86),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1773,Z6220,Z1773,Z1773⟩,⟨(R Z2665 u119 119),(R Z7158 u104 104),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3860⟩,⟨⟨(R u71 Z746 71),(R (R Z5414 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1987 7),(R Z6492 u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7385,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z1049,Z5696,Z1049,Z1049⟩,⟨Z2251,Z6779,Z2251,Z2251⟩,⟨Z3328,Z7627,Z3328,Z3328⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4660,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1274 121),(R Z5798 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6815,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3425,(R Z7763 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1598,Z6072,Z1598,Z1598⟩,⟨Z2472,Z7016,Z2472,Z2472⟩,Z3710⟩,⟨⟨Z557,(R (R Z5339 u26 26) u90 90),Z557,Z557⟩,⟨Z1829,Z6304,Z1829,Z1829⟩,⟨Z2744,Z7212,Z2744,Z2744⟩,Z3915⟩,⟨⟨(R u65 Z843 65),Z5489,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2091 57),Z6632,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3055 121),Z7476,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4296 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1365 u28 28),Z5845,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R Z6864 u104 104),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z5171 u84 84),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨(R u1 Z1672 1),Z6124,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z7072 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨(R Z647 u78 78),(R (R Z5380 u26 26) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1866 u104 104),Z6368,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2848 u56 56),Z7274,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5560,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2159,Z6714,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7546,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4841 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1427 96),Z5966,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2386 126),Z6893,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3594⟩,⟨⟨(R u65 Z424 65),(R Z5216 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1735 u38 38),Z6174,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2602 116),Z7112,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3820⟩,⟨⟨(R u7 Z716 7),(R (R Z5398 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1959 102),Z6424,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2953 121),Z7326,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4176 u84 84)⟩,⟨⟨(R Z969 u87 87),Z5668,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2209,Z6749,Z2209,Z2209⟩,⟨(R Z3234 u64 64),(R (R Z7592 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4420⟩⟩,⟨⟨⟨Z162,(R (R Z4874 u76 76) u107 107),Z162,Z162⟩,⟨Z1553,(R Z6012 u104 104),Z1553,Z1553⟩,⟨Z2429,(R Z6936 u28 28),Z2429,Z2429⟩,Z3649⟩,⟨⟨Z514,(R (R Z5317 u26 26) u90 90),Z514,Z514⟩,⟨Z1788,Z6240,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7166 u104 104) u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3864⟩,⟨⟨Z754,Z5423,Z754,Z754⟩,⟨(R u7 Z1995 7),(R (R Z6552 u28 28) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7410 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4268 u26 26) u90 90)⟩,⟨⟨(R (R Z1073 u86 86) u87 87),(R Z5755 u107 107),(R (R Z1073 u86 86) u87 87),(R (R Z1073 u86 86) u87 87)⟩,⟨Z2255,Z6786,Z2255,Z2255⟩,⟨Z3351,(R Z7673 u104 104),Z3351,Z3351⟩,(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4620 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z5761,Z1095,Z1095⟩,⟨Z2260,Z6794,Z2260,Z2260⟩,⟨Z3359,(R Z7738 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4885 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1572,(R Z6028 u119 119),Z1572,Z1572⟩,⟨Z2441,Z6946,Z2441,Z2441⟩,Z3663⟩,⟨⟨(R Z540 u76 76),(R (R Z5322 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1814,Z6260,Z1814,Z1814⟩,⟨(R u116 Z2706 116),Z7188,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3875⟩,⟨⟨(R Z783 u32 32),(R Z5445 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2021 71),Z6576,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7420,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1282 u90 90),(R Z5816 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,(R Z6841 u28 28),Z2304,Z2304⟩,⟨Z3439,Z7799,Z3439,Z3439⟩⟩,⟨⟨(R Z270 u38 38),(R Z5094 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6084 u104 104),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2484,(R Z7043 u28 28),Z2484,Z2484⟩,Z3718⟩,⟨⟨(R Z571 u28 28),(R (R Z5357 u26 26) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1844 u52 52),Z6322,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2771 u119 119),Z7224,(R Z2771 u119 119),(R Z2771 u119 119)⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R u65 Z853 65),Z5499,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2100 57),(R Z6650 u119 119),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7498,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1376,Z5906,Z1376,Z1376⟩,⟨Z2347,(R Z6874 u104 104),Z2347,Z2347⟩,Z3519⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1694 65),Z6144,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7078,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3780⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1895 u38 38),Z6390,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2939 57),(R Z7282 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z926,Z5573,Z926,Z926⟩,⟨Z2183,Z6734,Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7557 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4368⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4848 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1469 u30 30),Z5976,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,Z6898,Z2404,Z2404⟩,Z3611⟩,⟨⟨Z436,(R Z5248 u86 86),Z436,Z436⟩,⟨(R u102 Z1755 102),(R Z6196 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2632,(R Z7134 u28 28),Z2632,Z2632⟩,Z3830⟩,⟨⟨(R u7 Z725 7),(R (R Z5404 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6456 u28 28),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R Z7356 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4200 u86 86)⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5678 u107 107),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2244,Z6757,Z2244,Z2244⟩,⟨(R (R Z3261 u119 119) u128 128),Z7605,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4643,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1143 7),Z5775,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2279,Z6802,Z2279,Z2279⟩,⟨Z3385,(R Z7745 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z194,(R (R (R Z5073 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨Z1579,Z6040,Z1579,Z1579⟩,⟨(R Z2450 u107 107),Z6965,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3689⟩,⟨⟨(R Z545 u107 107),(R (R Z5328 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨Z2722,Z7196,Z2722,Z2722⟩,Z3879⟩,⟨⟨(R u1 Z814 1),(R Z5474 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2052 u38 38),(R Z6600 u119 119),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3031 57),Z7454,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1355,Z5822,Z1355,Z1355⟩,⟨Z2316,(R Z6845 u28 28),Z2316,Z2316⟩,⟨Z3454,Z7827,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z309 7),(R Z5111 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1644 96),Z6104,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2503 u128 128),(R Z7048 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3733⟩,⟨⟨(R u14 Z606 14),(R (R Z5362 u26 26) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u116 Z1852 116),Z6334,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2836,(R Z7251 u28 28),Z2836,Z2836⟩,(R Z3996 u76 76)⟩,⟨⟨Z865,Z5528,Z865,Z865⟩,⟨(R u121 Z2119 121),(R Z6672 u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R Z7524 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4816 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1387,Z5956,Z1387,Z1387⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6885,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3534⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),(R Z6152 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z7089,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3786⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5390 u26 26) u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u102 Z1902 102),Z6404,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2943 57),Z7298,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4136 u84 84)⟩,⟨⟨Z941,Z5582,Z941,Z941⟩,⟨Z2194,Z6741,Z2194,Z2194⟩,⟨(R u126 Z3209 126),(R Z7565 u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1487,(R Z5992 u28 28),Z1487,Z1487⟩,⟨Z2411,(R Z6912 u104 104),Z2411,Z2411⟩,Z3632⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5268 u86 86) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1767,Z6208,Z1767,Z1767⟩,⟨(R u116 Z2642 116),(R Z7153 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3854⟩,⟨⟨(R u71 Z740 71),(R (R Z5410 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1981 7),Z6472,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7370,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4248 u86 86)⟩,⟨⟨Z1032,Z5685,Z1032,Z1032⟩,⟨Z2248,Z6761,Z2248,Z2248⟩,⟨Z3321,(R Z7618 u104 104),Z3321,Z3321⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4652,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),(R Z5794 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2289 u107 107),Z6812,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3413,(R (R Z7754 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1586 96),Z6056,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2454,(R (R Z6996 u28 28) u104 104),Z2454,Z2454⟩,Z3696⟩,⟨⟨Z551,(R (R Z5335 u26 26) u90 90),Z551,Z551⟩,⟨Z1823,(R Z6292 u119 119),Z1823,Z1823⟩,⟨Z2735,(R Z7205 u28 28),Z2735,Z2735⟩,Z3883⟩,⟨⟨(R u1 Z825 1),Z5481,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,⟨(R u121 Z3045 121),Z7470,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1361,Z5834,Z1361,Z1361⟩,⟨Z2330,Z6856,Z2330,Z2330⟩,Z3498⟩,⟨⟨(R u71 Z327 71),(R (R Z5158 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7059,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z641,(R (R Z5376 u26 26) u90 90),Z641,Z641⟩,⟨Z1859,(R Z6362 u28 28),Z1859,Z1859⟩,⟨Z2840,Z7259,Z2840,Z2840⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5557 u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2147,(R (R Z6688 u104 104) u119 119),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7534 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4825 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u126 Z2377 126),Z6889,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1714,Z6160,Z1714,Z1714⟩,⟨(R Z2586 u52 52),Z7100,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3803⟩,⟨⟨(R u7 Z710 7),(R (R Z5395 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,(R Z6412 u28 28),Z1923,Z1923⟩,⟨(R u121 Z2949 121),(R Z7310 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5665,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2204,Z6745,Z2204,Z2204⟩,⟨Z3231,(R Z7589 u28 28),Z3231,Z3231⟩,Z4406⟩⟩,⟨⟨⟨Z158,(R (R Z4869 u76 76) u107 107),Z158,Z158⟩,⟨Z1498,Z6004,Z1498,Z1498⟩,⟨Z2418,Z6925,Z2418,Z2418⟩,Z3644⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5302 u86 86),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1779,Z6224,Z1779,Z1779⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7160,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3861⟩,⟨⟨(R u71 Z748 71),(R (R Z5417 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1990 7),(R Z6536 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7402,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1067,Z5707,Z1067,Z1067⟩,⟨Z2252,Z6780,Z2252,Z2252⟩,⟨Z3337,(R Z7646 u28 28),Z3337,Z3337⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1276 121),(R Z5800 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6819 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3427,(R (R Z7765 u28 28) u119 119),Z3427,Z3427⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1605 u87 87),Z6074,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2475 u64 64),(R Z7017 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3712⟩,⟨⟨Z559,(R (R Z5353 u26 26) u90 90),Z559,Z559⟩,⟨Z1831,(R Z6310 u28 28),Z1831,Z1831⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z845 65),Z5492,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2093 57),(R Z6634 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3057 121),(R Z7479 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4297 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z5846,Z1369,Z1369⟩,⟨Z2342,Z6865,Z2342,Z2342⟩,Z3509⟩,⟨⟨(R u7 Z335 7),(R Z5176 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1674 1),(R Z6130 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),Z7073,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨(R Z649 u78 78),(R (R Z5381 u26 26) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1871,Z6374,Z1871,Z1871⟩,⟨(R Z2849 u56 56),Z7275,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5561,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2162,Z6724,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7547 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4842 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5968,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6894,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3596⟩,⟨⟨(R u65 Z427 65),(R Z5218 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1737 u38 38),Z6176,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2611 u118 118),(R Z7129 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3821⟩,⟨⟨(R u7 Z719 7),(R (R Z5399 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1968 102),Z6428,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2954 121),(R Z7333 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4182 u84 84)⟩,⟨⟨Z973,Z5670,Z973,Z973⟩,⟨Z2210,Z6750,Z2210,Z2210⟩,⟨Z3256,(R Z7593 u28 28),Z3256,Z3256⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z4875 u76 76) u107 107),Z163,Z163⟩,⟨Z1564,Z6014,Z1564,Z1564⟩,⟨Z2430,Z6937,Z2430,Z2430⟩,Z3651⟩,⟨⟨Z515,(R (R (R Z5318 u26 26) u90 90) u107 107),Z515,Z515⟩,⟨Z1790,Z6244,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7167,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3866⟩,⟨⟨Z758,Z5426,Z758,Z758⟩,⟨(R u7 Z1996 7),(R Z6554 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R Z1074 u86 86),(R Z5756 u107 107),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2256,Z6787,Z2256,Z2256⟩,⟨Z3352,Z7674,Z3352,Z3352⟩,(R Z4608 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4624,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5762,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2261,(R Z6796 u28 28),Z2261,Z2261⟩,⟨Z3380,(R Z7741 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4887 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1574 u32 32),Z6030,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2443,Z6953,Z2443,Z2443⟩,Z3665⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5323 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1815 u107 107),Z6264,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7190,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3876⟩,⟨⟨(R u96 Z794 96),Z5446,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6580,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1341,Z5817,Z1341,Z1341⟩,⟨Z2308,(R Z6842 u28 28),Z2308,Z2308⟩,⟨Z3443,(R Z7808 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5100 u84 84),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u96 Z1638 96),Z6092,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2487,Z7045,Z2487,Z2487⟩,Z3719⟩,⟨⟨Z599,(R (R Z5358 u26 26) u90 90),Z599,Z599⟩,⟨Z1846,Z6324,Z1846,Z1846⟩,⟨(R u62 Z2777 62),(R Z7228 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5502,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2102 57),(R Z6652 u119 119),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7506,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1377,Z5930,Z1377,Z1377⟩,⟨Z2348,Z6878,Z2348,Z2348⟩,Z3521⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1695 65),Z6148,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z7079,Z2556,Z2556⟩,Z3782⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1897,Z6392,Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z7283 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z935,Z5576,Z935,Z935⟩,⟨Z2185,Z6735,Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z7558 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4859 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1470 u30 30),Z5980,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2406,(R Z6900 u119 119),Z2406,Z2406⟩,Z3612⟩,⟨⟨Z440,(R (R Z5249 u86 86) u107 107),Z440,Z440⟩,⟨Z1758,Z6200,Z1758,Z1758⟩,⟨(R Z2634 u52 52),Z7139,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩,⟨⟨(R u71 Z733 71),(R (R Z5406 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6460,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2959 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4220 u86 86) u107 107)⟩,⟨⟨Z1023,(R Z5679 u107 107),Z1023,Z1023⟩,⟨Z2245,Z6758,Z2245,Z2245⟩,⟨Z3317,(R Z7607 u104 104),Z3317,Z3317⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1145 7),Z5788,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,(R Z6808 u28 28),Z2280,Z2280⟩,⟨Z3386,(R (R Z7749 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1580 96),Z6044,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2451,(R Z6972 u28 28),Z2451,Z2451⟩,Z3690⟩,⟨⟨Z547,(R (R Z5332 u26 26) u90 90),Z547,Z547⟩,⟨Z1819,(R Z6276 u104 104),Z1819,Z1819⟩,⟨Z2723,(R Z7197 u104 104),Z2723,Z2723⟩,Z3880⟩,⟨⟨(R u1 Z817 1),(R Z5475 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6602,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3032 57),Z7455,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,Z5827,Z1358,Z1358⟩,⟨Z2318,(R (R Z6847 u28 28) u119 119),Z2318,Z2318⟩,⟨Z3469,(R Z7843 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z317 7),(R Z5114 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6108,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7049,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3735⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1853,Z6340,Z1853,Z1853⟩,⟨Z2837,(R (R Z7252 u28 28) u104 104),Z2837,Z2837⟩,(R Z4002 u76 76)⟩,⟨⟨Z868,(R Z5542 u107 107),Z868,Z868⟩,⟨(R Z2131 u107 107),(R Z6674 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3124,(R Z7525 u28 28),Z3124,Z3124⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4817 u76 76) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1388,Z5957,Z1388,Z1388⟩,⟨(R u62 Z2360 62),Z6886,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3572⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5203 u26 26) u86 86) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1703 65),Z6154,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),(R Z7090 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3787⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5391 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u102 Z1903 102),(R Z6409 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2945 57),Z7300,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4142 u84 84)⟩,⟨⟨Z942,Z5583,Z942,Z942⟩,⟨Z2196,Z6742,Z2196,Z2196⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7568 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4864 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1495,Z5994,Z1495,Z1495⟩,⟨Z2412,Z6913,Z2412,Z2412⟩,Z3633⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5270 u86 86),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R u116 Z2643 116),Z7154,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3858⟩,⟨⟨(R u71 Z742 71),(R (R Z5411 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),(R Z6476 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7377,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z1044,Z5687,Z1044,Z1044⟩,⟨Z2249,(R Z6769 u28 28),Z2249,Z2249⟩,⟨Z3322,Z7620,Z3322,Z3322⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4654,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1235,(R Z5795 u107 107),Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6813 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3422,(R (R Z7759 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1589 96),(R Z6064 u28 28),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2459,Z7003,Z2459,Z2459⟩,Z3707⟩,⟨⟨Z553,(R (R Z5336 u26 26) u90 90),Z553,Z553⟩,⟨Z1825,Z6296,Z1825,Z1825⟩,⟨Z2740,Z7209,Z2740,Z2740⟩,Z3885⟩,⟨⟨(R u1 Z827 1),Z5483,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2086 57),Z6620,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7471,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1363 u28 28),Z5837,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6858 u104 104),Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u71 Z329 71),(R (R Z5163 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1663 1),Z6116,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7062,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩,⟨⟨Z644,(R (R Z5377 u26 26) u90 90),Z644,Z644⟩,⟨(R u116 Z1860 116),(R Z6364 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2842,(R Z7267 u104 104),Z2842,Z2842⟩,(R Z4022 u76 76)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5558 u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2151,(R Z6708 u119 119),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7536,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4839 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R Z6891 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R u65 Z421 65),(R Z5210 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1726,(R Z6168 u119 119),Z1726,Z1726⟩,⟨(R u116 Z2589 116),Z7101,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3805⟩,⟨⟨(R u7 Z713 7),(R (R Z5396 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1955 102),Z6416,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2951 121),Z7314,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5666,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2207,(R Z6747 u119 119),Z2207,Z2207⟩,⟨(R Z3232 u64 64),(R Z7590 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4408⟩⟩,⟨⟨⟨Z160,(R (R Z4870 u76 76) u107 107),Z160,Z160⟩,⟨Z1499,Z6008,Z1499,Z1499⟩,⟨Z2425,Z6926,Z2425,Z2425⟩,Z3645⟩,⟨⟨Z493,(R (R Z5313 u26 26) u90 90),Z493,Z493⟩,⟨Z1782,(R Z6232 u119 119),Z1782,Z1782⟩,⟨(R u116 Z2694 116),(R Z7163 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3862⟩,⟨⟨(R u71 Z749 71),Z5419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1992 7),(R Z6544 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7405,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z5753 u107 107),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2253,(R Z6783 u28 28),Z2253,Z2253⟩,⟨Z3339,Z7654,Z3339,Z3339⟩,(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1277 121),(R Z5803 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u76 76),Z6823,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3428,(R Z7782 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z247,(R (R (R Z5084 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨(R u96 Z1633 96),Z6076,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2477 u64 64),(R Z7022 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3713⟩,⟨⟨Z561,(R (R (R Z5354 u26 26) u90 90) u107 107),Z561,Z561⟩,⟨Z1833,(R Z6312 u28 28),Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u119 119),Z7220,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,Z3942⟩,⟨⟨(R u65 Z847 65),Z5493,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),(R Z6636 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7483,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1372,Z5852,Z1372,Z1372⟩,⟨Z2344,Z6866,Z2344,Z2344⟩,Z3512⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5193 u26 26) u86 86) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1675 1),(R Z6132 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1888,Z6376,Z1888,Z1888⟩,⟨(R Z2850 u56 56),(R Z7278 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4042 u76 76)⟩,⟨⟨Z917,Z5562,Z917,Z917⟩,⟨Z2173,Z6725,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7548,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4843 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6895,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3608⟩,⟨⟨(R u65 Z428 65),(R Z5227 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1743 102),Z6180,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2613,(R Z7130 u28 28),Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R (R Z5401 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6432 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4190 u26 26) u86 86) u90 90)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5671,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2212,Z6751,Z2212,Z2212⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7594 u28 28),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩,Z4484⟩⟩,⟨⟨⟨Z164,(R Z4877 u76 76),Z164,Z164⟩,⟨Z1565,Z6016,Z1565,Z1565⟩,⟨Z2431,Z6939,Z2431,Z2431⟩,Z3656⟩,⟨⟨Z517,(R (R Z5319 u26 26) u90 90),Z517,Z517⟩,⟨Z1791,Z6245,Z1791,Z1791⟩,⟨(R u116 Z2700 116),Z7175,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3868⟩,⟨⟨(R u14 Z762 14),Z5427,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u7 Z1997 7),(R Z6560 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7416,Z3018,Z3018⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z1075 u87 87),(R Z5757 u107 107),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2257,(R Z6788 u104 104),Z2257,Z2257⟩,⟨Z3353,Z7675,Z3353,Z3353⟩,(R Z4614 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28897 ok28897)
