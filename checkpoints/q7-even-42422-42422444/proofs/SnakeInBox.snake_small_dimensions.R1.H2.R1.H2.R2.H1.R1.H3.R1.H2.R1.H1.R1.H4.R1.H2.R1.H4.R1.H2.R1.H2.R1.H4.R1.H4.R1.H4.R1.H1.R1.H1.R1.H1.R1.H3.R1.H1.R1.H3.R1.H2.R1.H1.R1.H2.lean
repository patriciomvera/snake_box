import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s28695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879282806915096) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 8855473077860397006892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (lf 1933532)) (node (node (lf 79174032212100) (lf 7822194192156302082076) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416605737) (lf 1053962166686400564) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305051) (lf 8191029990041315360788) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 10403094675) (lf 100059182432296) (lf 10403094675) (lf 10403094675)) (node (lf 12013887643) (lf 131954281152576) (lf 12013887643) (lf 12013887643)) (node (lf 127558517031076) (lf 792723701753053220) (lf 127558517031076) (lf 127558517031076)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 1144008871808237612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 131957099724906) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332299202606) (lf 8560289158177139441734) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 128652189450280))) (node (node (node (lf 1138823) (lf 954863182198259736) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 1116992771199516724) (lf 11745468587) (lf 11745468587)) (node (lf 990910679573102740) (lf 8560081958509419560968) (lf 990910679573102740) (lf 990910679573102740)) (lf 3318163)) (node (node (lf 95117487743109) (lf 1053928081825628188) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 1144046255204073524) (lf 132504104607917) (lf 132504104607917)) (node (lf 105784551419033653416149022) (lf 7453367392674450538516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871)) (node (node (lf 117108525670547) (lf 14227767336) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732696719620923834398) (lf 8265123235300205346880) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 135805189808295) (lf 891813892429758502) (lf 135805189808295) (lf 135805189808295)) (lf 3375473)) (node (node (lf 14966579351) (lf 8265006130714777223212) (lf 14966579351) (lf 14966579351)) (node (lf 1053962173196812426) (lf 1080980466318360660) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 132506990739632) (lf 12214919222))) (node (node (node (lf 1409392645) (lf 16107044888) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 14630469684) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287332377) (lf 5682263784414951669772) (lf 53332287332377) (lf 53332287332377)) (lf 3260685)) (node (node (lf 1302667) (lf 9150449837458353291292) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 128655075131446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556818512) (lf 7969741119849947774998) (lf 193520556818512) (lf 193520556818512)) (lf 3195211)) (node (node (lf 86871553228934) (lf 981901273039798312) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 16643981388) (lf 1581121) (lf 1581121)) (node (lf 16712081641) (lf 972878685991010346) (lf 16712081641) (lf 16712081641)) (lf 3473785)) (node (node (lf 2886000675) (lf 954857684640301100) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 1117012562409111638) (lf 7449731147) (lf 7449731147)) (lf 135255098540210) (lf 14630838362))) (node (node (node (lf 188423) (lf 1035951066443415576) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 116554004594740) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275530) (lf 7231799293808627335180) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463)) (node (node (lf 5436219409) (lf 1035913683047989276) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 9150566945342316298294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859779) (lf 8560262110191096102934) (lf 1859779) (lf 1859779)) (lf 3490135)) (node (node (lf 14698127515) (lf 1117021358502264872) (lf 14698127515) (lf 14698127515)) (node (lf 13624729795) (lf 17046683734) (lf 13624729795) (lf 13624729795)) (node (lf 129207784521898) (lf 1044943977549987910) (lf 129207784521898) (lf 129207784521898)) (lf 1105944)) (node (node (lf 11611185285) (lf 1008900880974135340) (lf 11611185285) (lf 11611185285)) (node (lf 131956429430990) (lf 7453115184498247565320) (lf 131956429430990) (lf 131956429430990)) (lf 17114783927) (lf 1117019160754192486)))) (node (node (node (node (lf 155659) (lf 1116987273641295896) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 9150666019036560490540) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531270608053633044) (lf 7969732104954111623176) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1720444884563640382)) (node (node (lf 221195) (lf 8633850931400998748188) (lf 221195) (lf 221195)) (node (lf 62125695672337) (lf 1035951066443415604) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101304989) (lf 6494001592850987663380) (lf 15101304989) (lf 15101304989)) (lf 3326251)) (node (node (lf 12013723795) (lf 116553870114856) (lf 12013723795) (lf 12013723795)) (node (lf 11946770586) (lf 105558888251456) (lf 11946770586) (lf 11946770586)) (node (lf 61029942616135) (lf 8191210142822503530532) (lf 61029942616135) (lf 61029942616135)) (lf 3457383)) (node (node (lf 6375596059) (lf 819749695953223724) (lf 6375596059) (lf 6375596059)) (node (lf 126457193447558) (lf 139654083887216) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913457) (lf 972891876104011856) (lf 62129856913457) (lf 62129856913457)) (lf 11543830572))) (node (node (node (lf 1204363) (lf 1144014369366392856) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 954868679756480564) (lf 15772016811) (lf 15772016811)) (node (lf 47834326425623) (lf 1044936277747367944) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 702640716170477700) (lf 100066027552796) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1080969475564880044) (lf 7822284278442500816950) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202699612367) (lf 7969930269934786052116) (lf 140202699612367) (lf 140202699612367)) (lf 3350935)) (node (node (lf 116558702747794) (lf 15435874344) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953575599) (lf 8634085138372831739968) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 999900283486847014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023)) (node (node (lf 12953297041) (lf 9150449846254446313516) (lf 12953297041) (lf 12953297041)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 100064618528822))) (node (node (node (lf 9463472261) (lf 136347495530520) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 16107044916) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691900403601495457816) (lf 6493920523659648335884) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3211535)) (node (node (lf 1433735) (lf 10469687324) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1053942375476985910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321437) (lf 7674638250666331865110) (lf 15101321437) (lf 15101321437)) (lf 3391821)) (node (node (lf 48929945346069) (lf 1144030862041055272) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526449) (lf 123159530176596) (lf 12953526449) (lf 12953526449)) (node (lf 61030076801067) (lf 8191246178216592326704) (lf 61030076801067) (lf 61030076801067)) (lf 3219847)) (node (node (lf 11476967587) (lf 1053936877918847020) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 8486511200076538052698) (lf 14027448523) (lf 14027448523)) (lf 8121147479) (lf 15435874315))) (node (node (node (lf 1237127) (lf 1144040757645852696) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 1080980466318344244) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350219) (lf 828753600296828940) (lf 122610379350219) (lf 122610379350219)) (lf 3162395)) (node (node (lf 14026940557) (lf 8855473069064303984668) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 9371954895824997842998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 999900282681540634) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 15944730714125) (lf 819749693805723692) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 131956025983066) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 972891881070067792) (lf 1974509) (lf 1974509)) (lf 85770967089180)) (node (node (lf 56628540153895) (lf 8265123224305089069100) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069898670224) (lf 6124985639985762959368) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1693419988264484952) (lf 10469212184)))) (node (node (node (node (lf 548883) (lf 426008) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 12214255668) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510599237829) (lf 828753600028393480) (lf 121510599237829) (lf 121510599237829)) (lf 17114775742)) (node (node (lf 1269899) (lf 864776894657495068) (lf 1269899) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 1144037459110920244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690034775) (lf 7969786154746709934100) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 131948911951912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532509) (lf 8043735284817523802176) (lf 532509) (lf 532509)) (node (lf 61029808136231) (lf 1044925280886259748) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 1302683) (lf 8855256905078282829868) (lf 1302683) (lf 1302683)) (node (lf 58829979623499) (lf 119852807929932) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792662138928) (lf 9060401204))) (node (node (node (lf 1597587) (lf 1053947873035026456) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1035933474257109044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 8191246156226359771144) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055)) (node (lf 1080969475564863632) (lf 8633941017687197483062) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1144037465621479582) (lf 828747003898052630) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227973)) (node (node (lf 1237015) (lf 17046683688) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 9371999937318829768768) (lf 140200686117039) (lf 140200686117039)) (node (lf 66528037642343) (lf 8191246172719034187814) (lf 66528037642343) (lf 66528037642343)) (lf 3424627)) (node (node (lf 123155906789520) (lf 11543429164) (lf 123155906789520) (lf 123155906789520)) (node (lf 1495239061920055308) (lf 9371954912317672259668) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 679987) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 119852807929880) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907620) (lf 5771984948) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15034163412) (lf 7305577262904345001996) (lf 15034163412) (lf 15034163412)) (lf 3326223)) (node (node (lf 1695919) (lf 128653330300956) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 954863182332723254) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305049) (lf 101165136986134) (lf 15101305049) (lf 15101305049)) (lf 3293521)) (node (node (lf 1261056275853262868) (lf 1117012562409111592) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 5033730115) (lf 136353669906516) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 1044931877956026416) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408255)) (node (node (lf 12013854883) (lf 8043735273822407524396) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 8855491117547673960538) (lf 14966972619) (lf 14966972619)) (lf 8523800631) (lf 17046757502))) (node (node (node (lf 22541129293829) (lf 954848888546983964) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879702695) (lf 123151745466420) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 1450129) (lf 864785690750451752) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 9372026953419035902006) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906660549) (lf 7969741127546529169444) (lf 15906660549) (lf 15906660549)) (lf 3490139)) (node (node (lf 10537361557) (lf 954857684640104492) (lf 10537361557) (lf 10537361557)) (node (lf 1459208065340948484) (lf 128657893703776) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 69826572574827) (lf 118759604731992) (lf 69826572574827) (lf 69826572574827)) (lf 1116978478823964700)) (node (node (lf 88859811120682653817520134) (lf 9150566939844758159404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107603027) (lf 8559955857719852957704) (lf 6107603027) (lf 6107603027)) (lf 136905775456473) (lf 105557411561496)))) (node (node (node (node (lf 1138821) (lf 128649974415384) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1008906378532012084) (lf 1400875) (lf 1400875)) (node (lf 990910679573217476) (lf 747672312316477448) (lf 990910679573217476) (lf 990910679573217476)) (lf 3187075)) (node (node (lf 42334217805837) (lf 85767678754844) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 1080992560946430004) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701855) (lf 972878684514615316) (lf 69825498701855) (lf 69825498701855)) (lf 3359031)) (node (node (lf 46732801155093) (lf 12885426216) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 9150539929242110165056) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 7969786164642314584102) (lf 135805324288199) (lf 135805324288199)) (lf 3244399)) (node (node (lf 10671579287) (lf 864785691555921964) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 1144034160575987788) (lf 129207314768067) (lf 129207314768067)) (lf 132507057856689) (lf 136348502523956))) (node (node (node (lf 872488965) (lf 14630469656) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1144019866924613684) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 8560262102494514708488) (lf 66526963769431) (lf 66526963769431)) (lf 3326217)) (node (node (lf 1187975) (lf 8043645193033766928412) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 12214517814) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 828753600967917590) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 84022336846697872777953286) (lf 128649974612008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325167) (lf 15033172044) (lf 17114325167) (lf 17114325167)) (node (lf 13282196226605860044840) (lf 8560289140584953397286) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375481)) (node (node (lf 123158188490896) (lf 128654404042796) (lf 123158188490896) (lf 123158188490896)) (node (lf 6376005711) (lf 8855491114249139077204) (lf 6376005711) (lf 6376005711)) (lf 2023603) (lf 704519))) (node (node (node (lf 13221666949) (lf 1008926169741606936) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 128649974612020) (lf 1433647) (lf 1433647)) (node (lf 136354476007636) (lf 8191020978444014092300) (lf 136354476007636) (lf 136354476007636)) (lf 3162391)) (node (node (lf 3288473613) (lf 954848888547278876) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 9371900852629469298742) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 7674755344256643710998) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 10404368998033136959498) (lf 1117015860944044072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277955) (lf 15435874390) (lf 13356277955) (lf 13356277955)) (node (lf 129758144512202) (lf 972885284000301124) (lf 129758144512202) (lf 129758144512202)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 8855392013067104190508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396644407632502292496) (lf 9150639026026098540640) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114800375) (lf 139647037456470))) (node (node (node (lf 9740061023700435124228) (lf 774704901304713244) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 136347495612468) (lf 12819226791) (lf 12819226791)) (node (lf 999920078253867162) (lf 8191327223218675843084) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260711)) (node (node (lf 1543675923) (lf 94563771711528) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 119859653066816) (lf 16644571321) (lf 16644571321)) (node (lf 15637979301) (lf 828759099465662500) (lf 15637979301) (lf 15637979301)) (lf 3375457)) (node (node (lf 121506572230797) (lf 1035922479140732972) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 128658296356966) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 8191246185913173721150) (lf 69826438324303) (lf 69826438324303)) (lf 1105960)) (node (node (lf 819750800901554310) (lf 8855446056262632734764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (lf 136905708339384) (lf 864785690750451736))))) (node (node (node (node (node (lf 155653) (lf 1008900880973791256) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 8855491092258906521644) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972254741) (lf 6493992579054663139336) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 9664798854) (lf 774704903586414620) (lf 9664798854) (lf 9664798854)) (node (lf 26941055115281) (lf 1080983764853276724) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853205) (lf 8559964871516177481748) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 12013707411) (lf 105557411659816) (lf 12013707411) (lf 12013707411)) (node (lf 12752142506) (lf 136352327729216) (lf 12752142506) (lf 12752142506)) (node (lf 129757540286628) (lf 972878685588357156) (lf 129757540286628) (lf 129757540286628)) (lf 3359079)) (node (node (lf 1302559) (lf 7084369473998944649260) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 136355146301546) (lf 127007486173379) (lf 127007486173379)) (node (lf 110621361574202983892762670) (lf 999907976310145094) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 136348502523944))) (node (node (node (lf 1204359) (lf 100061329932312) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 1144014369366392884) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232775721031) (lf 792708308590264328) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 95118293082253) (lf 1116978477548339228) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 1144050653250650164) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195727) (lf 7674728321559367811092) (lf 123710025195727) (lf 123710025195727)) (lf 3244351)) (node (node (lf 117108525670533) (lf 704552) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251527134608588390430) (lf 8486484164185122619456) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108013067185963206) (lf 909828290939273254) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3408241)) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478159274122) (lf 1117009263874195540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132506990543024) (lf 100060658843655))) (node (node (node (lf 2483134469) (lf 16643981336) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 15033172020) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865689) (lf 6051198665889813790732) (lf 66526426865689) (lf 66526426865689)) (lf 3293453)) (node (node (lf 1433739) (lf 9371810766343270563868) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 193520556769360) (lf 8191102048734865047574) (lf 193520556769360) (lf 193520556769360)) (lf 3244363)) (node (node (lf 100066162565254) (lf 1008922871206674472) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691389105) (lf 17046683724) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355549880550) (lf 999900283755282474) (lf 136355549880550) (lf 136355549880550)) (lf 3506553)) (node (node (lf 3422871587) (lf 981879282807177260) (lf 3422871587) (lf 3422871587)) (node (lf 6375989319) (lf 1035951066443415638) (lf 6375989319) (lf 6375989319)) (lf 2023543) (lf 14630871130))) (node (node (node (lf 319495) (lf 1144037459110920216) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1008922871206674484) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275482) (lf 7453160222693544607756) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326231)) (node (node (lf 9731940489) (lf 8486484144393913319452) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8634085132875273601078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859747) (lf 999881588031078422) (lf 1859747) (lf 1859747)) (lf 3178841)) (node (node (lf 14698111123) (lf 1144042956669141032) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 123159932829786) (lf 14161600707) (lf 14161600707)) (node (lf 16175177963) (lf 108864000081990) (lf 16175177963) (lf 16175177963)) (lf 9060401176)) (node (node (lf 94569074278532) (lf 1035922479141011500) (lf 94569074278532) (lf 94569074278532)) (node (lf 123159329751184) (lf 7674476113383164837896) (lf 123159329751184) (lf 123159329751184)) (lf 16577781943) (lf 1117024658312331376)))) (node (node (node (node (lf 286731) (lf 1144008871808172056) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 9372026947921477763116) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522401300) (lf 8560027915313891016712) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1720444884563509310)) (node (node (lf 352267) (lf 9150359765465805717532) (lf 352267) (lf 352267)) (node (lf 62126769446953) (lf 1053965465221333044) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803997) (lf 828753600833699860) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 14161207443) (lf 5771788328) (lf 14161207443) (lf 14161207443)) (node (lf 104465551409306) (lf 981890277923455040) (lf 104465551409306) (lf 104465551409306)) (node (lf 61029942616103) (lf 8191291207615796346916) (lf 61029942616103) (lf 61029942616103)) (lf 3309929)) (node (node (lf 4228112407) (lf 8043600165833586163756) (lf 4228112407) (lf 4228112407)) (node (lf 126457663250566) (lf 139654620758136) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856716849) (lf 8560289168072744091736) (lf 62129856716849) (lf 62129856716849)) (lf 100064618266676))) (node (node (node (lf 1335435) (lf 12885426200) (lf 1335435) (lf 1335435)) (node (lf 15771984035) (lf 105558888153140) (lf 15771984035) (lf 15771984035)) (node (lf 52232641372183) (lf 8191210127429340741640) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 774698310208405636) (lf 7822239228152575868956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328720) (lf 864791189785149494) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202699612319) (lf 8191327227616722354196) (lf 140202699612319) (lf 140202699612319)) (lf 3547567)) (node (node (lf 116558232961156) (lf 15704342568) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 1108013067185733798) (lf 1044936279760633894) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3506545)) (node (node (lf 15101075613) (lf 9371810775139363586092) (lf 15101075613) (lf 15101075613)) (node (lf 44535388872717) (lf 8486511196778003169364) (lf 44535388872717) (lf 44535388872717)) (lf 974931) (lf 981884780365135879))) (node (node (node (lf 10000343173) (lf 1035944469373550616) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 16643981364) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691900407449987498008) (lf 828743704692031500) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244303)) (node (node (lf 1695879) (lf 119857237147676) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 1080963973643862070) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179345) (lf 7969786155846221561878) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 48929945346057) (lf 123151745466408) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624272048) (lf 126458065109076) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076604459) (lf 7969930285327948841008) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 12013838499) (lf 1080958476085723180) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 8634085152666482901082) (lf 14027448519) (lf 14027448519)) (lf 8121147447) (lf 15704612970))) (node (node (node (lf 1368199) (lf 774704900767809564) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 121510733439131) (lf 7969759128750899150860) (lf 121510733439131) (lf 121510733439131)) (lf 3195163)) (node (node (lf 1187977) (lf 9150638988642703196188) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 6494001601647080685604) (lf 15772442819) (lf 15772442819)) (lf 3391835)) (node (node (lf 1946378261) (lf 864785690750517292) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 114361558220880) (lf 16175177901) (lf 16175177901)) (lf 864776899422322716)) (node (node (lf 56628540203047) (lf 8486484153190006341676) (lf 56628540203047) (lf 56628540203047)) (node (lf 131956429430928) (lf 6493920521460625080328) (lf 131956429430928) (lf 131956429430928)) (lf 206716307161192) (lf 1035913683047514136)))) (node (node (node (node (lf 548899) (lf 5771788312) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 100060658843700) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510599237781) (lf 7305658325498614562824) (lf 121510599237781) (lf 121510599237781)) (lf 140204243140798)) (node (node (lf 1400971) (lf 10469408796) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 1080990361923141684) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825498701915) (lf 8560081965106489327636) (lf 69825498701915) (lf 69825498701915)) (lf 3326257)) (node (node (lf 1220629) (lf 136347495333928) (lf 1220629) (lf 1220629)) (node (lf 434221) (lf 8265096213702441074752) (lf 434221) (lf 434221)) (node (lf 108203214782563847118798886) (lf 828755801064947750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387)) (node (node (lf 1302679) (lf 9150404810258172526636) (lf 1302679) (lf 1302679)) (node (lf 99739700883462732043010058) (lf 1035947767908483148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1657386792661942320) (lf 123154362794036))) (node (node (node (lf 1597603) (lf 622616) (lf 1597603) (lf 1597603)) (node (lf 3288703019) (lf 1053947873035026484) (lf 3288703019) (lf 3288703019)) (node (lf 53332287348821) (lf 7674755336560062316552) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 647199) (lf 864776895462899740) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 8855301946572114755638) (lf 3691421747) (lf 3691421747)) (node (lf 9371954918371161129118) (lf 6125057705276382412822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439)) (node (node (lf 30238650343447) (lf 116553870311464) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 14227767372) (lf 12819292335) (lf 12819292335)) (node (lf 62129454243881) (lf 7969930279830390702118) (lf 62129454243881) (lf 62129454243881)) (lf 3506547)) (node (node (lf 123158188507292) (lf 119858310889516) (lf 123158188507292) (lf 123158188507292)) (node (lf 1695823) (lf 8634112170965712289876) (lf 1695823) (lf 1695823)) (lf 1666396739890462770) (lf 1116998269764829248))) (node (node (node (lf 11074117765) (lf 123151745466392) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907596) (lf 119852807847988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136354476007636) (lf 7453151215494289850380) (lf 136354476007636) (lf 136354476007636)) (lf 3178773)) (node (node (lf 7600842271574581133446) (lf 131951865233436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 8634031089679745056822) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305041) (lf 7453367393773962166294) (lf 15101305041) (lf 15101305041)) (lf 3342673)) (node (node (lf 1269787) (lf 1144034160575987752) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 139652204838996) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 972881985465417790) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441023)) (node (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (lf 7986798679) (lf 116557292945492))) (node (node (node (lf 22541666230281) (lf 1008892084880736284) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819243183) (lf 126450683002932) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 936849886958714892) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 1712273) (lf 11543085096) (lf 1712273) (lf 1712273)) (node (lf 136352328261814) (lf 12885524544) (lf 136352328261814) (lf 136352328261814)) (node (lf 15235326117) (lf 8560036937906308562980) (lf 15235326117) (lf 15235326117)) (lf 3162463)) (node (node (lf 10537361549) (lf 94563771777068) (lf 10537361549) (lf 10537361549)) (node (lf 14295802051) (lf 131956428636256) (lf 14295802051) (lf 14295802051)) (node (lf 69826572574823) (lf 1044957171689521246) (lf 69826572574823) (lf 69826572574823)) (lf 1144000076319801372)) (node (node (lf 88859811120685952419553286) (lf 9371927868729675431980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107619411) (lf 6051207670890045292552) (lf 6107619411) (lf 6107619411)) (lf 136905775456441) (lf 327704)))) (node (node (node (node (lf 1204357) (lf 136347495333912) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 1035927976698888244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990910679573217428) (lf 828759097586614280) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195139)) (node (node (lf 80999653353768227677749252) (lf 981870486713958428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 1117021358502264884) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 999900282278887444) (lf 69825364451415) (lf 69825364451415)) (lf 3408183)) (node (node (lf 46732801187861) (lf 954868679756480552) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 9371900858127027437632) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805324288167) (lf 8560081975002093977638) (lf 135805324288167) (lf 135805324288167)) (lf 3285391)) (node (node (lf 12819095707) (lf 7822284272944942678060) (lf 12819095707) (lf 12819095707)) (node (lf 981897982089117834) (lf 1117021358502264908) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507057660081) (lf 136348770959412))) (node (node (node (lf 1409359877) (lf 15033171992) (lf 1409359877) (lf 1409359877)) (node (lf 3288702989) (lf 622644) (lf 3288702989) (lf 3288702989)) (node (lf 53332287348761) (lf 999873891449683976) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)) (node (node (lf 1302673) (lf 8265006121918684200988) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 119858981978166) (lf 1466531) (lf 1466531)) (node (lf 53332690018385) (lf 7231871356900223533078) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)) (node (node (lf 84023517438318590189256710) (lf 131948912148520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325151) (lf 15435874380) (lf 17114325151) (lf 17114325151)) (node (lf 16175145191) (lf 999890384124100646) (lf 16175145191) (lf 16175145191)) (lf 3408249)) (node (node (lf 1335331) (lf 131952938975276) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 9371999948313946046548) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 1106006))) (node (node (node (lf 13221798021) (lf 1035947767908483096) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 131948912148532) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 5435957261) (lf 1035913683047907356) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 7969930271034297679894) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 10671595675) (lf 1117019159478976552) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 15704342614) (lf 13624713411) (lf 13624713411)) (node (lf 129758144512170) (lf 107764488454212) (lf 129758144512170) (lf 129758144512170)) (lf 9060122648)) (node (node (lf 1351717) (lf 9150539918246993887276) (lf 1351717) (lf 1351717)) (node (lf 12396716465226540220432) (lf 9372063008604333998182) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16712130791) (lf 139646433148939))) (node (node (node (lf 9740061028098481635332) (lf 6715389547731715719196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 139646433148980) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 6124994653782087483412) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309863)) (node (node (lf 1812111379) (lf 1008900880973791272) (lf 1812111379) (lf 1812111379)) (node (lf 12819259563) (lf 123158187999296) (lf 12819259563) (lf 12819259563)) (node (lf 15906414757) (lf 7305703376888051138596) (lf 15906414757) (lf 15906414757)) (lf 3408225)) (node (node (lf 10537312397) (lf 1053936877918650412) (lf 10537312397) (lf 10537312397)) (node (lf 12027664488512300269574) (lf 131956831289446) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361578709332567834670) (lf 999903578263633982) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1138728)) (node (node (lf 1035923583015338118) (lf 9150593961442522431532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 7969669054559328321544) (lf 14698569923) (lf 14698569923)) (lf 136905708208312) (lf 11543085080))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667416) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 9150638997438796218412) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522516036) (lf 828752500516749320) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 69826438225983)) (node (node (lf 9664798852) (lf 8043555121041219354652) (lf 9664798852) (lf 9664798852)) (node (lf 62125695672361) (lf 1117012562409111604) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832853149) (lf 6125057704176870785044) (lf 14832853149) (lf 14832853149)) (lf 3244331)) (node (node (lf 14161191059) (lf 426024) (lf 14161191059) (lf 14161191059)) (node (lf 12752142490) (lf 139650862661696) (lf 12752142490) (lf 12752142490)) (node (lf 129757942939812) (lf 999900283352629284) (lf 129757942939812) (lf 129757942939812)) (lf 3408231)) (node (node (lf 2080595991) (lf 100067101294636) (lf 2080595991) (lf 2080595991)) (node (lf 113263053914246) (lf 139653681234026) (lf 113263053914246) (lf 113263053914246)) (node (lf 1974385) (lf 7969930299621600002122) (lf 1974385) (lf 1974385)) (lf 136348770959400))) (node (node (node (lf 1335431) (lf 1008906378532012056) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 12885426228) (lf 11611234467) (lf 11611234467)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (lf 3449251)) (node (node (lf 95118293049477) (lf 1144000075715215388) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607889) (lf 105565330604086) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202833862875) (lf 8191246162823429537812) (lf 140202833862875) (lf 140202833862875)) (lf 3277119)) (node (node (lf 85771907383428) (lf 14630469672) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732696719070564040734) (lf 8634058116775067467840) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1108013067185963174) (lf 936849888703545382) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3441009)) (node (node (lf 12953313437) (lf 8633941012189639344172) (lf 12953313437) (lf 12953313437)) (node (lf 44535388921925) (lf 1144030862041071700) (lf 44535388921925) (lf 44535388921925)) (lf 132506722107568) (lf 100064618446902))) (node (node (node (lf 4630618117) (lf 17046683672) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 15435874356) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769369) (lf 6124985642184786214924) (lf 66526963769369) (lf 66526963769369)) (lf 3326221)) (node (node (lf 1695883) (lf 10469605404) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212121) (lf 8560036930209727168534) (lf 123710025212121) (lf 123710025212121)) (lf 3342667)) (node (node (lf 819742003734659206) (lf 1053958868151468072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575609) (lf 14227783764) (lf 12953575609) (lf 12953575609)) (node (lf 1925227) (lf 972878686393663536) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 6644097059) (lf 1008900880974053420) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 1144040757645852758) (lf 7449731143) (lf 7449731143)) (lf 8523817079) (lf 15033491552))) (node (node (node (lf 581639) (lf 1053968763756265496) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1035944469373550644) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224209946) (lf 7674521151578461880332) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408153)) (node (node (lf 1187981) (lf 8486511165991677591580) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925142) (lf 8855446061760190873654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 828753601236353050) (lf 15772475619) (lf 15772475619)) (lf 3277145)) (node (node (lf 8043492070650799079562) (lf 1144046255204073512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 126458467762266) (lf 15235342531) (lf 15235342531)) (node (lf 1941739) (lf 936859785516154954) (lf 1941739) (lf 1941739)) (lf 136348502523928)) (node (node (lf 1368103) (lf 1116987273641639980) (lf 1368103) (lf 1368103)) (node (lf 131955422773392) (lf 5534689829625983565832) (lf 131955422773392) (lf 131955422773392)) (lf 1144050661371723958) (lf 1144050653854679160)))) (node (node (node (node (lf 548875) (lf 100059182432280) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 9372062976718496792620) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530437) (lf 738665113061720072) (lf 119311307530437) (lf 119311307530437)) (lf 140204310257855)) (node (node (lf 614411) (lf 9371720694350722990108) (lf 614411) (lf 614411)) (node (lf 62125695639569) (lf 1080987063388209204) (lf 62125695639569) (lf 62125695639569)) (node (lf 1008927827197329564) (lf 7969741118750436147220) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211569)) (node (node (lf 12013756563) (lf 119852807651368) (lf 12013756563) (lf 12013756563)) (node (lf 532533) (lf 1008911876090331200) (lf 532533) (lf 532533)) (node (lf 57731273252903) (lf 8191327236412815376420) (lf 57731273252903) (lf 57731273252903)) (lf 3359083)) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1035944469373550668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454063665) (lf 999917871914795096) (lf 62129454063665) (lf 62129454063665)) (lf 105562176487476))) (node (node (node (lf 1597579) (lf 105558888153112) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 981890277923356724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 7453367386077380771848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707)) (node (node (lf 774704907479523466) (lf 9150404801462079504412) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8855301943827497320592) (lf 8043645207327418089526) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1144037465621479630) (lf 8560262109091584475156) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178821)) (node (node (lf 954848892909928580) (lf 16107044904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114341567) (lf 9150620994035402981440) (lf 17114341567) (lf 17114341567)) (node (lf 1108012517094375590) (lf 101166210727974) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091)) (node (node (lf 15101075601) (lf 11543347244) (lf 15101075601) (lf 15101075601)) (node (lf 1495239061920104516) (lf 8855446078252865290324) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811091) (lf 1080963975187660854))) (node (node (node (lf 11074084997) (lf 1117009263874179096) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 17046683700) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930389) (lf 7010429357724455305228) (lf 136904298930389) (lf 136904298930389)) (lf 3260687)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 1116992771199696950) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321433) (lf 972878684648833046) (lf 15101321433) (lf 15101321433)) (lf 3211601)) (node (node (lf 48929945329673) (lf 1035947767908483112) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 128657088397396) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 8191327243009885143088) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359103)) (node (node (lf 15235063971) (lf 1116987273641558060) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 8855473103149164445786) (lf 14966989007) (lf 14966989007)) (lf 8523800679) (lf 16107266160))) (node (node (node (lf 1630343) (lf 819740897712603164) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 1144030862041055284) (lf 7449600047) (lf 7449600047)) (node (lf 121510733373595) (lf 7969786150348663422988) (lf 121510733373595) (lf 121510733373595)) (lf 3244315)) (node (node (lf 11879456905) (lf 9371999917527620468764) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 8855491097756464660534) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638225093) (lf 828753601907441700) (lf 15638225093) (lf 15638225093)) (lf 3440987)) (node (node (lf 1946378253) (lf 11543150636) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 139652607492186) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 999917876880851032) (lf 1941677) (lf 1941677)) (lf 10470088732)) (node (node (lf 88858040197222780681601030) (lf 8634058105779951190060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 828743704423596040) (lf 1728595) (lf 1728595)) (lf 206716307161176) (lf 1116978477548142616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745187864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 954863182198259764) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (lf 17114579134)) (node (node (lf 1663115) (lf 85767007666204) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 1117019159478976564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 69825498701911) (lf 855785094202769428) (lf 69825498701911) (lf 69825498701911)) (lf 3391797)) (node (node (lf 29139004497941) (lf 139646432870440) (lf 29139004497941) (lf 29139004497941)) (node (lf 434205) (lf 8486457142587358347328) (lf 434205) (lf 434205)) (node (lf 128108608643271) (lf 828759099599880230) (lf 128108608643271) (lf 128108608643271)) (lf 3506539)) (node (node (lf 1564831) (lf 9371765739143089799212) (lf 1564831) (lf 1564831)) (node (lf 99740291179273090748661770) (lf 1053962166686400588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657386792259289136) (lf 123154631229492))) (node (node (node (lf 7158066364012550996100) (lf 14227767320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1080969471201902644) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 8191291192222633558024) (lf 66526426882133) (lf 66526426882133)) (lf 3260681)) (node (node (lf 81605370723245044590002182) (lf 7822284264148849655836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 12214435894) (lf 1499315) (lf 1499315)) (node (lf 1144037465621381278) (lf 6493992586751244533782) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211591)) (node (node (lf 47830836387863) (lf 119852807847976) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 704588) (lf 12819292319) (lf 12819292319)) (node (lf 66527500754985) (lf 8191291208715307974694) (lf 66527500754985) (lf 66527500754985)) (lf 3539315)) (node (node (lf 1008911880251736208) (lf 123156845821996) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5436465227) (lf 8855473099850629562452) (lf 5436465227) (lf 5436465227)) (lf 2023651) (lf 1116998270033264704))) (node (node (node (lf 13221601413) (lf 126450683002904) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 123151745384500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644776148) (lf 7674512144379207122956) (lf 16644776148) (lf 16644776148)) (lf 3195157)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8855392018564662329398) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272273) (lf 7674728322658879438870) (lf 15101272273) (lf 15101272273)) (lf 3375445)) (node (node (lf 10404098780955983101962) (lf 1053965465221333032) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5570617411) (lf 14630469718) (lf 5570617411) (lf 5570617411)) (node (lf 130307900137643) (lf 909834889216999492) (lf 130307900137643) (lf 130307900137643)) (lf 3473791)) (node (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 9372026973210245202010) (lf 1712209) (lf 1712209)) (lf 7986798647) (lf 119855827861590))) (node (node (node (lf 79790579942186610048679940) (lf 1080949679992406044) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452199) (lf 128649974693940) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 972878683977744396) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 14027202705) (lf 94563100622888) (lf 14027202705) (lf 14027202705)) (node (lf 16644513974) (lf 116561118134336) (lf 16644513974) (lf 16644513974)) (node (lf 15906709701) (lf 747687705479266340) (lf 15906709701) (lf 15906709701)) (lf 3211615)) (node (node (lf 14832345243) (lf 981879282806980652) (lf 14832345243) (lf 14832345243)) (node (lf 14295801989) (lf 136354475212896) (lf 14295801989) (lf 14295801989)) (node (lf 62129856897071) (lf 122058139615326) (lf 62129856897071) (lf 62129856897071)) (lf 9060122664)) (node (node (lf 88859811120685952352403462) (lf 8486511174787770613804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 6124994647185017716744) (lf 14698586323) (lf 14698586323)) (lf 136904835801273) (lf 139646432772120)))) (node (node (node (node (lf 1335429) (lf 864791188308672536) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1053942375476805684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972894631594852500) (lf 7305703361494888349704) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 1008892084880834588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607919) (lf 1144042956669141044) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364418639) (lf 101165002768404) (lf 69825364418639) (lf 69825364418639)) (lf 3424567)) (node (node (lf 83417800140907063963435012) (lf 981890277923356712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823350956063) (lf 981890277923536960) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608413863) (lf 855785095410728998) (lf 128108608413863) (lf 128108608413863)) (lf 3309935)) (node (node (lf 14966579355) (lf 864785692227010604) (lf 14966579355) (lf 14966579355)) (node (lf 1053955576127045770) (lf 1144050653250650188) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132506789224625) (lf 139647037456436))) (node (node (node (lf 2483101701) (lf 15435874328) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 14227767348) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882073) (lf 1044909887723470856) (lf 66526426882073) (lf 66526426882073)) (lf 3195149)) (node (node (lf 1433745) (lf 8486367050803601473564) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 123157516910646) (lf 1466515) (lf 1466515)) (node (lf 1585320401457315920) (lf 7305658333195195957270) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342663)) (node (node (lf 84023517546408279781031942) (lf 136347495530536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833775) (lf 15704342604) (lf 140200551833775) (lf 140200551833775)) (node (lf 16712016103) (lf 1044926380397887526) (lf 16712016103) (lf 16712016103)) (lf 3424633)) (node (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 9372026969911710318676) (lf 5302214727) (lf 5302214727)) (lf 1859763) (lf 704523))) (node (node (node (lf 7231862348606289805445) (lf 1080983764853276696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 136347495530548) (lf 3288719399) (lf 3288719399)) (node (lf 52232909905995) (lf 666609718046916620) (lf 52232909905995) (lf 52232909905995)) (lf 3227927)) (node (node (lf 3288473609) (lf 8486457122796149047324) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 1144014369366655030) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892579) (lf 936831193247776790) (lf 1892579) (lf 1892579)) (lf 3359063)) (node (node (lf 10537361555) (lf 1144040757645852712) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 16107044950) (lf 14161584323) (lf 14161584323)) (node (lf 129758144315562) (lf 972886383511928902) (lf 129758144315562) (lf 129758144315562)) (lf 100064618266648)) (node (node (lf 29140078370853) (lf 9371900847131911159852) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396716473473078771728) (lf 5460866824533992112136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130743) (lf 1144034161180262490))) (node (node (node (lf 9740061028098951421958) (lf 7084324429206577840156) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941189365801) (lf 1008926169741606964) (lf 26941189365801) (lf 26941189365801)) (node (lf 990912328639266970) (lf 828744804740546580) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326247)) (node (node (lf 1812127763) (lf 1080958476085461032) (lf 1812127763) (lf 1812127763)) (node (lf 12819259547) (lf 126456722931776) (lf 12819259547) (lf 12819259547)) (node (lf 129757943185604) (lf 7969786163542802956324) (lf 129757943185604) (lf 129757943185604)) (lf 3440993)) (node (node (lf 14832345237) (lf 1080958476085526572) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106338197510) (lf 136354877866086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 8191327254005001420868) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 126452897726504)) (node (node (lf 1035927981061849222) (lf 9371954890327439704108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 8191029983444245594120) (lf 14698569875) (lf 14698569875)) (lf 136904768684216) (lf 954857684640038936))))) (node (node (node (node (node (lf 548869) (lf 1080958476085461016) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 9371999926323713490988) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257522515988) (lf 7305649318299359805448) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1720444884563640414)) (node (node (lf 106507) (lf 8486276978811053899804) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1144034160575987764) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305045) (lf 6493992585651732906004) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 10403111059) (lf 5100699688) (lf 10403111059) (lf 10403111059)) (node (lf 12752076954) (lf 954868679756578880) (lf 12752076954) (lf 12752076954)) (node (lf 1892455) (lf 1044936279626416164) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 4228112411) (lf 819749695282135084) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 136355548954736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913489) (lf 8191327260602071187536) (lf 62129856913489) (lf 62129856913489)) (lf 819749699241558060))) (node (node (node (lf 1597575) (lf 1116992771199516696) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 105558217064500) (lf 15772000427) (lf 15772000427)) (node (lf 48934106488855) (lf 999900281473581064) (lf 48934106488855) (lf 48934106488855)) (lf 3482023)) (node (node (lf 6346382602072256233604) (lf 7084369465202851627036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 864791189114060854) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862863) (lf 7674755343157132083220) (lf 140202833862863) (lf 140202833862863)) (lf 3309887)) (node (node (lf 954848892909928580) (lf 15033172008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 8486511185782886891584) (lf 12953575607) (lf 12953575607)) (node (lf 1044962122311188646) (lf 972878685722574886) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457393)) (node (node (lf 15101075615) (lf 8855301941074556616748) (lf 15101075615) (lf 15101075615)) (node (lf 44535388921869) (lf 8855419056655101018196) (lf 44535388921869) (lf 44535388921869)) (lf 1085497268139327664) (lf 954863185621057590))) (node (node (node (lf 4630683653) (lf 126450682920984) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 15704342580) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691792317210438565912) (lf 6272559594774731063308) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162383)) (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 139650191573046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 828759098526138390) (lf 123710025212113) (lf 123710025212113)) (lf 3375437)) (node (node (lf 13745439023113) (lf 1080980466318344232) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575601) (lf 119860995244116) (lf 12953575601) (lf 12953575601)) (node (lf 61030076801099) (lf 1044936280431722544) (lf 61030076801099) (lf 61030076801099)) (lf 3187075)) (node (node (lf 11208532131) (lf 1035922479140929580) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 1117021358502264918) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 15436144742))) (node (node (node (lf 1122439) (lf 1080990361923141656) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 1053958868151468084) (lf 7449468971) (lf 7449468971)) (node (lf 1558295504352788506) (lf 7969732107153134878732) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424537)) (node (node (lf 11879456909) (lf 8634085118581622439964) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 9150593966940080570422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 972878684917268506) (lf 15504007363) (lf 15504007363)) (lf 3342681)) (node (node (lf 1286173) (lf 1144050653250650152) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 128657491050586) (lf 14161633475) (lf 14161633475)) (node (lf 15906726061) (lf 972888582535184458) (lf 15906726061) (lf 15906726061)) (lf 139647037456408)) (node (node (lf 30239321546787) (lf 1144008871808516140) (lf 30239321546787) (lf 30239321546787)) (node (lf 1080987069898670224) (lf 6051198663690790535176) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2039929) (lf 819740897712504856)))) (node (node (node (node (lf 286739) (lf 105557411659800) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 864791188308672564) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785989) (lf 6494001586253917896712) (lf 121510330785989) (lf 121510330785989)) (lf 17114775774)) (node (node (lf 1155211) (lf 819740897712701468) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1117015860944044084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1826911) (lf 8560036929110215540756) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 14161240211) (lf 123151745187880) (lf 14161240211) (lf 14161240211)) (node (lf 532525) (lf 954868679890862144) (lf 532525) (lf 532525)) (node (lf 65428391780423) (lf 8560262117887677497380) (lf 65428391780423) (lf 65428391780423)) (lf 3391851)) (node (node (lf 6375858207) (lf 8633895976193365557292) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1080980466318344268) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 1044957166723465310) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1105972))) (node (node (node (lf 1335443) (lf 1008911876090232856) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1008911876090232884) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 7674728314962298044424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761)) (node (node (lf 253969) (lf 9371765730346996776988) (lf 253969) (lf 253969)) (node (lf 1080969475564880016) (lf 8486367065097252634678) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1008928926708908190) (lf 999880488519450644) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205)) (node (node (lf 116558702747780) (lf 16643981352) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117047) (lf 9150639008433912496192) (lf 140200686117047) (lf 140200686117047)) (node (lf 1908841) (lf 8191210143922015158310) (lf 1908841) (lf 1908841)) (lf 3391859)) (node (node (lf 105563720745104) (lf 116559775957036) (lf 105563720745104) (lf 105563720745104)) (node (lf 1495237412451287052) (lf 9150593983432754987092) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 811059) (lf 1116992772206690358))) (node (node (node (lf 13221568645) (lf 1144030862041055256) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 116553870311476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136354476007636) (lf 7231790286609372577804) (lf 136354476007636) (lf 136354476007636)) (lf 3293455)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 1144014369366573110) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321425) (lf 999900282413105174) (lf 15101321425) (lf 15101321425)) (lf 3244369)) (node (node (lf 10330573011789929414664) (lf 1080983764853276712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4765294659) (lf 131955623329876) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 8560262124484747264048) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)) (node (node (lf 11476983971) (lf 1144008871808434220) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 9371981937213971415130) (lf 13893198023) (lf 13893198023)) (lf 8523800663) (lf 16644104312))) (node (node (node (lf 1122313) (lf 10469310492) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 119852807929908) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 882806691430170636) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 14026940553) (lf 94561490010152) (lf 14026940553) (lf 14026940553)) (node (lf 12886417590) (lf 9371999931821271629878) (lf 12886417590) (lf 12886417590)) (node (lf 15638225061) (lf 7305658340891777351716) (lf 15638225061) (lf 15638225061)) (lf 3473755)) (node (node (lf 1946329101) (lf 94563100688428) (lf 1946329101) (lf 1946329101)) (node (lf 11953868503918561476612) (lf 126458870415456) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856929895) (lf 1044953873154637912) (lf 62129856929895) (lf 62129856929895)) (lf 85770967367708)) (node (node (lf 88859811084653856798556166) (lf 8855419034664868462636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 7969660047360073564168) (lf 5839167571) (lf 5839167571)) (lf 206716307046488) (lf 3489988632)))) (node (node (node (node (lf 1106053) (lf 126450682724376) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 100061329932340) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510330671253) (lf 8560036922513145774088) (lf 121510330671253) (lf 121510330671253)) (lf 140204243140798)) (node (node (lf 1155085) (lf 954848888547082268) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645356941328) (lf 1144040757645852724) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53332690001951) (lf 891813891221798932) (lf 53332690001951) (lf 53332690001951)) (lf 3522869)) (node (node (lf 46731190542357) (lf 12214255656) (lf 46731190542357) (lf 46731190542357)) (node (lf 368669) (lf 8634031095177303195712) (lf 368669) (lf 368669)) (node (lf 128108608643239) (lf 7305703377987562766374) (lf 128108608643239) (lf 128108608643239)) (lf 3162479)) (node (node (lf 1826975) (lf 105564659515436) (lf 1826975) (lf 1826975)) (node (lf 99740291233317385788735498) (lf 1080983764853276748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507057856721) (lf 126452897726516))) (node (node (node (lf 1089541) (lf 704536) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603545) (lf 8191327221019652587528) (lf 48934106603545) (lf 48934106603545)) (lf 3293449)) (node (node (lf 1187979) (lf 864776896133988380) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (node (lf 1144036915530023070) (lf 6494001593950499291158) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227975)) (node (node (lf 47832447000599) (lf 123151745384488) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 14630469708) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642281) (lf 8191327237512327004198) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 123158188507280) (lf 126455380754476) (lf 123158188507280) (lf 123158188507280)) (node (lf 5436465223) (lf 9371981933915436531796) (lf 5436465223) (lf 5436465223)) (lf 2023635) (lf 14228185172))) (node (node (node (lf 11074183301) (lf 139646433148952) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 126450682921012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16644833497) (lf 7969660049559096819724) (lf 16644833497) (lf 16644833497)) (lf 3227925)) (node (node (lf 1140957193) (lf 139648446742556) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1013431976714764496) (lf 7674737329858134196246) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829)) (node (node (lf 85232590831888008332066826) (lf 1080987063388209192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 15033172054) (lf 6644359235) (lf 6644359235)) (node (lf 129207851638955) (lf 936856486981271620) (lf 129207851638955) (lf 129207851638955)) (lf 3506559)) (node (node (lf 15235113123) (lf 8634031084182186917932) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192781) (lf 9371981940512506298464) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575) (lf 136348502523990))) (node (node (node (lf 9739988966106397196292) (lf 1116978477548240924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 131948912230452) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253867210) (lf 101164465897484) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943)) (node (node (lf 1204243) (lf 954857684640038952) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 12885606464) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906709669) (lf 7969759141945038684196) (lf 15906709669) (lf 15906709669)) (lf 3318163)) (node (node (lf 86322065875085) (lf 1008900880973856812) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 139653010145376) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438324327) (lf 127555697754216) (lf 69826438324327) (lf 69826438324327)) (lf 100059182333963)) (node (node (lf 127005875298467) (lf 8634085127377715462188) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 6493929528659879837704) (lf 14295916739) (lf 14295916739)) (lf 136905708339416) (lf 94561490010136)))) (node (node (node (node (lf 1597573) (lf 12214255640) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 1080963973643681844) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990909030104334484) (lf 7969786148149640167432) (lf 990909030104334484) (lf 990909030104334484)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 1035913683047710748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 1117024657037197364) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424664186958) (lf 7969849205141493235732) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3473719)) (node (node (lf 83418980732527781374738436) (lf 622632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893667069982) (lf 1008911876090413120) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 127008828350631) (lf 882806693175001126) (lf 127008828350631) (lf 127008828350631)) (lf 3342703)) (node (node (lf 12819095703) (lf 8043645201829859950636) (lf 12819095703) (lf 12819095703)) (node (lf 1053962173398212746) (lf 1035944469373567060) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 132506990739664) (lf 864791193073483830))) (node (node (node (lf 4630585349) (lf 15704342552) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 704564) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 1695889) (lf 8633941003393546321948) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 126456051843126) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818520) (lf 7674593214670058078230) (lf 193520556818520) (lf 193520556818520)) (lf 3162443)) (node (node (lf 819742003734659206) (lf 116554004594728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9371810785588483047582) (lf 16107044940) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136905372803303) (lf 7969786166841337839658) (lf 136905372803303) (lf 136905372803303)) (lf 3449251)) (node (node (lf 2885984291) (lf 139649520484396) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 1035947767908483158) (lf 6375989323) (lf 6375989323)) (lf 1728691) (lf 1138774))) (node (node (node (lf 73735) (lf 1144034160575987736) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 139646433067060) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 6124994649384040972300) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 5435957257) (lf 9150539909450900865052) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 8855419040162426601526) (lf 135802505322647) (lf 135802505322647)) (node (lf 1925347) (lf 8191327228716233981974) (lf 1925347) (lf 1925347)) (lf 3424599)) (node (node (lf 120407060603027) (lf 1080992560946429992) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 16643981398) (lf 15235326147) (lf 15235326147)) (node (lf 1062978719843958954) (lf 999907981276201030) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 105562176487448)) (node (node (lf 11611185315) (lf 981879282807259180) (lf 11611185315) (lf 11611185315)) (node (lf 132506252353681) (lf 7231754255613330292744) (lf 132506252353681) (lf 132506252353681)) (lf 17114783975) (lf 1144037459715145824))) (node (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688745) (lf 1035947767908483124) (lf 62125695688745) (lf 62125695688745)) (node (lf 999919527894007962) (lf 7969669061156398088212) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424553)) (node (node (lf 10134659219) (lf 1116987273641295912) (lf 10134659219) (lf 10134659219)) (node (lf 12819194011) (lf 128655746220096) (lf 12819194011) (lf 12819194011)) (node (lf 129757943185572) (lf 8560081973902582349860) (lf 129757943185572) (lf 129757943185572)) (lf 3490145)) (node (node (lf 14832345229) (lf 1116987273641361452) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504854511622) (lf 139653412798566) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361578709332567638062) (lf 8191327255104513048646) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 126453166161960)) (node (node (lf 1035927981531652230) (lf 8634112148975479734316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981901281160872082) (lf 8559964864919107715080) (lf 981901281160872082) (lf 981901281160872082)) (lf 1941725) (lf 94563771711512))))))
set_option maxRecDepth 524288 in
private def p28695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a40c9813e9cdb061c03182c51cd93b4e2678ca4870f008c018838687d313541f44ed1832e13340d84ecf899a06ca1c6c06d07191a9e37b86a69d9b12544ef46c58d521b12765c63b0cd31d1c3344ec9810e036411c804301353b1e035819305aa04fa6d5c19301a51a0e341821e8c9b0f4c296404d809a36aa05ac64d0169368602480671b41020e05d80c701053b1607a83cb01a53b0e07a8ec1879a034a75fc673013d3a3e076865d80ce020a03fc0690282006c03f4085809e0212325c05f016a017c32587370cba3a3c09c4ebd8b160f6a75dc39112493ae62b789649d6f1acc317462180be02343108e9e9d6b19ac35a4eb380d614741c54eb18e5e1c12748c3531d2138de71b80b49c2f098c70b4eaf8d6a1b063a486c09d5b024c13780d2873f02541cf464780be02d432387470c5e01e40028e889d5703c40d84e39816a38e409d43a3812a0e8a754c06b04e2034a753c18701123a9a33dc2c50cf53a9e07e82c51cad3a9605f82ae9d333a641d14ea38072027a750c6330d093a7e1da805f06a60df274ec05f06f93a5e74b80b49d371b2c1ed4e99804e034a74bc64b0c6601e2328c65101693a5630283249d2710542284e918a960e5a747c2c303f13a3631986ce8c3f017c30f4e8b8c8e02d2744ce1903dd0bce2fa82f28e5f1d2c39785b29d0f16741574e8580ae0492741c05f040a00f403a4e818c661a3a721c05f007e01da712c183017603343028581064616141a082ae8cf7017c72186f70cf607b400780051c49390e02f86370cc2390a71bce3703e539fe30283228d4b1c6c3524e7d8b3a0aaa73dc22f054d1a1e37b86869cf301a40d081408d631cdc35846bd8d521af273bc17b1ba919ce33980b48487014c1218e758392078a324c649016938ae05a8e2b02a939ce1a482f89c63071c7184e2980ae38a2738c05f01ae026c03b8e6f8c6618fa736c0fd027139ae1f9849108c538360358e0c9cd30fc4202421b8116086a733c2a103c5399634386f70c85029e04780e7048e029a701c27103f11b6e1f884431c0518a631486da9c1b09c47064e6387d612fa730c5c50bd5397e29e85248dd71d2c3754e5d897e0fac2f6473d8e7e1cf2327c64f01691b5e3a586d68c17173c24a860a8e9b1d3c3a68e008cab19543a486309c53071c0f14683816a38a434146818e8e1a0272dc04d1b7503be03380ef010539660e0851103e919de39b86768c671cdc3194e5780c202d471c813c9cab03cc26a81b68d1b1a0c34682909ca7012c6dd463d8e9218f2709ce130521029e02980a69c8f022c03181c11c8e087433a8e518e921a0a71bce370ced38ce0318e468ce7191c3a3863a8c47036411c82908c431af405a86230ca11866339867b0c32188431786bb1c651ade32580b48c3f02d4323864b0c32187c31786b71c6738cc03c4e4f869e393605a837d0c96392e39b86b69c9319ec37b86ba9c8f07040f74e4586a610ac1c04e4380ea000c09c4e41809a36da346c7490d1938fe04a8e3d8792034a71ace35016938ee39b865c9c73197471bc7370c9538d63268dcd02711a4631086909c67001c1be46598e8e1962708c075016a38443174e3184f201ac16881f88cdf1c6c3374e219c4219ca717c185027138b63a386728cd71d2433546b38e8e1aca715c66b1c531d243244e2781fe04fa32fc65f0e3619e2712c13900ea388e32c8e218e8e18ba70fc7490ca93876310867a9c371d44387c74b0e1d386633d80b50c42193a70bc1c103d938561478e13816a1a2c708c7470c8d383e03582791c1b071c0fc47278eaa1644313c6270e4d382e2e286091b3f367c2f44e09803e381e01981e29c0b013c6d54da181c60202350c5c51b4118ae31586a083a707440e985c09c07101c36d85ed0c5318a43a1462d8c5a1d32700c5c50c151a563a586948c5b18b439c85ec9bff177417685fa9bfb17142f64dfb839a00d234cc74f0d3137e61f884068e631cc42d946d98e7e1b626fbc5d90c211ba6374874f0e7114fe29f85f68c4b189434e82c89beb1b5436ec74f0db937ce1828307057608b2152c2a5053a034a217c5d7087604dc2174df184ea08b26f7c44d0bed37b6303858f0e9a1d3c3904deb8bd237a625e83eb8e7a1cfc37e43e187c202fc1f54de789fa37962ff84189bc70fbc2024de1803600c41bb4ddf839607241844ddd860a0c2404981c904ee08b26edc32d0609376624381b3036206541a54db386c236ca6ebc095079e0d841d14dd581fe04926e9c6730e8e1a2a6e8c0bf019e06c21c2c06d070901fe075807e9b9f1ae46e6c71b0cbd372e1c38dc98a2a14642e04dc7818a032c01a41cd839607342e04dc580da0f3c1c24dc38bb212b26e0c10507fd32961e68dbe990332ac6408427194936fe0cb84ae9b7b064c0d84dbb81d636da379c7470de506e607f8126836706e405d81b29b7317642fd4db780ce02026dac0f106920aba6d9c095079e0e6a6d8c4d30c0113260cb81b1099218026d4c09506b636a26d7c3cb096301b41ac8386895b12c406784ac9b5b065c26783cd096536ae03380ef00fd36a61e4839a9b4f0f2c1c24da5872215426d1c39108cd36862f586091b3f1ce46cec74f0e99366e2e4843d0bd9366608781649b2f172c2f64d7b87ee0fe401a4d799af635e42888d2e9b2b073c13a82009b2712446c8c3f308c1) (q (ReplayFast.packedGroup 6 0x1ce27f9c3a7074a313a7f8c5911fdf189c3a04fed98ae052c61f4feb873615827f4c2ef0bf53f9e07980e518a93f96118821a9fc700e41d3809c9fc31aa43444fdf80ae04aa7eec18501fa05527edce8d07b53f66737809a9dc3011c770457f8a9615fa7ebc09304ee034a7eac27903f1047e201811f00ed195607c80fd1881047e32a811e9fa7186c3184e3980c238e2750cea104353f4602d803489cf139c7e7c5e30b813f3612d81bf046208727e5c3c50a120df27e4c58b05293f1e0cc810702893e961e78fa49f8b153c18c8219060516a637887570dde1c4c2b8854d0b52181a158c24b01ce02aa154c2b1017a0aa27e1c17d0c013f061938fbf856a0c0a7dec3d71bd93eee0f48d1c9f730fbc21984069f6b0fbc7da4fb78dfe1d5a7dac4330c16101c36c87529f67121c3004fb1890e1062094c12f003604a27d7c5710c113eb613b833e9f570fd420c4fa9889a3e527d3c5630c013e961b0838c9f4715b43004fa18ad2169a7cfc5670c013e761ad83769f3717dc2da84fe9ee715047b94f998a8213f27cbc493097d3e5624183f508353e4e1fa841e9f2316ec27f84fd00b60d741bb4f8f844e0c222a8c5710aa13e3626f85589f171bec25e4f89892611927c3c7430bd93e1635786cc9f071cec2f64f81890a058423c4f7f89c6138401a4f7d87ea11da7bdc5b708ed3de6046808b0aa13dde2b286009eeb089c2ad4f7389be13fa7b8c22706053dbe15085a29edb07241164f6b8e7a1c427b4c60d06093d9e7358f658dda3d8e39e85ec9ec30cb43084f5f87e2119a7aec0630d76392c70e86b7001607ba7adc08d07821c027acc08f01ca034a7abc01b03c53d561ac83849d633ac42894f5380aa02a2789c0f31e253d4631e86b49e9f08547a6c3531e970df475b80789d83065c0798ec09b9f018421587351b9e04f27a4c03f01ba085403c4f4789ca15627a2c64f0d4e0c7a7a1c03f06fa3adc03b4f41803602a279fc04901513cf62388d989e77161c284857c9e730d6477b4f3781b601141d5809e9df3159477c468d846206fc3464f3589a21802799c603096d3cc602880a886cb122c300436386ca0d8c2e04e2b811609947154683811609943414e219c4207ba736c2c51cda197c0f64f2f82fe02a2796ce8b06ed3cae1e5838c9e53092c0554f1d81ce3c72793ce2103d93c96189811c9d0f03d47434f2386b2369a790c4cf036d3c7e01c83ab00ee39bc04e4f1d848e014c0554f1b8342051278cc4df09f93c5e2b1855c9b5701a46d5459b8b36180278ac2670d6d3c4e26781b49e23061c0aa4f0f867e3c3615a830886570cac0694ec384e6068c7614f0b869e0dea784c6a90cf93c1e02d83769e0b00c41c24f0380260df2780c2c303e53bfe16f82db0b813bf612e850b0b1215f277dc3d307153be626f855e9def0f4c1c24ef58cd2055a732c03901ae3992779c3ab01393bc632f81f49ddb165c7764eef87960f8a776c0e507c9165e2cb86009dd713dc3004ee986b20dda773c7010ca218bc35e80791dcb001c1bd4ee3885604f274dc7011d353b86201811e9dbf059c0964edd8dee15fa76ac02503c53b16283838c849b09343004ebf8c6601e272cc0dd1cb13af61a7837c9d4f0d14177468d84b61a3410e4ea381d202aa732c09b1cca087274ec0f303613a460bf86009d170d7c1ae85c09d13014c12680aa9ce306243804e598b160eec1ed404b809636da724c6ff0979391e07983e285d301440bd8ed485c30b842dc82e89c8b39241be464b80d6192a712c3c71c4938de0438ebe9bb3018c7444dcb80c638da3a7c06d1b951d2e0708ebc8c430ef4310461980ca18623a4c0df07b11d1e0468e908e7f09a4753473780ca396239ac3bf1c891cce0438e708e63122c6ec408180da0202394c06d1d891c7e1db8e9c8e3b021c751471b84c6391a03cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f90556044815483db018c0f6409f810e027a10ec08b0439055e044815682b302240ac437d80ca0df204dc08701350e56046839486f701941bd438180ca0e021bfc06506fd07c603181f083eb018c0fa41ef80c607ba0f9c06303e504f6030813c8277018409d413980c204e21c9c08d07250276043809c875b0f5c1d6421f8116087a1cbc08d072d1c5e39f87308e0f1cfc38346df8e7e1b7a34ec73f0d3919fe39f867e8ccf1cfc33346c98e961b2200ac7370029195e39b86568e031d1c74546bf8e8e1c5a355c7470d7d1a5e35586968dff1c0437f46f18e021bc2370c7010dc11c4e39487128e131ca4384461d8e9e1872386c74f0e191c0e3a787028d531aa438f46e78d521b9a369c6a90da51bde37b871c8e171bdc38546e58e361b9230dc7490c351abe3a486ae8b671cd42d9472d8e6616ca30ec72d0b65005630e80148c37186c00a4edb830e099418f4e1780c6385a717c0fd00c238ba759c3cb1d65380e0358e029be3024c6f84da780da369a1cdc095073502ae04780aa83f301ac0fc439d812a0e721d0c09507410806035820083fb01ac0fe41fb80d607ea0ffc06b03fd08b6049822c828701a40a1414580d20512056c08f0159050603481409b3302446cc4165812205921c4c06d07110e2e036838a8a7f176c29f4ed986c2371276bc04f1b7536560358d949c4f01a47134ed581ca02a604780a8827f) (ReplayFast.packedGroup 6 0x17ea886cf651b25442e2ef8f60a2130cbc832510784e207fa882c2cd03f9440e0e381fca2033dac2f650ff8b7a14a287ec4df0aca13fa87dc5951fde17ba87cc34921c143de07480ac8c333d2c30c468983821a2287ac057025943ce18a831712fd2f6e243841a8ba7174c2e485cf17b543c65bc8b7f0ade2e125bcc5730ae22de2877c5e321db137429150eba1d614c429b8928a1d724bc2998b7ca1d303b41574ddd861208f46ee4fd980723f62873c1bd04d207b279fc0e31e7d43961fa84789b3f17146cf8606a1830d441d283929be3073c6f84fd981ae3f6403a4cef99de082486050e381d61972259c3d108e612ca817c175205e0592870c0f1035e06dc15382af21bf12248554609844e09422d7c5730c121d4c34e8707058e16bc28950dd8b6a16ec0e990db84e207ea7c2c3ab008a036c1db834f1f0a3c2c35a8e4b0d5e1b3c1b7844107b13e161d5804501b610dc21d836f1f0a0f625d7c437087610f45d750d98cba36ec05f801f070941ce2889072a19343243a150d78c5a181a854c1bd21514356265845b095d434e2398164a1a3078c28150cf84361a1c80850cd87fe1702865c7c70ec91e0e1048782a1931bfc26150c7858a1ea2862c18d085604ea861cf9506ed3e1e18782908dc313541f1442d8b9210b43708f86a183081467d4ed5802e3b5230dc08b0382186a85fc5690a8542f62dd841e813f08e404f50bb89ba13f285cc173015142de2e485eca16b0d2474350b3862a1dba858c59d07c942be0e08dd89c67098c71950ad8e9a3982855c56b0c0142a6101907a986717642fb40c9819202e41574be398660ea45f1508782c241e20e2c5e1210d070e0e281c30c39429e35c8e4b1b9a1adc004813a9843137427f4c179842305a852c54309ba140a33dc6c10ce914ae134867a8a4f14ac2da8526a147171430350a186a60e4a801c1852005422637f84bea103158c1ce475fa1121d7a83fc2b505cd1f1e3e387b09e97004c0028f4a9ccf17642fc47c78f8e1d826c7c56909f9360e01f8077198b0dc435786308f8f360c03580690f8e17d4662832705c133166c187c70bea1e843dd8137198a01ac0348cb8998b42043bc47c78f8e32ce2ee82ed0bf11f1e6c187a108a201a403390a10196032406380b900d61de43e38cb9198633145fa84af042a084c2418cb71966399c7d182aa8f8f1de40f487c70bb641fa6c1c0691b1e3a0c6ff90a30bee1d843d08d830f7604dc66f50a38ef23a0c6ff8d8f00d601a43b087a121023304850c1370f75427e08c840a9d07031c05c81b683d73a0c31781eb0e013d0e2138cb29a2f0d3c7a14cef99de083c68b50818a7a420284ec203040a307a84dce8105214266104814d190d425e5fb814917d54256035806900ce42545fa814d18f542560358067029605245f44d8f8ec21eec21d87c49b07032c0638d8297fb01b40348067186e2ff42138c309b07176425a4d8183ea197c09e4d3b8046005c0954d399b0234e469885091a7536066c78d810a16360a6c7c50d0a22363a849c06d1abd42462ee85f89c9339243ab4c2184063082847c31921091be637c842ea11b08f4153508b890a1802649cc9317d608346445089861a1d6a843c06b00d20cdc842c2b505d5399e00b80251cce0bba67cc209040a33e2841c77921031e840f487c68f631ec4186878ea0ff01b403584dd0a511be636e86f89beb0fbc7dc8df5085d3ee608c8fb8a0fb00740fc507b84ba376230cc61903dd41e615a8304a0ef06640a05075837a41ce13581ee9d7f3afc3675071803e009c01680331af61072837c6b10d8541b628e900ea0d7033c834c0bf036d419e1ad839aa0cb1784308506383a607e2830c45f02b13a560c7826d1d29417e0c280fd02794176030818d0c9d416e1b485c0a06311cc6d9468984c607d2144c18b02790a0e046854b03820a0c6ec81ef0e3619f414486a90af90a0e141821d0d1239443548649051a15f2141c285050640c42be46ef8e261bba82cc14105d5415e03581fb0056034a82ac5df0c1d414e2e385e8a0a317841978612a09f06547eb504d892641342d685ab0a9a386c303504d892616a4823504b8b8a17a27cec4ff09fa016c7ce504989be088c2ad504789261182822c56f09b61532821c27b0b211f866898d230a9634b23c2c7e10a661e12710ce2100f141062ef861099ab17540f48eb098cb0254048848508f5318666a8c65074a318266ac3a70752335281fc5db0bf140f609b8ccea07700ac0fc455d8ac6157281cc12b030140de2b48600a06b023c049856d04a5407e04780930542407a819c58120631bdc327502f890206c2816c5370bd540ae1c8854ca0530e442305027888237e2811c0950122120c811502587de10dc203502387ea11f2810c0190056078a260c7570dfe130280fc56b04a53d361de8f4c8abb0254049855c8c4b18943a944638926118a80ec03900ee39bc38e501b818602dc155501984ea073c0fd501784e2403a80ac0550155404e0ea81d70b814046045825b0c9d403e0e381faa01b12d405d83e6872f0ef41a983811d5e0e5a805c4cd096940260788349054d401e1e083530a220e02802c51106fd400e07e8e38a0030854695423f81ce08fc0554fff8b9a18227fec0f1032a034a7fdc59d06920aa27fcc0f11fef065c0694ff58b3a0f2c1f2474d8e9a))) (q (q (ReplayFast.packedGroup 6 0xc3443e48a1a36602541c788a51142239c1ce80d1079244bc44f857720721c4c3aa8fff063237cc2368600a23f121488f51018a9244ac18a9100a0b70d9c82d51678a82167a897c53b2382149c2d290ef1c1944ae18a81d70a92239c1ce912b0792167c2a090f2a2570c5c473839d07922604300848108da167c4bb83070a5e14ec21f831922ce25e2473c033003e239a868c0d1017e434281cc4db0aee15327ccc3111f31350e6a1912b225e40e2440c313110144d61868313133540e60b09038a2530c5c4b841d78a92350c0eb488986262222880c31712f5269618989a4a1a30a9c8dd4f99862e25aa6a1c02f006244a20ebd12b03ae00cc473c36906b643420ebc39d1b8e075c0e488b586ee140a453c0530151152684588e70a9218042368307061216f415a88a722d6350c8e3833e914f033c1ce835b1f3115262a4908b11ce471c45a4549a11615248dc88a70ed5230613d8250914f422c2a491bd2372464482a9101226a230444888bb117a229c21f84db0b8e0acc2f6873b0e5e0fbc45b5135a11644041868892a20315248dc91808a93152484588e7238e44048de9134a20346f418885492116239c8e391008a93422c47391c70ed6239c84591c72302470c46188c11122171421f85ed0e7236748e288a705e20acc2a488b69a8702f4068829b073a094c00f80a88a9336742e283ef092a187485185491a85471e150825104a6014c05480e91edd471615a83030632182c45b51c3a3860c3445151c3887e0c3445285c50bda1ce46ce91c5111e0c6c8e151c5856a0c0c18c91c38c1622628c0c311228f0c54512513591760c3444e5101862a28ba864c52f0b3d239e84591bd11ce45ac8dc88b50ed645fc82a919104320e3c89a9101111e2274864889ea26b0c548c8905504320e3c188914f145e283c864c4db087e44d2473d1bd2116432447391c3116943262a085a1047a13fc1b488ed873a0f242cf48e7a28e2e0c8a38a47237a422c18a88ed11ce10fc3b582a10b42168c29783d52192412a8a3d1bd044a422c8a391c3062a46041c78219062a471411e91c1220147161c78315237644041ce803123894406880914b861a22f2880c4db0b8e44048a551c589ba14ec27f84fd03c20d6c6e3839ca28f46f48a391c3854246ec72385a2a383137429d84fea37f22541888a26a37b12043005147a116451a8ddc3c90b4546e619686010c2611b48dbc5b91bb546d61e4839c89cf0ad427351b386c246c61e7839ca35f05947875119a232184a8d6c0951af6106420d835b2357048401a517fa30645fa896c095006a049489651a9819e0cfa8d3c6e908cd468e00f835b234546962e28f62a347107c8d0c1010249467e85285049f171bac7c5519d887e2dda880c43f2201464e15982c0804f009c8c94b29861a2ca2598c30d1661466e1868b2ea333046436d5101a202154a8cbc30d16494656018801f0255464e06583a2a3230cdc2f08616a31f177c296518d86d20d6c27e518b8b8a10fc7b2916ca29f227c1888a30a0a7453c3a945318a62414a8c4c199020e05928c3c5b1080d46161968614a3070c548c0c30d118145fe4518311146d45f6193907891d70c5447551738e7a17ba8a8d17322a144e629e84dd227142ee29e90baa2f70c3458b51798b9a15cc3035175a2ea2ee28bbc0f5055d44e62ed85228ed744e43b551758ae62eca8b9c315061a230a8b8c5710aee2dea8b7c5710aee2ed289ec441227945b61f89046a2bf0fc482385c522bd45ae2ec860ea2d315dc3504bc389362f0a8b3c5771c15459618a88a6a2c7038474d5161822e1b6a8afc6e90bd5457614f825687d70fac2f7515b8ade2eda8acc74d0bd9455e24a84bea2ab07242814b7996f22e028a9c5711c1544d689a8d96a2a322941888a38993b07842814c95992a32743028c9aa29f1cf4730514d8ae63ffa8a5c315061a22ea6cfc50d1b3d45261868b02a28f224c1888a24a28b09bc15748b5a28a0c5418688b4a28b225c1888a288ed722841888a328ed31dac3b45143886628fa8a0c5d90c2544fe21f843316bd44f62198836a27706440da476b862a0c343b55139861a0c5445f5137862a1db289acf6b0aa51e3621f844110351da63b483110f193d3e1de8f4e9c57061c7154683830e1a0a7e4c0e11f9140361e6900c9b9f06346e7502f84ca0c9279dc3c51e7539b61348e6c8e970eec3a5462181be1882304c191205d027e2b386088087010c04f461b80c6186a826c571209941860c49060a00b0f148024ef381b63bca7fac0f51fe93ff61398ffca017065c8054e7d81ea39f278fc0db1e3d1d1e1de87468e6f099c39b473580ca1cd2399c0390e65448e2429122a22f120c88b510583a24412860c3b5218112ce0ce84b2a1a7067486950498ace4122899c193028141de08390769e27065c7894f738ad23dca794c0e91e513cbe0728f2e8e3b035c38e4f8d8aca3e3286ec51721b93cf60ce8f3ca2631554122912fa23a44ac055512d86b6107a895c01d003e44a611680d10739449e2ff860f0c2a16dc17f8478a24b144430c512382c211ea890c5ff223f058423c85bf0611447605e80bf045a00cc1ce511b87ae12f288cc5b9060518a681286291b35445e0b090e4a22b14f42fc85250a4609e416883d31eaa1404889c1c703f1444615a82e2a04b0464812510f889a) (ReplayFast.packedGroup 6 0xc4c4f548bb862627d245bc1d707ea120c23c8027222e468c70d839c90f309c42d0402783ae02548b3802710f2121c1cf83a101a2033c0198031003e0d9c1ad88bb225a107c0b886010ad608b445e8df31e1e16e4307487990f2459c1c78a95232222dc5428a8f144229e424883f31b261bb436f842f10352a568b383a106b621e41c788b7150a2a3c55184931f323dbc54a48b7a2ce0e8400f8033004e075c8939167073e0f245ec872d116d2f668b381d717b20e842458033004e007c8684bd990f245ea51bd1e1146d230e2f184e90b8122de8c18879a2ce075c45b88c30c1e18542dc832d07420e7c43c8b2d891640da43cc35b06d200c4067816510f215ac1848b2d2375230e8b383a106ce007c0188033116e009c0eb90391176449c1cf80d1074200cc1e4872d045a3f041b48031019e375c04a838f02ca37cc4618319225e2f648d6d1c912f144be4c083171149449e24590d188ae46b281ccb23116e459c1d0835b06d2007c019839f0792009c6eb81d721a2122c8d68431149a17142b5838f225e13f429785e90e761c3c81c8a44a1a3459c1cf83a100622c8c06780d1224e0e841ad8369073e0f242b58503047a168a591d1670c3a0e82587cdf10605230e45e85b90a5a2c8c6f88279060d22f6184830504ee08b245bd167161e22da45dc487035644b245bd167004e075c18a839f07420344019801f06ce0d6c45e860f0b7222dc2438a2f083e05c418486010ad608b245bc60f0b860e3c45b848b235a1804218856b061a22e62f6873b06261bac4d0899f1b26267245bc38f061a22ec45c90d1116d22f68b383a106b60d9c019839f019e03440eb8095117a121c517841f02e218042b5822d23b922f68b383a1062a075c45e848b2156187245ec39f0792375c1c7830d1176230c45c8569225e124c7cc88bca3370c4c4cb49a38626268a517c0cf145d465e2de8302a2f70c54445516783ae44a624190369edf15a426e853b09f928be05f81ae91cf0ad419983029143120c1fa805b00ae107a30ec56911cd075e517861d1142075c517861d073e0f24533856b1ede45ea30ec61d03ae43261cf8e1b87922caa5ecc5772072386c7ff4b2b8ad2459a58dc2b50bba170230ec1d7161e187258ccbd904592c3e2b491ae8e5b15ac7b7461d945e075c8948b1b20aa46448cb8b19162a2aa426d82b30ad20e7c30e83c9219118762e58b11071e185418c8b0f07e61cb42d9861d0de218ac39c8461059210942f44b1b945e075c595919716222c6c58984930ad2375c1c7839f079244bc7cc8b14a32f0c34894510d857a0c0a868c43922192cae2b48b2b21a144a65178a3c9f3340e470d8b2692f744a44bd4a2f945e075c7cc85690c020e7c1d08489019e183c8dd803106d20d6c2dc81651bba140a5e0c3ef178143462b490d09f3315a451781d7073e0e8430791bb06d20d6c30085b90a0612340ba8ddc90fb21f443ccf9910f121f6186831510f928be2b48a2ea2ab115426b4b3194620c3c4bc4b2383f214b2517d1d903ae28bc5914b298232101a591cb2303ae2ca45984bd989c64552598c38f232e466c8f491ed16622f628f6d1eb22bf45b4249843f22be1bac29786fb1113222425e51e9a3d2466a8f5c31313ed466e4f683131501465e54e8313140d2cc68c5831314092ca60eb8b23073e0f247b7838f166247ac8cb8b29166247ac8c5919aa3d72a048f4ca9b23162a2a598cb3115392c8e59191d983ae0e7c1e491669647075c5918a2f945e2cae595860109120e7c1d080d1019e46ec018836906b63dbc8938b2d847a140a595c3c9073d26a618689a89647075c5918a2f91ce0e82442c313110925de4bb8a2e9647075c8ec8b0523d22c8c59581d71bae0e3c1cf83c9225e2dac8b684930de21d5c593830d16592c9e2bb85cd0c0d2c8e59181d71bae0e3c1cf83a107920da48978f9d0a5e2c9c8dcc43516ad2c9e825830d0e7646e45934b2383ae375c1c7843f23160e7c1d083c906d244bc7ce852f20961cec387830d20722c8a8f4cb0503ae375c1c7839f07420f241b4912f1f3a14bc5258a43087e457c8258a7f23721cea582ca4d061a2c124f8c31313e13e0e159872f1f05479e18989e8a3cb0c4c4fe49f3862627ca4d4c3131351478e1868313133d4786187897e92ef0c3c4bb51df945a0c3c4ba49aba3b60c344d551dd9e1e37ca4d5c3131355476e4c0830f1471476615091d7a3760e7a595c30d165547562218814a1a3239c86883a2a35f0e7c1d083c91ede239a893c165235e0c1a44bc971062e225a0ebc56903ad44868939120a3a70c3c51b51d1856a3f0419385dd05da37c417151cf862e223a8e6c30f144d472e24a8606a3930c5c44f51c79be23f028e2c7030e71470e15985d50c3946e63879038a30311442fb516981e20a9c06681aea25704643f45129861e28ca544c30f12d922466f89110910f15dc54445498a5e16820ebc54903ae221c44891b9211644aa43ec31310f9224684591b910f321e41878890910f15240eb8315110d22261ea859e910f46e47cc41d783ae447c2a488871112440644088969143275c1898a669113221c2a483152251221e0eb911f0a92440445088890a92075c88f9101114246cc473839d079244bc8b3888711170c4c4454887879218042cf846d0a5e0c1c18c8313111a45a4443512b8626)) (q (ReplayFast.packedGroup 6 0xcc1bb4e278b8a389a89fcfc11be217848965127829e432618989aea0730cdc8324fcf89ba3f3a7c5c3912315389e7b2846387e2118a66ecb4b0a6a2482587cb0f1085335e21f91b8999326a451b4bb1a26a25c25d7c31313792c3e2208b7495d72ec4222884e95570a1486845af8ba216ba543c2b30b960b1a540c5bd09c622f2514c12b101125c64b8830f14511e36521878d147929e606090c894eb3fa418147958f2a44fc8fa8825909a2ebc5d14795969246e45ba4793892a37d22d4cccd1a4e309464c8d53058a051c41244ab8b8a172c2e38aea86d70504170414f891612ac81b814f06e629d41ba836b0b5217644f0860109ea13c46199167163610c481c8f8b0f2a1e4c89344ab829e122c53a903706d6290c25591fc94eb122c1fa911702c211f440cc3d123c11ba61eb8a3a8ccf2a742498a8089572aac525414f8b5229e4245903707c22c3c2ec836b150e0fd4811911702c212a42558419083e40e4247847d1ec2389c21881130f8e0e3c8d986e90672034c89c80d50402290c6c28a3b07ae12f437d86fd0e1e199c7fe91dd1032053c09b8a75208a29ca0a7c14f19ae337465f8cc923cb08241e282612249206640c9045102d477650e904514352a1e2d4848b14f22c3c81b836b148627845438f8b949247341eb920123be12448ee84bd07221bf436f91e49cd739ac2488f8a94f3122c53c83f523ed482e2f487430dfe12f41eb8d84a0b30c3c4b44a7989160dac53c905923ed479653a8819143a47941f9842ea39b47344b751ed88c2262e0a9898a94f347c45478a790876206a82cc48b0b5240dc1b591ed20b225da904c4db0ade153a82ccd8520b225ea903c5cb0b92285a8f6c32d23d948164b69203861e2892900c973061e28aa8f2ca81092229d22d4c48b23ca16a28ffc3d1096916a6245903706d616a48ff8a87902210ec51f4a7b94de2a1c2488a7aa3ff122c81b836b0b5247f65239059149129be24a849314dd416651d8a3f20b229022d4ca7d14e229545458a91151a0e442d448ef92060c3c47751f788ae10628f8caab102a10f45384d8592fa0c3c51a4aab888a2a9e21c8812901722f40c0801d035202aa404caa7032a0c12400ca490a6e24121b5c48b10160dac40083f5222e058425491e108f920061b5837506e6122c40588010bb2180427a84f122ce170481c82bd1b8e36fc8b54801a3f20c341b583730742122c405903708ae2c3c55591f7024204fc40091f5062620224efc305060e024c7f44809901210ec4f24801961e115c1f088009317123c8f84801862626ec6c2898b13be20044e181372392336a6c2c9b9135a0e441eb8d84a3f702440498306a3f30c4c4da51f7865a122c8f6841aa3eb111421c8836a32302dc06081b6a24f3fa401a815d11792c3e5ec815d161d41a641d843d16ad2c3e5ec8b0f02b60502809c0bf095d3fa615d82bd00690dae245880b06d60fd488b8161095211f41ce8033117a16e47b088b9861a466a374cdf3017a06da1b5cfe9091e1ba46e187c7117240e46df848b083e048c09080c507a20f4c6e3912706d522e64058fe923da068c1969069095d1ba68c8880b20261ba42459037083e22e4196817123e70c142dc8f60a3d3034405f82aaa323202c80986e9091640dc8f6832d061a2aae55589a89fd3202c374848b206e3fa420c8431232217648f391e8a323122c40590371fd2404c374919123e222e620c8431061a22e28f8d1b723cd47be17e8612a323122c7f48171083d22e645c89a89fd3202c80986e9091640dc2db91e723223fa421891e9861a0c4c45b899f1332269c82c899ca323202c2db91e71352202c80985b723ce122c81b86e9061a2aae45c8439088a20b2553c18101ca06da45ccaa70b9622e2553caad154e2aac5598ab120b30f5c82c48b9862622dc45c899f0722266282cc39123b9404e15a83370bc22f64181815b23d208b48099059232147a606884af23211ba637491e8a3d709bc11651e990160c4c6a189fb13c30cb46fb49c58bb2479a374c80b09161ba41fa911702c212a423e839d006622f42dc8f611a851ba68f4848f23d60c4c4f489c5100627841c883f31b361ba42304b0f856a0cdc2f08b0f05d547b62db8610a0b30fe42df85b7066e2f64181819d1be241628f4c80b230a350a8f3c32d0c25202e245880b23cb0fd4811911702c211f41e890c90969460e2b883d7230547861ad839ca35f15c485150398576138c2e049f3872241324f3c31313f5202e8d7903913e6478418989e70876202a8f0cb2d0626281c50589cf07ae0e444f391dd89223e2c6c951afa072468c59691af23b30c4c4d951c987ae2da28d7c313137641341c889ac9fff0f5c5c04fc589b615dc7e28ffea357111441f51a3862626e28c1ce49214545ee2b98dec963b125458e5039a3ca40e48f351678b6e10342fb512d864e0ad482c5127891616ec27184e12356107a81cd1eb165a0c4c4fc89c5072240e2868cff11cc1432606681a31be52806249904d1f32280281cc9e10b530fcc24d85a908c13c3e24d86069c3707340f14d4386260c344d04bd9856a0cdc1824b23856a0cdc1814aef86d213f254ac4851a86447a448cfc1064e22424fac49322f126962e285cb15dd009e8b3839f07922c8c396856b004e075c300848b0ed522de18689a4804f22dc864802693d7) (ReplayFast.packedGroup 6 0x1bbe3778da295030c4c3fd4a79862623ea417cb131642466441747ff888a10e43ff48f1861a0c4c4784a6f8b8a4562536c15313a9299e30591a50ea5275621c89d494b30acc2e8871694670fc45194a51891e185a51bc25b219d28ce2e58f8293cb0c4c4f24a298432154a506c0951d31282e1778e66940328041898a6e940f051c6654a03861a36124fec9fd146928062498ecc90a3124c24a885093ff124c58e49fd8626269a4fcc4db0baa15bc289c1e90a2527de377854c93bb1a64164497d92ee466c512497b861a25d24bbc30d151122de45b8a3292e305844044703a3c6477a316c8b712f517361b1838c898313f40adc05b03c5053e316815b0b9a053c26081611a8625c237ecb45087620d2316c15b098218b40ad85cd02c2350c4bb46df96ae10dc41d462d82b6173426091430dbd13060b08485029e2a5453c84c10c5a1c0a260c14f152a1304242816114f2053c25a80c501a20f446f9847d068a16dc22885fa8dbf121481b816117b2350c3009121091e2774187896912de25f44b983d707de12f437e86df085e1fda4f6c3d714a127765138a35141e28ac1eb83ef097a1bf436f842f101d27562e48f6693a3033c1f1415b82b6173426089e12409273e26e9114939714dc14590fa939312bc30a48f7821604fa395c72b09791be637c84bc8e47164439188f70e4122261e8839e82b722240ad49c7850a16424c7c36d2149261e2b890d092ff387c35a48f78e1e36747e248898b9a22242a08a43148e29045268a3b13e62922444c5cd029e290c51d8a41149a291c2498391209a3e6452489871489202e22885fc8b9b053c45c85cd02c2121454a8889117a202c00e802f02552226242816112fd173647b88b913c20c4c4dc89c9029e23dc2e691f9062622244ee89d109260e448268f9913b2261c4ea4889862647641c889ed137e26ec2b4916d06261bac37d89b10866125444449878ad2176c7b789cf2381173626088b923a247e40a7852f0a8214f44c381611a862a5424789c90626263c4dd83d7137e15c46f685cd136d263e7ff8a071406263c4e389fe93930c4c4d649878a8214f429791d1029e0c4c4c389e113911cae37f872a939314bc4e489cb136627b61c8904d137d272e50589ef072228024e4cfff140e27b4501898f13fe124c4e3c5d122f5261e4e089c9130e272c4e188f5138e0fc415984db0ade33524f3c3d7169d276e71389d780aa0602316c161098212140a78a81056a18b458d49cf80b63e4470d49a99c0e0dda4d2cdf1132b0b4418147038e0625fe2df82bd08fa0f441ce801f0256389a381c3091f5a0c12316c3fd117a007451445938e061c82260c15b02c223dc260897f0b26350c8e9459382b605840a790c911ee130454f8a8f14ba0f5c54d897f15462a542b8848f0c5a45f451089970eaa189c2c98285122518b647b8a370983053c0ad8161219223dc5408485135213045ec8d43240e25c421f862d091e36148e683d7241612f429792010df60fbc36b8407080a044c1b68e270302014c280462d82c2121423c85bf22423d8a260c9a9029e056c0b090c911ee2a5424784c122fa273c21f8995134a18b452f8a2307ae172c231462d8b8a18b48d749a5a2fa29644d289d6932b05845408485154217143168a991c022c9c18c89951525273e2478a4f14ce29b453485710b8a0f5c6f685371211130624791db12f647346c283d7098246ba4d4c14f11ee298c8ea815b02c2273c6a189a90ea61cf447b917d1b2e28624e7c8f712ed26a60a7815b219223dc5468a8b152a3d9454848f7829e056c8648161135245f46a18a95091e23dc4f3831313b628144e68a0d1412264c1eb89970eae1bfc25e843313c9265e2b885d10c0d265618383051be216fc2dc852d236611f247bc14f02b605844d48d43152a123c8be90c9132e0c4c47b843f13ee26ec4ca85cb0bda1ce43a18d9d0dfe46bc25e83d7139d26564c39183132927de4d28a031392275e1eb846291ef123c4eb89dd138227642e2857107ae37b429b88f6932f053c0ad81611352350c54a848f21920c4c4fe89f713f217148d787530e7a265a6a1c32d23e526a66a189a8a193121481b502787a20e727b1c309060a09dc8ee4d4382b612140a790371a8644d421f830d062626644d3899d07ae17247b186fd09852a560b08485152a11ea7b2c48f235d3d7e08c90269bd307248f54a9d89ba14024cbd02d11f5262e2b491c08a8f15a4282415b8a8e292c2a3814f02b6290c3c6899714820fc451d898b12da291c50883910b960c3c5128f6508cd262e5268a4707224134524856922bd119e230898b08cd265e89f854782b6151c89391f9062626f418989b3087e0c3418983f1135a26142e58f630dda26e44cb86d9872247b46d14547829e43248fc8313137a0c4c4d983130a8e26fc189918b072226e22a3c3f1087e0c4c4c389cf13920acc2e5918b09263d8c2f687530e76181c2a3872e88c737a42f6415ba072053c0ad878d227e290c5258a410db21bb4231815322fa476c4bd91cd072245b236cc73d0db239a41b685ef0bda20042e285c71ede2a5a231c4631ebe297c1c88a9ca27f053c51e415b82b62eba713c18101ca02aa0adc8b9224e45f40ad815d227e054c8fc8313136626fc21f8e26a41b0fc46d151fd87ae47de2b8858ea3bb2c6411691b9803a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac24ffd055208214ec76185a092a701641bb4937993230940a38ccc8e9b1d3482548878146457242cc091012a11f2417c5b70b720442071c0e301552096270837309f9202628284ff09c20dda333c66b0c6115261e483e2857b3fa424588090069075e27181df09fd006659685490ad200648e081e10a763dbc7c8837706b2139c2d08e0d0a4d006681b848908b2006424282f90a9208bc443856902ce3d8c0eb8d2f0cce07846dd882f04a6168480c852f057a2164412913e857b116457582bc90b3116417c8e610e761b5c4298d6718ea44f46ac83a910b2241c49a89371ebe24ca417c5490cce07846dd8f63090a075c00c848908b20be4117888702ce08f480b88531a82359c6938c75184a35c413181c10a963992333cd2f0a923d8c2448459090a006417c88870ad2095412b85050a064064151852f0b3a16f432e89530cce20947ab46678cce0c640ba83048ccf17142428489215a199c67389ff105d34be2a48f630912116400c82f9110e15a469781e109f236ec1bb85a106b2405c3ca8d27184a35bc6ae820d0a1a24a2697c48503ae0be412a825704420a8c32e848921c216a4697495388b22bac4a94d2fa032122422c817521c241ac0ca84b10f2a2522615c4e31855075e44481d68ba7174c7b34cf794c639a453e4ce7861a199a4eec9dd0b45335e29a8afc98db15a47004c6b8122024c1844c2b8ad230aa633c0951a5d068e0d18304846f319c69f8c6d046e33f2633cc67046208e46354c6798ce08d467b4a0182be3dd2260c0d109812776137855a8a93152481b49d1861a41622d4c0bb13a115262a48489029e12142d491831f19256e26f84ff21a2245602d84fc8feb337421f8b6f0a6a249a2a4c019090a12240a78549233609bc15380bf1cea007c1cd8f8c8a93137c2b485031f1a156c1ad826f0736130605f82a6803315a4700856906ca0062255c0451de500662b480190c0108a62de81cb098100664ad8e5b02ea12140ed88870ad216148be89dd003208bc7b182a123ae16841a5852f0a760c64707822915d61e344128cd71b2e1a842a484ab0aee0524425422988b244fc22c8229057b30946938d4504121fd2114ce0b184a339c6938c751a8a359c856805f01ae0824044818904d60efc709401982fa05d44ad8ddf034a06a42428887029e078c26f919b0032005c15e822901a616a62b491bb1f190af68be84591cb615a41a483471c1a0c1c1828e75057a016c0a284fd0a5e16743ca8f570b52280448a4f5798ea35a46ac83ab1681245663a8d691ab20eac5a14745817a034448a4697805e3d5a2a4d12705660b0434b87450a9239827c1c9b31af30c4c520495b8ad2256c3004d2f86b600d2593c35b23760e6a4adc8870ad245ec24281a902fa05d44ee865d034a053c8be84df0a0637840a287950ad2137c27f852f0a060db48e0895b17163f64593495b8ad2137c27f852f2382466c80c850308b23e346d9861d1b520e6c2d183d1068e16a422c8a011f32256a500d04b1402398a684c3a109c20d6c2814c2b803a00cc45a495b9f0630ac6848d2f1af208144ad519d81f204ea8cdc4df231715a42ad51838c3a0e6a8bdc2a104ad27768be82f489572bac2558e61224e1ce415989dca2db152c10e436786ce0e6a8afcb03061a292a443c5691d21199e35090ad091e009c8918667110d45664159143861a204289fcc251a8a349c104892ea27b30946a282091a4d2a5605d8a94a26b09e40fd4d85a3fe11f23c4cd850f11400e2159002975312145d44f999ada18146b84ba987fa057c5d48bc1a04e11f25d4c4851f3211e41ce815f1b8d2a2e5468bc11751221e4438a8a8ccf199c249857714fd2026090815d1011449e55b8abd087e2b12890c92b1f16247a88cc5e31836170267cc03b00ed1f7e3ef8c0519f233b2834d1f520d1445617390d782161702868c4df0abe39d427f49e99cd227a260dc2b721a11f7e3ef8c1aa1a30ae401a4b0f879a0f8a4b3ccd7106a11145a4428384d60a0a4aec5c521ad254e17c87f51a4e340c1028c24904b2c3c41249499ad2359c6938d531aba30946b88ce704d614440c38620922b0f8c2d147df841e080c60847dd8fbe1f7424887d88feb259c4a4895d12a624543fa81190b8e1b6a6a3cc291a8e082469550cf891635ec01a812108352bae5c5919d15d5214e429830d0f193f6639d86d716da39a45a94859984a3f6463a485396062bd421f8afa90a3214442c849b10a51bf689e86fc90bf217c24888569837345467c8c1a8bcb17942e050a380b204aa34ec69d0ea5414e08181050b81413629e903e8a5314f42ed85289f5b0ae41714f659eca34541068c1a9f33121423b4f8389262daa7bac3fd08f128b6516849b14553d9e2e38bc49ecb082c10a8c109ec7137c766c5671ee93b2e1868af69d330c3457c4e07a0a6428a232c15305fa1194247911886570ca41954e01891218024cfc56706c920b657a843515ea110c416497b92f6267a6f6cb51108610dc5af4d97969a10d45ad4d8586261e3a6a1c16108f9335605e80bb067d2e8e1ac8388964f12ac2f4494d9cd22532590c137199928761868a1c9407280c4fe4b1d8ae23fc48254b139d963f72551c5b915430bbc2fc4a9b8d821b3247ec31311f92a661898a3e952b02fc25b4a8f894e1852546c3f107e62e8a544c48b0835) (ReplayFast.packedGroup 6 0x38f6080810508f13856245841e9b3f0f148924d9b81ae01e26bfc3cb071535be07984d69ac30d3c0e083c518e9357e7ba85948f97152c3e54d53a076034a63fc03d18fd35261048cc09a7707fc0fd82d703a534c601c809a99bf03f409d4cc381fa055a0d0c1a1195703fc0a04c9f8da60f6227dc4fb0c0132061e89066851f3a041474c7f841e01d2633c353077a0df2618c03900ed2ff605d80cf07c929be1e491e094cf06840a149718116096c1188e1492bb15b427e47fd89ba14f427f47e5839e09d40fc47d9801a004c6ec47278ae64534299828b0e4d1f5e86e90170a050b262b282c88fab15ac12847d38902129423c47d181fe04fa3e3c19f02851f0636b90248f6711e423e83d106b60cac4ef47af81ba426c03c47ad876a0f6a3d4c1f703c51e9e21c8a6686d316ec23c847d06d2409a3d2c3d107351bd637a8803087e1ff237ac4450886274a250c4a102ae19ac37a479f87723d123ced1bb0ab10e661cc84768f33016c633479780d2277c08380348f2314442858d608f17064404880f31c791e0e02f8e968edf1474258466782ae199c03b4769831a10948ce476787863c2a3b2c3b7084e3c2a3b1c09304ea034a3afc3bd06a60dea3aec10721a5047e01d811e885f0634771442981d20f24054801f07350b2626f855a8387120c87240c78f76070c21780c70f8e0716247860e818f1f1421482c9038a031c09b875e838b1f140638429059207140e1806b065a3e643a6cd27058a354a214c4390f2d0b260e280c7058601a417a8ccc838b031c0e184570f1e1d8409b842f0f8e123c30983190f8a12442eb82b305921a6c36b8fb90f6e1f048f391170ed1032e06e8078818f10a424787c7018e032c25781c30f8a07143c5875d0f5e10ec6cd873b0e861b5c37f8fb90f4e120c3a686008853070c21791e7038610a40e2879e8853070c18681c50f15070e0e184290eb7179c22b46dd8d620dc22d8c4e51d9910a63dd87c51f5610a406580c7096a10bc3e387990dba3e643d780c700d6008c89685b08c4b173c312860a8dbb01a436e903d0f5d1b76035806920fd16c618687b288531d8c3e241c38196031c25a842f0f8a01a403386dd038610a42d8875b0ec71d947e987c68eb710ec49b45b18bf61f5a214c06900ce10a43b18445126d10a60348067087224dc7e98d6c83871b7406580c7096a1f14036806b00d21f443b385c50b6237f439c8d9d0ede12543058bfd1afe34dc66f8c810eb609a42148d9f01f2062c0a3813903863bc23b7c7670fa216c46fe873b0dae1b7406580c7096a02e43c887830faa3e543e98763023206c4203816707da1dba3c1c06d00d601a40338d7f1a6e337c61b8cab12ba29bc6cf83c506fe03e40c581470d72373409d45b18b621d9e3e287d10ece1e0c24a843b21951e0e3b387c50dba1f5c3e387d51f2a1f4c22087608ecf1f4436e80cb018e12d403487670f221f5c3e387d51f2a1f4c3b1811918fe031c05c806b0ec606dc08c834505da327c8638c8c8ecf1f140368069092a1f1c5fe8cdf1902051c3b246dd8196031c25a8023002e1b743ec8d3b0ece04943c187e50f8e445c3ea47838fb2032c06384b50f8a42dc3a191170dfe1f5425f47678f8a10ec3b346dd8046005c09580cb018e12d421787c50f3a1f543e387830fae1e943d687a90dba1d6a3d6c06b00d2423c3d2c6dd14dd1e0e3ce87d50f4a032c06384b517fa1f1c3e280b900d61eb43b2843b1a6e06dc1a487831a991eb60368069199e35b42138d5e8f4b1f1421c85cf1cb91e7606580c7096a0fd401180171f0204923cbc43b0ec91e1e2dc85b702c23da47c047759ade35742868d268edf3e043b74773890a25c2217c42f1d051d6e03580691a6e0b1466f442f8f8a170c7e485b10bda1d0c37f842f097d1d363a683130f0d1d362b587a522361eb22d8c74d0f8910be2d8842e8e9b10e436ec4450ec510be3a687d5091e10bc2db86dc8e9b1f1424a87d5091e10bc2db83151f021dca36ecf8121650c863528320885f10bc3a685b1891e4612217c74d0bc21e2c3c8806d00d601a43ba842f197a04dc3ad442f8f8a3f243a687750bc21e2c3c884390b8617b439c8699085e16c421482ca885f1e442e18fc90f8a10e43a685e10f1617b439c86dd085e1d6a3bac5e10f16177c3cb81e90ee91d363e287910196031c036806b00ce12d43ce84950e9a30c469890930eea0d241048d488e9b1f143c8879d092a032c06384b51f9210e403580690e9a330c7ec904b0e861bfc3e2879122ae1e727ecc7910f3a125421c875b026e1e2c4ae85e30a121e5a3a6c06d00d6367c3cb85e30e9a1f7629785268e9b1e2c2f3874d05ea1f726cfc5111b3d1f7603482c5199d1f563e287dd092a124c3ea4fd38ece12543b14fc98f8a1f3c3e385d91f571eec24a87d09f330b0c17a4f759fde17aa7b3cd21085634a2641cfd300f12f9663d806900ce320c1068be49eaf0ad47b84ef38ad60a842d0452989ba01b403585289ccb15b485e85029c8b3b341139196955714dc5554e3584c23f22712c187205d350e2428d42808703640214a01890a28020ebc56d03ad382e2418faa9ab303fc89941eb80c607aa6a0c26d1c4934fe0308e349a5f01848534ce7840a42624e7c5db139d31d62888e4520e52bae700814e824f01646f08126956337848514a1d943a)) (q (ReplayFast.packedGroup 6 0x313a8cdc50b18b93c262838f0918aa09d4623827118923174030825901a202f480886f7233616042c283e4a337034406686030c0a316426784b49e1309d4623808b04e2312462e806104b2034406680e10776162c32886490d5219ac2be85810a96180c3028c5318b212dc22d8473188219540ac400f831601841628d810d6e395c33b800f03e93606004800b1b01374e2c580e104b209e413b8c45188e3c2479d8c431c66374c82c519784b209c41398c45189a0704162905f83ea197c82f51638b16458a141c3c10505460e6db8bdca2bb093c118820f11e5453661f82dd1899435e08490d69fcb096c7f2513f8856426a89ec06701da034a892c5850551445e04582650d6d43fe1dd8c5ca1cb0d846d350d1840a312c16a8c449fa33a2c7e850cb8316431e62582d5187d42f62c58c5ca167098462e461b831a062430d8c3ea15f312410780e104c2162c80c82910462311a119c23307b9429e01e907ea14b0d0c625509b828a30fa84ccdb51895424e0ca90e0a11f0d24625407f832601fa83fc0df00f141be070858d07b94166118820305211c667848c45038e038435f86cb0e32392c37b83c500ca0f7411985072032403c6238279202231340c58c3f03fa412e16a8c4a84670f1438f8e9f06fe08cc629849706ae31627f0c267043a3f842be503d8fca15ee1688c4a855b0bec30180bf04ee08f46ee82ad0a8a16142bd8c5c9f0f022c8574f3b840608246218bdd009b3c240268c549e133a6c72d8bdc9d3703848f24e3588e6375a710c5890a16082c3638e138116022451bcc470e1b0bfc62046c784ba018c6ec864f1c2606ec0e086f7045e311c2be82ff0a8a0bec45e4693879e01b42c4850b041609747eb8c471c6619f4354857d0a8a46ca323ced918a1154e000800b1c4112ce04683b50c8d0ebe76c8c5286af0edc1d787191c960df41a68013069e0d5c62743af830609842c580e1076e15f42c085450c060ebc1be8e4b0d9e0f7425c9027096600c46208187030a313461f82dd02890ebe1a6902686af1a2c62d82610b160edc640902708e6151462084f9030e06146218c4d187e0d5c6228511040615f478481ee86af0b7481d4233869e313c006868b18b609842c580e1076e0194328864f1d361aa434382330afa141c2888c4509f2310c7e69019188d08ce1a9834f06ae004c07083b700ca0ebc363870d0aa608cc51b468b8d161a4c79d8e348d271a4c79dc215042231d65ee8e5b18851a4e34582610b1603847c3468b8a1209842c580e1076e1a3c34586931c961afc3698fcb06fe3cec2c083dd069a0d4c24a854518a6409c62c461b9f8e3102038c3c50a220704045826b00c631d41be86b50d76392c70e8737058601c481d86b680e301c430d80f7027d40ee0c18142a03b14441a783c507013afe2b690a49a1f08541078d0e99473fcc6514ca79d7e329c1d48c549d7f0eac1d28c528f5b037c75f87ac9ecb0f1c3804d4781ae4072697c0510259341e1d287ad0a961b34360839499270b0c39b4c2980b204b23d6c3a50f59303e06f83dd1d1a01da605d019202e09522bfc2670afd301671c8d2f180700441bd4207840e341c69582051851081e601820d040e3012601cced042630420cdc30903360c0a46ec7eb11ba046444f4c019eca351a5f8c207041a30323cdcc930f362fc41048c8e8f371e6c1058be88ee3302c60787711802302c60787711805303e60582110426081c6074c018416300275ac1a3096d399e0d184b499d72bf41868a4493ef11a464040c589ba177c06285228fc7030c05b808f01260abc12947b587ae130a060c3ef086a101a010c0c10f9a008429b877a8183030405b87b5036e06c480f8c6b029e16f475a47b58a5e15a43da91fb068e36c42d347b5818202dc63681ae88c30e444fb84608f37083410a8c8880430084062c0c5005a0e123c2c5b90b7a148a010c0211e1a1e6c3c282ee8f3703040618785012602442978e67067e17e42dc830a8f0b14bc049809123f60c242dc903c8ee3083410a821319d5008606280c30182008405b8093012214bc81787710f6a06ac0a78f0d0612407c6a9903b0f091dc63b883150f351ed63cd830d0f691e163c287e2a07b0d142fc503b8b7243fa786c09301223c3275ac0950126158239ac7351d6a4182555c5711555058e0b1822514e9058e01a816313bd40be04980951df132762b683751939027e113809f04aa039c0544a77860217022add01921ba156a3f3c80d1042046c3f349ed93da29da814c4731b7d07c60de820503e11b8e35986e29fb305848be4fd38e5a053a75bceb70ebd3f260748fb987920f927d5c2271f810f9e25c83e68d5b1acc3564e438316467258fca71061a2c7a5d5c0df1c85237e0e4879891472eac222884a90c710fc221886090bf237c08c88a290a3214442f88629f33178c17545d58ace13942ad45138baa144a7b4c5410ad22cac7b485a09eeb441c2d04d1b843223020cfc2e305ce067c88a814099ff0cb41a54c178ada13fa4e7cdf7139e45aa4ffc53b0ad227fc2cf41a3833a068a605ccff182e302a67fcd1b0412081467f4d1b99e6083c68d4f69a2d63b0c6fb4deb8b9212446f54f45890212240b24ef186a20e54837837081c701240714dd580b23752771c05908313a5e1f990289d0715c42a74e818b9640b272ec4e52315) (ReplayFast.packedGroup 6 0xb0c0fe469398ba0f046d98c528617018c61f818b0116018485a866f016a02061d98f0480c7317403180811892041c139826f02120c2a124c51f071902060408c4518960b548b6408180c602f400d824904123cec5ee808118a101368ee8511215201346214521807e4692124c0312096477412481071882022485a806301a200c4039838518a214446e582c30285092603180d1017a041c620810b021242d40188023005202bc0598187189a438c7fe827918ba2f746248c45041209246cf8c50849301cc349874f18b5018e018806304920e14628424998ba0924014802300e6018c0698521188a42d406a90d1a1c6367c5ee471f8cea394410f42498052018c2908c4502160424018913d18b609243a78c50849300a4011806321a231342908c4518ba3cec7fe8c4880c7092403142d387a2314a124c521188a041c620810b1a82315462e83cb079a0f246288c5908fe314c288845f21c62f7406e8c4904922d92031d0d1189a018c62582d32075018e1d980bf21a231342908c4500c6041c6208089216a006c05a864f0d6e19bc70e86f71c9631748d883cf0792314462a85110e3e004c8398f3b1892460c2a2857d0b0a4294157518381ee00c40ac845b07411c7e05f871f230546c60838c41011242d41d98521188a018c05a866f18ba1adc72580bf01ee006c629906118b20f4c1e68c5118aa144474f9182a27b01cc105820d189244f45ee50d1820e0c640848304a0970eec1e28c551b4e3142290d04b21a1147e28f85210b8145b60398142a16b42d462e50e7805e07ea85ad0b504b200bc0fc826d189a15ec85a50d1805e07e285acc4504d6317282fc60f0b6a15627fdd16b05ed3b1e0c7903b05a6313273ec073028139b60a08c3e9b6b00cc1c44d618a1609ac10681ef0cfa1b4c35491d684cf152c623402b805e01cc84d83bb1a82141c01980611ac200ac62281cf0a3a311c62d808b04ce161c32786f70afa15142a591b118a500ae6b0802b004a01cc6da808b011a311c629826f079e03c40694db584d601841dd8d41037601cc35b864f0cee1a1c37b81f5058a312c626827306860cfc30185810b0a0aa411782250436311a6b0c02b004a06340c58c59189a0f4c7fe4d3f84d610ac288905e8e370eec1e283c118aa314462980950e5117561dd826d0d6d0de6626818b187e40ec167830281970824065424986f2438c5ee80f500e6311429385d5040a312c6218ffb069209246d881b68bab0de4293859d188a141c6258db51ff609bc11785d5188e1c6c6b0854b189e29bc6294c939926063c62690a51a7d38967638c4a9a7f09cc03990e0992735041e2806504ce022c05a87010ca2373431786bd1a7e324c2888c45202e441c62182c3007a01e48688c3f0856300c2174c938116099c1e28d3f00ca35043278e1d0ca21af4039861f23da30fc8688c451926050a69fc0651a82194435e80730a0e47b461f814102860ae40858fce8cab099c8b6452b8a0e1cfc6228271055615b46054195a0323112041ce1d0d1101ce0418c5500e60ed4629852b0c8d01ce0418c551a8201cc622818321c6064c0c8819517ba30fc6208655189a022413482c523f234fa6a0c0df23b514ae2958e248e7f144462e452b810631541db8073188a438c0c88197032a2f746208c59189a037c215873e810735049058e2523f201cc62282c5010601cc6228e6d18b603343308e1d0a56082462490b5189514ae0398c45058a39b462d8183019a14ac8738e1701ba310c6238c49047a39f2736c073188a08340c98191032a30fc6208c4d058a47e40418e6d1b9a001431a807aa417065462652079eaa313a902d1f318b9477606e91dba1c62f728e6c26123b938be06e8c7e8107064c0c88c3f1c5e3102039c073019a47346254073810601ca0e8c57b189904c628e81fa80e7317461f8bdd00e60654626819718b2064462080cd03a207ec0fc85070586317471783c704da19848ed86a70dee037409841d1832a06440e881cf061547fe33186bd06fd47e60398c5ca3eb1a9c74a8c5c9a83020c5ee407380e6064c7f643e9890e107a039d1f31a82316c02f80cd032606440cb8195187e310462c8c4d00e6312c62283e923ea037406f8c49216a31528fac26d0c0a02240c180cf0ca21cfc354842b0b023144283838a9a83312c8f980cd1a8231140398c3f239b0b548e651f3878a0f041d78c509a83142c1068d411c4b064c61f4d4184d6060c0c88197032a310462c8c4d01120b140f98dcb0cf219f406e86a50d5204c66a08c4880e70654626819718b2181462581311fda0184712861500e624c28f6c42b06fd38960ca8c4d04da065c62c8605078e064462080890306033405a86510d4a1aa41f485810a0e07fc80c82c31c4a311a1f4c0cf017603342c28db51892162c1f48c54a3cf003462383810a0e40628f2c7e50116311a8f1c23d055547762c48294a3b703f40448183019a192a77ec2c303f11a4e036802101a63f5c12c827904e6311c6228c490382466c0f7867d0d523bf42a5869318a5475e135820d07660f4c1e583cf0b02316462a8c5301be12cc24c83dca3a7037c3c1503da3ae31348e9903d188d475e1368c5ca3a7099c62e51d1807a00fc62184f9189d47360fc802f027d4346138901703fe43446214dab81e236aa8e0c3b506a20e528d2c38d06b2))) (q (q (ReplayFast.packedGroup 6 0x44400691dd189209c40fac3bf02b3141c0fd400d989a05640408c5101ee018c61f8111085e198c35e8e3b009a31140c6842b002631040868061216a00bc72b9117001a311c1c082750a0e080462e82e50bc218143ed41598102314407b8063187e044421786630d7a38ec0268c45031a10ac03090b502b2395c88b91e682b3004c620810f23ba31241388d3b0a0e0efa088c04d188a0c2c62491dd0586018c61f818d005e07f478481f8809b018c61f804d058a0564626404d809a31240408c5118ba14440888063187e063421590b501ee0efc6c08e5682b30134624808118a231742888111091e01cc1618c4b06863fec19f4111810231440318c3f01ee09bc1398c47189a0b14140842e809b006c34191dd00c630fc0c6808118a210ac85a82090e7e3d743ec8380802731740888c4500c630fc0c280890102314485a8511078a004c0ac8c4923ba01340fa8bdd058a1a8c6264159802603440408c51022231142888063187e061407b807304de09cc6238c4d0382465c1628d3f084e1cdc0fa8c5918ae19d46a0866b18aa43540ac4013810231440888c450a22018c61f80f7004600a4039801301aa35040698c55079a0f2462c873518a5004e0408c51078a0444622851100c630fc0c2808900c242d432786511c3a1af40fa852318923cec026907317ba004c0028381026e3842291c063187e044462281f518960b14626808118a20f140c290b50112018432886bd0c9e1bdc324866b0a46144407b803100e60d0c19f86030b02160c0ac85850a8a116c8748bdd055e45dc05f8c5507463a7c62941f5810231441e28063187e061485a808900c2194435e864f1c3a0444622851103e9148e0408c51078a0444622851100c630fc0c2808900c242d416183bf0a3f193c3288e1d0d7a07d678181f4877f02046288063187e03dc011802900e603546a080d318aa0f341e48c591b9e314a088c02f02220efc8ee90db18910efe08883bf005e148c13a8279188e3134825851e8a47044487343bf810231441e28c5c822300bc0888279055b15ec0fc411180c6054c417802f0222316c1568d4123ba31546248e0304e23a1c15c834905c90ab62838c4d0222316c62e8517055a020462883c5010231440318c3f0112061407b90b51cae109c62b842b18b2018432786a70c9219ac18f83bf02a9147e0408c5100c630fc044818501ee42d472b842718ae10ac62c80610c9e1a9c324866b1e223b6c1dfc16706823b3a156c08118a231741e28063187e06140448061216a03dc018802f00e60b0c1858c4923ba07e43f286490c9e0344623866b0dee056422d8feb0746314c2a590610b063ccc62c411182a60204031852f105e1e1429185bb022109261e58c5483e30434087851e8103018c61f80310102063477b8c588103018c61f81f10492311462582c5189a1a4c5ee8081077e141c1618061216a00c400d8023005201cc351870d18921ca41a18c55067e350430185df1fd20ab4106820518b6310c28a85c118ba043c62080890c9e1bdc2c185451bb90ab6018802900c630fc0f882c5189a42d41df850701021a4c5ee86a3058601cc625870d18920d0c3948c551a820cfc0308f87188e0bfc62080891bb2193c0de86f718860ab41c2470da16a477404083bf0a0e1a4c5ee82091f0e311c0318c3f03e20b146268c5d1b5a1b1c044870c9b5b3174018858b1b4e3152351c27304ee312462391dd04123e1a124c1f1058600bc70187e503f23124623827923ba09246264693803636ea341cdbb17b9197e6268fd7188d15e60318c3f004600a40398ec301ea313475482c51889154e01f87ad2062314a24ec2ff188d0efe018838883e300c41c48f0507a631640318c3f076606341e58c551a8203dc85a83cf18a6023472b842518ae018432886d30c9e1bdc70e8c5d017e006c2838db717ba312c1df8c5b0a3a17d4622845708aa07c426883f9188613e420f43bf8b0e0f7424a8580870f0824065800503d90a0e10685531b950a0632f8688849300a4039824918920a046228283064b03c4754430b84e200bc77e4283849231241408c4504e2018c61f818b0116018485a802f07660f4c1e780b50c9e31646298c5d0d4a1bdc2a58e950c0a0b0c2c1850704010a060318c3f0316022c03090b5058a0a041d983d3016a316462e86a51d290a060318c3f058a07040c5808b00c242d4018830b0d0a1a8c35b821f064a15e462e424980c630fc0c5808b00c242d40188283188209246298281188a0b141c3830b0d461adc18f8325076a0efc1a0860318aa3164789815f1b590e1e1d983d3202247d462c428185063104087810d00c630fc0c58061005e147c14080d107660f4c100901118b2317416186a71d290a061418c41021a043c28f838684930a0c620810f021a00c41e7828104923112140c3cf050631040318c3f0316022c03090b501ee00c40e082c506161a1435186b7043e086c18f83250a8a0a0471a8e1718b219e424e8dcd05110c2e33b8ec50d110a0e0318c3f0316018407b830b02b2116c8c1916d188a07041418c531bae15143498682850703dc0318c3f03160c2c0ac845b230645b4622806100620e34283828318b9460e1e983cf18b2117c629516da16a018c61f818b00c21a4c80886f718ba0e1c283851d1b66316c62985890a9615f289ece572097) (ReplayFast.packedGroup 6 0x9c403982c303e6187c03182dd0102438201bd0e317ba00840068d41055a310c70681c70bc63f446278267007e1af431c907e80570ecc1388021001a01cc39483d30706315462c830b006e371c0fb802a8617438c5ee8271004201cc3948c550b0e350483f86370c721c2c369853907ba179c25c84bb08ae315a144c02121c62f740398289188a057c138901718860c2c1568c510e52065462a430ba1c62f740068e2500c5074e0e981fa855b438c5ee803d076600340398f4d00f2314c31783d10d6631641bf91ed218e44fa144cc5d0042438c5ee807304d6004c75680d3188e000c7198e2d0c5e0a2462883c50c310a268718bdd0a4201e2009c26b0042438c5ee807301a20ecc009861918a21ca41e983cf18aa31646298587096635840c4818f0382310424e8c4c8027438c5ee800d00e6018c00986bb1c3a3c040a2427784620a42133c3b71d79086e0c6804d187d07d630d81f3831a063c8a64195a02e310c01e8195079e317462981d118b6084c2c387ad03cf2e8c62741d19b6a04c20cac0f100e6415a0afc0730649020e1e2826123ba020c623808b02b2311479d8d9e82b3315c7189103189a0b5461f8fed084e062c602408384c2477404190191e76311209ec4df0a05044601e826123ba367c03c8c450c5e01ac340807304c23f346cf8c470ec63112041cd9f0329020662683411cfd018e0318c3f004247746248d4118aa01cc03780030e52314406a80811e4231642158836810347748478c4880c747746248d4118aa01cc7f6908f1ca9000e5ee8003009b003473e4003a3ba31246a08c5500e630fc6258349000639547f64003a3ba31241388c4504e63134162820d18ba142c1378c471c6638b431786791b9a02bc09c800300f5004e03980d51a82315401091dd1892317439480d318a20f247e5835318a5003e039806b0ec6311c31b86910c5e1afc02f802101a63aa413c8c4918ba31348ee82150b120f047ad91cd063a15fa006c031010231440098c41001a0ecc1e183bd001e3162006c00d18b9003e0fa8c52801b057c041800d18b2008c09e8c4902b2018c61f8111188a013485a808118a214440078c4d0052438c7fc834701e22f741e884c1055e40141028c530b0a1aec62186f7047a099c2be415f8106003462c808118a20444622804d216a434209ec08118a20444622800d18b2020c011802921c63b045ee8e9b18a9020e0ac8111188a02046288063187e42d40af808318ba14440078c4d04e609dc6248c471e76374c7198c550cfa1af4803901d18a636a4627408381a205640888c45001a31640408c5100c630fc07b80af1a82477462a8c490af209bc09e8c5d188e1984288808282bf31740af80131882003462c847318a6116c0ac8111188a02046288063187e42d4288800f072e31342a58277188d057e0688159001a31640318c3f01ee02bc6a091dd18aa31242bc826f027a3174623865b0d8207420acc111188a003462c808118a2018c61f8073084e315c0ac8d4123ba013462a8c4901a2132c2bc826f095e317462385110d1219ec0e84159810231440318c3f084e315c0888c45001a31640098c41004600a40ac818b189a438c2668bdd18ba057c7608c551d3631247fc834720d5057e26680bd01a2402c6df833102be44ea0acc111188a02046288289189a056413982771892311c62e808b0382144479d907a82b305640f98c5c82b3018c61f8111188a056462582c3051231340408c510026310403090b500e6194432486a91ca21cfc15681e7061631241a18c5d05fe0cfc6238603043616041179124861742a41048c74855b04446228013188242d47c3849c8513018c61f8111188a0b140accc5d02b20444622808118a2018c61f8061216a144428f81f3810231440888c450a22003462c8013188200c4011802900e6022c04687c9188e314c1e884730746034c54a8557231d05660888c45001a31640098c4101023144018807301a20564045808d188e314c23983a318ba12dc2ab8511231e1f220acc159189204446228063187e018485a86b70cee31740408c51216a144479d81f282b30444622808118a2018c61f8061216a09bc62e8c470a22022c70c8688822305640318c3f022209c462491dd04f231340c58f0883a3004c620808118a2116c239874718a505660888275188e022c85a8271189247740318c3f00c209e4626818b0ca21b1462e80d1001a31640098c41010231440ac842718ae13341c08dbf18a6116c3a34159822209c462491dd00c630fc13c8c4d031609d4623808b216a03dc017913c822304440408c5100c630fc07b802f21ce141c1bf86b91b9a07e4161828903a10446088800d18b2004c620808118a2018c61f90b5005e109c62b82ad026a31741858bdd099a0e0462981590c410ab608882ad17ba3174185c0131882043c0408c510062006c0118029005e07e40fd91190a2e316c747868b18910ab60318c3f001a316402690b501ee00bc185864b0316313401782ac87030f44814430b801a31640098c4100620234629828187a207d6239839a8223003462c802300523b0462a404d804600a403980d51a82034c1e68c54801b00bc0268c45001a09e477e804d188a003413c8063187e06340408c510856004c62090b501ee044472b808b0939044601781f4801b0134622802f189a)) (q (ReplayFast.packedGroup 6 0x438c5ee8c4f007e00b40098c5d078a09d4623808b04f2313412c80d1000601c41078c4318961b840414071a3ba438c5ee90cb0f0500b60098c5d04ea311c0458279189a0964068800300e2314c0408c4f069e00b2040c3e51cba29ba038cc5d188e022c1a9802d8a0e0f148ee90e317ba017c006807306fa392c0a086b7031630fa009c06b000647748718bdd00be01cc0098c551c7e314c046802d18a201c41de8353041e310c6258c5d201e38c488982d504c2141c6268c3f03163932016c01318aa01ac03983cb01a600b40108c5b0a3a3caa038c01318aa01ac039807118b20f343bd80d280e30ef4046800323ba438c5ee8c5d04c207d430f87830a0e00f48078c428027004c8718bdd18b6000c2c6821507aa09ec2d2892c8027000c8718bdd00e6004c62883b700e2141c28d851718ba09842c580810166083c6218c4b0e3238c488982d50b0215f462682cd187e151430285c1031631643108c5307a211bc50640b3a1c62f748e8907e8103162c1db90e317ba477431786390d661b4c1194071800609ec8718bdd201e310c01e820f20fe18dc34890af18b900ae12d8276802714740e84003a1c62f74624800318b600ac0388c5500263114138851d0329004e0388c5521fe317462480130102311c131807118aa35048718bdd00be02cc04586b70cee1a2416180c9005601b4006807303e6314c04a80d304e608361248c4c83e70204623826300e231546a090e317ba017c059808b0c9e1a1c0e0815f8a96087a059c0c90102311c0e08c4b189200ac036801300e602cc1bc82730686034c15782a7012a31742c2822f18a6152c7f040c98102311c0e0826321c62f74625807118aa3504624802b0026017c06883b307a60f3c62c8c5318ba0324763818d187d03262a5808b0ca2193c35486870afa19542c2822f055502068718bdd0102312c1028c4318920d240af408180e231546a08c49005601b4009807318960324756808107660f4c1e78c4318b2314c62e81bd011a41d41358e1d041a3762064cc4b00e231546a08c49005601b4009800318b6438c5ee805f00e6311c04582631c6619dc70e81f30192034c1d983d30c9e3164106cec720ba30fa064cc47012a1dfc0648c5283e7311c0458d4121c62f7402f827318ba31341bc85d4819314542b08c5d0a961e02040c07118aa3124015806d0006316c8718bdd00e63ab40f384f9079e16146278c53007e1eb2038cc490006316c7fa802b8006316c04090b101023144009800318b6438c5ee807318aa35041db807118a63a7c72586cf041a311c0498ead1d52311401580c90b0a0f6c62e8ff304d607cc27c8205188500ae0348c3f21c62f74144862104d200aa144c18b00550836628801321c62f7462a807118a63a7c35d8e1d05120a6462282630d12083431082c3207630fa14cc28904320204039806b04e23f046a94289843201c46298c5118aa02040018c5b00e60a2462290dd1d5215843e58c5c8513086400990e317ba3a7c35a8e510382098c3108c4b18ba0de432a82731cf501c66288c55076e438c5ee8d410102017c0068073012a3aa46228071211e032462382af189609cc62e8c4d06f2445c33b873705070b0c124c2c52135032603980c91d5908361db90e317ba350402f821918960d0c6268379058a445c33b868883cf09bc8f14071810201cc04a8ea9188a315462890e317ba317413581f3040a310c03882a11daa0a92038c00318b6317462a85990c02438c5ee826b03e60814621815f188e324c62c83b71a82004c03989f7189e0d3c68b80711fda13140db415f84de4232040cc510026000c62d80d102be17fc0f3908f1d0e0abc62e8c550b0a0204622853b1815020611783b321c62f7413581f3040a310c11e8c471926070404041f3a1c62f746a08d9e83cf423c260415f8006034462d86010b324262040cfe118b2152c169406389f2310a015c3471899004e0098c450006316c62e851118a20204015807300c609bc870406398ba004c622851118a2141c7d28c5321c62f7462381e7006f152c1ea83c1007e329c778402b80263114283800318b600dc2ce829d18ba3154135851118a23504039871b0682438c5ee805f00563e941e98c5318b202348528c4d0c0a063c19080b4806f004c62285070006316c01b82ab18ba0344139826f0a22311c62884b1189e150c1c68fa51bee3be41a68c5300c602067fa8c5480c70f046a090f11a0d00de0098c45053200dc39f8c50806f000c62d85070a86004c622803718aa01cc7d2802b07a6317462c8c53076a02346a0834121c62f7402f826b1f1a45ac8528c4d0c0a063c32786a7064607a475c8962805701b401580d2806f141c0398c5d0a2231441e58729005700b41c640138a0e000c62d807304e2415c0158c510a5616640098c0b0981004e88390191f81000e01080030a0e004c622815f005631442848c5c805709c48718bdd032a0922009d19b0007438c5ee800300d63114106877d000601b403587dc8007438c5ee8073000608346228c4b04e243e2001cc5d0042438c5ee807300563114135801301a6000c1398c4d009a30fc0c582c523e60a0a015c28918ba008429790e317ba00340398ea9076600ac6288785006e31541e483cd207a314c62c80811c1a310c156814500c502068718bdd06a63f2c35c86a5011a) (ReplayFast.packedGroup 6 0x18bc71681ed0002000c06a90e317ba017c0318e130e01002e0028c4321c62f7401e80090165001600480030172438c5ee800d00163f9c007862f0106313c002867d0cee387435e802b0116023462388df18a500ae8718bdd0006013461f8fe70106313c06a805f0d6e417401b8c591e723144772907e800b0024001804d21c62f740058fe7001e18bc00280f11892000462583451fda03540f682c300c60bcc62d8e2118b900168718bdd000a41fa007c00121c62f740268c3f0016002400180d500be38b4709870100c6061470b8a368017004c62480090002000c8718bdd1c26002c7f3800f0c5e38b4016802b18a100b6001804d187e3f9c0c68c59030a310400480bf017202dc8718bdd001a00b462790bd0aa500b602d8359006a06ec0f785070961003e00180d521c601f45ee400b8012000c06a90e317ba017c380862f00f9002600190e317ba08240394001800601cc00180d521c62f7402f804d187e31340c580090d6e19dc380862f000231141628386800300048718bdd001600f462181c7000602f40fc400b8002013461f8c4d0316438c5ee805f0006035400487010c5e02f488980c9188500260008c4d009a30fc00180bd01720034045808d0016311c6298009188607243cc8c4f005a003c3178e2d00e2444c6224071858a07b2016c003017a438c5ee820903f23112007c00321c62f740418fe6801300040268c3f189a438c5ee820f00123114162877680134794000cc4d001e31140168071189e00340458c47039e0234629800301721e6462180891882002400082c3009a30fc0c580d5017e438c5ee8013189202047f680c90c5e19647aa8c51085e3164065c4cd070103268718bdd041e02ce00180d500f1020609c8e2318fd01c6001807100e703c46244071805a0224620808d18a6022c62380031fce000c06a80bf21c62f7403886b318960b3416b80810c6e18e434886d300e6316c10a858d20de0a5414884b9068208bc0d9911d0ee6155c1b385c080e7073c00180bd203204c40394081800602f48718bdd01063d241078c5b2032310c836807280e3438c5ee8003017e18bc7a48c5b2032312c28b85e3059a170423a8366805b013461f818b0006035405e90e317ba017c38086b70c5e392c0388013005a312462780831e92083c62d8c4320da403c039cc510a0e099a038cfe7000500b60268c3f0316438c5ee800301aa02e405b800d0026312462582cd05ae00b4621803d041e1e0a016c1c71fa1004e0788002801f0b0c0268c3f189a062c00180d5017e438c5ee8fe701e23124104800f189e3d5462880130002002c79380ca801f00fc04187830c5e002c71681ec800700b4628807100060f4c10d8c58800700b462890e317ba000c0078c45041201c40268c3f03163134039806d18ba020462a858b1fae311c12e91dd016618bc31b8e2d0d2238cc14890590a0e08bc6218e09071902ce0408c55005a31448718bdd0006003c62282090106481a038c08118aa01c40168c5100da000c0078c4504ba438c5ee820923ba003403980c9188e02cc627803f01061e0c317808d001638b462981ed079e0b0c7eb820c816700b46288359005a31441c2808118aa01c40168c5121c62f74001800f188a08248ee83cf18ba314c2c5808d0712141c05986c718990326038802d18a2000c0078c4504ba438c5ee820923ba017c0e08f872022141c3438fa518a6057c62e4083807e41fa040c02d18a203240408c5318ba00b462883cb00e601b408880831fae311c2a5800f188a0704001825d21c62f74104871f1c6504460408c53011a00b462883cb00e201b4001800f188a09748718bdd0412477403981111f0e02cc32f4111805a3144064c5071afd02ce0388003001e311412e90e317ba08248ee800d00e60a0c6e54083989a0f2c039818f18b23bec267904109690206016864680e300b46288c5d07820eba031c2c3001a01cc099909a806f003403981351cd900b662e90e317ba000c0078c4504ba08248ee8d9e80573a6c62e401380be1c0435b87831dce18bc33b800500fa04dc0f6400f800647748718bdd00be004c12c827504f231746238c4d0116003c62a83bb0b1600b4628868b0056316c6218719006e141c2c0857d0c0a152c62c8c5309f20d5c7278c4e806f438c5ee800323ba004c12c8c5d04ea311c0078c55005a31440158c430d16316c13d83bb0116312c0ac85f50a8615a42d1402d801e31540098275188e317406890e317ba00b43b7851d189e3e9401b8c52805b3174001800f18aa162c13d90e317ba316c2d28215125900ae01e820f046206fc7508078801f004c13a8c4718ba000c8ee90e317ba00b462d82150b12003c621868d005615142a5868f18a618cc5378f49189d003e001801318ba00b462d858921c62f7410a827504b2034403591dd001a071c0078799189e3d2449680630c6e1a448e68291068208bc704802721022bac7894063925a39747d289290a123142007c1c70006438c5ee8215002609d46238c5d04b20344061806b001a314c2a5800f1e92313c02d803506be1584495402d805a3acc628402d802609d4016806318a60b245374063802609d46238c5d0a9600b4068800321c62f7403184f90222310a031d0e317ba083c031402da1c62f74016801304ea311c001827b00e2440c8ae8c4280e3))))) (q (q (q (ReplayFast.packedGroup 6 0x8c00b844d0bea1d843db878f0ef21eec3d0812b023204dc5f2406d80da1ec40128023002e031c38f85fb0b6e06ac0928bda80db01b43b0476d869e0dba033c7b100d2019c1a4804c818314446b840258ef21f3c01287c50f621e3c18a81ab0ed900963b080c1004a01a40338023002e12e422c82f502560132060c7890ada0d943ea40258ec20304063806b00d21f6417084870f6200943c78023002e1f6c3b68125022a0d243d647db83561ec23ecc3270f6103063db84430f621eec85b873b0dae03043b681ab018d1f5689b878e838b071488d47cb887237aa2d7c1e90a6616ba39fc1370e7d009600b80251f46078a3e4cfa7029d1eb603580670f5a1f245f4820317d51f26102820f19111eb60358067190a2f9c1048c868eef32245f58205190d1cfe03480670eee2fea05cc11718f501b63db87bb0f6202e4036806900ce008c00b812b0f1e031c026811903563b4439f479d835604923c0c4811f4d1dfe2418f928efb281c648477b97ea080c5f9477780d601a46a48cca8ee7081465b476f9bde11342db8bda8ed30edc1bd476788b60e6a3b1c56d1b611d5e2b78a468e9b10e41df4747815e01da39fcc7d192e10ac64d47378e9a333239ac41521451ca62ed85fa8e3f1134063471b86363eea38cc20f18291c3602c89d68333041c7e3819922591c2e80c91108b270a242c985908dfb17dc2da85008183045c06041c789c6071c27f46f7874e1c72351ca7b0d4629f2356c481090e0ffa133c3ab008a0d3c13386ad06e1191e580846f861a29221b3c46f07a20d9a2ccd1ff02750dfe1e2837e8a97152c2cc45c98b92191a20fcd7b083d1536044854c87fb17041fdc3fd07f600d2106cc61041a318c1d58cd88ddf10d421f894a8dc30eec2c583dc8dbf065c26b46c7a1ea30a428140838dae020a362cf6310f909a68df830d04d11afe20a81288d77160c7a88f368d53022473846a7884a12d2351ca91093629c2349c49309222d82347c32d06051a362988f6b24111a2e73c82ea8d1335dc3c88d2a8d0f0c5444146838d061a1c413843510451a1e21b844315b51a0e4108ad1087a2b5a33ec3bb22c516266c485891a9519ee045825b0d6d169e2d38eaf0ebd19e62dc85bd0a4919de0fc852c8ceb150c87e465b8cb62912338c5c70a6a17aa335c8cf0a6a21ba330c8d30a6e21ba32ac0db0ca9197e1b6800e8cb714d4482412d8062007c0964655874e0ed471b464f8c9e217c08b811514d5193e42687ed0236206a325c2af049d09a618a88b284cb09a41328d128c8f172c2e28adc8c430c34523461f861a28fa15cd1fb1be5032615c80c88c37173c8e540c58a76031230cc1971e41174e2b1879c8a4700bc29145ab841240022d3c3bd214116661d291c08747121c1d14583876e3c2a2c0c0d7186115fe15087d48afb00e46cd457b82921da22bcc4230ecd14762f3851c8ad715ac8bd456189063df20e8c17103a1155e2b28f188aa703a47a9454d8786400a29cc2b9222914ae2b488b48a47006c5d4452181ba3d3a28fc56313b914762e285d286170c2c6f6451b856e230a28bc3cb05ad14565aa8b6d092a2d8a265c0e51ea5131607290b8897f015c6fd44b7824a04a402c8e0a896b061466f44b3846a34c2258c18f0c0a40ca0e7c5b50b7a073a253c27903fd0fae22283eb097d12762428fa288eb15ac1b2442f8a8232ca1e0c1fb202e138c27f43bf9cc642da0ecc1f703b10ebe7298ed708410e8e226841a872f11340a080ff02162f6a1c3c14320ee45f21c1d18906090df67f885ea86f3176c29e85f686bf15b47004357887a2c82198c5e708a90c962439036864714f465943219b2a0c0a0a2c36b02890c765d2844310ad0c2e185843d08862d12185c835086a20da179c6fd0dbe2d2216bc4d51c8d0b5634b90f485a703c40db42c583d204dc16542ad92da0c5443f42998fca0a560ff827906050a2629989f8850708ac0ec42778aca053a13ac54104d500b617682b5064e00b48be426b8ad213fa131c44d0bf909761c886ef0a99092618687f6827b159409e42338e4a1c1c289423187ae26b210fc5df094e183a10dcc2f074e30b2106cc6119a507e61b1838483eb23740fa81170236205a0fac84b022a29920f9c0e5015907be1e4839a823f03ec08f41ed80ae014c0c041eb820205920e8c101032205920e7c3630711070618a8a4c837b03441378fea837727b45384195861a29020afc5cf239642243ab41599efe140209cc567044e0952099c3d70b1d04c62a085631ee6016c78c4111822234f46888205187904465f88c19042633d2064d17d1f820c9c083901905d502ce2b582a10b4d020e2d58406810300c400f812480fb28244fd83d7139901ce43188a280e302541e88ff680c72efc24a8bc8809b24dc0268c7d029a2fe2026c14b02922fb201ecce31876051c657403785420d2a016c5dd005741dc17240138ad60f92007c56d0a0500362458fa2801726341898a188013159c113855e800f16f42da82e2800b0ee40c7870080070ee406d83a708be055c338866f0d8a19041c9800701390006000800301e242cc6244001a40a0014622800118960b447534005a1c62f740028c43037a000c06a80010012002c3178e2d03da0034340801318923f9462381ef009a30fc70982ff03d60614620400d800a310c0de80090016) (q (ReplayFast.packedGroup 6 0x774401856d1287200440385371399201e18988f2900713742f18237804214bc41284fd0a4a07dc19241dd82b60b9411b853702b6200c2b68a490a6e056c5a78841171226ec22181190b8a0774160480382b608dc29b8a490a5e13740ad82370a6e2d3c4208b89088604642e28802858317b439d86d70d2a461c16048038bda1cec36b84fd06da102a377c35d09cd08de11b815b10020c3460c81ab13ad08de0ad823705c9162628085050b7637921efc0cd01760aaa0fdcc3f03f50b962f390eb125a14d45bd42a78dde250a11bc4dd004214bc11b856d03ae13f4153882506490a9e29784dd046e15b427e8bf10bce113c3ca852f046e15b460d84dd182e07840eb85e3004200d442b88c320a60ff4085810f185e45f417c42378bce115c26e85e3004214bc11b82a71c1214940fb8e29064a13f42ff8420854f13742f180210a5e2a741ba837317d508de2f384dd0bc614bc11b8e5b0d2e3f7c29281f703c6016c2ab83df1be2033c0a082a71f820be2153c15b1002179c1868df108ae01341898fc10ff108de83485e708ae0a9c0ad823705f214bc26e90fd0bc62f7a11bc52f21de14bc54e84dd1bc2178c5588ed721fa0d64172852506ee034405f80cf1be201541558141046e01344d6880710060f5c2c44c19923214dc58043df9c120b92192c4dd06ea2f72172c38521dd0a9e1f0815b82b60c9415385e700320b9c3dd42a78ad214bc622852f02b6179c00c8c4318320a9c2b484e310f2137c2da85bd10fa066445e42a78ad2138c43c85b50b7a0b9417585a1068609cc15383df0b3d3116019801f03c62022621c98b1c1214bc26e8c1890f321e40fd4c4189c607ec0034c3f84e2094261dd04903f530c605e80a8985f12b402688511ad930662b48d8f1e0e13fa206c40d0b812fee813802682b7056c2f38c0497db229c129475b8aa61692171ccd71231056e2f380190a5e0b8c5f68c190eb6056c5fd82e70a5e30c42b484ff0d2e30ec0a04bfb8ad214bc60d804d17f630bc6c7415b8a5e179c00c82e302b530ee2d4859e85c70d246e88e471f41056e1738c3b2372056c61d91b90a5e2fb42b484ff0b7a16d41714c3b8a5e2fb42b484fd186316f42da84e305c70c9c1714c2f882e18025fdc5bd17f530b61ba88b4845316f41144c1b9cb63b5c2824c198fe614d441e42e385c607ec14e834a97f716d41724229845213fa173c52f1de50b961738bfb05c9301600c87ba97f7071c89a4bed8ad2008429785e31ede262c26e805b17da3dbc4c5805b0a5e0ddc5f8c35921dd2fb64128beb8a4a07dc5ee4be5861a2cc2095c0210a5e158c0954be3879a167a5f0c2b5064e45f47e08df120ee3e625efd1c70a492f763fb88c2928724fc21c894286670ccc19a80d2902f205c2cf402b856a00aa5dfcee30835213e2e2849308c5204e51e8435886a110c409431d863a10d421e884e97530e3c2b0438387060baa015c02b06092e9615a830520ee0baa5a2c25f00092c8642b85c095bb2a9456bc30d14211e263c48b3295a323cc18b886e952b2344548c315148d2a3e1eb8b3a950f1a645434a7586262842538c5150926126c5ab47a18f423d1a4dbc86f062a2412275c5630c2218542dc85b509d60c123e4c313136d11d623a848b0f910efe21c83be94d70c4c5254a65862626c251bc3151021283645483151421282618a8a48940f38f425b49ff8326050a2d3c45f0b4d27ee4fd89ff074e0e9463749ff9aaa0eac6384025804a2f8c1d283ab17c127ee6398d650752355a4fcca4b102210f451f46778b7616fc33b49ed862a22a24efc315119927763ec912a93af0c5443749cd862626ea4e4c8c7062a28f24c6c32d131a1e1c308498d865a06947b089c90c2a16d41e685d31fa5258e54782a4929743cc46a4937862a231246fc8df062a0c5c4b648df91262376189887e919f12948c240e781ce02b220fc14f10f9005e00b841e87fb005c1fe43fb802e0fea25fc017097d056600b815880e3005c0384799802e1e620b1c01702c5230e00b9118916b005c7bf48a3802e27fa441c0171ed1218e00b8a748f67005c3d9478b802e1e2a15ec01705790cae00b832a90bf005c8674857802e306a426c0171fd120de00b89de905f005c8274827802e3fe2411c0171ff9208600b8f589037005c7604817802e3b0a152c0170549034e00b80d2806b005c01a47f7802e35ea10dc22704351fb646a831514951f7676682270b7a16d478b83090702183a3edc70f0e09086e10d860e8fb3046c08b88108fab05845ec47cf861a290a3e2cebb12550efe24883be8f771ec43dbd14711611ec6186831111251eb65228315119d1e8676c852c8f3b3dec29446eda2e61bb210dcf170436462a095c12b0f1e167a2aec0170ac6167c095855d20be156476185b50c211e3e00b85e120ca3b0c307478993ce2d223bcc48f20a91b1e08d86c700010e6600b83fb073200d23b0c5b50a511cfe2ec85288e3f0c544644529894a183a275c3810ab1086e27587a48257158c2d040c7802e447c7c0822507f501b60c88171035d01ae1a3909280d303c48a24067a1ae0502012c21b17bd008e52c8752802f1d8406387b1002e008c3ce87bb00d201b43d8802505da01ac03387790e7e1e82035c06d212a01ac3d8802505da420a035c529004901a603687b1004a0bb4063806b00d2) (ReplayFast.packedGroup 6 0x15a4281480d995a220461c47cf994e328c65047c797ce080c5f447b7883217fc28147b1908220cc1eb883a8efb41dc17045318fca0b22119c53104651cae693814b197114368e9878301ae31ca285c72b0a1614346b1472b9a42142469647198e324274604820919f91c6668c871919e11b6e6868d4d041e30da349c69304121df2349cc8d028e330228ccdb11d3911ae23585c083f314640fc468d817a03340d84679847a37a2314c1b1019a0aaa1b1c3631b8e07e228aca710a2a1a4c5bb4001807600e40004531a1e214c2309c42b1ac5159e3e38a670c2514de49e839112a114c68b88b8888b31cac2ca445383ee067a222cd631a5a14346bb423396f22e12099c2330265048e1fa812306b611f200bce6503c2005a21ccda118210c46543873885ef136c2bb8512858319e4530843914c5092629b85c082470fd45e081c28107020c091824905ed020e041843d0246179c4d8831313f1048e3dd808302460b041af830d154e2052160c083024615b470084450f9d048e041800d1059020e0418a1d0106048c310883082470b040918083152222fa160c0830c41048e0418a47061a020c45b8083148e15b42e5800d162e46648458b248107048c041881d061a2032041c083024606ee4e888ef141d020e0dd808302460c420ddc0830246459450740838106048c56b40838246283c17281bb0ada17bc39d86d70bce0034554811901060b0420581db06da14c41abc567184106ee09182e5165a283c55485ef02321cec04186db21922ab2091c1230f621edc091c123228606ea124c30f04910cc643083d7108d0bde3fc8313101d06ee41581238246179c17b868d06ae114c0dd82a908b20a2c1988d4488b306ec43d4453824606ec50143578d1a048c2f382f703760aa44fe835708a6179c4b5828508aa3512229c68d0376240c1abc313133618a44ce41bb8ada3804346891b10b20b940918a490b9617a43a186ff08b2272c2f3845306ae06ea22cc459121d246e18688598d1a179c229835715ed1a36346800d12ed1a3609185e705ee1a3424582e50b9617a43a0870910b20a2448d8a311f460aa44b58aab050a28ac51c813720aa299c663491b801a22e242ccfa310f51a363468a348fe3003420f468d862600344d344598f6a241a091c7bb18da1162090c123024222d222cc41f2322179c17b800d0d1a2164186801908b21fc445191031a4e07a452248598d1a179c17b800d131630ac0fe84591a06349c3f88205040630947478d448fe30c34482468d8bce0bdc8c8800d0b961a3481b848500321164451910310b21fc448d48599a4e07a457e468d9316179c17282f7001a172c2f4873b0dae15a461581fd0d1a40dc2428d0910b21fc422c8d031932349c15f81e914611fc63f889032332247242cc91b162a21640f48d228d1b0034089919517f640dc22c84851ace21646fc8af886af179c17b83568a632abc55985310ade1a343a082190c4e410c128431186220c344474859960e0e4458846e18fb22774449435793fe0d5a063cc65018d186607086e08967035c25945378b7214da062c0c51145148e0798618882700c4291417d82fa104c09447b390b21eca33ec05f1905119618084648acf3dbc75f44a184c219f21e0c189094109c613883c0823f053408f40038312000a04fc567013d1e5e8fd879691e315944ad4163a3f6058a431d1fb10c523be18989828cef16dc33b45378b7e14dc3e94881828e338243dc8f111dd21ae5f289a316611a7634e8fae87f304fc3e883f917b520a618a888090030c5c4bc47f5871e154233cc43f23a90b9e18a82e710f512de08084b68cd7453c18a914a8cc316fc2dc90630cf1196e08c882880c7018c2498bc28a6b0c54189886a89632ba421f8ad8878f0f1c25842e78626473a172c2e705ca0b9c32d8535165a19aa29ac2e705ca2f7c173866118da196c66e82e70bce006481b848517e21fd429a82e7100224ac49284db14652fc61868afd17db0a844c6466b85ce19aa5f5cbed04a12f7e17382e511be2ac6636814e8cd70c5433548018256245c29a8abe85cf0b9c330800d156119863dd8ab10a5e3bcc40083150cc12ea60728252956325f454ec80313af06ac46f4943a35e15442478ba89007053c46f475b890e3e8a29bc4a523dd091e123875a838f071c0f142e785ce275c26e82e7128614bc4008c1703b604ac54e8537122e172c40187f2953b137460b81db1586172c401884093af2d3c29b892092870b9c4a148539cd22a0a2a3c5e710a50b9e17385e70042228c60242e785ce310a135c59f1e46149a11bc1ab029d056e40389048257056c2f0826b0a8e1594095823705c9151e135815b0bc2275c2b682370a8e0b924ebc15b0bc2151c172852f09ba14946f88b22846f137411b454782b615a42a3440d89e61032171d077210907ee80c81fa84d709ac172815b066e0b8a3c7c4dd0a490b8e820815a84d7056c2f082e304d6016c345c2b51e59151e010852f0b3e1e3c2d042e382b6442419b82e281d303a412942e38042056c451852f1b1e275c2f382e284d700840ad88a304d6196a171c2f9188109ae0ad826b0042056c451830d05c509ae29785690042228c13584e310f216f42a385e1065e41446f0868a93af0cf4832432586e60c92401c11908860b020eec2b51f89056e0ad82e502b6))) (q (q (ReplayFast.packedGroup 6 0xbdc1ab85e70a86075c0fe840a90530bdc3bc8139100215fc2b685cb1c020d5c414440b8b9617a43a087090e761b5c2058e6910a62e4c1448b9490a7172c2f487430dfe0afc67981e90f6a2f22414c8ef0bd21cec364856d1052213e5998789131d20a61b688ef0bd21cec38786d70ada101473485ad10522e545cc8b1d1a363a0a414c36d11de17a439d86d71cd21b242b6898f23922d8a17bc1391002020c2bf856d009e1de4700835711de172c2f4873b0566213c1b6800f09b216d426e872f1ec223bc2e585e90e821c2417b83f1177a20a45c742f797aa2f4417b8bcc909f23bc2e585e90e761bac36b884f10a62ee45d68ba70722364c5d04853a13e39a442e484f92062e5a414cbad174e279c42748019ec615fa3bcc57f0eb7127409c457f827215fc11b80828aff04e41ab856b027a0db42b2804f11de1d6c845857e8eb70c4c37a457f8b9617a4189873b0dae15fc3ad83ad117e27023adc9d91cd227ba2bfc9e913a515ae2b28e0086af04e42f3835718da3d8c04184358542263400c43578272179c55882a98ad204f4173908b12d5013e09c804f09163e8c21a404f809e291c15481390b9623bc21a835f093a0b042f4873b0dae15ac2b685e714b6293c529891d1cd2295c1b683568ad723bc2f4873b0dae1b242b685e7233e290c1b689a30987214c5344435809e04e40a7804f081304e41d8c1ab01050aa62b48139009e020c1548e910ad50aa60278ab10271013e02783b10bce3d8c298813d055224da027c5e707620bc42b2813906ca179c26f813d0aca15641ad898b21fa14ac409804f08aa25da1d8c13d06da15942e581390bce38041d882e706ca29a45278a63075a40b21d8c565027238042f384010f1a179c09c840105ce1594700813d06da172c47785e90e761b5c734908b150625a453e83ad8e761b241d642e789be04f42b28019211610242ac416b9fde47f209cc16b0afe0b9c6158139086a15ac79f83b1131604e4261887087630c541d844c38542130a21ac57f05ce20a21d8c16b0afe0b9c6158139121210d441442e78eb615fc1d8816b131630ac0fe81390bce0b9c150856b1e7e0c544a2886c85cf1d6c1d882e68eb70ec40b589010afe30ac09c8873086b15ac79f875a876325d41d8843511251d6e150898b098707f42f38944886b0ec448288ef027205ac1d884350b9617a439d86d7098615a43ad836d0a0616d47b0475b9bc628fa261c8ef027205ac1d8857f185610d44c581fd0ad2179c26182a10ad63cfc4a244c38b9617a43a08709148e179c07384c305ee2002261ca5f13022a5c04c81e905ea31a2204c32d11d90ec609c857f02d60c544c58c2b03fa179c46e82a10ad636844a2886e82d70ec418a816b14910ec6469816b941a05ac18a857f118e05ac2e58313062a0ec443f856d237a232c8cc87e88763172c0b58409062a15fc43888d907624402204c16b062a231447785cb0bd61d0c37f84c308121d6a261c16b0b960c5446f83b191de17ac39d86c90ada263c1eb88cc82d723bc2e585eb0e82189c4ba8a47132a05ac4d3891d0762225444e889f07ae47f421f84630ef222921d8c975148e23bc2e585eb132a05ac4d3891d11de17ac2bf83170bce1e3452284dd07620db4007896c87631d0c37f873b0dae1b24205816f0762295437484c2876324d41d849a78e861bfc3ad8907081310fc3da416b82d6224c18b85e7233e15b44b6416b932a172c449836d12ea28ec47785eb062e1cec52386eb0dae25b42b691bd14820fc4906816b081126562bf8a3c92eb04f404f88de92d3293c7348a52913725d418b889a926f0bd476b87de90e7473c4b4475b90e6243a2bfc5e70272237c3ad857f0fca15ac6d089b7054225123adc99513da265449b88ef0b9617ac39d86c911be15b44ca89b70eb6277c18a88d313470f5c4c7c5e7131d2656508875b136e04e446f88ef0bce172c2f5873b0d92265451d856d11de179c5248935131f357c13d898e933b04f42088fa6931f095c12880971b421f941d8898f0ee126562b5857f054236843f2894585ea1f7a439c31510e513ae19684ea926b1ba4521475b8eb6237a44bc5651f6520a641488968273020c09e887d013f027c02a813885770674069428385760a0a499c9331cd224d21d6c3ad071e3e322a7cdb31f19144e40a854f15a62ecc2898944888721042218b4e850714c41414983a03226524bcc455061630e46878d4e92d73e342b2896b0b46130483345018a0242fc2814977984a340c102820f1a4e156c6a2496b9b523e32477c52f21fa0b92325c56509be23ba061c8b507f9023e049808f016e030c325491b8176404a3d0ccef1826080c60e422789ca1e8210dc2271236086a4adc1ed1c4d250636b86fb038924fe49f894512663a5c4a049518ac6168a49ec3910fb741143ed8288923b3a048e282888fff1ffc4da40e781ce43dc2d140f581ea0f8a05cc1e9026e02e2477c8ef0a05246e2da918a920739a45c748ef9d164332476cc810c291df63be8304917f39a44e148b7819a08b40cd433f97062d041c88b6a841b0c0c0cd833e804b1f3c0128147041908060688200910303448d44815902a45bc8ba4815977a456c5dd406380c6205242cc47908fe17fc4764831831a33a2416c13719c520766c2847880c7018c5e78491178920560318bd6901f) (ReplayFast.packedGroup 6 0x6ac061800d0f29030e064805d812641a446f856d1f66024c02e88df054209ec11588ef0886365c4c3831c8127013c8848093018600340cc40c9819208ac0a740c98356024a061c5e701260064027822b00ba030c2b6919f06be0db413d88ef056a0c9c8be8fd902a603247e783ed0bde1cec36b86eb080a07143c490fa838b2ee45c78da3174d03262b6919f237207ec2a18c170692001a061c04f0186178c11583271f8245f46f882e28187179c049801904560174027901b0a860aa48f58fc08127017402780c309ba032414f800f1ea607142b68255012613740078c9d046d0716064856d01861374007804f0bc637840e283ad0c010326061822b17c2013a061c05d009e179c06181990ada0a8414f919f0a863d4c1ba8c1704aa16d404980c911690666115804f03320ad41938fc11be21df20ccc34900b9030e02e804f0bce030c2b682a1045a150c6058c170b7a16d4193917d03320baa061c05d0456013c2f38fc123d646e4271850080bb013c02e84dd018615b41288257001e40d402a81d9046f0dcc1128bdc83b31bbc1bb40c3809e08ac5f0805c81430adc0ec405d80ba0284006822b046e028602e804f11be15b47d980a080bb030c02e856d04ae15b4748405d80ba08ac0a780c28553007401791b902b1030e02e804f018602862b680a104ad08b62a1919f00aa2022050c0a10b6a132c00740c3809e030c1d841ad9f5a39e417040c38bce0174115804f056a0c9c7e0917d130641dc17585b50a0246e4346822c81433f04112856d01923c3419382b503f60e0c17580c3014236f202ec1ab0bce013c15482e7025215b42b48f0d03e606b42a185010cba16d402e80c902b10b9e154804f0a0616d406481c4855306ac6f0804f055215b40e242a991de179c15484f51dae25e456842a98456013c8dc8de1056a18048be88b71e8908ae17b9069027a0aa41b9902f009e0dd426f85650456230c20786008457013c87e82a90aca0b9c2ad82c9027a0dcc1ba832704561e5c1a482e085cf43f42f3813d0a860b9c2b2835721fa179c09e854309be15942048b270abe406409e84090bce0b9c027910905520dd417b88ef133a36ec38c85350fde1a8c1f5890e881304f41548373205e013c1ba885707ea3f3c24190fd0bce40dc2a143b1864e0d2a154cf630aca180402782a905ee0ec40ba917c8763178c26f83ad891a0ad4235917c8553159430082f70bce43f42a182a9091a013c1bed17d08da3e3217bc89705ed0d5e2658256838b0714300431f834e3d1217bc565237a013c17b85e7056a04f487e85431bc2178c32542f7809e04f46f08fa7038b45f40c88f4482733d840ba91b6809f04e4027800d038a04e417b814e838b04e4027856506c9013e0e2837d06ae013c04185e7065a1844153c5b50bbe03862a18c16809f013c15385e7224e013c0e282a706fa04e404183570afe0eb42b6834111de17bc39d87410e721d0c38786271b3a1bfc1d88409130e46bc8a9857104f6097c0c78f790b1e094418f80e1077208643528551016a1e8c1c887aa88132ba43da8ace87632b243da8ae2875b2b545768acb15ca2bc47c58ade86fb0a9c09c81c50106179c21a8357838a04e40a782a7881207167b184d9038a04e42f382a921fa14c42a1828389be153c8c741c5809e04f41b681c50bce04e415482a711de0a0c477804f027a0db40e284d90bce04e415482a71cc2179c1d8831306ad0a9e50f831313210a0e2588ae9159e0eb42f7404f82720a0c2b683650272013c17b82830a26020c2f4856d0b9623bc36c86f50c020cb41be827b0c2216d432f82a686fb05fc12b42a78bd61d04313873b0dd61b5c2ca837d0e1a15bc30a8611091e0a9c2ef894d127d1bd602782f70a2617a437a470d92aa0f5c49c46f5924224c4493912112491b6647785cb0272013c17b82830a26020c2f485eb0e761bac37a8bed128e257c49d894f07e21b6237ac139009e0bdc28985e90bce00644a3895f12ca24ec4a78f8b12ad17a63ad82828aff15b4242888702c20da4007870d02460ddc1ae87b28a273d8c141c2f702720a0c0a743b18f1a144a141c2830761144e39d86d719ee25a41d684c28507136447785cb0bce04e417382f70bd604f41b684df205e013c141857f0a261bd41898911120e0eb4487457f89160dd41b9885f006a10540ae89da8a271cec36b89330a2623f418983ad11f5144e39d86d719ee0eb448844d98272159484543b1809e21ea17bc139076207162b28e010271013e0e28139009e0bdc205c00d029d0bde09c83b1009f071402785cb027204f41b6856b05ee40b4189899f06af26d41d689ac85ef04e41ab81c5009e0c4c00689ba838b04e42bf856d1c02259c2bf88010106071400785b51ec215fc0e2800f09ba136417b88ef0b9617a43a087090e761c3c400856d06ae102c2898815043223041be440b91de172c2f4873b009e0acc2bf81c5001e136439784dd0ada1de4400813905ee38041f8840b10522e5448e8b929053172c47785e90d931d0c37f87b488172f2c48e8bc8838b0bdc09c857f0ada23bc2e585e91c021cec3648357109e0db43bc88ef0b9617a439d86d71bc639a45c8836d11de172c2f4873b0dae39a441482f70ef204e42bf856d1c021d0c37f840b0bbe07145b1440b809e0db44778779027220042bf856d1c02)) (q (ReplayFast.packedGroup 6 0x1a6c31587c10eb20c545a788d309163e7c5c0823309b6186c2d98b7307e646f45b442179492137410b836d1399085e524821704ef15b44e6426b89ba14f42ed8525222603441c29138842f176c29e84dd2176085c89c41f184660442059c0b3149107960068276816727840e2405d947e0c3457b80b300ba442455c405d861a2bdc059832d00ba37dc5af405d862626c47b18b5b03ca2d7402e8b59123a248a0f2ca6503ca1504059830d15ee0cb4161824883cb0c3457b8ef314c902ce38f830d15ee07942b4805d16b20064845842f0a822ae453280b312463dd40f4836521be329417984510a2a34da0f2ca650e3e0d7c38f849d16aa2d845ae8b57166a27cc7b18b5a838f15042b481d70a82177443c8ba482b3178c192868a80bb017454c85b1136101764918a3f00ba3dbc2b4853b1316016c7658ef3038e09aa02ec61f15ee2d745ad815903ca0a14146827f136207c41888b5f00ba442c5b0405d947e180c2b88e0700ba123c0f08315119206ac191c0c70a290c462b684dd0bb644e429e836d2176085e292911301a23d520f8caf70f7a1ee4161910916c215c41918b5f1cc21a847038741031e189c3cf858e83cb187c57b8b5b16ba07948848b6105c60c8c5af41e58c3e2bdc5ad8b5d03ca442c5b082e316be176c26e8e5e83cb2ae40ac8b5d147e07943f281f116c2177c4e7861116be0c641888e8083e30acc5ad857105c614042c88b5f06321c9433f83030626085c2de89b103b60db20acc61f15ee2d745ad8a3f0f7e14bc1728b5f207e0bb42ed84dd139e44e455c852516c20acc0f287e50a020c64183830303e2198405e80d10c120e147aa8fa3003e38240ac45018ba21a7416342e385ca261a0b1c1e102c507be18a88d4804f0b8c30e81ef0736009c06885692012168a013c027039a150400c82e1231241e2171c027039a150400c82e311bd13a600c88de85c707342a082f505c600dc7b1808288d308f416442e3839a009c2a0801912960734013853b0a820b8c1788ac5171624bc581871b16f90b8e2b482a12376168c3b18e46839b15a40e6918d08d20b8c1d044e583c2077c01a4001800201da234c46908da40da234c56909ca13fc23484e58ad246342dd84df204e21620afca19142a057c50b44698ad246346c7805b106d07362b484690792155c83384df22523e72086c5c1039a04343cc4469a36a29bc5774027804e18541e884df012a15a423485a30a3e209a234c61507a2133c7234027804e2224234903689c70394453436d8a7a305a098c13109c631b40a7856306da00642779037065a15642428e0903de0e6c260895086db43240988c6d029e00647c6836d0c29138e63681310392053c23a85571bc21e642ae8018826315a42a08aeb06ca155c09889a889b30cb472244c3862a22b2004cf8f0b7a00220afc433092a057a258c99306262882253c47b1536430223dc3b5074a1d22235c6ab2181118632c86b308560f0c60190c4881f09344ad4203881e118423582030f42109c5fa446b980e109c5f9446199de083c1048f4282970534673814b18f5114e6868d4d040634da207c40f084e32d43b98bf6855f034475240cd85a60334157420b8f36114c2308149029a2fdc1058bf488c31a4c60a820b183d114e4068149029a2ffa127c7e5220e093a221d05b07350abe07882ae886b22dc0b288bc881f1e8467d40b9894e37da012c025156a247c4628b33167602e459a440983d204dc63d432f8bba17ea0d6c5e1065e06b48284405890a20720cfc5b7033d089669083c31a51028611280a087d7406489a8302878f15c459e43b18ada138c0ef8502875b16ec64e87f681030204838439997522faa1bac49108c10db630e87a486af1774887431d8bc63dbc29d898b0f1e016c3d442f787ea228470d42eb892a0b9a0e7c1cf174613f2173c4bd1f6e45e2061cc2d01850b8e2b1859e856f416c1d042a9a0ee20720cfc5bb0b7e067a14fc2b5066e3dc2015c5e10055023e2428a01011d09e613c8831196109e60c28189199d09ce0ed919284ab0c54457424985ea00da11bc89b062a221444d422d87ea1d84124422b89ca230a0ccc199225d07ee4b983171131048e2418122814313a405041dd84da0f1a035c27300d5023e047839883b3120c5038f9483330c4c18a888c813f0bd41a5409183fe09e41a5408f8122025423d40698bce013c049809f01921374007898b011e01a464e837310ae178c26e82f908a60c92034c09f09ba0324007856d009e178c4c58093056a3cb402a825500d2095a015c3370055048681183f51c16146c19240e1a0460fd446140c9812625f204fc04f013e024c2f380a585f2048204fc1990126027c06487f1012603242a380930bce032404f80190332107c2b6919f0bce0324049809f0032066420f80a50b6a0382052c5e70192024c47785ef0e82189c39d86d7009e0ad404f8019083e12742b6836d1e5a029412b827b03b208cc2c841d9898607161868b008193032404f84891f4623bc04981c5009e14742f582b513561ce46ce873b0e1e18b47e2886a838b15ac04f4199813e179c00c86748243178419b870b1645027e04f80c9a072013a04fc51d0126013c477809f0bd61cec39c870f1b3a1dac8a881dd0cd5027e09e809f012621f2061c5bb02423852049c04f2212017604985e700ba) (ReplayFast.packedGroup 6 0x3042037c0f31a4a010c69483b9011e16f42dc85bf01aa01bc02f803923a6195471b87df1a460eac0868d1e80cf03cc69280431a520ee404780d501ca31a404380eb01e2304468a805f0072019c0968cb9016a330c672823b02da026c68e8b450c7502d601c805f010e19b433786330c8202d42be827d013505b617e808e825b04248994067808634a40478189031a063c6728cb91a3a0b6c7e34043811e16f42dc80bb01d630440b68d1f0086019c65c872b028e13347498c8a808705b468f80b7017e02f44138d150176208463480eb1822023c2dc85bf01e634942c0862f0d02010c1d38d2306b60a048138ce50a8a04b439981691916040c02c8035097e07546768fcd1a2504b604780b7047233b402d884c80871604318863d0072023c06a80b71a8e010c04e823b19da059c672805b02d221341b9812d191505b60b68ce5017602f405f882118d203cc69283ab010e03ac608805f016e209c68a808f0b7a16e40338cb9030a0a162508d2c82db02ec05e80bf104231a40798d25075602dc4138d1501d63044047823b0e3a351c31d816d0d56133448d838108b60a120b6c16d0e5508ee04785bd0b7216fc11a823a850b4304691423b94ee344a0b6c2b51f8d023e047853481db18e4369847b0a25023e0b680b7017e023c05e88271a2a03ac60880f31a4a03b42c086390da63964696416d816e02fc04780bd104e34540758c1101e634941d383ab1a46347c1ad828119ca03b411d816d0e6503b60758c1101da349c395814d191602ec65541f98e9634b2076c0e518d207e41428d1f01e634941d580ed1a2a34b43a586cd0c7a11ba142ced703f3039463480f31a4a07e469083b7011e02fc05e80b71822209c68a8497050a12641c98039069e140428dc6dd0c7d140605b80bf017a209c266803901aa02740b381b319fe402a24ccd1519da15747378042892f02dc05f808f017a03944138d15182231a40798d250756347c24b86330a9e13e42ae4497811e039463480f31a4a0e9c69183ab1a3e206405b80bf017a209c68a86cf0a360f5c4a8809283f3154404780f31a4a02fc0fc8d2b04f6163413fc5a5012507e60fc8efa811f03cc69280bf017602f469483b90a3a03ac41080f1182231a468a808f1a4209fc142838b0cee3722142c0f31a4a0354695854f0b1a3f6a13fc51d011e348405d80bd017e03cc69288210a0231a2047c0bb017a02fc0798d251a52208463480eb182200e40788d15050a348c13f83d70756347c696835b20ce09841ce808f0f5e16ac0e4c4f90fbd023e69283ab1a3e345411c8235013233b4689805b0392023c27c8c010b4a21d213fc0bb017a02fc0798d25104231a404380eb1822017c0788d15077209fc1178239046a33b46898f6d1a5a1514130858b09421d2c24c8edd0da109fe05d80bd017e03cc692882118d203ac608803900be03c468a83b901aa1c7431f86451c9618cc369854f0afa15741ed827f1c6e125c2c1839389f2347a142c0f31a4a03c468a80bb017a02fc4108c6901d630441dc8353074e0a1437b863f0c76392c355875f09220e4a142c0f31a4a0e9c06a80bd045e08e411a8ced1a263db42a283950d861aac31986cb0afa0a141ed451d9a52147469080e518d234b42a8808700ca03cc69283b901aa098430c86cb0e021aa40c6842e8abb30443ef90a719d9147628e85470aa303c468a454f8b5615f22a3c2611a59147628e853581ca31a228dc0f30a36349228ec0f31a4a34a41dc80d5017e021c28e8cb900c2063438086cb07b214061d585008a3b03cc6928d290772035405f80bd016e03ac6d58c111a2a017c28e86a920ee339228fc14d191514760798d250d96146e30c8d2c8a273b6469145019eaa347a274ced71a3d11be0218e5b19d9119620a835912a510be672907719710fee8dc83b08723244c1bec31510ed0dd62a0801886db08643fa4175829e05d485543578b9e15c478742c39aea184c668428d851a224c3ec8a3c851b1b8446381151069080e101871884ef1254724861a84c710ec6c6422b87e60dd210bc08b1e2907160e291091f5600b427441db946e1fa20e2cf7706fa45f40ba917d1f5606440b2801b056a31ac6cc803104561a5c016867482a30e3c7c68a468127024c0598b8705ca071452440938c8e05445c480b3149228244698b87167e024c0ed8ac30b960cb42f5873b06261bac4dd8f63093a027c5c0867916d21a3c183839108c9076e0a89109171105465248a0911a6054413b8e0082a329240e28b73167e11bc58080b3170e398439d869502a228244698b81029e077c0f0821716d212140ed42179cc21cec38786eb09260e4485690471f120c642d6815314520c1a0edca4903b6282446987cd02c20fec7ec8f811a8606a456183d123260cac0898307048606020e2cf63139905460598069170d02ce4208a49016600b40e240b382a202cc18a88d303cb07941b240b3958602cc5c4815116e62d3c3c9805c82a3085c5a7805d02a22b0c016864682a310dc08c81370f8219940a84217842e01741ab844d04c60fe456185fb0a7a04dc2db8b7b125a438c5fc83a31f6207a4189872b09f226ec174824e842f085c1768646842f017452489cd1586210409b821716f602cc5c485d114920acc14682cb03d224b2146c56d1082085c5bd80b317122b0c2e88a490566)))) (q (q (q (ReplayFast.packedGroup 6 0x34b46958d150a121482014c00502f6322c0018d2509aa349c0a68438800b000c69280431b42304400281b109aa349c395814d0052322a002cda11822064c0308cb88007000c21c806500da000c0218005036213446938f310a3d0196036800303e6010c0368005035e019405780b10682000c79f822f0c0209341258d150fbe0a3c2ae4005800a34840c98cb9032e34a4215805c80cb01b400181f3000601b479f8c1101be0d040028d21076e0194126860119da0914125807880c3051c030406d8006010c0bd817f191601b460881471972064c03781b7011e34a40bf808f0326050c0a081ad14021452047c1931cf2299c08581ad055212b203ccd150fbe25c4689406f800605ec645806d1822053469380df02e633940bf80051a420edc0328043099a34a4300818900de347c02a8e89056202ac2ae8d15048a18cc33d8d1280df000c0b98ce502f6322c0368c11029a349c2668d29031212e401d800501f60224690806f00f2348c22f84a680f3000c0bf860100da304406f817b191605cc67280fb02ce001469083b700ca44c42078d130fbe38ac0358d1c80df0d3c06f83b700f21e0c33e86391e961b4c1ee85751a5901b66d08002800b000c6d08003000a01861748c8a8053014473b40059822051c65c8193025a44cc0188143033e3f3c1c44003800a347c00180cf1eaa001468f806f00c230443958cb9028e322c20a8003032233940cb8d2918d2348421580291a460d6c4a94061800a13a2014c3a70b4d000e0378cb90006349c39581491822394c6454003800a347c014806f197231a40218ed71822051c645805900d601840d782d300da059c2668ce51a5203f40018d2306b620da030c0051a3e01bc65c8ed71822051c645841500b201840d5812e80c300a40378cb90086001468f8ed71822051c645806b1a3a062c0308c6901b606c40b381711f86339407e808f1a520ee40018e2b1a46344c2aa8241029d023e06d808700863ce469083b71c56344c13780711a5a348c13686731fc501be01480051a3e010c0c98d590286050483b8c8b021201bc608814d1a4e023c05a845508ae121c05b82df060902de7d68347030206ba05ac1930282050c2f884ed0a71023e0478193028634ac095850b0a4e42445be406f8326050400d806e811f35646458c6920ee33940b48193028203dc0028d1f1e723b6469480031a4502166db8c10805f349c395814d1ab2322a014c02902ce31a402180051a3e021460880391a2a00bc67687df1d9239bc83f402f8052059c6348043000a347c0428c110072345406d805b09f2153c318863d0966026c689822f1ce900a602180051a3e02146088d15011e16142c68d2b016a00a465c81470d7e322a014c043032606c405b8c8b051a0e5c0a191330a8600bc0148324816f03fc39a40b58086021405a8c10811f010c0028d1f010a304404780b59a4e1cac0a68dd51915023e05a8d2b0086001468f80850392010c7688d290772001468f808518223454634803901b641fc43786370c721a4436983db011e0f7205ac3d50a5e09fa047c4b9013206cc1a08296800b31a402b808f000a01ac8fd40058116304402f83ab01b6021c0358d1d000a08bc79b86450c7a1b4c3a483db0972161406680b51d56060c0c9864919721cac13281470482322c0be8600816b08bc79b863b1a3a022c0d280b71a3a036c04387010316061c65c8ce5020e0512002c06b1a3a022c608805f0756036c0438043000a059c255863b0c8a1b4c1ed85850556096413787010316061c65c8ce51f7e3f1a002c06b1a3a022c608805f0756036c043804322d202d436686cb0da61b0405d80bd055609641378701000a344c696818b030e34a42a58cb919ca1d7469140bd834e022c06d8087054a34b41368701000a062c0c38d29197233942519188817701ac68e8c1100be021c75581830ca202de1368d2c816b1d241ed84b90b0a18a2047cc691a2a02d435880571a2a31a404780b587561b3c0fc408f9a2a30441d58045010e18cc2a7808f1916356402f8cb9050a04d402e408f828e32e40478d21025a44cc018810b1b920e22047c34f06e1022e1dd8d2c80df010c6db40679b4231a202bc65d0087010c69480bf017602f441080f118d2345402b8c8b00de19b4033823b19ca06240b480fb02a9019e037863f017602f405f882118d203ac608806701e6349479b86f71a3e419c691406f80ae322c05d80bd017e208463480eb1822023c3198581028e04b465c4057817602f405f882118d203ac608803901e2019c0218d29011e16e42df80f31a4a02dc08181d119ca062402b806f039612fc1a6808b1802078c27c822f1a3e0eac28d8f368117023c05d80bd017e2084634808701d6304401c80f11a2a03cc69280431a520ee4286825f04b6347417d8d1280df02ec05e80bf104231a404380eb182200e40788d1501e634940218d2907721f7c2a3850c80af03c468a80bb017a02fc4108c6901d630440798d2500ae01643ef8ced1a3e15f411c8e6f1e6d019e021808f0b7e03cc692845b00ce01bc67284790bfe03946348169191603ac0788d150116015c02c87df19da095c68f8239075623d2045c08f08b6019c0378ce501ca31a40b48c8b0206010c0e18ede80df14d42a8808f0602344c04582fd1a3a09940218d29031e09ec11a806f01d6) (ReplayFast.packedGroup 6 0x349469380b11a520f4423990671a3e00fc6458003012a32e407c8ee10ca61acc3b28db31a4102560588d29033a0f4404a8043020e3c6c199836a816301b4634817300da31a41c7808b1a4a3cfc04ecc1101be0192045c08b08da010c0368c690792027405490f7003e3e7c1ce409d80da05cc634408b80da31a40b9842880db349c04a803f1916000c02b8c1101ae160404e8ce502d2047c045804100da347a04ec057071e027469484731da600fc645816f0081027660880d700c901d60218db306c20f3c7e483e3210246f2032cd271a4600fc6458c110076017c00180651a4a12ec1dc8077181e18bc31a86b30dca027403a8d1f0af202dc690409d8de61acc1dc84bb1a46000c1e78d211a5a108c2c3837f0a1e15cc3b4844b0aea17ac24f83550d52469a03acd2700ca349425d8c110772000c01f8c8b007601dc31786590af632e431a86e5012a017c02190671f2a064c06982590d52339408391b91db21e6469080690846112a032cd27007e322c608803b000602c403a862f0d6602740328d1e813b0f2401f835b1b5229bc7ca80b5013a420426f8f9c816b010c7dc40b18792304401f8043016a36a47ca80b11f7102d6693803f191600ec0018d1f00ee18bc35980658af20192058c35b013a42047ce84f3040d027660884f919da000c02185850b3a34543ef8d2d01ba098471786370d22188c1488c69045e4052020c03f19160274020409786b6430c6d940859db23482020c0b11822349406d803f1916010404b80030002021439940b19dae349401f8c8b0082000c0218d1f1e3e12ac608863f0cae029c720811d057e33b2053c03f1916027607c80fb085d022e01f8c8b02d203ec31786310cd218f40458156813700fc6458ce502d2304406b80031a3e3c7c08f8d251a4e023e1e482d6811700fc6458169008606240c38d291a3a0f444178823017902163188e1f1e4901e60218eef161e3d9a037c03f191600ec001807680db116c6d44065a1ca3482025c03f191603ec1e1800308460f0422d8da91a3e15e44bf8ee0808b2eac746847a807f02740478d2100da347c0258d27008a000c03c8031020604140808ce500ca304401f80851a4a029c03d862f0cb201bc25a408580ca30440368d1f0116035203cc06d1a3e0114017804300f234a42678d250162394c60880e5013501e60428ce50096349c01784b90006010c21286a70cc637343738635088e100403c8045000616046978c68810b01b4025804503a2382c094406d8096349c022802f0972000c0218059010a3d4c20b848118d201b469080b51a4636a44fb8d251a52089469680db084607440dc8ce504f232e42a680fd00221664365857507b901b60428417008a01b461440b5808601e41de8045008602147a98c690096349c01780030b02001431c84230da634a405d84c71a49021604280b4817700bc25c80df01d602ec1ec40b59a42023e025808e810b0164021808501da34941e58043016903b60758c6906b203941d38dc51a45039600185810c721b4c06b802f0972022c1ec406d80da0d6407f8cb9020233940c280f70096349c001806f0276373431a8e530b023042053c3cb0e9d012e072804b08ca347a025c02f014e0394021804b182203541da851281d7010c0228f3081cb010c0258c111a42039469283b701aa347c20a80d51a3e037c022802f0972000c0218f5312a631a41ad85811a4618e41d38c9e81cb135401740d5808a00bc25c800301622eac7468748808b01140bd8c68817b344c2598d14816b40dc1f24045808a059c0b88ce5013a033460880030c5e1602022c0451a3e010c05a4045808a035c7298c10808b00bc02180451a4e012c0b3800318223c7c053c4d51a490116022809d9ab232e2022c0a7084e34840b88ce5008a059c05e8b13013903363348fdc817b0ea428940a7808a059c05e86b90c82029c255809d1a4234941d48d23236636cc1e5802f00861e041f240bd8006373425a817119c9029e1a7837b078a34b203dcc11000601ec2c08c01040e029c63440bb874e31a2008c6b30cb20dec008813a8163010c1d5809b9e6231a2017c02f08a2349c179802f800600bc41d406f884a02ea017c0b11a42026c1ac802f1a4a01bc69384bb01773bdc694409b80ca30440178d2500de349c0588d211a3e382c04d80b7800603b45d540b580b236da058c06f011f349c047805c813712ec69483d31b7d023e21184271a52068465c406f805e3494037802f1a4a105468f84010006010c0258c11007e2eac31886af0eda0dbc69083510a2501e60258c1080df105468f83ab00db0ba463440658086012a017c043005e3bbc5878d290ac2018428a916b08ad01866948d211a4e108c02e4039800612b44288d28805f010c2a440298dc61122010c427000b3adc2c0400380ae304401780430006349426a80050b5206c2002c0031a4a13541f08167000a31a402b8c110072035c02f8087000634942c280210b3a34b468a82610052026c31d86430d220a4c1a08e550a46060c7b28d28805308bc11a82391a2604c467640218006349428b8d2d1a5600842c2800518d2015c60880d700be021c0018d250a4e142c4948c0100d634740ee8d290a460a7440d4005805200140bd8c8b02fe000c69280431b4230440a6803b1a4e145c69083e307c20f242cb859b1a46)) (q (ReplayFast.packedGroup 6 0x1c2a08f351f35001e02b8e7300ae01ac078800718da06bc0cb86150ad23ecc03481290c9e32545c540078ad2014c2cf800709da015c07882a1035615a47d980691ea60152003c057068e014c2b491bd054206ac078898b0036140c28287d70b6a13840038fb30992185c1d080e7009e04a432787cf192a2e7202bc5690b46014e2b48db08037014c00f84df0036174c7c68781073501565a089bd11aa02645a8856900621b1c52540539ec6137c2b482c91f1a39d430e805680a3070446b40278ad2168200dcf8d09be15a402882a10c3a014c2a0853b0ab60154164801b038a18043c086ad004e0cb417d85e480ab3e34150861d09be15a402a80579f6614aa02ac2c908d239d2029cf8d09be15a47d98f9c80a33e3426f8ecd09821e0426f85690736419c30e84690a0500c600d80310d2e14aa025c4c10ba5000e17880028093142c3444047810645fa001c003000101160a781391eed010e08b8115142901061108329060d00fe028810102ee049201dc1e9000100e685d87fd2272016c7744021890a3e7a00ac56f0516164a001c00316f9004e47f8313122500460088013187a083c6884013842a084460640119aa2308c1098d00800b2df40fa80731931000e3c88444800300e4692800500420e1400f803f1916015c608803b0006010c000858118d23cbc0098e911dda01ea000c0011a4600540088d1f06a200fc6458057182200ec6624015807234940028021070a007c0088d1f0002348c02183a9002a31a201cc0011a46004468f835100ae304400180df074a360a010c0111a3e015c60880050002348c00183cb07a634946948bab008a0174317849108d500460028359070a0f4c69480011a46000c053801120ee27fc0cf8ce508fe117c41c4011800a0f4c6948f231a4a0ecc65c8011031a015c60880df1a5a017c01f8c8b0006344c10b863319f1004600283d31a5232e40c680571822037c696805f0002348c04680110c5e18cc33485d51a3a0bfc8308ce48023015c60880df00dd001600880050326010c1c381ae802300140c980011a4600fc645800302ce0044608803b007244cc05390770216050c6728021099a13546948d250312117c06f86668043010c01081b68073349c0028193007e050c0cf832f15120c2a010c1ad080a00e2008c07f000b34840218cb90022001421584271a52349c76881671b4231a40778040800b34840008d2319720014010875e805344340b24021807e322c0008d2306a60ef400186b50d721b046e68395096a390c6728d1d05fe1f82008ccb91a420004691803f1916000c608803b004200443af40219822001465c8d21085634a401f8c8b007600046918d2106a60ef400180211a4a037c03b862f0c721acc35586d318ce0e541ed856f1a5900860218020800b00fc6458cb901f200046918d21077a000c02180471a4a001468f8029004234a2008c6b90d7a373431c87472339001665c80471a4a3484008800518d100862678b0e800b01240008d23000600140108d26800b0004691800309aa01e400240119972011c69280011a4634841de803f1916000c2a9817302fe33940c2804b1a2a3814608803b01ba004469384d5206e0f82008c42700ee0044317404b8aa601547948e90808f000469183a7074a31a468f8055099613140b38ce5008e037c024ced71821011e01f8c8b00063b5c608803b00ee033431740158796004c7778e010151004e0098ea2800300540478d25010a000c0008d1f009230445d5863301be017c0238c69002a010c0258cb9226641dc0c981430036339404480530312061c6948d1d07a201c419e900a80a70edc35b8d2d042e0984689823f1a29012e1db8015014e000c0008d1f009230445d5862f0cb218cc06f805f0086431469484cd070201c467282590112061435b404980ce011e01f80011916011c6728169008203bc04d4047810e005401f8c8b000641dc65c80f9019634a40c680470f16096476c8d21044a10ac71c80d701b230447478d14808f005483b8cb9019634a401f8c8b01f2000468f80031a4a02141db8029a18a10ac33186bd1e15000600a803f1916000c0148c691db234840238d250082036c0b48ce51dae3044000862f20ee32e423080cb1a51011e04780148053015402180a9202a0d6c0068376802b00fc0368c69005201240238015012e347a00ac04b02ce011c1b083cf0116339400a8d29031200fc64580fb1a4e000c77086530cd21d9c0ab404b80da31a40148049008602a2023c01500c100a600a8d29011633940368c691a4e0e3c0218c1100ca027406e8d251a2a0f2403a8f1d1a4200a40b3817f0096166c1f34029884600fc64580030aa601a468f8403005215e200ac3d1007e322c0458ce501f601b46348d270006010c04a8d1f002a02b405580e302ce007c6088ee1023e0e6c32980af08b63bd200ac03f1916025468f80470116339407d808900da31a40018043045e02c400f804900a6409c6088ced0a8a017c03882590446344c0df821d0d0a18cc00a8bab069e349403a8d208163025468f836707a200fc645808b19ca03ec0368c691a4e000c02180a902ce3b84329866902fe3e7c1cf841306d2116c0ab8185030e32e468e8eff027d02560368c69008640544fb8f9f1031022e0368c69008602c4694808b02ce3d04869408b8116) (ReplayFast.packedGroup 6 0x35fc05f801f015201940948024803b1eb4032800f003a03bc094806b1bfe0d246d8803309ee440c0584033801e04a400e80ef00d637fc019409f80c6019200ec00f025201ac6ff809f1b420a341a484e3003a07ca04fc1291bfe027c8dc81fd00ca003c76b806b00c60d2427c820a813f003c094806b1bfe019405e800f025201ac02e8dff1cb6440c05d840906922adc21b809e817b438c019c03300c502ee02181f503d204dc6608cbd1976317c7c28cbe802304448838010816f01740078811148610ec035834900c21a8c36d40b580ba003c4088a43087601ac6ff83490d1a018472d8dbb0d4641f422940b1851a1e6a04fc065051a1a4c5f740918fca441c12840638692018a00ec09f03fa07fc048801d1861010e3f3804311560464447409b801e37fc019409996de11045a5406381361c62019cd95220a0a52007c5fd0a8200cc6ff8a111bfe36e439485fb0b72003c0198093149a01ac2d7803b06320c82019c0331b7237fc042404d869608f418140339bfe1ca405a800e805f0e241c580330401003e39480b716de37fc6dc85fd0e520264058802f0a822dfc2fd85b50b7216dc55f805d001e182c7da875116961a5413987b6801f0c64181834b04de03c415581e7001d00be01780b10e521f22017c0bb0bfa3b5c6ff872900e602dc04c8db90a8213e4494802f1bc20f8409f82f3009a1ec4654402f817a12b4031802e817b127409340bb8e5202dc04c8db901763e8a017c02f1a0a081461340bb8906105c2568063193502de0d587290f5902c63948a4481331ca404c80b71489026604c80b70e5202c45c68119108d02c604c80b70e5207d40d580bb0bfa36e42a080bd109621a44338861066210cc24a80b0817b04645db8bb516920f5c24a843b016335a48068d6c813317f42a080b70e5236e408985fb0b6e0e8c7ca8a890b6a026454b8a4314fe295c54989f3148e3b348d64099822617ec2db80b70e5236e41d18f9500c62a2405d80b10b6a026408a885b10d2219c430884713e6219418b8ecd1009026647288db11c623a43f583d707e6026205dc0b70bf6044c2db872914e602ec5cf8a89062a238205dc729016e29cc08c8854816f02c43948dff016b01cc00081e900d502c66ff80b11b720212058c0bb016e17ec08985fd0a5e170c2db87291b7237fc50d8a1f0ae602c41d18f951486284c3518fbc816302c405a40bb8a8217f205bcdb91bfe288c12a8db90bf6044c6ff8a230b6e2a2432d8ad8816b1ca42fe8db91bfe223c5118a1b0356150450f857302bd02c66ff8043146d02be2f18226815b07ec18986868157019421e805c814f13447d1409b813e052c04d81490ef5027e3bb87c7041e0824642409b8296425a04cc43b0df10056299801480cb204454080651ec620fa032c06501324564016809b0156029a04dc09f012602642b8856f01362112055c099013e024c3f985330155029e05691590132029c4f08844815b207c04f80930fe602643a98707051202ae188883c814f207c2e88811056615b404f80930fe602644cb8601062220f426d87db03d23ac422e8839062a12143f4409f813e019603287fa813f02648ac809d8a823bca04dc9cf10790266408884306261fec186882b03b61514172856d1c0220cc41d8099108a0064730816b0125026609c8fa2812b0a2c04a405980b204942769052812f13ac0a740958a8a0b8a048d103049d023e13a8018811b0714448404f8212013a044c5330265005e1d8801680d71fcc4db806b120a06ac044406b920a023448b805d136e249c21d808f12621e4c490848b08ea024c48f83d7062601ac4798f9f1255023e493808f011a245c02e8905136e022c8a0848f1bea0794490408f80ba023448b8137120a0acc18c862512620cb4044408d920a022c016808881172414044892f120a247c0458931011a0b940ad856d062a21bc1b28e01093a248449389250f8a0fc421f86ed08cd022e497808b05ca02364828f63100d022e4978603120a247c73087410c4e0c4c18a88f310de15b47b180191c0224ac04991fd124d02261868918810f14f41358e090ada209401c4085810a024c55a8ac714ea0c544c288a91ec612741af8ac1157627cc55e4085810a29d418689851de62a92042c541003227b203fc23d0b4101ee26d902a80f30c6404f4077859204c40644075934a2e92039d107012101be7d4844d096d01b6177904c80b701b402d817100de1f4a02dc481094a01cc2db84770fa6016c26b878b0672185202dc481094a01b439f8e3d02521cd402d80690fd901ce036822d025101b6252848100da1e72037c5b70a5101b625286150a5216dc3e9806d06721e2a036c4a50c2a233c29485b70fa60bfc164806f00da47843bf406f82c228ba036c4a522d612048aa406b8ae209da033c757153d0196189881080c336e41a2914080bf02e401d405b87ea11e43bf88a1234100ae17c802a80af1f94707825080ab0cac199808280a705e4126404f859e04fa018c91509fd006e15a8382800f00c402782f90036013c029800709f2396c81b84890902121c26984d109c615a42d1853b0fae00c40788a2f035e04a4035839f032627ec02682e101062122018d03709a615a42d18007090e014c277801b034e1cb414e834700623d1415c40538ad2014c2cf404f8ad236c459540078ad2))) (q (q (ReplayFast.packedGroup 6 0x178c2b2855700621e3c16c8f2c811f0204048808f033206ac4d5408f812201a404784dd0bc6421c43e91bd056a071404684f7134a1492047c007012600cc39c8d9d0e761bac04a808f015a06ac9004095a3be06ac11b409180661cec040808b149a001c04987391b3a1bac02e8a41011f126c1ab81511b21022e2408fa2810f28b4045849b010e242a045c90d010f02547ab8a4681030cdc8204079a082087c02d8f8d05060b64221407383c201a2037d1b321dd018e2f1808d12f901863748a48809b440c048401d804a0922006c00d01262db4006801d0099017e14d85a0809b1f0c4418b6a803b179c00e80930f8629044518b650b8e3e0c150808b0ce21ce434c802515760acc0f48079058d0076381809304360162006cb6d14820074026800d1d31016681c8082801b0cb426c800d16ce022c30885e10bbe2aec48e8b64809b2db40068b6a808708641cc401d9af225ec5b6801d046d00ee29989c6801b065457c9109148200345b28313062226ca006caf9001e20e401d85f5157629040068b47023201ac2838533062607a405c8c8f136605f47d1403b957601ac826805f16c900365208315119600348ec4037810e1ff2014c2c31ab631dc6b586bb1ac5004e2ef85d916fa17842dc82f1053200ea005c5e10bb20bd48fd834b001600a414e80130c2900a61a580f10b72010c2dc804d0bb20a9a009c4a9104d002e1a5800b0bbe17848fd81a712c606ac03980f10bb216e40148b7d006e004c021c2ab04de0c0a01bc03b072100a6005834b0bbe17848fd81a712c627fc0d580f100e6176403481e71cb600a401b80a7002602ac39b403781e2177c2da82ab23d238240de839f071a18540558ed3099a2522009c1ab014e3e8c24386830252010c64c400b8016123c30a400b8bb200dc00580130bbe17842ec80730002002c01b805900c207a4258400b8bbe178401b80590e9a177c2f08073006e01640308063000207a400540638bc2177c01b80590e9a290c2ef85e1006e01643a68a7880c317642ef8b7d00c2290c1df8a7e80c3177c2ec8b7d11760efc4f5405980e601644f1831314e50166000805911f20c4c485405983d226241898a16806f17642ef85b50b7200dc0268c16806f00dc2a1404f879a0aea022c5330e4500f60608d5c806704ac05585ee805f001c04b8018804b001c8be81c502ea15a415081910a32168a010c02512dd00260108b0b13aa364c0a9838f001100960108a52803f294425e401d83560112008ce8701d1003e1bc90e300220074035805d001e37fc00f80250be600bc0198b4900ca409436a8699157a2dbc2eb82b3058900ce00f8093006637fc007805d00d60074008801f004a17cc01782f300ca0acc2eb83e1026e00f40f4831305961a6c34f87c10e121e244d782891a660fec61d8b4c807b2a3c5a58cdb02321f4465440339bfe003c02e801d0022007c01285f3005e0194049805d003a00441798dff156a2adc0428941204900be17983e1148629145088811026e024c37482eb19b6159c52640258bee16d40088dff00ca00bc88180250ada13f46f090a3027e00f2017c00f00ca00440358dff0dfa37848dc90a3027e07f40314025802237fc8818697027e3f7c01e401f802215042b485f71f3616d40188d8f237202740f14011803e0044012801d027a102a008c01f002213d41b240119bfe01ac00f80250bee16d42ed8c330916023c87e83af04660042012c01f0916009427d8418804b007c2db85f709ee0d9200fc0251cb6009401784f9005e459c01285f70066106c2ff8dff0bb6440c00f81d9009e1a5c09f803d00c9013e2fb85db00ba073c2da8c33003a37fc77980650166145401e8143019e419c2ac8d3921e2098c5b7403d80d6003c1a4820a8067105c27d402f805e17dc2db85b51bcd00be012800f0be613bc01790531d0900be2a0802509de13dc00e8dff00ca02041bc801f03b2107447b8dd100c20e6c2ac82330a2a00f2012c065006600bc210841d0bfe0092017c01f03b200bc02e8dff0fa2013c019801d06f204f42c485410a2a08cc4168084809f007405a80b6806737fc007804f00de3b5c02c809b11ee106c2ff8f9b0be600ca02ccdff009e01640378ed7005e01ac20b860109e2159413a84f503e1026e035809f001d01666ff800f009e01bc76b802f003e076400e806b0bb614fc2fb83e10066016403188510f62342c61a82051a6901be1bc9106809f013c1bc809a809f003c76b806b0ee217cc02e8dff0066080c1bc8ba2806723dc02784ed0b8100be4e2801f803e17fc00e848312361322012c5bb0a05007e00e801f004a16fc1fa8ddb09590096007801f00ba37fc533801d00d610645df841b024a0094091847d1f3e0f4434b802f075e3d542988202805f3e7c1a18fa707be37dc40e40258836106400e8dc300b217da00fcf3d177e468420d401d803a121c0d5802500de00bc00f8f3d03d6106a017c1ab001e0074243806b00ba37fc01740258356003c00e848700ba37fc0358025005f135c6b786010692121c1d783f906f2001c3b18d7f07ca03440ff802e804b06ac007801d090e0ebc02e8dff07f201ac1a283490c020de47d18efb004a00be10186971d0a13dc3b74025a20a0c1200fc01d090e1b7c0038bfc803b06ac6ff89ff06f237fc00e90d91db20e2c0178ba30712) (ReplayFast.packedGroup 6 0x94041809300620012009c5b51d99002e00585d91495002e2ec85e100162b9c00989588017002c2ec8027007a0c5444585d90f0e27c466485850bb227942dc8ddb02a60c4c03e8e6a807b17642f0803d001617642ef8b7d004e17842e185b91ec61e1c545803f178e25845cd8bd30a660f5c2488e6b08b2054c1458ddb165d00fe2b784db007e012e15987170e5e1c443829045051214da01fcadb15c208ac566403d8986004c1be400b812600c4002814f001606ca018c7dd0005004e0058012804f17643ca400b865a002a012c32d0016184200dc025003615a4003854100620064114800f053a11440e6860111e2009a018c00f068617e440585b50c02104427e402788222c6418140259656006c00c84c1000e03d200dc541004d00667b18003807a012c00e856d000613fc4ae801b00321e3c2dc85e30a4e0d641c28da701a2169411e820c8033000c00d804b0ada13fc00e8007039e009404180190062209401f807f15460c0a01fc2f1089e1e543ba8b7c806315b4025803109fe01fc4314019803a009401e8cd51102001c1f18b2b00310096025800312ba00f400e8007004a00fc1ae8b1b003300640d9403f866a0ad4786856d0096257427f801d000e139401f830902ba06d4151824704a500fe025856d00fe13fa012c2b5009615b400184ff00fe0c0a00dc04b03ae006c0fe82b507d5006e2b6804b006225740eb801b1faa1f94181886306b21e1200dc04b0ada00c44ae81d71e1a0562001c03f0b7a000c181822109ba13842da85bb009600740e9801b004a071c550401b803a020c00d816300d1011e02e8495171500fe2de8003060a31ac2da803d0096001c0ae80c323020062001c01d0006001c83540038b7a13742da85cd09ba16f463585b5009600742b685a1054609c419980551542000a01ec04b0ada00f42de85b518d6018a01ec0470096001c2b6804f067600f4306803f095d00f600e9039010615b4025895d09fe4154307803d1b5e167a027c04b0ada017c30a91fb0ada012c27f80071236013c03f8306809f013c2cf40638b42184440b860e808f012c81c849d003a282c023404b8a823d8c0379039009614ec881801d05e2020c031406f86ea007400381b280971504037804b20720062037c541003a0bc42b680070a7601bc0ff91070e8901be03485410a76018e035800116fa07a4562404b80d21504012d17f003b0094779804b003a0dd42b686010e5a150400382a1091a03cc17a873080a70214508404b800e1cb42d4856d093a146200ec09d065a0072008c22f002101260418f63176100fe5f1860e807b177c2ec8b7d0bc20bc48818048800b001c2758005007a44a44b5403d800a3e3430e82c909be203c0258e7511420e6a002c2c909be00f4407813105aa001201ecf8d0c3a254c002c03d000e13ac002403da05e220c003844e800b001c81c902f11060bc416488a31b2a00047c68fa5000a2df43ca803c800b40bc441800700ee1e54164902f1146001c81c8d951f1a3e942f382f1000235746b885110009005e00b8313003d00a6704869707fd007e26e85e3056a170400f803f1e1a00a41d6403f8bc600fc2f382f900c5007e2f18011007e005c05584dd056a17041f680330e761b5c00f899b16521fe201fc03f0119004626e85e3056a17042b680110a763e42014c1df014100462f184dd056a3c3476680730ada02ac2e083ed002e141c2f380691e5a077c1fe801104860174014844f07c20c3402986031ec22f640068a6d15f5014e02e8515095a35f46c38c7904ce10b2014c0330e761bac02987bb0052054c1868af315f22bfc9068af480b312243dd4053a2fa1804087831e805312240c091951b8100462f184dd056a3c34766807300d2077c1fe82b71e5a15b42e08f911f820c240cd810f1b320d8c00882af00a6094a008c8e7056a0c0c5918fc11e1a178c75a83330a5a028c00882d105ba00a44fd8093078e2d0a01fc2b5038a0c9c03a401f861a005e02c9203003e29344b680171ec6291a00bc5c500de0204048848700f2024c02c806900661ce46ce873b0e1e04ac8d78faf130e123c18c827b12da077c043902307ea250c23c8325002e086401f825280df01e40498059003e020403480330e72367409584f70aca15b40558a4700de25b452691af163a123c143856114590246040809107ee139a048d1f1148601e4049801f010201a401987430dfe02544508090812b137401987430dfe020400f8079012647c452180e1012329ec047ca430dd212f203cc01f09ba020403485e30256001c2b4853b1ede290c8f8882500621e3c0708a7b095a362c6b982cd0819016604084dd00b2024c2b4853b063a075c4128031203e2f7202cc08100b2121c7d1808100d201642438eeb09ba02040348697204201e402c85e30a4a07dc714832507d2155c2df81ab086901e62f182f680b3290c37491f100661d0c37f84bd0102290c00f85e714f6115c090401fa212007c0628092803f178c02c8a4323e2007a02cc5e300f20162040c08f018a024c047808114860b042f1801f80661d0c37f83370dd2007a047c03301020b045218a4d0e861bfc8ab805c810304ac0038081011e0c6404a881300d213dc04b8091015e0b440314097812e024a04ac0070102023c4098093063204ac04a8097948e454c526409589ba)) (q (ReplayFast.packedGroup 6 0x422c449400d8012001418680211161002e0038600801300040048ceb000601b4004c00b0006003c003800906ca1142005c003000e00da004c7ad0003002400e8a9500d600342bb80090016000c0168a0d0032003c2838007009a07a400085f50036024c2998d3c80171eec004c0090026141c00a8019003a00340018093046601ac00582ed002e0c3400980030a0e007400680150466024c00582ed000e380484580248017000c0038e0101260f846b5800b061a00b40084013800e380400f801d0012024c0068021002600941b28027167a2cdc59c8a3b1666136c24983f1004645e2013c003001e10c400a801d0a0e08cc049800d004e2d9c5b884931ffe0b9a013c09309b6009c5b1808900d5009e26d89f300f6290c5a4871107e22962012caff15f22bec4f98af28027004c0064021800e422a00fc01d0012024c006800715822ad47008abd13e6422c55d400d802a2c1400f8015003a2e1426d80070006422c526800d005a0d947008ac716a62ddc1f891c30daa3d7c032401f802a014200ecf63003300644b68015149a000c003801b012615cc035803b11be1c848458e011b3a29044fa8a42803325f4001800f003201742268431002a006c0498313137e26d411882ea80330c4c001800f000e114470082ac802b40e4012897d004a000c00d80930c0601ac00c849d001a3d8c56e801515e624f457f40158006006c04980150c41006601287ba802f28942b9872705160c647ab82b5008a291a009c31b0b5e01aa008caf307ae2bea003c5ff000e3e8c4be40078ada001c0088565234500460038565148d002600d8002800f17fc7d18545153900160168003800615940028f630005001600480070b8a0014001897d005e15ac0498011062626d400989b30926005c1188462802f001400180090ad61ffa009d08b00090046002908b000e00144be8003001200bc2b591f11bfa1d0c37f8a4301262904249808e800f000c0038f6312f9001e0018025149a0c4c7b189be800b000c7b188de8007002417280071006000c5b88a47061a2bfc012801d170a024c59e8e6107ae1d043a186270dfe163c0028605235612f2002c7a700b9000e00187bb004a014400480071006000c3dd801d01260b9473087410c4e47dc00283150015001600e8093119a47f446240038012001c401856d0006006404187e300661d0431380050026005a002c06903c2077c2b6822f000a004427082bc8033002400388030006024c03580250026005c392873d00663a0402940178012001c401800301262ddc5a183d700d20784172858f0466017405580170b921f2c231800d091e031a009c009000e200c001809300d2078417285711c0e123c191400b80c2290a003c0070016275c4be400b8ada380400487bb112600948de8a4d14823ecc2e289c922c20192003c0070126002417283150626004c00f856d0032002c02991bd0b9617ac39d870f1c02235c46288cb130e15c46d2827b0085007e4eb88b880330024019873b0e1e0c541898013000e024c2b6835f0f7600948de8fc111ae231446582190ae23692009c8d106be26e2008c073000a1784034801f03be150c3fb8825164100265259149149607bc525800917063d8c5d7400980262dd400880930a8a053c2b68b41003200245b5833f13e641145c5910b16f900260098545029e00440498009230a447c891836d171500660098545029e2dd400880930e2a1c4c3788755003200247ec9185158a2e2c02389968033004c5ba8b410a8a00440498b6b067e27cc5c58365151a119a009ca6b06be26f2008c019002200bc46f401180323322004c0090b7e1fb40b08d43008206a40384009811600440d18a4b0fda05842428ddb1f1e002440e4011803a457a004cb8b1706024c2b8848f00ba173c30387510e1e1d4c2df83ed00122df426d920914b2086456283031f8201ac18c8727160500262b68b8b1706024c2b8848f00ba173c30387550c4e16fc2dd85b700d600241e9864d21da14bc2c8827b05162c0c00883051e7a11c470084ac80230c9c02b40098b7e399c8de8eb4800b001481c800a800b009436280050016002481780691c121a5c008848502c2377c0f680348023009400280090bce0bc4005853100020a0c0dd886b03d221ea004cf63001500160048b230faa0a7c5ec800509be29dc014806880130024012841f004a179c00880a48013004c005856b0011004e19b80050c21002600480250bce00aa004c0250d8a002a002c009000a159470080250d8a00262f080090017009404140098012001400380928013002400285d90016291c502835f11d5002e2ec800500b6002454585df16fa17842e1800b14422a1452e893d1225002e26d805b0096264c1af84c28013001402d85d91516177c5be80070b7208bc1898a8500ce291c26d8a5d04ba054c6ed8cc8800b002c01280050bc20122002c5c3004e002c01280050bda17840048013007a020c189830d077e00fa009c5c3004a17b452186c9002500262e180270016009400285ed0bc200240108a42802717840418a27061e004c4b7402181061b245138269061e0082004c00b0b86009c01280050bda1cec37586d70bc2020c0188407023600f4186831300121b2401fcf631341002658688b30012266201ecb1f061a1b24584403187de0172002c00b0bc2) (ReplayFast.packedGroup 2 0x500060024007844d0002001c00580390f59002e00280071c010026002805900150016004800706ca0012004c00d001200040088b6f148a2d2c5b2806501323d7c36b86fb20723e5c5bf4011800611441bc400d801a059c002c7bb000a0022006c007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28695 : (runProg 6 (evenMask 217) (s28695,get4 s28695 0) p28695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h107 h114 h119 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4776 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5304,Z969,Z969⟩,⟨Z2136,Z6793,Z2136,Z2136⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4927,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1193,(R Z5393 u90 90),Z1193,Z1193⟩,⟨(R u126 Z2377 126),Z7050,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),(R (R Z5073 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1490 93),(R (R Z5595 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7521 u119 119),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3763⟩,⟨⟨(R Z703 u94 94),(R Z5207 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,(R (R Z5702 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2850,Z7830,Z2850,Z2850⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4803 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1051 93),(R Z5325 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2188 u122 122),Z6837,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3326⟩,⟨⟨Z285,(R Z4948 u90 90),Z285,Z285⟩,⟨Z1223,(R Z5416 u90 90),Z1223,Z1223⟩,⟨Z2423,Z7146,Z2423,Z2423⟩,Z3579⟩,⟨⟨Z473,(R (R (R Z5128 u36 36) u84 84) u100 100),Z473,Z473⟩,⟨(R Z1577 u29 29),Z5625,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2659,(R Z7590 u28 28),Z2659,Z2659⟩,Z3826⟩,⟨⟨(R u71 Z749 71),Z5240,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1922 u102 102),(R Z5758 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2926 u119 119) u128 128),(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1106,Z1106⟩,⟨Z2255,Z6885,Z2255,Z2255⟩,Z3376⟩,⟨⟨(R u71 Z324 71),Z4989,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5450 u36 36) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7223,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5149 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R (R (R Z5661 u36 36) u100 100) u102 102),Z1606,Z1606⟩,⟨(R u114 Z2703 114),(R Z7648 u28 28),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5258 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),(R Z5794 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4482 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6909,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R u7 Z344 7),(R Z5024 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7288,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3722⟩,⟨⟨(R u93 Z635 93),(R Z5188 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1698 65),(R (R (R Z5679 u36 36) u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7752 u28 28),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R (R (R Z4002 u36 36) u76 76) u100 100)⟩,⟨⟨(R u114 Z909 114),(R Z5278 u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6725,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u121 Z3057 121),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4782 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z5310,Z976,Z976⟩,⟨(R (R Z2161 u46 46) u58 58),Z6802,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4933,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,(R Z5398 u90 90),Z1198,Z1198⟩,⟨(R u126 Z2390 126),Z7096,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3525⟩,⟨⟨(R u65 Z427 65),(R (R Z5078 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5599 u102 102) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2619,Z7536,Z2619,Z2619⟩,Z3789⟩,⟨⟨(R u7 Z720 7),(R Z5213 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5706 u36 36) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2885,(R Z7845 u119 119),Z2885,Z2885⟩,(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4812 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1064 93),(R Z5342 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2204,(R Z6846 u28 28),Z2204,Z2204⟩,Z3337⟩,⟨⟨(R Z295 u102 102),(R (R Z4954 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1230 u84 84),Z5433,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2441,Z7163,Z2441,Z2441⟩,Z3613⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5133 u36 36) u84 84) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),Z5634,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2663,(R Z7594 u28 28),Z2663,Z2663⟩,Z3830⟩,⟨⟨(R u80 Z798 80),Z5245,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,(R u57 Z2939 57),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4857 u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1115,Z1115⟩,⟨(R Z2266 u36 36),Z6890,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3384⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z5460 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2484 80),Z7243,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3672⟩,⟨⟨Z550,(R Z5156 u84 84),Z550,Z550⟩,⟨(R u80 Z1649 80),(R (R Z5665 u36 36) u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2732,Z7715,Z2732,Z2732⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R Z5264 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),Z5818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57),(R (R Z4495 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4897 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5379 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2323,(R Z6961 u28 28),Z2323,Z2323⟩,Z3441⟩,⟨⟨(R u71 Z364 71),Z5048,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,Z5493,Z1392,Z1392⟩,⟨(R u121 Z2548 121),(R Z7359 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨Z657,(R Z5193 u90 90),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5684 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7759 u28 28),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R Z4058 u90 90)⟩,⟨⟨Z926,Z5285,Z926,Z926⟩,⟨(R Z2081 u100 100),Z6735,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3092 u58 58) u64 64),(R (R (R Z4739 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,(R (R (R Z5315 u36 36) u90 90) u100 100),Z983,Z983⟩,⟨Z2173,(R Z6808 u28 28),Z2173,Z2173⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4939 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,(R Z5402 u90 90),Z1205,Z1205⟩,⟨Z2402,Z7124,Z2402,Z2402⟩,Z3550⟩,⟨⟨Z436,(R (R Z5085 u84 84) u90 90),Z436,Z436⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5609,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2632,(R Z7566 u119 119),Z2632,Z2632⟩,Z3805⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5219,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1879,(R (R Z5717 u102 102) u107 107),Z1879,Z1879⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4834 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5347 u90 90),Z1077,Z1077⟩,⟨Z2242,Z6866,Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u7 Z314 7),(R (R Z4979 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1234 u84 84),Z5439,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2450 u107 107),(R Z7178 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3635⟩,⟨⟨Z493,(R (R (R Z5137 u36 36) u84 84) u100 100),Z493,Z493⟩,⟨Z1588,Z5649,Z1588,Z1588⟩,⟨Z2671,Z7615,Z2671,Z2671⟩,Z3837⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5773,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2947 57),(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4868 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6894,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3390⟩,⟨⟨(R u71 Z332 71),(R (R Z4998 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5464 u107 107),Z1372,Z1372⟩,⟨(R u80 Z2493 80),(R (R Z7256 u28 28) u119 119),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3694⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5170 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1666 1),(R (R Z5670 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7732 u119 119),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),Z5269,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),Z5832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3031 57),(R (R Z4510 u36 36) u100 100)⟩⟩,⟨⟨⟨Z153,(R Z4911 u84 84),Z153,Z153⟩,⟨(R u71 Z1161 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,Z3449⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5507,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u114 Z2592 114),Z7497,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3739⟩,⟨⟨(R u80 Z679 80),(R Z5198 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5689 u36 36) u100 100),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2827,(R (R Z7765 u28 28) u119 119),Z2827,Z2827⟩,Z4116⟩,⟨⟨Z941,Z5290,Z941,Z941⟩,⟨(R u57 Z2089 57),Z6746,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3105,(R (R Z4755 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4795 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5320 u90 90),Z1023,Z1023⟩,⟨(R Z2183 u122 122),(R Z6817 u119 119),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3318⟩,⟨⟨Z267,(R (R Z4943 u90 90) u107 107),Z267,Z267⟩,⟨Z1210,(R Z5412 u90 90),Z1210,Z1210⟩,⟨Z2411,(R Z7133 u28 28),Z2411,Z2411⟩,Z3572⟩,⟨⟨Z456,(R (R (R Z5115 u36 36) u84 84) u100 100),Z456,Z456⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨Z2647,Z7584,Z2647,Z2647⟩,Z3821⟩,⟨⟨(R u71 Z742 71),(R Z5236 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,(R Z5731 u102 102),Z1914,Z1914⟩,Z2917,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R Z5351 u90 90),Z1088,Z1088⟩,⟨Z2248,Z6879,Z2248,Z2248⟩,Z3359⟩,⟨⟨(R u71 Z319 71),Z4983,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R Z7217 u28 28),Z2454,Z2454⟩,Z3647⟩,⟨⟨Z514,(R (R Z5144 u84 84) u102 102),Z514,Z514⟩,⟨(R u93 Z1594 93),(R (R (R Z5656 u36 36) u100 100) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2691 u36 36),Z7630,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3858⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5254 u36 36) u100 100),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u7 Z1986 7),Z5783,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121),(R (R (R Z4477 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z5369 u90 90) u102 102),Z1129,Z1129⟩,⟨(R (R Z2294 u76 76) u100 100),Z6898,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R Z5002 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,Z5472,Z1378,Z1378⟩,⟨Z2507,Z7278,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R Z625 u29 29),(R Z5176 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1689 65),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z7744 u28 28),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z3886⟩,⟨⟨Z859,Z5274,Z859,Z859⟩,⟨(R Z2052 u36 36),Z5848,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3045 121),(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4921 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1172 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u125 125),Z7031,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R (R Z5064 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5590 u36 36) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u114 Z2602 114),(R Z7512 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3758⟩,⟨⟨Z687,(R Z5203 u90 90),Z687,Z687⟩,⟨Z1765,(R (R Z5698 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2839,Z7779,Z2839,Z2839⟩,(R (R (R Z4142 u36 36) u84 84) u100 100)⟩,⟨⟨(R Z964 u84 84),Z5295,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3119 u122 122) u128 128),(R Z4771 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4777 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5307,Z971,Z971⟩,⟨Z2151,Z6795,Z2151,Z2151⟩,Z3211⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4928 u107 107),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1194,(R Z5394 u90 90),Z1194,Z1194⟩,⟨(R u126 Z2380 126),Z7051,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R Z5075 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5596 u36 36) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7527 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3784⟩,⟨⟨Z705,Z5209,Z705,Z705⟩,⟨Z1803,(R (R Z5703 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2851,(R Z7831 u119 119),Z2851,Z2851⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4804 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z5326 u90 90),Z1053,Z1053⟩,⟨Z2194,(R Z6838 u119 119),Z2194,Z2194⟩,Z3328⟩,⟨⟨Z287,(R Z4950 u90 90),Z287,Z287⟩,⟨Z1224,(R Z5417 u90 90),Z1224,Z1224⟩,⟨Z2429,Z7147,Z2429,Z2429⟩,Z3609⟩,⟨⟨Z484,(R (R (R (R Z5129 u36 36) u84 84) u100 100) u107 107),Z484,Z484⟩,⟨Z1578,Z5627,Z1578,Z1578⟩,⟨(R Z2660 u119 119),(R Z7591 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3827⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1923,(R Z5759 u107 107),Z1923,Z1923⟩,(R (R Z2928 u119 119) u128 128),(R Z4325 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1108,Z1108⟩,⟨Z2258,Z6887,Z2258,Z2258⟩,Z3378⟩,⟨⟨(R u71 Z325 71),Z4990,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5451 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7224,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5150 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1637,(R (R (R Z5662 u36 36) u100 100) u102 102),Z1637,Z1637⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7649 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3863⟩,⟨⟨(R u1 Z825 1),(R Z5260 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1995 7),(R Z5797 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018,(R (R Z4484 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4888 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5375 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6911,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),Z5031,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5490,Z1389,Z1389⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7291 u119 119),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3725⟩,⟨⟨(R u93 Z644 93),(R Z5189 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1700 65),(R (R Z5680 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2800 126),(R (R Z7753 u28 28) u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5280 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6726,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u121 Z3059 121),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4783 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z977,Z5311,Z977,Z977⟩,⟨(R (R Z2162 u46 46) u58 58),Z6804,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,(R Z5399 u90 90),Z1200,Z1200⟩,⟨(R u126 Z2393 126),(R Z7097 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5600 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2620,Z7558,Z2620,Z2620⟩,Z3799⟩,⟨⟨(R u7 Z722 7),Z5214,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5707 u36 36) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2888,Z7849,Z2888,Z2888⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4826 u36 36) u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1067 93),(R (R Z5343 u90 90) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2207,Z6853,Z2207,Z2207⟩,Z3339⟩,⟨⟨(R Z296 u102 102),Z4956,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1231 u84 84),(R Z5434 u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2443,Z7167,Z2443,Z2443⟩,Z3620⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5134 u36 36) u84 84) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),Z5636,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2664 u119 119),(R Z7595 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3831⟩,⟨⟨(R u80 Z800 80),Z5246,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,(R u57 Z2940 57),Z4337⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4863 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1118,Z1118⟩,⟨(R Z2267 u36 36),(R Z6891 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3385⟩,⟨⟨(R u71 Z329 71),(R (R Z4994 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z5461 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2485,Z7244,Z2485,Z2485⟩,Z3689⟩,⟨⟨Z555,(R (R Z5158 u84 84) u107 107),Z555,Z555⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5667 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2735,Z7723,Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5265 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),Z5819,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57),(R (R Z4500 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2328,Z6978,Z2328,Z2328⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5052,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z7490,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩,⟨⟨(R u30 Z658 30),(R Z5195 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1706,(R (R Z5685 u36 36) u100 100),Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R (R Z7762 u28 28) u119 119),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4070⟩,⟨⟨Z935,Z5287,Z935,Z935⟩,⟨(R (R Z2082 u100 100) u102 102),Z6737,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,(R (R Z5316 u90 90) u102 102),Z986,Z986⟩,⟨Z2175,Z6811,Z2175,Z2175⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R Z5409 u90 90),Z1206,Z1206⟩,⟨Z2404,Z7126,Z2404,Z2404⟩,Z3551⟩,⟨⟨Z440,(R (R Z5086 u84 84) u90 90),Z440,Z440⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5610,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2635,(R Z7568 u28 28),Z2635,Z2635⟩,Z3806⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5220,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1893,(R Z5727 u102 102),Z1893,Z1893⟩,(R (R Z2902 u54 54) u64 64),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1078 30),(R Z5348 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2243,Z6869,Z2243,Z2243⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R Z4980 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z5440,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2451,Z7202,Z2451,Z2451⟩,Z3642⟩,⟨⟨Z499,(R (R Z5138 u84 84) u102 102),Z499,Z499⟩,⟨(R u93 Z1590 93),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2673,Z7623,Z2673,Z2673⟩,Z3840⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5250 u36 36) u100 100),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4462⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4869 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),(R (R Z5365 u90 90) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6895,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3412⟩,⟨⟨(R u71 Z333 71),(R (R Z4999 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,Z5469,Z1373,Z1373⟩,⟨(R u80 Z2495 80),Z7266,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3696⟩,⟨⟨Z599,(R Z5171 u84 84),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z5671 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7737 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57),(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z158,(R Z4914 u84 84),Z158,Z158⟩,⟨(R u71 Z1163 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,(R Z6996 u28 28),Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5587 u36 36) u100 100) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u114 Z2596 114),Z7499,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3750⟩,⟨⟨(R u80 Z680 80),(R (R Z5199 u90 90) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u114 Z1746 114),(R (R Z5690 u36 36) u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2830,(R Z7766 u28 28),Z2830,Z2830⟩,Z4118⟩,⟨⟨Z942,Z5291,Z942,Z942⟩,⟨(R u57 Z2095 57),Z6750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3106,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4797 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u29 29),(R Z5322 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2185 u122 122),(R Z6829 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3319⟩,⟨⟨Z268,(R Z4944 u90 90),Z268,Z268⟩,⟨Z1212,(R Z5413 u90 90),Z1212,Z1212⟩,⟨Z2413,(R Z7134 u28 28),Z2413,Z2413⟩,Z3574⟩,⟨⟨Z459,(R Z5117 u84 84),Z459,Z459⟩,⟨Z1560,Z5616,Z1560,Z1560⟩,⟨Z2648,Z7586,Z2648,Z2648⟩,Z3823⟩,⟨⟨(R u71 Z745 71),Z5237,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1919 u102 102),(R Z5748 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2920,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1090 30),(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2249,(R Z6882 u119 119),Z2249,Z2249⟩,Z3372⟩,⟨⟨(R u71 Z320 71),Z4984,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5446 u36 36) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2459,Z7219,Z2459,Z2459⟩,Z3649⟩,⟨⟨Z515,(R (R Z5145 u84 84) u102 102),Z515,Z515⟩,⟨(R u93 Z1595 93),(R (R (R Z5658 u36 36) u100 100) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u114 Z2693 114),(R Z7631 u119 119),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3859⟩,⟨⟨Z811,(R (R Z5255 u36 36) u100 100),Z811,Z811⟩,⟨(R u7 Z1987 7),Z5785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4878 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z5370 u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R Z5007 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R u57 Z2518 57),Z7283,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R u93 Z628 93),(R Z5185 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1692 65),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2767 u119 119) u125 125),(R (R Z7747 u28 28) u119 119),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z864,Z5275,Z864,Z864⟩,⟨(R Z2053 u36 36),Z5868,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3046 121),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4922,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1182,(R (R Z5389 u90 90) u107 107),Z1182,Z1182⟩,⟨(R Z2345 u125 125),Z7040,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5066 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1484 93),(R (R Z5591 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u114 Z2605 114),Z7515,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3759⟩,⟨⟨(R u80 Z689 80),(R Z5204 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1787 u36 36),(R (R Z5699 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2847,(R Z7795 u119 119),Z2847,Z2847⟩,(R (R (R Z4144 u36 36) u84 84) u100 100)⟩,⟨⟨(R Z966 u84 84),Z5296,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),Z6760,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3120 u122 122) u128 128),(R (R (R Z4772 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4779 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z5308,Z973,Z973⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6796 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4929,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1195,(R Z5395 u90 90),Z1195,Z1195⟩,⟨(R u126 Z2384 126),Z7082,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5597 u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7528 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3786⟩,⟨⟨(R u7 Z716 7),(R (R Z5210 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5704 u36 36) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2878,Z7833,Z2878,Z2878⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4806 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,Z3333⟩,⟨⟨Z290,(R Z4951 u90 90),Z290,Z290⟩,⟨Z1228,(R (R Z5431 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2430,Z7155,Z2430,Z2430⟩,Z3610⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5130 u36 36) u84 84) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),Z5628,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2661 u119 119),(R Z7592 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3828⟩,⟨⟨(R u80 Z787 80),Z5243,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1925,(R Z5760 u107 107),Z1925,Z1925⟩,(R (R Z2929 u119 119) u128 128),(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1112,Z1112⟩,⟨Z2261,Z6888,Z2261,Z2261⟩,Z3380⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4991 u36 36) u100 100) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R (R Z5452 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2481,Z7225,Z2481,Z2481⟩,Z3670⟩,⟨⟨(R Z545 u107 107),(R Z5153 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u80 Z1638 80),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2719,(R Z7693 u28 28),Z2719,Z2719⟩,Z3864⟩,⟨⟨(R u1 Z827 1),(R Z5261 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),(R Z5810 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3019 57),(R (R Z4486 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4894 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5377 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6912,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3433⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5037,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1390,Z5491,Z1390,Z1390⟩,⟨(R u121 Z2544 121),(R Z7322 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3729⟩,⟨⟨Z647,(R Z5191 u84 84),Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z5682 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7754 u28 28),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R Z4042 u76 76)⟩,⟨⟨Z917,(R Z5283 u107 107),Z917,Z917⟩,⟨(R (R Z2079 u100 100) u102 102),Z6731,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z3069 u107 107),Z4730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4784 u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,Z5312,Z980,Z980⟩,⟨Z2164,(R Z6805 u119 119),Z2164,Z2164⟩,Z3256⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4936,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1201,(R Z5400 u90 90),Z1201,Z1201⟩,⟨(R Z2396 u102 102),Z7103,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3546⟩,⟨⟨(R u65 Z430 65),(R (R Z5080 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5601 u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2623,Z7561,Z2623,Z2623⟩,Z3801⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),(R Z5712 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2897,(R Z7850 u119 119),Z2897,Z2897⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4829 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R Z5344 u90 90),Z1072,Z1072⟩,⟨Z2210,Z6857,Z2210,Z2210⟩,Z3341⟩,⟨⟨(R Z297 u102 102),Z4964,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1232,Z5435,Z1232,Z1232⟩,⟨(R Z2448 u107 107),Z7168,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3632⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5135 u36 36) u84 84) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1583 93),Z5645,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2665 u119 119),(R (R Z7596 u28 28) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3833⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5247 u36 36) u100 100) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5771,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2945 57),Z4358⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4866 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1121,Z1121⟩,⟨Z2280,Z6892,Z2280,Z2280⟩,Z3386⟩,⟨⟨(R u71 Z330 71),(R (R Z4995 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5462 u102 102),Z1369,Z1369⟩,⟨(R u80 Z2487 80),(R Z7253 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3690⟩,⟨⟨Z561,(R Z5167 u84 84),Z561,Z561⟩,⟨Z1659,(R (R Z5668 u36 36) u100 100),Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),Z7727,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R Z5266 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),Z5829,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3029 57),(R (R Z4504 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5381 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2330,Z6988,Z2330,Z2330⟩,Z3445⟩,⟨⟨(R u71 Z366 71),Z5053,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,Z5503,Z1427,Z1427⟩,⟨(R u114 Z2589 114),(R Z7491 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3737⟩,⟨⟨(R u30 Z660 30),(R (R (R Z5196 u36 36) u90 90) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1712,(R (R Z5686 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7763 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨Z938,Z5288,Z938,Z938⟩,⟨Z2083,(R Z6738 u28 28),Z2083,Z2083⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4792 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5317 u90 90),Z989,Z989⟩,⟨Z2177,Z6814,Z2177,Z2177⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4941 u90 90) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,(R Z5410 u90 90),Z1207,Z1207⟩,⟨Z2407,(R Z7128 u28 28),Z2407,Z2407⟩,Z3564⟩,⟨⟨Z452,(R (R Z5087 u84 84) u90 90),Z452,Z452⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5612,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2642,(R Z7578 u28 28),Z2642,Z2642⟩,Z3808⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5221,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1894,(R Z5728 u102 102),Z1894,Z1894⟩,(R (R Z2904 u54 54) u64 64),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5349 u90 90),Z1079,Z1079⟩,⟨Z2245,Z6875,Z2245,Z2245⟩,Z3355⟩,⟨⟨(R u7 Z317 7),Z4981,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2452 u107 107),Z7204,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3644⟩,⟨⟨Z500,(R (R Z5140 u84 84) u102 102),Z500,Z500⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2675,Z7624,Z2675,Z2675⟩,Z3841⟩,⟨⟨(R u80 Z808 80),(R (R Z5251 u36 36) u100 100),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u7 Z1981 7),Z5780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121),Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4871 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R (R Z5366 u90 90) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6896,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3413⟩,⟨⟨Z334,(R (R Z5000 u36 36) u100 100),Z334,Z334⟩,⟨Z1375,Z5470,Z1375,Z1375⟩,⟨(R u80 Z2498 80),Z7267,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3707⟩,⟨⟨(R Z620 u29 29),(R Z5174 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1674 1),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2755,(R Z7742 u28 28),Z2755,Z2755⟩,Z3884⟩,⟨⟨(R u65 Z854 65),Z5272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,Z5836,Z2030,Z2030⟩,(R u57 Z3033 57),(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z162,(R Z4918 u84 84),Z162,Z162⟩,⟨(R u71 Z1167 71),(R (R Z5386 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,(R Z6997 u28 28),Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u71 Z370 71),(R (R Z5062 u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5588 u36 36) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u114 Z2598 114),(R Z7500 u119 119),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3752⟩,⟨⟨(R u80 Z682 80),(R Z5200 u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u114 Z1758 114),(R (R Z5691 u36 36) u100 100),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2832,(R (R Z7767 u28 28) u119 119),Z2832,Z2832⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z943,Z5293,Z943,Z943⟩,⟨(R u121 Z2115 121),Z6751,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3117,(R (R Z4767 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4800 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5323 u90 90),Z1046,Z1046⟩,⟨(R Z2186 u122 122),Z6832,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3321⟩,⟨⟨Z269,(R Z4945 u90 90),Z269,Z269⟩,⟨Z1217,(R Z5414 u90 90),Z1217,Z1217⟩,⟨Z2418,(R (R Z7136 u28 28) u119 119),Z2418,Z2418⟩,Z3575⟩,⟨⟨Z461,(R Z5119 u84 84),Z461,Z461⟩,⟨Z1563,(R Z5617 u107 107),Z1563,Z1563⟩,⟨Z2649,(R Z7588 u28 28),Z2649,Z2649⟩,Z3824⟩,⟨⟨(R u71 Z746 71),(R Z5238 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1920 u102 102),(R Z5752 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2923,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1103,Z1103⟩,⟨Z2252,(R Z6883 u119 119),Z2252,Z2252⟩,Z3373⟩,⟨⟨(R u71 Z321 71),Z4986,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5447 u36 36) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7220,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3651⟩,⟨⟨Z519,(R (R Z5146 u84 84) u102 102),Z519,Z519⟩,⟨Z1597,(R (R (R Z5659 u36 36) u100 100) u102 102),Z1597,Z1597⟩,⟨(R u114 Z2694 114),(R Z7632 u119 119),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3860⟩,⟨⟨(R u1 Z814 1),(R (R Z5256 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),Z5787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121),(R (R (R Z4479 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨Z87,(R Z4880 u76 76),Z87,Z87⟩,⟨(R u7 Z1135 7),(R (R Z5371 u90 90) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2306,(R Z6900 u119 119),Z2306,Z2306⟩,Z3425⟩,⟨⟨(R u7 Z340 7),Z5016,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z5480 u107 107),Z1384,Z1384⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7286 u119 119),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3716⟩,⟨⟨(R u93 Z631 93),(R Z5186 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1694 65),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7750 u28 28),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,(R Z3990 u76 76)⟩,⟨⟨Z875,Z5276,Z875,Z875⟩,⟨(R Z2055 u36 36),Z6713,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z3048 121),Z4646⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4924,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1183,(R Z5390 u90 90),Z1183,Z1183⟩,⟨(R Z2346 u125 125),(R Z7043 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),(R Z5070 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1485 93),(R (R Z5593 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7518,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3760⟩,⟨⟨(R u80 Z691 80),(R Z5205 u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1788 u36 36),(R (R Z5700 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,Z7812,Z2848,Z2848⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5297,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2128 121),Z6761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3123 u122 122) u128 128),(R Z4774 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4781 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,Z5309,Z974,Z974⟩,⟨(R (R Z2159 u46 46) u58 58),Z6799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4932,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5396 u90 90),Z1197,Z1197⟩,⟨(R u126 Z2386 126),Z7084,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5598 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2613,(R Z7529 u28 28),Z2613,Z2613⟩,Z3787⟩,⟨⟨(R u7 Z719 7),(R Z5211 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u100 100),(R (R Z5705 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2884,Z7843,Z2884,Z2884⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4811 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1058 93),(R (R Z5341 u90 90) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2198,(R Z6845 u28 28),Z2198,Z2198⟩,Z3335⟩,⟨⟨Z294,Z4953,Z294,Z294⟩,⟨(R Z1229 u84 84),(R Z5432 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2435,Z7158,Z2435,Z2435⟩,Z3611⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5131 u36 36) u84 84) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1580 93),Z5633,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2662 u119 119),(R Z7593 u28 28),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3829⟩,⟨⟨(R u80 Z794 80),Z5244,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1928,Z5765,Z1928,Z1928⟩,(R Z2930 u128 128),Z4330⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4854 u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R (R Z5359 u36 36) u90 90) u100 100),Z1114,Z1114⟩,⟨(R Z2264 u36 36),Z6889,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3382⟩,⟨⟨(R u71 Z327 71),(R (R Z4992 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5453 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,(R Z7238 u28 28),Z2482,Z2482⟩,Z3671⟩,⟨⟨Z548,(R Z5154 u84 84),Z548,Z548⟩,⟨(R u80 Z1640 80),(R (R Z5664 u36 36) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2731,(R Z7695 u28 28),Z2731,Z2731⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5263 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z5812 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R (R Z4494 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4895 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5378 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6955,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3434⟩,⟨⟨(R u71 Z363 71),Z5038,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨(R u121 Z2547 121),(R Z7358 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩,⟨⟨Z652,(R Z5192 u84 84),Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5683 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2807 126),(R Z7755 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4046 u76 76)⟩,⟨⟨Z919,(R Z5284 u107 107),Z919,Z919⟩,⟨(R Z2080 u102 102),Z6734,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3071,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4786 u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5314 u90 90),Z982,Z982⟩,⟨Z2167,Z6807,Z2167,Z2167⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4937 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5401 u90 90),Z1203,Z1203⟩,⟨Z2401,Z7105,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u65 Z431 65),(R (R Z5081 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5608 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2630,Z7562,Z2630,Z2630⟩,Z3803⟩,⟨⟨(R u7 Z725 7),Z5218,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5714 u102 102),Z1871,Z1871⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7852 u119 119),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R (R Z4266 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4831 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5345 u90 90),Z1076,Z1076⟩,⟨Z2212,Z6858,Z2212,Z2212⟩,Z3351⟩,⟨⟨(R u7 Z304 7),Z4965,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1233 u84 84),Z5438,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2449 u107 107),(R Z7171 u119 119),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3633⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5136 u36 36) u84 84) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1586,Z5648,Z1586,Z1586⟩,⟨Z2666,Z7602,Z2666,Z2666⟩,Z3835⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5248 u36 36) u100 100),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5772,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2946 57),Z4362⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4867 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),(R (R Z5363 u90 90) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6893,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3388⟩,⟨⟨(R u71 Z331 71),(R (R Z4997 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z5463 u102 102),Z1370,Z1370⟩,⟨(R u80 Z2489 80),(R Z7254 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3691⟩,⟨⟨(R Z568 u16 16),(R Z5169 u84 84),(R Z568 u16 16),(R Z568 u16 16)⟩,⟨(R u1 Z1663 1),(R (R Z5669 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7728,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5267 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z5831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3030 57),(R (R Z4506 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4909 u36 36) u84 84) u100 100),Z141,Z141⟩,⟨(R u71 Z1158 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,(R Z6993 u28 28),Z2332,Z2332⟩,Z3446⟩,⟨⟨(R u71 Z367 71),(R (R Z5057 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5505,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u114 Z2590 114),Z7494,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3738⟩,⟨⟨(R u30 Z669 30),(R (R Z5197 u90 90) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1734 u36 36),(R (R Z5688 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2826,(R Z7764 u28 28),Z2826,Z2826⟩,(R Z4086 u107 107)⟩,⟨⟨Z940,Z5289,Z940,Z940⟩,⟨(R u57 Z2086 57),Z6744,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4794 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u28 28),(R (R Z5318 u90 90) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2180,Z6816,Z2180,Z2180⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨Z247,(R Z4942 u90 90),Z247,Z247⟩,⟨Z1208,(R Z5411 u90 90),Z1208,Z1208⟩,⟨Z2408,(R Z7130 u28 28),Z2408,Z2408⟩,Z3570⟩,⟨⟨Z453,(R (R (R Z5090 u36 36) u84 84) u100 100),Z453,Z453⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5613,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2643,Z7581,Z2643,Z2643⟩,Z3818⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5235 u36 36) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1897,(R Z5729 u102 102),Z1897,Z1897⟩,Z2916,(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4840 u36 36) u76 76) u100 100) u107 107),Z35,Z35⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨Z2246,Z6878,Z2246,Z2246⟩,Z3357⟩,⟨⟨(R u71 Z318 71),(R Z4982 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5444 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2453 u107 107),Z7216,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3645⟩,⟨⟨Z503,(R (R Z5141 u84 84) u102 102),Z503,Z503⟩,⟨(R u93 Z1592 93),(R (R (R Z5655 u36 36) u100 100) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2684,Z7627,Z2684,Z2684⟩,Z3854⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5253 u36 36) u100 100),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u7 Z1984 7),Z5782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4875 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),(R (R Z5368 u90 90) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6897,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z5001 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,Z5471,Z1376,Z1376⟩,⟨(R Z2501 u128 128),Z7273,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3708⟩,⟨⟨Z621,(R Z5175 u84 84),Z621,Z621⟩,⟨(R u1 Z1675 1),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2764,(R Z7743 u28 28),Z2764,Z2764⟩,Z3885⟩,⟨⟨(R u65 Z856 65),Z5273,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2044,Z5846,Z2044,Z2044⟩,(R u57 Z3034 57),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4919 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1169 71),(R (R Z5387 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2342 u125 125),(R (R Z7000 u28 28) u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩,⟨⟨Z387,(R Z5063 u84 84),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5589 u36 36) u100 100) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u114 Z2599 114),Z7508,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3756⟩,⟨⟨Z683,(R Z5201 u90 90),Z683,Z683⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5692 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2836,(R (R Z7768 u28 28) u119 119),Z2836,Z2836⟩,(R Z4131 u84 84)⟩,⟨⟨Z958,Z5294,Z958,Z958⟩,⟨(R u121 Z2117 121),Z6753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3118 u122 122) u128 128),(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4801 u36 36) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u29 29),(R Z5324 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2187 u122 122),Z6835,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3322⟩,⟨⟨Z270,(R Z4947 u90 90),Z270,Z270⟩,⟨Z1222,(R Z5415 u90 90),Z1222,Z1222⟩,⟨Z2422,Z7141,Z2422,Z2422⟩,Z3577⟩,⟨⟨Z462,(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),Z462,Z462⟩,⟨(R Z1574 u29 29),(R Z5618 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2655,(R Z7589 u28 28),Z2655,Z2655⟩,Z3825⟩,⟨⟨(R u71 Z748 71),Z5239,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1921 u102 102),(R Z5756 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z2925 u119 119) u128 128),Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4845 u36 36) u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R (R (R Z5354 u36 36) u90 90) u100 100) u107 107),Z1105,Z1105⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,Z3375⟩,⟨⟨(R u71 Z322 71),Z4987,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R (R Z5449 u36 36) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7222,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R Z540 u76 76),(R (R Z5148 u84 84) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1604,(R (R (R Z5660 u36 36) u100 100) u102 102),Z1604,Z1604⟩,⟨Z2697,Z7639,Z2697,Z2697⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R (R Z5257 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z5791 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121),(R (R (R Z4480 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5372 u90 90) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z6904,Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u7 Z341 7),Z5019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,Z5485,Z1386,Z1386⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7287,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3719⟩,⟨⟨Z632,(R Z5187 u84 84),Z632,Z632⟩,⟨(R u65 Z1695 65),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2770 u125 125),(R Z7751 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u114 Z897 114),(R Z5277 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2076,Z6723,Z2076,Z2076⟩,(R u121 Z3055 121),Z4670⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4925 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1189,(R Z5392 u90 90),Z1189,Z1189⟩,⟨(R Z2347 u125 125),Z7049,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3510⟩,⟨⟨(R u65 Z415 65),(R Z5071 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1487 93),(R (R Z5594 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7520,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3762⟩,⟨⟨(R u80 Z693 80),(R Z5206 u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1790 u36 36),(R (R Z5701 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2849,Z7827,Z2849,Z2849⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5303,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2131 u107 107),Z6762,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3207 126),(R (R Z4775 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28695 ok28695)
