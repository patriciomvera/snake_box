import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40374 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 7305766419586253045782) (lf 90117)) (node (lf 864779649745649808) (lf 125353654517856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907571875973) (lf 9150548930943806783542) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610177917086) (lf 7305604282303086018568) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 109960827576452) (lf 3408215) (lf 8191147090228696973344) (lf 109960827576452)) (node (lf 783720904639398026) (lf 1080969471201902616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698537163) (lf 12885688384) (lf 14698537163) (lf 14698537163)) (node (lf 7047274569) (lf 7969885227341442498568) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187981) (lf 100064886702104) (lf 1071957877524906022) (lf 1187981)) (node (lf 864788446912544912) (lf 1116978477548388380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 8855401042256591503444) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 7453232280287582666764) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194837147) (lf 1026920779927552054) (lf 972886378143219782) (lf 120407194837147)) (node (lf 106115691372719) (lf 864785692898099244) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287234073) (lf 87969184874516) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018097) (lf 87967909806100) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335429) (lf 3309873) (lf 7231844337501482516506) (lf 1335429)) (node (lf 15235113123) (lf 15436144742) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 900825483422728250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 6125057697579801018376) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 8191246169420499304480) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1035944469373550616) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8043735289215570313288) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040681643) (lf 765688905285664780) (lf 16040681643) (lf 16040681643))) (node (node (lf 945853788618670227) (lf 126453166161944) (lf 792726999885283370) (lf 945853788618670227)) (node (lf 12349489316) (lf 8412616103305648078876) (lf 12349489316) (lf 12349489316)) (node (lf 118761551708356) (lf 9150666041026793046100) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736280076) (lf 1138746) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197744825) (lf 9150503889449974857772) (lf 141300197744825) (lf 141300197744825)) (node (lf 52232909840411) (lf 122058139672670) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 118759604551700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 747682207518474266) (lf 1409392645)) (node (lf 6912663591) (lf 954848888546885656) (lf 6912663591) (lf 6912663591)) (node (lf 1646665) (lf 786490) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 747672311913824264) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 385041) (lf 3408241) (lf 765702103586127908) (lf 385041)) (node (lf 4228243499) (lf 1035953265466703896) (lf 4228243499) (lf 4228243499)) (node (lf 1695943) (lf 8855473093253559795784) (lf 1695943) (lf 1695943)) (node (lf 1941709) (lf 8191029985643268849676) (lf 1941709) (lf 1941709))) (node (node (lf 100615985488019) (lf 981870490002604060) (lf 8191327243009885143088) (lf 100615985488019)) (node (lf 135802102669463) (lf 963856088607408156) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 14630518874) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 8781650055176219508748) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 13422362635) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 125355869110316) (lf 6644359235) (lf 6644359235)) (node (lf 1810525) (lf 693629111150739464) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 6125012669280108625942) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3195211) (lf 6125057710773940551712) (lf 581639)) (node (lf 3288637449) (lf 900819985864507416) (lf 3288637449) (lf 3288637449)) (node (lf 13490512009) (lf 8855355995265201438784) (lf 13490512009) (lf 13490512009)) (node (lf 135805189808295) (lf 891813890416492552) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 3187075) (lf 7453250308979743342630) (lf 1433735)) (node (lf 4362477615) (lf 774704904257503260) (lf 4362477615) (lf 4362477615)) (node (lf 131955221430472) (lf 981896875395989580) (lf 131955221430472) (lf 131955221430472)) (node (lf 132507192058063) (lf 6272613637970259607564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48930482233365) (lf 981879282806915083) (lf 7969876249829001691198) (lf 48930482233365)) (node (lf 94905178124558541550665754) (lf 7084369473998944649260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 8855473108646722584676) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708208312) (lf 101165404733460) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 8191210140627843104918) (lf 117656804655190) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 900819987475267638) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 7305658333195195957270) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155655) (lf 3457321) (lf 7305793441184017317910) (lf 155655)) (node (lf 2617548835) (lf 786443) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1026920777310273590) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 693629116385280008) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 352267) (lf 3227993) (lf 891813892027105312) (lf 352267)) (node (lf 24741897609229) (lf 981894675969933336) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 126456722931776) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 7969903241739952013320) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 112159246352408) (lf 8191210143922015158310) (lf 11879587985)) (node (lf 1080969475564880016) (lf 7896071240443822080028) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1744981) (lf 1026937269984690260) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 6494019602851450667020) (lf 1007735) (lf 1007735))) (node (node (lf 8043492070650799079562) (lf 1116992772206690358) (lf 1071975465952804952) (lf 8043492070650799079562)) (node (lf 105565935550622) (lf 9150449846254446313516) (lf 105565935550622) (lf 105565935550622)) (node (lf 103972048106303450790821912) (lf 972865488697360416) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162371) (lf 765703198936973332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3522871) (lf 720660609754202138) (lf 1335431)) (node (lf 11611185315) (lf 16107233392) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 12885426234) (lf 118210990497987) (lf 118210990497987)) (node (lf 59930162520133) (lf 7010501413119470108680) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 112711552868493) (lf 3391845) (lf 8781623044573571514400) (lf 112711552868493)) (node (lf 130303739076749) (lf 117654187327512) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 116561655005256) (lf 14832738445) (lf 14832738445)) (node (lf 130857723052202) (lf 882782497342128140) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10182728842672787832836) (lf 1105944) (lf 972870984980430890) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 109961632350236) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1026938369496318038) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255098540210) (lf 7305793435686459179020) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 121506572230797) (lf 12886007872) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 9150539918246993887276) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610379350219) (lf 5903588682303826657288) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 999903577189629972) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7231889373497756303386) (lf 4630814725)) (node (lf 127005875364007) (lf 1035913683047514136) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 16643981370) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 7305676339897124077576) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647179) (lf 3539313) (lf 792723701350400036) (lf 647179)) (node (lf 7449600047) (lf 15435874328) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 131954818023496) (lf 14966972619) (lf 14966972619)) (node (lf 16175177901) (lf 6272586616372495335436) (lf 16175177901) (lf 16175177901))) (node (node (lf 819742003734659206) (lf 1035913685531148316) (lf 972881985465417790) (lf 819742003734659206)) (node (lf 135801968320663) (lf 9150566931048665137180) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 131956025983066) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028512710705334) (lf 738672804676943892) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375596055) (lf 13691314252) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 136350985551916) (lf 15235326147) (lf 15235326147)) (node (lf 6241869853) (lf 792708304429285384) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 8191048005539336503318) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3342667) (lf 828753601639006240) (lf 1630343)) (node (lf 1333122667527847972) (lf 12214255640) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 119310502109321) (lf 8486457142587358347328) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108012517094375590) (lf 7231979435594699227144) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 3416479) (lf 7010555472807673069606) (lf 1695919)) (node (lf 62126769446957) (lf 9150359765465805717532) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955221397648) (lf 1117004865827766348) (lf 131955221397648) (lf 131955221397648)) (node (lf 1080995317645164718) (lf 7305631306099873546252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10330573011789929414664) (lf 100064886734902) (lf 8191246185913173721150) (lf 10330573011789929414664)) (node (lf 4094124077) (lf 100067101294636) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769431) (lf 131956697071716) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007725) (lf 972862187813158932) (lf 1007725) (lf 1007725))) (node (node (lf 53328528777241) (lf 1035945571368353878) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 7822338321638029361206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034767) (lf 7010438362724686807048) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326235) (lf 828755799991205910) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 8191327228716233981974) (lf 548875)) (node (lf 11208532131) (lf 1080989264223535204) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 12214599734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3440987) (lf 101165808025632) (lf 1400971)) (node (lf 90671650296583557193433100) (lf 954875276826345496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 7822338331533634011208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098345) (lf 972852293282758664) (lf 8121098345) (lf 8121098345))) (node (node (lf 1543675923) (lf 117657073008664) (lf 882796793409601574) (lf 1543675923)) (node (lf 1499315) (lf 8486367050803601473564) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 14227865684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007715) (lf 7305676342096147333132) (lf 1007715) (lf 1007715))) (node (node (lf 1286173) (lf 12214255627) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8412616112101741101100) (lf 1581121) (lf 1581121)) (node (lf 136903762026697) (lf 101166881873968) (lf 136903762026697) (lf 136903762026697)) (node (lf 3285391) (lf 891803990382395412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3473723) (lf 7010501423015074758682) (lf 1597579)) (node (lf 15369347237) (lf 16644104312) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 13690830906) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678058756990325784612) (lf 738665112659066888) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112711552966797) (lf 3539301) (lf 6494001601647080685604) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 1117010363385823256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 8412697192288196706376) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 999876089398591500) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182981046451145187332) (lf 819740903148535836) (lf 7969849220534656024624) (lf 10182981046451145187332)) (node (lf 105015777091763) (lf 8486421093999130017820) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 9150611998930776129622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 891789699013197836) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 963880280480464968) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119024) (lf 119858310889516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122610245066907) (lf 6493884492663606050824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 108858631045140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 7453340374375221149722) (lf 11074117765)) (node (lf 1035927981531652230) (lf 864785690750451736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 8486403099391829803072) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 828759097586614280) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 3252619) (lf 8191210142822503530532) (lf 1187975)) (node (lf 16040468655) (lf 6715389547731715719196) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 954875277631717452) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 7231817308207136849932) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 10470088732) (lf 107764488405060) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 1080949679992864796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1117018059967332448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583256) (lf 101165136265236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819112095) (lf 981901276328181844) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 7379562420672666271798) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 891787497707831304) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 7010483406417541988374) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4899086345) (lf 3490125) (lf 8191102054232423186464) (lf 4899086345)) (node (lf 1400875) (lf 6442926104) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 963875879816708160) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 8191210127429340741640) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 3539325) (lf 792724800862027814) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 9150404801462079504412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171752) (lf 7010501415318493364236) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 32437673631771) (lf 918834388870463542) (lf 972881980096708670) (lf 32437673631771)) (node (lf 4094009373) (lf 94564442914860) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882073) (lf 136354877866086) (lf 66526426882073) (lf 66526426882073)) (node (lf 893021) (lf 765699900402040852) (lf 893021) (lf 893021))) (node (node (lf 53330676293657) (lf 14362435670) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 112162400469046) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 7969669054559328321544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 7969786155846221561878) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 6125039693076896153626) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 15301959780) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 126456051843126) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789635) (lf 7453205256490795139080) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217707533) (lf 3277151) (lf 7305793446681575456800) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 13690830872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480331) (lf 8486421118188385828936) (lf 15906480331) (lf 15906480331)) (node (lf 16040960203) (lf 693631310173995020) (lf 16040960203) (lf 16040960203))) (node (node (lf 12013723795) (lf 125353386082328) (lf 8191327237512327004198) (lf 12013723795)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 125358553464916) (lf 121510330785989) (lf 121510330785989)) (node (lf 679987) (lf 7010555458514021908492) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 119856096297018) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 918828888426643500) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1117012018962530504) (lf 972874284387729456) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3449251) (lf 855780690384781332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7010510430214329516058) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819740897712504856) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1117010363385823290) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 7010510420318724866056) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980976582794) (lf 3260783) (lf 8191102056431446442020) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 126450683084824) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8486529204579442917448) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 5903633720499123699724) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 900805696709787676) (lf 882802290967740464) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 954848889352650780) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 131955757547606) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 909804097522712588) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 109960491696200) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1116987273641721900) (lf 1597507) (lf 1597507)) (node (lf 999920078253867162) (lf 7969624018563054534664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 122052770775060) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3293511) (lf 882790196339834906) (lf 1105927)) (node (lf 7046750245) (lf 1026915279751708696) (lf 7046750245) (lf 7046750245)) (node (lf 13490512069) (lf 7896125303430559924288) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 8191147077034557440008) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 3449251) (lf 972867686445547556) (lf 1302667)) (node (lf 12819226791) (lf 7527046286976412385308) (lf 12819226791) (lf 12819226791)) (node (lf 16174915785) (lf 116561923440716) (lf 16174915785) (lf 16174915785)) (node (lf 1648378493358686254) (lf 8191048000041778364428) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 18143619768329) (lf 94567328596012) (lf 111063023288394) (lf 18143619768329)) (node (lf 16711688377) (lf 126454307012636) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061472918) (lf 15435874400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 999881586956746772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 105565330604086) (lf 46734143692867) (lf 46734143692867)) (node (lf 14832853197) (lf 74773770174472) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 7010501420816051503126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900799099506311300) (lf 3473749) (lf 828759099197227040) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 954868679756480536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 1026926274868412480) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243913) (lf 7969876220142187741192) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288604689) (lf 85770966892555) (lf 909828290939273254) (lf 3288604689)) (node (lf 106114751766673) (lf 918820090991296540) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 131955086458956) (lf 14295916739) (lf 14295916739)) (node (lf 16175194349) (lf 6494001588452941152268) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590831888008332066826) (lf 981884783385329718) (lf 972885278631592004) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 11543199788) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426865737) (lf 765688910721662988) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 882793492458504212) (lf 2105581) (lf 2105581))) (node (node (lf 106113677893777) (lf 1117012563415990362) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840344261) (lf 9150539923744552026166) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099679) (lf 6125012661583527231496) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 882806692101259286) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 7969849206241004863510) (lf 155653)) (node (lf 105563922088080) (lf 126453166162016) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377247941) (lf 117659958689846) (lf 125908377247941) (lf 125908377247941)) (node (lf 122609909481630) (lf 7453178234893030866952) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 1138699) (lf 3424599) (lf 792721502327144480) (lf 1138699)) (node (lf 1417261) (lf 12885426200) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 8486529200181396406336) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 8191246156226359771144) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 9328607256) (lf 7305766428382346068006) (lf 10805715081)) (node (lf 1080969475564880044) (lf 10469457948) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569923) (lf 9150548947436481200212) (lf 14698569923) (lf 14698569923)) (node (lf 16175177905) (lf 8191102043237306908684) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407060603027) (lf 1035927979182309430) (lf 999907975907491910) (lf 120407060603027)) (node (lf 106115691372703) (lf 8412580083304722071596) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526963769369) (lf 96765278027796) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 1071944679626637332) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597573) (lf 3359031) (lf 7305631313796454940698) (lf 1597573)) (node (lf 8338730055520019054755) (lf 15435874315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 918839882200645690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 6272631650169745866760) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017453136196747268) (lf 3490145) (lf 891800694129475616) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 1080980466318344216) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 954873078608461896) (lf 14832738501) (lf 14832738501)) (node (lf 15235375275) (lf 792710503452540940) (lf 15235375275) (lf 15235375275))) (node (node (lf 46730922074131) (lf 131950455947288) (lf 101166479114282) (lf 46730922074131)) (node (lf 1458340) (lf 8486403079600620503068) (lf 1458340) (lf 1458340)) (node (lf 120960574963908) (lf 131955623329876) (lf 120960574963908) (lf 120960574963908)) (node (lf 1859795) (lf 101164465848332) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663780156267462668) (lf 900825487650652224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691323553) (lf 112161729380396) (lf 106115691323553) (lf 106115691323553)) (node (lf 104576584825608357357961290) (lf 630578715964833800) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 122058139484180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 6494019610548032061466) (lf 4630618117)) (node (lf 30239724199971) (lf 963856087935844376) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964805) (lf 15301640250) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757741613220) (lf 8781397851398063046664) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 647185) (lf 3441009) (lf 828759099465662500) (lf 647185)) (node (lf 7449468971) (lf 1080989262411497496) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 9150620998433449492552) (lf 1827023) (lf 1827023)) (node (lf 1941677) (lf 675616916899020812) (lf 1941677) (lf 1941677))) (node (node (lf 118208171532435) (lf 85771235885084) (lf 972874283515314224) (lf 118208171532435)) (node (lf 100617327796375) (lf 9150548916650155622428) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 125358956118106) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1071933684510949388) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 981896874993221643) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 126455380754476) (lf 13356277955) (lf 13356277955)) (node (lf 6510321755) (lf 720650709317615624) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 6272586621870053474326) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3244363) (lf 6493992592248802672672) (lf 1122439)) (node (lf 7046832165) (lf 954863182198259736) (lf 7046832165) (lf 7046832165)) (node (lf 119310502125705) (lf 112163071557696) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720846534) (lf 972878683709308936) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 3219847) (lf 8191120071929467584550) (lf 1695879)) (node (lf 7583703087) (lf 8412490002516081475612) (lf 7583703087) (lf 7583703087)) (node (lf 113263389507728) (lf 119860458373196) (lf 113263389507728) (lf 113263389507728)) (node (lf 132507192058031) (lf 828750301761896460) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945329673) (lf 11543830572) (lf 8191237178713918963774) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 7379517379178834346028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200232120) (lf 855768595756695572) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8412616117599299239990) (lf 55531042086981) (lf 55531042086981)) (node (lf 995415378645057692) (lf 6272568599774962565128) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3244315) (lf 7969741119849947774998) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3522857) (lf 882787997316579350) (lf 548871)) (node (lf 2885984291) (lf 1138784) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1035927976699232310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517664) (lf 6051252706886319079432) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 614411) (lf 3277145) (lf 909828290536620064) (lf 614411)) (node (lf 59926403964941) (lf 109957605818392) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 9150666030031676768320) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121032805) (lf 8191264170624869285896) (lf 8121032805) (lf 8121032805))) (node (node (lf 1319057) (lf 116557292929048) (lf 855775195645329446) (lf 1319057)) (node (lf 1080969475564863632) (lf 8043645193033766928412) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 46734814781461) (lf 1035944469373648980) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947))) (node (node (lf 981871590655615114) (lf 1116992772475125814) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105565935485086) (lf 105564659515436) (lf 105565935485086) (lf 105565935485086)) (node (lf 119311441764553) (lf 101166210785318) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195139) (lf 792724797103849492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3359035) (lf 6125057707475405668378) (lf 1597575)) (node (lf 125905692565667) (lf 16107044875) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 13422362682) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139018789) (lf 7305649318299359805448) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293049477) (lf 3424613) (lf 999887085186564128) (lf 95118293049477)) (node (lf 792728653582860428) (lf 1026938369496236056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906480269) (lf 963880277863219272) (lf 15906480269) (lf 15906480269)) (node (lf 129757540335786) (lf 891789696731086860) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 83418980732527781374738436) (lf 196619) (lf 855785096081817648) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 7822338307344378200092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 1080981565830070358) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 7453367388276404027404) (lf 991349) (lf 991349))) (node (node (lf 121506840682637) (lf 12885426187) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695649) (lf 116559775957036) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610379350171) (lf 6051162634893771505672) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 104460584468500) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 765696606027989018) (lf 9463472261)) (node (lf 819750800901554310) (lf 1080949679992307736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 7822320312737077985344) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 7453250292487068925960) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 3359091) (lf 855785095276511268) (lf 647199)) (node (lf 11879702699) (lf 1117024657037197336) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 136352864600136) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 6493947545257412608012) (lf 15906676941) (lf 15906676941))) (node (node (lf 963857191810515078) (lf 1080949681804935196) (lf 999903583229689918) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 119857237147676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 136354072559706) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 747680004065902612) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 13690830859) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 6510321749) (lf 101164196724744) (lf 6510321749) (lf 6510321749)) (node (lf 3326229) (lf 6125039690877872898070) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3375437) (lf 7010510433512864399392) (lf 1122313)) (node (lf 1333122666856742920) (lf 105557411708952) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14564270217) (lf 8855392024062220468288) (lf 14564270217) (lf 14564270217)) (node (lf 1108016365720617126) (lf 7305766411889671651336) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842271574581133446) (lf 3441021) (lf 7305703377987562766374) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 94568469331996) (lf 4362477585) (lf 4362477585)) (node (lf 131955087179920) (lf 13690994764) (lf 131955087179920) (lf 131955087179920)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385))) (node (node (lf 10330573015638421454856) (lf 864791193073483830) (lf 891817186803892286) (lf 10330573015638421454856)) (node (lf 4094124061) (lf 864785690750566444) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348761) (lf 136354743648356) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007709) (lf 84669374873620) (lf 1007709) (lf 1007709))) (node (node (lf 53328528777233) (lf 1117010364392734806) (lf 53328528777233) (lf 53328528777233)) (node (lf 112713432342723) (lf 918834385984782390) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690034719) (lf 7231799291609604079624) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375389) (lf 8191120063133374562326) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 972859989864153110) (lf 286739)) (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8486529194683838267446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 7010483398720960593928) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 3473755) (lf 7969849211738563002400) (lf 1663115)) (node (lf 90673421238059478307651620) (lf 112156629106712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601103884) (lf 8043699260418551283784) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584161865) (lf 999873891047030792) (lf 7584161865) (lf 7584161865))) (node (node (lf 1812111379) (lf 119855827861528) (lf 7969885243834116915238) (lf 1812111379)) (node (lf 1466531) (lf 8855301932278463594524) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 8486529211176512684116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007699) (lf 7453250294686092181516) (lf 1007699) (lf 1007699))) (node (node (lf 18143888236565) (lf 12214951990) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 8855337969871575646252) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117012018962530504) (lf 101166881923120) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3318163) (lf 972868784883023892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3522875) (lf 738675008263716890) (lf 1335443)) (node (lf 125905692565637) (lf 16643981323) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 116554675683386) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 6272640657369000624136) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 6346382602072256233604) (lf 3424615) (lf 828753601907441700) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 14362001432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 119860189937736) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 76972793430028) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 819740903416971292) (lf 8191210149419573297200) (lf 1237015)) (node (lf 101717107957927) (lf 9150503880653881835548) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 125358687682646) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 8781541968785162420236) (lf 8121147495) (lf 8121147495))) (node (node (lf 120956816408716) (lf 963880280748900424) (lf 120956816408716) (lf 120956816408716)) (node (lf 1153027620231119008) (lf 1026915279752134700) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 122610245001371) (lf 7010393326728413020168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 111057654333460) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8191210137324945391642) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 918828887084204056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214755541699262988326) (lf 7010555456314998652936) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 3375481) (lf 855774096133701668) (lf 1302673)) (node (lf 11745452199) (lf 774704901707366428) (lf 11745452199) (lf 11745452199)) (node (lf 13893214409) (lf 8486457149184428113996) (lf 13893214409) (lf 13893214409)) (node (lf 13503521126143398363182) (lf 7305604284502109274124) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768341) (lf 10469212171) (lf 999907981276201030) (lf 18143619768341)) (node (lf 12953526455) (lf 1116978477548699676) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 15301640288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988130267224) (lf 855766396733407252) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966595743) (lf 116557561462868) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 7822284278442500816950) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 909801896485748744) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 7969714098252183502870) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4899151881) (lf 3375445) (lf 747685506053357600) (lf 4899151881)) (node (lf 32438613270563) (lf 136347495383064) (lf 32438613270563) (lf 32438613270563)) (node (lf 99739700883462732043010058) (lf 117660629778496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 855758702970912776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 3383707) (lf 855785095410728998) (lf 3288473613)) (node (lf 106114751783085) (lf 100066027552796) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 125358016593996) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 7453223273088327909388) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 32437539397651) (lf 954863185621057590) (lf 999903577860980798) (lf 32437539397651)) (node (lf 1564735) (lf 1026915279751823404) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 136355548954736) (lf 53332287332425) (lf 53332287332425)) (node (lf 892989) (lf 792721498568917012) (lf 892989) (lf 892989))) (node (node (lf 87045020344130017658339344) (lf 119856096346202) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 7896161326730020814902) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913153249393756454942) (lf 8191029983444245594120) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 8191147084731138834454) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 6272613645666841002010) (lf 1106053)) (node (lf 12013854883) (lf 1080990363735162982) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 9150666024534118629430) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 7969714090555602108424) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3318163) (lf 882793494874718240) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 963886874261880856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980237) (lf 8855355999663247949896) (lf 13758980237) (lf 13758980237)) (node (lf 15906463915) (lf 720652908340871180) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 125351036649483) (lf 972868785957175334) (lf 14161207443)) (node (lf 12416606373) (lf 7822320292945868685340) (lf 12416606373) (lf 12416606373)) (node (lf 121510599237829) (lf 8855473099850629562452) (lf 121510599237829) (lf 121510599237829)) (node (lf 111830139851395718072385586) (lf 7453277316283856453644) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521677) (lf 131950724382778) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187618913386528) (lf 8412634126500250615852) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136354006221000) (lf 972874284790382640) (lf 136354006221000) (lf 136354006221000)) (node (lf 3482023) (lf 972874282441244692) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7305658335394219212826) (lf 872488965)) (node (lf 3154436131) (lf 85765799510040) (lf 3154436131) (lf 3154436131)) (node (lf 8486466154191170060422) (lf 14362001466) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 129757741859012) (lf 7305658325498614562824) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 747687705076613156) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 131948912312344) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 8855464086054305038408) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 6051207673089068548108) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 918820095219302428) (lf 7969885249331675054128) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 8855392004271011168284) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 136353804124246) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 1026930675532202056) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 11543511084) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253801626) (lf 8190984947447971807240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 130849266532372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3342663) (lf 891797395594592282) (lf 73735)) (node (lf 3288653833) (lf 1080958476085461016) (lf 3288653833) (lf 3288653833)) (node (lf 119310502125765) (lf 918839883542921280) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726941383) (lf 792708308187611144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 3473785) (lf 6494019617145101828134) (lf 1433739)) (node (lf 16040452263) (lf 7822194192156302082076) (lf 16040452263) (lf 16040452263)) (node (lf 13758963857) (lf 963882476886474828) (lf 13758963857) (lf 13758963857)) (node (lf 16175194343) (lf 693631315408535564) (lf 16175194343) (lf 16175194343))) (node (node (lf 48930482233367) (lf 900814492802809900) (lf 999917876880851032) (lf 48930482233367)) (node (lf 136352328261814) (lf 131951865233436) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 1117024657037197408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477912) (lf 82470351585300) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12819095703) (lf 14228185172) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 7822320307239519846454) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853149) (lf 5682272789415183171592) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 6494001593950499291158) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900799099506311300) (lf 3490133) (lf 7010555469509138186272) (lf 900799099506311300)) (node (lf 11745468587) (lf 963875879145439256) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 1035933474257371200) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161895) (lf 8191237149027105013768) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 85763786211335) (lf 972878685722574886) (lf 9731940489)) (node (lf 132504104607917) (lf 954848888547131420) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 136353133035596) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 828753600296828940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897477251082) (lf 981884783653765174) (lf 999906876395864132) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 7379562415175108132908) (lf 35738356211759) (lf 35738356211759)) (node (lf 48933972287513) (lf 792710508485935116) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105565) (lf 891800691847462932) (lf 2105565) (lf 2105565))) (node (node (lf 864779649745649808) (lf 14630838362) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713432342661) (lf 116560447045686) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610177982670) (lf 6272586614173472079880) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 972878684648833046) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3408169) (lf 8191210135125922136086) (lf 286725)) (node (lf 105563922071696) (lf 136348502524000) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111747289221) (lf 9150566945342316298294) (lf 117111747289221) (lf 117111747289221)) (node (lf 1004422578034032798) (lf 7969687068957837836296) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 106507) (lf 3490135) (lf 855785095008075808) (lf 106507)) (node (lf 26941055131685) (lf 954873077803057176) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 8855464081656258527296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227529) (lf 891787499989942280) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456905) (lf 109960223064088) (lf 7453340380972290916390) (lf 11879456905)) (node (lf 1080961229026328720) (lf 7379562406379015110684) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569875) (lf 117661971955796) (lf 14698569875) (lf 14698569875)) (node (lf 17248952497) (lf 747674510937079820) (lf 17248952497) (lf 17248952497))) (node (node (lf 120407194820755) (lf 1080963973643681803) (lf 972888577166475338) (lf 120407194820755)) (node (lf 864796144030826654) (lf 8486367059599694495788) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526426767385) (lf 792721503199559712) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248952513) (lf 792723697592205332) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1138823) (lf 3408183) (lf 7969714100451206758426) (lf 1138823)) (node (lf 1351717) (lf 15436177510) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1026926274868150330) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859747) (lf 6493992579054663139336) (lf 1859747) (lf 1859747))) (node (node (lf 95118293082253) (lf 3514795) (lf 8191327234213792120864) (lf 95118293082253)) (node (lf 130304007577765) (lf 1117009263874179096) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 8412670170690432434248) (lf 15906480325) (lf 15906480325)) (node (lf 130857723248842) (lf 101164465160204) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 46731190542357) (lf 136348502523928) (lf 8781505956480817807402) (lf 46731190542357)) (node (lf 1507492) (lf 8855337961075482624028) (lf 1507492) (lf 1507492)) (node (lf 120960776315076) (lf 136353669906516) (lf 120960776315076) (lf 120960776315076)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 963875882433953856) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 954857685445673004) (lf 141300197744801) (lf 141300197744801)) (node (lf 104576584825608357357961242) (lf 5534653800828964536328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 12348882964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 828755800259641370) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 85768349646872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 15435874362) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3457393) (lf 7010555471708161441828) (lf 253963)) (node (lf 4228243495) (lf 15301640216) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 126457259802696) (lf 1958095) (lf 1958095)) (node (lf 16175177957) (lf 6051225687487578062860) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782145171) (lf 1026906486276390940) (lf 999895881279586352) (lf 118209782145171)) (node (lf 105015642742935) (lf 117658213859356) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 9150621008329054142554) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 693636807732150292) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 981896878281670732) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 9150666019036560490540) (lf 13624713411) (lf 13624713411)) (node (lf 6241869909) (lf 738665108095533064) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3260747) (lf 738678306798600224) (lf 1237127)) (node (lf 7046733833) (lf 963870381587218456) (lf 7046733833) (lf 7046733833)) (node (lf 14564270277) (lf 7896161332227578953792) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365720846502) (lf 999900281473581064) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 3375485) (lf 765703203097755686) (lf 1433759)) (node (lf 4362477613) (lf 8486276978811053899804) (lf 4362477613) (lf 4362477613)) (node (lf 1080977173958426768) (lf 1026932871938179148) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16040911055) (lf 7010483400919983849484) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233353) (lf 11543085067) (lf 882809987549134910) (lf 48930482233353)) (node (lf 94905178115550791936065562) (lf 819749696624312364) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603545) (lf 126459138850916) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007707) (lf 882790193923571732) (lf 1007707) (lf 1007707))) (node (node (lf 53328528793625) (lf 1026938372113596502) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926090784102505085681668) (lf 8855337975369133785142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8191102048734865047574) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 8191246163922941165590) (lf 155659)) (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 1080963973644025910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348640) (lf 6125039683181291503624) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1155211) (lf 3359067) (lf 972878685319921696) (lf 1155211)) (node (lf 26941055082509) (lf 1117002666804314136) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153092) (lf 131954281152576) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7047258185) (lf 909801898499457032) (lf 7047258185) (lf 7047258185))) (node (node (lf 1450129) (lf 116557561364504) (lf 7305793449980110340134) (lf 1450129)) (node (lf 1466419) (lf 864776896805077020) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1080980466318442580) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7010528436916257636364) (lf 974931) (lf 974931))) (node (node (lf 981870491076804746) (lf 12214255623) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864796144030826654) (lf 7527172396562072010796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136903762043093) (lf 101166210834470) (lf 136903762043093) (lf 136903762043093)) (node (lf 3219847) (lf 101166210138132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3391803) (lf 6272631660065350516762) (lf 1204363)) (node (lf 15369281699) (lf 16107266160) (lf 15369281699) (lf 15369281699)) (node (lf 118211393167559) (lf 954875276826345530) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280644) (lf 7969732104954111623176) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112710479093893) (lf 3457381) (lf 1071944679627227168) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 1035945568885194776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 9150548940839411433544) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857051963562) (lf 909804095509004300) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182981044251920580612) (lf 1138712) (lf 972878686393663536) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 918820092333621276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 1117010363385905238) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 7453376395475658784780) (lf 958565) (lf 958565))) (node (node (lf 87971467575436) (lf 12886040640) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197630113) (lf 9150548925446248644652) (lf 141300197630113) (lf 141300197630113)) (node (lf 121510733373595) (lf 6124949611188743929864) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 107759119400980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 999900282681540634) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1116978477548142616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 7896107289032050409536) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 7969759126551875895304) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 101166076461092) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 16107044888) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 7896161338824648720460) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 828747003226963980) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870385950048390) (lf 1116978478555529244) (lf 104465953521726) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 1026906483659112476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1035953265466703968) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 765694402843820052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829787) (lf 13691347020) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1116992771199549494) (lf 14161600707) (lf 14161600707)) (node (lf 6510321741) (lf 855758700151996424) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 6493974572352735019030) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1677795333) (lf 3391821) (lf 7305658338692754096160) (lf 1677795333)) (node (lf 1333122667527847944) (lf 109955995090968) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 972888033719779464) (lf 9150539929242110165056) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870067985174806694) (lf 7453340364479616499720) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3473789) (lf 7969786164642314584102) (lf 1187857)) (node (lf 7583834161) (lf 819740897981153308) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 720652913172807692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573015638421438472) (lf 900819990360948790) (lf 909831585313407038) (lf 10330573015638421438472)) (node (lf 4362575917) (lf 918828887084318764) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882121) (lf 9150666050922397696102) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007677) (lf 1071941381091704852) (lf 1007677) (lf 1007677))) (node (node (lf 53330676293661) (lf 14362402902) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 8412634131997808754742) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690001999) (lf 7305586267904576503816) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391773) (lf 7010555464011580047382) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 999881587628425238) (lf 548883)) (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 9150611981338590085174) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 7231844327605877866504) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3162463) (lf 8191210140623480274976) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 1026932871938015256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980293) (lf 918844281589432392) (lf 13758980293) (lf 13758980293)) (node (lf 8121032777) (lf 1071931485487693832) (lf 8121032777) (lf 8121032777))) (node (node (lf 1812127763) (lf 9060483096) (lf 8191246172719034187814) (lf 1812127763)) (node (lf 1466515) (lf 9150449837458353291292) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 8855464092651374805076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 8191120057635816423436) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 105562444922938) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702576) (lf 109962706092076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 119311374647496) (lf 855780694075883568) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326211) (lf 91266444738580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3309887) (lf 6272640667264605274138) (lf 1597587)) (node (lf 15369281669) (lf 16644137080) (lf 15369281669) (lf 15369281669)) (node (lf 127008023109831) (lf 1117009263874179130) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304034852) (lf 6494001586253917896712) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 7010510435711887654948) (lf 7526974222789667537028)) (node (lf 1433647) (lf 14630469656) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1117002666804510792) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 1071933684510261260) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447000599) (lf 85771235573788) (lf 855780693203468336) (lf 47832447000599)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110882003) (lf 126458199326806) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 7969903243938975268876) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017759884) (lf 981894679258415176) (lf 120957017759884) (lf 120957017759884)) (node (lf 1153027620231053472) (lf 1035922479141093420) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 999917870841004052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 855768598575562778) (lf 13221798021)) (node (lf 3288653861) (lf 954857684640038936) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 7305703361494888349704) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 3408249) (lf 882795693897973796) (lf 1433745)) (node (lf 12819226795) (lf 7084324429206577840156) (lf 12819226795) (lf 12819226795)) (node (lf 16174932173) (lf 8855392030659290234956) (lf 16174932173) (lf 16174932173)) (node (lf 1648379043718479918) (lf 7453178237092054122508) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 13745439023113) (lf 10470121500) (lf 108864000032838) (lf 13745439023113)) (node (lf 16711622839) (lf 10469769244) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 1080990361923141728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956299961) (lf 891795194289242132) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671579287) (lf 1026937272601968724) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 8412580088802280210486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 972852292208459784) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 8191075027137100775446) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 7010528447911373914144) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 475160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 981890278326222912) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7047274597) (lf 7305793433487435923464) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731785) (lf 9059893259) (lf 882806693175001126) (lf 2214731785)) (node (lf 132503030849709) (lf 864776894657544220) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 126457528238156) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 738667311682322444) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 50031738724379) (lf 954863185889493046) (lf 7969885260326791331908) (lf 50031738724379)) (node (lf 35738356244535) (lf 1035922479140782124) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 720652914447876108) (lf 66526963769429) (lf 66526963769429)) (node (lf 761917) (lf 101165807435796) (lf 761917) (lf 761917))) (node (node (lf 87046200935750735069642768) (lf 1026940571136852058) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 954863183003811894) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913148743045081579550) (lf 675614717875765256) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 792716004769005590) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 828750302701420570) (lf 1138821)) (node (lf 15235080355) (lf 1117019160485757030) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 131953610063926) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892579) (lf 8191075019440519381000) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 7453376406470775062560) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 116554675683352) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 112163608428616) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040878283) (lf 738667307118788620) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 125353654517784) (lf 999890383721447462) (lf 12013756563)) (node (lf 12349489316) (lf 7896107269240841109532) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573217476) (lf 9150621005030519259220) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023651) (lf 8191147079233580695564) (lf 2023651) (lf 2023651))) (node (node (lf 33537050976269) (lf 1105978) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691389105) (lf 8486421102795223040044) (lf 106115691389105) (lf 106115691389105)) (node (lf 136354006204616) (lf 96765278486576) (lf 136354006204616) (lf 136354006204616)) (node (lf 3514795) (lf 96764002959380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7453232287984164061210) (lf 1409359877)) (node (lf 3691307043) (lf 864776894657298456) (lf 3691307043) (lf 3691307043)) (node (lf 8486466157489772093574) (lf 14630469690) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 129757741858980) (lf 7969741112153366380552) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 139275) (lf 3309935) (lf 6494019616045590200356) (lf 139275)) (node (lf 7449485359) (lf 136347495694360) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 9150611991234194735176) (lf 7449862223) (lf 7449862223)) (node (lf 1974509) (lf 6272568601973985820684) (lf 1974509) (lf 1974509))) (node (node (lf 84023517546408279848181766) (lf 954848891969896476) (lf 8191246178216592326704) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 9150539909450900865052) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653084887) (lf 1026940568519573594) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 972854492306014220) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 1035937874786959432) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 8855464070661142249516) (lf 5033730115) (lf 5033730115)) (node (lf 990912328639266970) (lf 630578721601978376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 5903651740395191353366) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3490121) (lf 8191327230915257237530) (lf 188423)) (node (lf 7046832167) (lf 1116987273641295896) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 8412634137495366893632) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941351) (lf 855785093397463048) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 3506553) (lf 828755801064947750) (lf 1695883)) (node (lf 16040583343) (lf 7895981168451274506268) (lf 16040583343) (lf 16040583343)) (node (lf 16174915729) (lf 9150548943038434689100) (lf 16174915729) (lf 16174915729)) (node (lf 16175194319) (lf 8781343810401557757964) (lf 16175194319) (lf 16175194319))) (node (node (lf 48929945346057) (lf 918828887084204043) (lf 118759604682840) (lf 48929945346057)) (node (lf 34638576050203) (lf 136349911810076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 16107044960) (lf 1777753) (lf 1777753)) (node (lf 140754200477880) (lf 747682203089190932) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14966579351) (lf 14227767307) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 5903633718300100444168) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 828753600967917590) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109960357789828) (lf 3539285) (lf 7305703374689027883040) (lf 109960357789828)) (node (lf 11611234467) (lf 1026926274868150296) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1080969471202164800) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 882780300735184904) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 85771235328024) (lf 999900283486847014) (lf 10805715085)) (node (lf 132503030833297) (lf 1026906483658801180) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 963886874932985940) (lf 14698602707) (lf 14698602707)) (node (lf 17248952559) (lf 7010510422517748121612) (lf 17248952559) (lf 17248952559))) (node (node (lf 85232590957989897410068490) (lf 100064618610742) (lf 1071964470836527172) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 7527136367765052981292) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865689) (lf 909804098395127820) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 972865486348091412) (lf 1941725) (lf 1941725))) (node (node (lf 88521290514576) (lf 14630469643) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377215173) (lf 963870382258569270) (lf 125908377215173) (lf 125908377215173)) (node (lf 1004422578034032798) (lf 6493947543058389352456) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211559) (lf 999900282413105174) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3424553) (lf 855766399552307222) (lf 548869)) (node (lf 1335331) (lf 1106016) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 119858981978166) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018337) (lf 8191047997842755108872) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 221195) (lf 3178841) (lf 882806692772347936) (lf 221195)) (node (lf 26941055131661) (lf 963880277192015896) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 125357211287616) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 8781541966586139164680) (lf 7584161893) (lf 7584161893))) (node (node (lf 1187977) (lf 109960491499544) (lf 7969849215037097885734) (lf 1187977)) (node (lf 8855301943827497320592) (lf 7527136358968959959068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8043744303020015894674) (lf 119860995244116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 8781397853597086302220) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 711654513434574986) (lf 1080963975456096310) (lf 999917871512141912) (lf 711654513434574986)) (node (lf 105565935550638) (lf 8855301941074556616748) (lf 105565935550638) (lf 105565935550638)) (node (lf 103971162662587912732344344) (lf 792721503602212896) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303889133760) (lf 855774093314916372) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 1204359) (lf 3424567) (lf 8191075029336124031002) (lf 1204359)) (node (lf 6778363941) (lf 1117024658312331376) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 1116998268757737530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 828752500516749320) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3375461) (lf 972865487422292000) (lf 112710479126669)) (node (lf 130304007577741) (lf 14227767320) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 9150539933640156676168) (lf 13758931085) (lf 13758931085)) (node (lf 130857723248810) (lf 855760899175251980) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 46730922074117) (lf 196615) (lf 891806191687614506) (lf 46730922074117)) (node (lf 1499191) (lf 9150485866255372320796) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 855760901994168332) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 981890281211904064) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288670369) (lf 8855392013067104190508) (lf 106115288670369) (lf 106115288670369)) (node (lf 104576584816600607743361050) (lf 5682227753418909384712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 972881979022753812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 127005875298467) (lf 1026906483658555416) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 16107044922) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 7010528434717234380808) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385035) (lf 3482023) (lf 7969786163542802956324) (lf 385035)) (node (lf 7449468967) (lf 1080990361923141656) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 9150666034429723279432) (lf 13893198023) (lf 13893198023)) (node (lf 16175177933) (lf 6125012663782550487052) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782210711) (lf 1035913685262712860) (lf 891817192172601406) (lf 118209782210711)) (node (lf 135802505322663) (lf 8412697168098940895260) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 126458467762266) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 720658405899026452) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 112159514951756) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 131952938975276) (lf 14161584323) (lf 14161584323)) (node (lf 6241869901) (lf 747672307484491784) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3293515) (lf 6494001599448057430048) (lf 1368199)) (node (lf 7046832137) (lf 1026920777309929496) (lf 7046832137) (lf 7046832137)) (node (lf 13490495625) (lf 954868680561950784) (lf 13490495625) (lf 13490495625)) (node (lf 1071983720075411622) (lf 101164197412872) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 3391869) (lf 828759099599880230) (lf 1695903)) (node (lf 7583703085) (lf 8855211860285916020764) (lf 7583703085) (lf 7583703085)) (node (lf 131955221430416) (lf 1035940071327137868) (lf 131955221430416) (lf 131955221430416)) (node (lf 16040911023) (lf 7231844329804901122060) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573015638421454868) (lf 11543863340) (lf 7969885257028256448574) (lf 10330573015638421454868)) (node (lf 4362575931) (lf 9150404810258172526636) (lf 4362575931) (lf 4362575931)) (node (lf 53332287348809) (lf 9150666049822886068324) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007675) (lf 891797393312530452) (lf 1007675) (lf 1007675))) (node (node (lf 35736342732825) (lf 1035945571099918422) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 109963377180726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034775) (lf 828744803935240200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 747680008495218710) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 891795196571336726) (lf 286731)) (node (lf 6644097059) (lf 1035953267949748324) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 1116992771199860790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401323098144) (lf 6493974564656153624584) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1269899) (lf 3391835) (lf 999900283084193824) (lf 1269899)) (node (lf 33538393350157) (lf 13422362648) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124504285601153036) (lf 136352327729216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528037642313) (lf 8191327221019652587528) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 117656804573208) (lf 7969876236634862157862) (lf 1204243)) (node (lf 3959873587) (lf 8412580074508629049372) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 1117009263874277460) (lf 51132995510293) (lf 51132995510293)) (node (lf 974899) (lf 7231889365801174908940) (lf 974899) (lf 974899))) (node (node (lf 981871590588432522) (lf 12214919222) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015575691422) (lf 900814489917128748) (lf 105015575691422) (lf 105015575691422)) (node (lf 136903762043081) (lf 91267720347686) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 855775192826560532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3440955) (lf 6493992588950267789338) (lf 1335435)) (node (lf 11611185285) (lf 16643981319) (lf 11611185285) (lf 11611185285)) (node (lf 127007486189767) (lf 112156629106746) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280612) (lf 8191093033839028895752) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835717) (lf 3506533) (lf 6272640672762163413028) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 1080981565829988376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 972854491231715340) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046450943836164) (lf 774704907143184412) (lf 101166881767472) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 8412634117704157593628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 14362083414) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 8191246158425383026700) (lf 958549) (lf 958549))) (node (node (lf 120957017759898) (lf 954873077803057159) (lf 120957017759898) (lf 120957017759898)) (node (lf 869299194036617376) (lf 117659287601196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610245066955) (lf 6272523563778688778248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 972886377069330452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 101165405372442) (lf 13221568645)) (node (lf 1035927981061849222) (lf 10469212184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 900825485033406528) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 8191120055436793167880) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 3506547) (lf 7969849213937586257956) (lf 1187979)) (node (lf 12819243183) (lf 16643981336) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8043735291414593568844) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386419851398) (lf 10469212167) (lf 891820490707484740) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 1035913683048071196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 1080989262411497568) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583272) (lf 792716001010696212) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805829783) (lf 963886877818667092) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 12214288438) (lf 15235342531) (lf 15235342531)) (node (lf 6510321693) (lf 882780298318872584) (lf 6510321693) (lf 6510321693)) (node (lf 3211543) (lf 828750302432985110) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1677860873) (lf 3457357) (lf 7969741125347505913888) (lf 1677860873)) (node (lf 1333122667527831560) (lf 116553870163992) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1663051) (lf 116561118134336) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 7969849198544423469064) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 3506557) (lf 8191147093527231856678) (lf 1140957193)) (node (lf 7583703057) (lf 8486322014807327686684) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 8855464088253328293964) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 6493992581253686394892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 918834384642424843) (lf 8191327250706466537534) (lf 1269787)) (node (lf 4362575901) (lf 954857684640153644) (lf 4362575901) (lf 4362575901)) (node (lf 48934106505241) (lf 131956831289446) (lf 48934106505241) (lf 48934106505241)) (node (lf 958557) (lf 747685501624123412) (lf 958557) (lf 958557))) (node (node (lf 53328528744465) (lf 14362001419) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571876035) (lf 9150503894947532996662) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690001951) (lf 7453160220494521352200) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 7305703369191469744150) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 1071939182069088278) (lf 548899)) (node (lf 15235063971) (lf 15301640203) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 125356540198966) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 7305631303900850290696) (lf 1876195) (lf 1876195))) (node (node (lf 24740957921293) (lf 3211615) (lf 855771897110446112) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 1117004865827602456) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738507) (lf 8412634141893413404744) (lf 14832738507) (lf 14832738507)) (node (lf 16040960227) (lf 675616911396077580) (lf 16040960227) (lf 16040960227))) (node (node (lf 10403111059) (lf 9328918552) (lf 891803992664358950) (lf 10403111059)) (node (lf 12282388643) (lf 105563585773596) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 9150611997831264501844) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 765688909446594572) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 109960491499578) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702560) (lf 7822338316140471222316) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136354006221012) (lf 855780694478536752) (lf 136354006221012) (lf 136354006221012)) (node (lf 3350935) (lf 792726996127137812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3350935) (lf 828753601236353050) (lf 1597603)) (node (lf 1026915284114751620) (lf 774704900767711256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 14227767354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 828753600028393480) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7969741127546529169444) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 125351037239320) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 13422559304) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 5682272791614206427148) (lf 7315693645) (lf 7315693645))) (node (node (lf 84022336846697872777953286) (lf 864776899690758172) (lf 7969876242132420296752) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 7896161312436369653788) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 8191264172823892541452) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 109960223260744) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 1080958476085887020) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 999920078253867210) (lf 7453115184498247565320) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 118754235842580) (lf 3162383) (lf 3162383)))) (node (node (node (lf 882795696314450053) (lf 3260743) (lf 7305793443383040573466) (lf 882795696314450053)) (node (lf 2617548809) (lf 94564442800152) (lf 2617548809) (lf 2617548809)) (node (lf 12101532535098123517960) (lf 7822338327135587500096) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131407143526567) (lf 7969786148149640167432) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 3424633) (lf 8191327236412815376420) (lf 1695889)) (node (lf 16040452267) (lf 7379472334386467536924) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 9150539935839179931724) (lf 16174932169) (lf 16174932169)) (node (lf 13503521126143398363182) (lf 7969687071156861091852) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48929945346069) (lf 94561892663307) (lf 1071965575314260038) (lf 48929945346069)) (node (lf 136902151184567) (lf 125354795368476) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076770979996205891734) (lf 1117019159478976608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 972859988789870612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 999873890375335944) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 720658410730946582) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79174032212100) (lf 3424597) (lf 8191120068630932701216) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 900825483422728216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 119859653066816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 7453367386077380771848) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473609) (lf 85771235328007) (lf 891813892429758502) (lf 3288473609)) (node (lf 132504104607919) (lf 900805692213379100) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 9150666036628746534988) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792527921200) (lf 6272640659568023879692) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 85231410240267290920763402) (lf 963870384875814966) (lf 891820485338775620) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 1116987273641410604) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287332377) (lf 747674512212148236) (lf 53332287332377) (lf 53332287332377)) (node (lf 14020074998952721350716) (lf 855771894291628052) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 106113677910173) (lf 1080983766665396314) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747322053) (lf 8486457137089800208438) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610245099727) (lf 5903651732698609958920) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7010483408616565243930) (lf 1204357)) (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 136351656640566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 720650714149552136) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 7969885240535582031904) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1026937269984591896) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 7896161336625625464904) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040878251) (lf 747674506507747340) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 126452897726488) (lf 7010555475006696325162) (lf 14161240211)) (node (lf 1507506) (lf 900805693824106524) (lf 1507506) (lf 1507506)) (node (lf 120960776315090) (lf 126458065109076) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023635) (lf 792710507210866700) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280084) (lf 475147) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115691389089) (lf 8855355984270085161004) (lf 106115691389089) (lf 106115691389089)) (node (lf 1794139) (lf 104465953628222) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 104465953177620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8191102050933888303130) (lf 4630585349)) (node (lf 3691372583) (lf 900805692213133336) (lf 3691372583) (lf 3691372583)) (node (lf 8486466157489704943750) (lf 136347495694394) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909249589412) (lf 8191102041038283653128) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 3342703) (lf 7010528450110397169700) (lf 253969)) (node (lf 3154468903) (lf 786456) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 125357748158536) (lf 1695947) (lf 1695947)) (node (lf 1941733) (lf 7453160222693544607756) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546408279781031942) (lf 981870489734168604) (lf 891809490222497840) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 116558702215196) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 1117012562409160794) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 999876090070286348) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 13422878792) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9150611975841031946284) (lf 5033746499) (lf 5033746499)) (node (lf 999919527894007962) (lf 675614712372822024) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 6051225692985136201750) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3162443) (lf 972862188887408666) (lf 319495)) (node (lf 7046750217) (lf 11543085080) (lf 7046750217) (lf 7046750217)) (node (lf 14564270279) (lf 8486421113790339317824) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 882806691161735176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 3539321) (lf 7010528451209908797478) (lf 1302663)) (node (lf 1450033) (lf 8043555121041219354652) (lf 1450033) (lf 1450033)) (node (lf 16174882961) (lf 117661435084876) (lf 16174882961) (lf 16174882961)) (node (lf 16175194287) (lf 6125039685380314759180) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619751945) (lf 954857684640038923) (lf 7305793463174249873470) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 819749694074175532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 16643981408) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 765696601867108372) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966841503) (lf 981902375839809622) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8043681236124437119030) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832803997) (lf 6051207670890045292552) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 7010510428015306260502) (lf 3162395) (lf 3162395)))) (node (node (node (lf 109960827576454) (lf 3359063) (lf 7969786161343779700768) (lf 109960827576454)) (node (lf 11745452195) (lf 1035933474257109016) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 1116998268757999680) (lf 14698520779) (lf 14698520779)) (node (lf 8121032807) (lf 7453376393276635529224) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 94567328481304) (lf 101166210678822) (lf 11879456909)) (node (lf 132504104607889) (lf 1035913683047759900) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363505) (lf 7305658327697637818380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87421711769747) (lf 100064887046198) (lf 8191327255104513048646) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 7822284272944942678060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769417) (lf 909804098797781004) (lf 66526963769417) (lf 66526963769417)) (node (lf 17181802716) (lf 999887084514967572) (lf 17181802716) (lf 17181802716))) (node (node (lf 105563922088092) (lf 14630871130) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111478853765) (lf 8412679167994082541622) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177982622) (lf 7010456377123196321800) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227943) (lf 101165136936982) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p40374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad242ac0cd24da04e23dbc0cd0f6e1eec47088d10f46215403a8007083d4c1607f930380ce0b3407553018992180297dc1c3010e4bea97fc32912d14bf608680eaa5f70454194928aa5f309e40098176a5ef035c18447c18f82033297ac05b02b204e2979c37503e54bc62d085f4a5df0c9c12552ed85ca3232975c7b70199233647488cd0e354ba61ba8a74a5cf02540da52e580b600fc2298074a493039406f9248a5c749bc3f1478d803203343c6878a902b226c40a52e181d213a296fc06503ba14fc0a552dd839e080a425c8d11095216e41b885aa4ff49fc06647b98f7203323c8c35d019a1e440bb52db874e080a96cc03d00b603d40c980750f8a04a296bd2bb073549ae108926aa5ab016c077809d00ea4b4e3d387b084eb0d7413a52d18b8613cc2f385a4a59f179c6a952af80ce4aba966c1d725970b3c1c552c9811209d2963c269258b202446d52c386da0b941cd482d91d220b2960d26f0ff14afe45d88128f6b205444d87b4a57b03fc1518300a507023407f82a325054aee46b883ca573042410152b7844a0c8a95ac2cd04954ace3a792b18eee235447488e69013231c40447518e5613c42be85c50ea11e763ce887aa55f0b3492452ad89d6182a447c8e9111d4aae1768394907307c4307482b905623cc41c48d791b2235a3dfc7bf019921d647488748f430e543d0882aa553075c1c752a78ce246b2952c23706451f163e288e30f494a8e0269294a5431314075529f89a2180293ec0fb24f94a560319294a4af01940ed9256a53b075c090480d91c2203294dc1df0c014a66031810708c201fa94bc20d0c9a09123ffc8d10ffd4a560838076a5271fe43d3c8d10f4d4a460c981f2a51f03ec03b528d82b207ca945c05d019a49b409f528991e620aa943c10b04054a16073838e8f5f238c3d751b18e361ddc8d888caa5070144059480f91c6203a940c1b9032a033404f927f8f6e23843d6527d811a012c059479790b603343cb87c0a4f71eec0665279819a10843dd927791a2215293ac3bf0a5e109a939c09324e312fc075482190420332937c8d10fa149b63e888d10f7520863de91f9026d1e4e3c988208f9b23843e65251819a49443d1526b85b2019c19b824aa4d322ec3f2526788b2103a932c1c1026d498e47187e090a3238442847918fc21e3647187b8801705e43f087e50f1a1e443dc8865019a002c239526183a20b3c1d1838aa4bf03e40f980cd24a21fd20c5c08f0315200606983008fa71f4c45d8800a4bb1f3447087a2a4b707cc09487f724b3238c3e2492f832a24ba401c7931005495e19c8148a4ab200c06687930f7d494e234807c831f023c08b818ea4a323843db524f81a6493606a838ea497019c16c92498422092a03ec06300f923161aa875c8f371e6c46251c3809e470a923c10300ed0e26047818e870f0e240728386a48b039c1c5482987ee177428e479f8f3e20a2921c21b043a1ca2920c5910eb51d46289887b0ea21e763ce88dca47f173c0f4860a907320e41cb523d8e6619f43a6419f82ea067a90dd21b10551e6646b8799107a0e5291dc311063d48960ef9227071518363bb860d244a239a91cc74106aa1d7a91bc7410f060d5c3af52358f021d6a3d0c7a1107148ce1768bbca463084c0288236a45f13d42c6851ea45b13d4915c5df0a3d48a641c882391e6208a913c0e90c054896474889ea44707b41cb52218e561d4290fc5d90efd0cb609a832c8fdf1fbc43bc8d910ed487608e87288fb71e743ed488d91e6223290dc8f311a548660848300a42f21cc43fc8f310fd485617f82f701d5484e39d856b026a14c2908c2d50501483e3a6920d8c1213ae46b88d91141138627080d709d5482e31d877d0a39482600f80350819481e2a6854702414816031810500ed15661e58558a407034c06b8600a40313340ee854d0bf947fe06b80e703f947f603484390e8610da8fdc85723f322ec3e951f781ba038c01c51f58e5a18d48f9c777115623644754215842a085c39451f180d2131c21b51ef8e7e17ea8f6c0690eb61cf439f843e80f3018c085846b00f147ae0e781faa3d3134407551e78e3a1c8c2aa51e58986478e0e985fca3c31e0c3b151df8e7a1d828eec10323b7073c0fe51d98206475e0318076912b040c031846900f10816470889483ff081406981fea3ab1b3c3bf51d381ca08028e8c063020a01ea8e7c3a70611473616886e88ab3024c26384848aa7156438f8552a397074c0fe51c181260f148e045ff898201a422c83c3087117ee2ff80e70bf546f626091bca393074c8e3c4c30c01471603184c108c210e28e1c063020e119c03c51c1892a12fc24251bf8982118421b51bd88c213a28ddc777072a239c474883aa37308d41168038a36f1cdc2c18750a36b17843bf51b38b461ddc44691b191e623928d7c219050146b6395874f0c5e46ae46a88a991d222a28d4c293234f1ddc40d88c711d94696393831ea347170c2d251a1823e06ba8cfc72b0e6a15c43a8519d823e06228cdc7230e3e19a433182db0495466639586950afe1d4a8cbc72b0e6e1d428cacc6b06da2e9a8c9c4f909f600e28c8c6b505d21bda1afc767061e0dd41b3835ea31f0864169825297c3170c3b285e709e6168a5eecbe117ba15fc5fe4be18ad215b45f0518d85d21ad4149518b848209a23a6c72b0e99) (q (ReplayFast.packedGroup 6 0x4d2a9ecc2cf02120e8c18053d789e2168a9eac31106394f4e182878507654f46266843ea79f01940ed80eaa5a74b4c04f53cd890e138a9e5c1dd02914f2636086aaa78f48a41ca53c5a4ae4f0e00f91d6a78300748eb53bf8c2e18ea9dec2d106014c9e0329326a7771c14381877ea7731c0418453b7858649ea9dac0e909c54ece363877ea76317743bf427986ba0b043ef880d275e004c13c53af86ba070c0bb53ad864e0e329d5c725063d4ea616781df25dd4e9e36391b4a74b077c8f453a38dd24e8630e86aa9053162c27a8828a73f0eec20f539d8dba03aa99fc1db00ca4cfa9cdc14b006a10da9ccc1f5013e1ebc3fb5397a34610429cac5d10eed47a616e91e8a72713342a6843ca723185c355538f8f8e1ec29c6c61d0cd14e2e35e86aaa713133421b53878fbe05e29c2c1d1250d4da69b48128a52f1e9c3e3926f252e01d29c1c10304054b5607c819900824b529c0c11302514dfe2ee851ea6fb3cb43258f38a5ab0a1c96a537b898210da9bcc31b0e514dde26084e2a6eb0354069838a85530aa43bf5373808e04a29b8c353071d4dbe1e1840ca6db00dc207536b842a08da960c6070a5607d49608138a6d31f343e153678a5e04fa9b2c50d02554d8e09c92e302f14d8644d86d4a6bf0f0c21f535d83a2080a9add31b02914d6602691d6a6af130421f5355895602da9a9c6c305594d464218776a69f07440fd534d8d6222da9a5c0b70bc206ba9a4c2dd07154d1e360877ea65747cc319531b82320c7a986c11503721ec43d9926f0ff604dc0f9832707220e1297dc09d25eb1ec43e38128a5d70f0c20752d98202129c05b52d5813a1ed413b52978256158409c5281821607f293ac77710860e5a8d1c3c9078e1ca28c6c7810ec51f960cb87e491e7042c27148f182b249923f2c1130fc91eee03387ba8fc306e43f0400b8116002a050c085014123be07892808fcb0b043f24275811209d2476c08b261917d625e85f491d30b1497d48e780c24a5a471c4b524e9238608992d891b3021496a48d183764caa463c069263522fe0dd92f480eb016c03a45a38eca168a318c72d0c6118ce396863282ef021c0bb40a3810a028a13bc08904ed05e6043817882fb021c0be442380c2108a210c06108410276042809c88eb022c23a441f80c2107a213c061084d1096030842482f7021c0bd424580be091209fc05d027d04e602e81388277017409d413d80ba04f209bc05d026d11ce0458472813f021404f45158e5e1452289c72f0a2509e6044827888ef022c23b474f8e561d3a2d3c7650b4d16963b285a4917b1d948d143658ece0d921b1c76706c50d863b383608ea71cac3a945118e5e144245dc36d231918d639686348c5b1cb4316462f8e5a18ba459c8d91165220e46c8882904f2364413480791b2201a455c8d9115522de47488e690db23a4436481791d2205a3f6c8e90fd91e3e468878e9113234444447c791a21f1a452c8e125d51e26470878890bf238445b484591c2217a421c845108520ce4228832903b211440e480b908a202a3f9c8450fe51f7642287dc914722944514885914a221243dc8a510f521c6452887090bb229442e47f1914a1fc245ac8c7116921be463886e915b231c456479591e61e5241bc837117d213e41b884e9137226c45e489991762262445c8bb11151fee45d87fa8f17238c3c5484991c621223bbc8f10eed23ae477877691cf239c3bb48e591ca1dda467c8ed0eed232e47587768e37233c38d479591961c6a00cc79500311e3e3c780188f171e2c00c47898f1200629a2c35d03860b041bf5265822a0174932533983724ce295ac06725694b463b292d0a4831cf492053438bbe48ba908c091242146fe03491bea37b041c8de44858126121205dc08d017502de04680b68497019c125425380ce094a127c067049d0936033824c84a3019c128428181220a028d7c091235d10e60348438829301940a4414f80ca053a0a8c06502a101fe031807e816b023405a40b3811a02ca05cc08d01710536032814c829701940a5407b80c601ea8cec08f233906260478188830f023c0c3418d811e063221dc069087510f6034843c886f01a421b53418e7a48d28f8c3cb23e1474602691d0912b013c44a518f80ce463a99fc2dd25414cf60b281f4a677374c0cb8db6a673021c089819302ed4cde3118038a66b1e1c3bf481b918e206a3f0c15f03261f840f9533387561dfc3658236a5f301940e781489027163c39f875a8fcb02240e1835d0fca05da3f0c0890ff61fdc45d88e310261f8497c47d180ca073c3e8443f80d210fa3f2c7e504f14cc63008603265f13f42de52bf8d860aba3f2d2bf0fc920d644d8834a65b1dec1d84869906e21a23efc8e10fbd4cae0888153026d4ca604781d925dd4c9e0e780eaa64b084411b53238862155a990c063009a01ea3dec0fd040503363de80cca51f012c031928ea63f01348ec5205809a481298ec1d3035d4c6e08684c101d54bbe086927f898603aa03bc029004201da050d27f0141491e1ae89a08fa3052400f92468103013c04047c991761f223ddc05b019a016c3dd88d10fa24bbc09b5319872607ca98bc10103694c56044928aa62721443d148c991924c46422884307354c3e2938604a61b0efc23b530b821a4c1a984c85310c3238c430530781220b2c075526d80e6) (ReplayFast.packedGroup 6 0x1cdca998932938b1e14a3b493b812602449c880dd01b627d449d86c12a3d24ee49d8175138927d635d953d13ee27d2aa2c0dd01b2024c04795170c0616eaaa0c727064554fe049801d012200bcaa14fc38506024c00e8091005e3f0caa08ec5aa7e3b14aa1d391046d550614180db019e0ea4a3b83049f8702440478fc30122023c80d8ee11ebe054c47e553f811a023c14482851d953bc677882872189549e395953e9ddf0e3c1da4ee18122549c7708195032e3dc2770d527011a024475081931dc127de046953d128227dc04d82e7044e3bbaa9ec3690ece1cac2e3953d129654fe958953aaa7b0234048808f02ea026c7628ecb050a3b22a9dc6910e9d50f62e5943caa3b0a0ca97877d01260074048802f2a3950f6395857511d6232c43d943caa731cac486897513a64ac48db55378aee54d62788512aa63024c04785d72a6154ce0ba897a9e9b3d347a2839f1ea53d167a28e97032a3d1a7a6cf4d06ba3d12196c73b0659485e27785650a2540be2e9873b026a15940928531242e144a762c08d0122023c762902d050e40baa98c4f70b7954be046808f036540ae81583291f7d3ef6a9683291e8a3ef40cc8eb6aa5b023404790191eba0664763552b8d920abaa94c8cf115a18b2a93c08d0122023c764901b03323d7a80fd01f13255496157952381b6033c184552184620ac2a8fd3a30d5154769c886ab046e541e39283229ec702340478ee59ec6541c7bb81971dc9546e4168824a03f0dd44d64f639ec6407aa8cc79f11bd545604980910d725452a8bc093011e4cbaa8ad3911301544e4ba857512fd544639f875eaa1f00b406c8148aa1b1e6c467487790ee232aa85d4630a21542645488b70e2218ba7b1cf6303323b3aa83c193032a3a9a775c1971dd55416169821904994976972925d026d540e16694fcaa03014c05b421f843e088439454ff81120adc3df54fd84220932a7dc60301a6139aa7cc4b3077e109c9848476a9ef043427354f580be08243c454f382120e9c18054f1896e0efc3268426a9df193421254ed811612d445254eb84ce43faa74c0f301f236a2a73c0ff053e02daa72c1d7030d538e08494e183a203aaa6fc10929bb074c07554db899e10f2a6cc2cb060a1af435254d785960a74a6ac2130501534e3448683198153463589486a99f19dc33e86711975533633e9189223619348c054cb8d0618d48d5874ea9730194a5c54c980aa4e5aa63c36d05d246eaa62c6f329871e6c46d5403a806107aa60ceaf02ba3a5aa5fc6ad0d821212a5ec25b1d3d52ee12d8fe2a97301a42a952c98b4211ca3dac287013a1ed496454b7838204540bb54b5859e0c02a59c2cf071952c645188eaa6cb011c9b254af81220b5407554ad8ab252ae36086a6a953470475654a785b2092aa52c50d0b0d1f16228850d0f8a01d2a51c111022a3a623e2c7c50255528625580b70d92139aa4fc11d0711215602e8854a93b04440cb81c102ee4b8c09c549b80aa00e2a4cc61f292f1d143945495856e082c1428276a92712ec3238420a923075408b8150a91f14ec266843ca8e7131ca3942a7854e0c2e07f80b686070c2c06a8302a91b1784a45c0b103695226167838ea90f184c317548589de157c28954838f061dfaa40c7810eb951fe27e85b8a8fb0fdc292547b8a3a1c8c31d547989ee1472a3bc6bd0efd51d608084e6a8e70f2c21c5471839a4a1a20ac7810efd102e2058023082951be467946d8f361bdaa35c101016d51a61e2840ca8cf1d6c38e863ca8cb1c94320546390f623aaa30c5c30c15517e2eb84f70a3d517643a88a90c5a1c5428844918ba20f8c248545b89ee148aa2cc2310645515e3a3855aa8ab1d1c1a6545387fa514627a8520a89f1c8c31e863b00aa0f1c206544d89ea147aa25c6170d4951262ec847f0b6d1fc63f888eaa88f227c304520b87fa482aa22c61b0071510e43d88dd244121de43b8512a8830b541c5543f8f0a1dfaa1ec8d70a261c34910543b8d66123aa1cc4030a4550de30d8619007150d62ba81b503c6183aa19c4f70b6d50862e29420a5774aec1cb543185d20a5aa17c6170c7950b6958874c912721bc449542b8b2248d2a14c08b010a123aa13c36f284b07b40d0542391ae4882a10c4f10b4d507e16a92a8a83b022c25b88a4a837023407e80eaa83317642de54178786116c21b541580a602d27e3cfc7038250527e3d4171f8e07248295417838e070c0e58fc8a82b07140e19004a8271ebc4295411899a07342a385b10bf9503e0e9810b24fd503602e852f11c647ec09f540b80820174078940911a21f343d6540983320272a03c61d0d490dfe15d83930f7e20d41bf404381e6122402180a0a80b00fc223842128074c4c03a54019e76193479653ff809602d22fbc5f709fa16da9fec1d5022e061a9fdc6cf095d4fe608e8186a7ef07540a453f5838e0ca409b53f3846e0c4c18f5389878615349c453918d7e4e429f8c1870316047c2db53ef860a03a427253e788d601fa9dcc54308be05349f3937aa66f189499b465b85a24ee232ac6550cb61ca29f6c0e504054fae2ef877ea7d3178405b53e7866a0d049f2c3cf079a1ca23c8c08905821e429f1d1a308194f7e0d593df27c30eb43bf53df83561dfc3828309061603a405884e6a7bb130421c5355854e4d529edc3a90efd4d2e02592830546))) (q (ReplayFast.packedGroup 6 0x3641c783b1242f0b7c379504193ca0a2a7e2c987123a3f147f4c73f12fd3f16a87891d2082248406d89a101b2024404789e9026a3fa47e2835d071e3fda872ce3721ea111c87b50418482036c4d08feb005e092c06c838f0122023c872904106ba442a7a6c8b1101609a24c5d0db1459261e7f580db005e092c14590db123a262c4c3919f1435262e4c58f4d1fd60a2c90b874f11aa22a4049808d01224e4436186ab141e0ac430886b1044a18ba90bcfeb01b600bc125828b123a024c048919f2722485c3588980a42f42f4049808d01224e443618981055e0ac416f82250de653448d8c8ab118542f604980910da242f24c5cfeb01b600bc125891d143e262c8cfc24121fd42f636186a89fd70a2c86d8a2d1fd619ec5124feb8516436c7f5873d145a1a4451a4feb8516436c48e897f1fd6289c34589e514213fae348891d12fe0a2c34389e514253e2639e897e9e471cac2bf85cf1d893c868918f23050e44ba145c28b13413ae606e80db0126024438e873d0d5924b62e98125242d0a2e496828b1469282e31e8725063928061138634925b24743c1892d0eba1cfc4f849c78b1e5442496c9c7125a17944ea89938126023c2ed85ba925b264c293891d2a1e037406d80d9071e180c49649f38e7a1d72496c091011e41348a5835d125a04d47f549c78a4e247406e80d9011e271c2fe89d5209a27fc0ba895493ab282c2f389fe93a7036c4e7c02f0495271e48e852712ce25fe3c1875c92cf037406c8093011e1c7c30185be92771794304471ba962182a145c9932a1e24744b3893b0e3625fca98895513e61cac06d808d012200bc04785c902ea0c3c1b48767208a3b347e2828b0eee20cc1b08329049640da4bfc9671276247438d89cf12aa037406d8093012225fc4e386c10d521aac3bf861d0f0a1ba24bfc9d3012602449c88a01011a00c400e8487013625fa4e7c96712761c6c4e749d18e4a08dc18e49cf8b821df4187873706d21cac3b380930122274c4e785d913e613c49c886ab1402184435c91b0939f24744a189c70136274c049808d006200740489391140225fe20983e31e411c6e81889d312fe0c3c39b872b0ece245c2be952f0efa17042f085db138e27cc278809301224e443558a010c220f8c38d894590f614424a0c6c50efd24ee4b3893b1f12273ca9883690e561d9c04980912062250447e85c3236e235445b86b9272225124e7cf890e56024c047895513aa17042e585c3121a27448db95170b7616f446989cf0bca13b443f921293ab0da43b3902b13aa15d475c49d581260244a9c86b92722275275cc1e31d72410e451860ea057023404781ac9f130da439587672a2a24cc818951312ea172c47588a3011a023c7b181e303593d8e2e5860e927724747b18f8912ea54c44bd817503220364067808f127624027c4c5cf1f121cac4b383690ece1ae445b88d5236e24b2356c6ab0d5a1af43744f89812602449c88a189ec7173c4b383690e561d9c2ba8f451ec61cdc91088d5116e1ae450c4f63aa2a50f409289009ec31b6c3834f45812602449c84eb986d21cac3b388dd11d6465ca8a49699eea3d840ca8ea492971af4354493b83fa07a480e491daa1e0d6451a893b12d2259c4c9899b1296036c017824b074e0e7416f89e52086247435789bb0e6e251434189f4923b1cdc049808d01220ac4112891d11aa22a44dd89450d061ac431786110d55279604680910d9a54824a5c0db005e092c1d3839d21b6261c046808f035a252c4ddcee11ec60d747c4499b811a024495f491da4421d3c2ae86830cee1a3c48e8a0f1376467c2be89e5205627524b4c93b12b2436c4cd950f06b228d44b49043126a1cdc06d808d012200bc047824b0d2254ec46d8809217a089436182af05be0e741d382691ec63e241948f450326065c75c50db811a024417d952aa17b023404886c3056142be0f485830c1d410e0468091011e06b40d983a720671df4157493b92762682818c08d011e177c0d9502b89ea1d0c9914f978dae3ade44d87be9277547449d80d9019e07f4a364e47819e4f0249dc93b0efa543c1ac8a3501b600bc14180cf0126023400e80911c8e0e7418293910d5208dc36d8eb706ba3e5c7dec67f0d16283a7cbcf270512434a75bc283005e007411b80db049602340478eb713021a2c11390329d6f3adc144902b20613ade75b8ec706523b3a7c4c08d011e3ef47b14e4792761deca8e80db01b2391c7774f4d8e6e1ccc4c14f0f8d763b16a1188ca9c8f036406781fc9277543c1ac8a350506024c00e8091005e24ec1d391d91c8e3b1406d802f0496024404790352086096c6fd4e47803a47641d3951d01b600bc12580912a66391c7878f4d1c66098486d4f4d84ae09547224f0f81b600bc1258091215e42f412d8e229c8f54cc1d5877f003a47641cf83a701b600bc1258283011a024411b93330c721b1472381c32a7a05cc7cb8f4d1d4236bc77b8ebd1e2e3c3c07b832902aa49727a6c08d0122023c0cb809b1e9a3e2419489709f2f02340488f09032e3e5aa9ec09112961a4417391209c8f024488f90df04b6391aa99c39f074e0a0c049808d003a0244017835d1f86550c7784fc385120a1478c493baa1e0d6451a951d12763f0aa36cee112a927de17389f5aa7651b446d493b8506036c067953f138a0c14aa289c51276) (q (ReplayFast.packedGroup 6 0x1c9c390855aab5f1cd491055ad83da183aad5c25b223556a672b8e3d04ba3a428bbc449089e39d28bad5a922ea11548bb55a988a2114c8c055a7888e11342259178ab17038c06884a52b161392ad2ce85088639f2acbc6c90efd54d62e29534ab1300ac00d84110d96103272fce67088a397a502d5971ef527ae50289eb00e62452502c96b00c6375c4f59589122a1614502558980c65622ad1c74d0f2a234a4f5c063000a25ac4f58dd72b13375422080e301a2138c24380630b3a166c2ee943909ea148c24a8dd300c6019c6e380691ba23764ac4864b141a28724f5c96b01c6037c03480650aba15fc2b9856713b227ac2a9945f0c01568630a863c941b19f43448a0cab3f1c8c38e855692fb25f472048ef810e23baacec8610ff9566e309862c9f471d0c7d155998406128ca1f559782b224a27c8d43f22a1001622080e301a2019c7c88447089a3e547d684e909c6405424a84a30dd6121c7d984b3077e19ac7dd82c70c9a0012ac4c3bf0966038c06f86450c061804293859f2b12109a7c8c06900ce3e4412f8fb08cd71bf43bf46678cd61c7433351558bba51328a8c0df01a2080a8a7d14f08a6111c8aa514fa29e11348a8559582aa24a29c7c199271d3ba6aca9023032e3ba2acac19903263b4aac9c63726f150e627a85dd2871564623f86a4ab1f149c301558d8b661802ac5c02b00361b1c362840eab134c2423955878bbe148aac2c3bf08e555fe2eb877eaaf336a46e18da3032a37026d4d5791b52065c6fb55798332064c6d3538f813e4e3c095557784823f72a02c6c50c75280635c8a00a2b70bec1db515380ca018cabf4e838d621c6a1abc74106ae25fa4f0c4ef0a210d3e3a08355069d26de176839a934b0eeca0249a384aa095c72b496b934a3a0c4b580e301be01a40328603134618024d8cde502ae3722482c905136e27842c089b0936f15ac2b789b6920b24544828567121d3e8e034806509ea155a741c0e301be1cfc30149a592d63e8c4d28e8300ce446412f91869f4725ac4d28fa31d06019403395771fc9445639e875a9f472694296896b1d06019c034911504be460a741c06900ca018c7478df30a5a3a0a4d2c06512d601a42a98fa300c627848a9915b1d1e55e44d2890f01be034403181f104063872abcc06500c637cc1ab890f12ee056cabc839f1c39456e4b58fa322a60194034855300ce456c1ab89770482279c39e938ca2b701944b580690aa627844d2915b121e037c068806503e2080c7ea515b80ca25ac0348553134a278406f80d10406243c0f8815d2149454e03280690aa6019c03191191c7e3f940ae890e9f4725ac7d1806500d2154c033915b22a63ff487e852d0ec21cf43a0958393ce09044bb4fa381c6037c03480650c06180439f89a389fa155a4b5c96b1f46268aabfd57d2afe372c03280632b03054c6f3557f80ca55f40318e10aafb55f40ac815f1ea155f67ba81551f9d55ee12287d3027d55d68da89469f47038c06f86010c0614f47d187592ae7038c06884e3202a487a4d1c9a312d6038c06884e909c640543c093b0a1570564847501581c60344274900d8d8e138a4d1c96b0b2a1cfc4d18fa381c603443ae878109d1268e4b589291f4655c41ac89a302b242aa4d1c06900ca40548068fd5089a268aab8c06500c641c66f990711c393e8e06f80d12ae125ae49480e301be03442c786031f4625acab8957492d70d641aa896aa0e3054c6eb496b81be038c301907101c20e344b595732af301940318df3065239c2ab9d07100ca55ccabbc25f202955d603280631c3a55cc7ea4fa39252037c071858f0c06018c0328e651ffa05547d1557381be03440ac8359040642aa838c0df01a2019c03280631c7e3f940ac90fd20e255c61ac820292fb095472d496b92fa07c44b5556faabe484a4d1c9b7120a07c44d1556d84b64472ab5ce0d04ba383aab4c25f04ce419a855c06700c641c470e825f2155559e2ed877eaacb3e746e4825f1f155196366823128ca0c721a7c06700ca0c441a7556380d2019cab0c6150cd1557e43f889caabb475c010824aaab71a843518662aab348a41cb42238e461c9c11155578bb606d2aaac3bb0886107aa97c04b2a5d494e0279252aaa7008c0158031006e464c29055519096218aaa7d1f7087155362678438aa97420c12d9072aa93039c06b8202aa8f1284aa1c3c509091f9e089819702f116c62d883888f6b490c125400588ea1b4c44d886680070d74143800502ee000c00987b4800b1f9c93488150f6609d4002809caa7f16840be47b5856e1ed2a9ec1c1022a04fa1e9c3d30e5154e615f8244aa67071c09f5363838204540c9815326c554be07d807aaa434aec3a9551d80ca052c01680eaaa2b2354454862caa2713d4a88c7470e5151b635b946ca6af4d5c236546d87be1a24316546983a252ba285c7150a1618caa1ec47f095d508e30a863aa783123443888aea74318f431d805528d14c8e467886f092542f63a38550a0830c541914feb8d9e02c41574fc587de100401c498b8d720db411382e50535261e02980ba92eb024c04893a092e324741458feb130e262c3c18fc5130641044c090bd0c261ac4046809129a218b411282b10d9e0c744b8872107be0f8c3af896d0b2225d285ec28b1fd6261c4c58fc52082260435890bd0f0622a4460891d01b6) (ReplayFast.packedGroup 6 0x1bf46fa86670c96251a4ebc5e1036925ae01583d900c60194220823b11eb37ac2228df480b30c44191402b8882241400289e302aa23d41ec844d088e00ac02c81110882038c068806713ae13a427185272b7a16744b5909b2222072425c80f504b6215489c82c70e0245f250ec5dd0a45278e015800507b224a40a989e2941b069405a49e38882018c4828e89088a38524ebcdcf0b3504b609c87cf24b204b248fc4ed0a2101c62e284f10a2100ae220805900e20f6400280e301a2019c031891f12520554744802b13c6275c6da8e0d0c9628746e88a0c93af110403480670cce397cac589d69cbf038c06886fd09d1275e0aa84410056146c3bf402b8056006c208840d2b12397c4eb86152ac656dc3ab85989cbf1d642ce49d780ce018c74489d70c96241470649d793ae0494aba49e3888216344b5852f1cbe278c3468e8980c6241470f4e5f81c603446e8c40309c5373e804896a923f373c0024915808237423ccc7990ea5242ea58860e9213167c2fe48d18db6199a3c5c1bb01f2215220dc39d071910662d0936280b30014aca8058847b06640c98ed680b3001402c83d902ae14b40348065121e154c2f2891512d615fc4924059800a04441ec844100c623443c58e1b0376016420d84190966247c48781391d123e8c3e78f2912161ebc73c83dd008e2424ae2849b1b7101664688063000a1e2c70d80671c7a0f6422080e301a2016474884451cf23ca411d8e891b720efc9e6823c8f17110407180d109d2397c3c2878a9cbf110407180d1000a0f6446884e3090e018c08880e101be08040c88e5f1b7201047fc8527201e1f3c3d780a3013e0a0c07983011cad403e03180671c7a038406f93f502764eb47374ff980c60f6406f80d111a208040718e5f1b7206447fc86031d1d3fe6002804102220f649b48fe09cff0e6c30788419146210272fc063088208ec73c84451d2123460318071000a110406f80d102a6386c468820291f31b2c8da48d187561e2e07180df01a2138c80a91b503f9090e38f872706a101c6038915300c60f6422080650486379c223878b1ff1090e002807102aa090c038844122a61e2e07180df01a24054271959909d1090e1ec80631cbd01c61ec8063048601c472f424380c601c40338e370882038c0688a05094613a49dd8e6704ba394211ec041010a04440dd95c501e21ec43d6926f0f1e229412181368477038c06884a709c501c60388069229e11041ec844d01c6034411d9159092a138a11dc3d9089a001403390ff04b644bc12b90cd00ca3ffc088803d0882016404584b3077e08ec3e793f5229a08f484888d1037639fc11f927a847b038c06883a309c613a447c93ba847701947ff806721fe038406880590f16572411e823b2246208414e81bb038e0c0484883a322994026297890e9fc3072429781389f23096c88b4f298056006c73ac495238238aea2f840c87b30f646dac441120924f6174836d0735241607180df01a240540fe84e309d217847c848f981be03442f0820087b324141ec806900ce41b412f90a2917f142409543d987b206ec482806500d2019c7f0825f201d0f66482800502be03d401e844101c6037c0688069004e138c2748487117e38ac6da85dd0bc2176425181891dd223e449e8e7508a60f6479487b12b8a3cc2794c03d00d2019402c900f1cff49bc08888d1047a1e3a73ac0e101be01a40328f292012415cae28111261a1ec48af926f27e938ae07180d1088213a427184a91b6b4eec12f806904b644fa45fc0e301a21104271890500d2001403390f7117e3bfc253910d08a6445a45fc06500d2019c7f0811101c603442718487202a057c07a803d033257149c787b10f66142493792970ff622fc88981f50a4e164c4b587590bce1dfcab985e1127d2416031806900ca37b40028e61120a454470b81bb0222054c09c87cf0882018c0348e1701c6034427193731c5601040238db5094e39d2715c4870f5e018c03480651bda04440338e3b00b257146da84a71cea126c7158e7f1c920ef4ae44e2b81a2006c059806700d2018c71d95c7053e38ac12a8e54ab8b0664ae255c781a2006c15080b2a6e7121c92c87af00c601a40328ded1c2e054c08881912b8e36d425393731ce95726044820d0f15571e02095c581e2027a8a8c44101c60344ae291510756138c80a91b4ab8b037c06881fcab8701040cb812aab831f1c3f14dd183324e626e7c153125127ae02080f1271d244e31d87230a45241600284410a4e01a403189051d02166c4b585e50b2a01946f680e301a2138c27490150bba3e4470b8153122a179c48984f70b6e1254291400580d2018c4f580051ba2018c6e78063088a3762adfc59d0b3656f62ee84f50a4556de034806729e31d0c3344fbb91b61d4a4f5c9eb140b110407180d109c527ae0318a0513d601947dd852f1b7e11347ad4fbb93d6281422095b7089a56dc24384b901c603440338f95092a13a47d983bf2b7653c47dd870104b63e72addc8532b73218423a55b780c6121c25c80e301be0344033806500b2009c6df8dc72b16128c24a84a709d2374c1df8dd90c96238c429886108e6167c2d08dc103123e440da55b58f3a1d4aad9c06900ca1c8c38e855a940b1104ac580e301a213a427184a314093d562f389ec940b01a40328f5500c637447c88a04ab63)))) (q (q (ReplayFast.packedGroup 6 0x3062a23d2d10bce511ab36c72b1d8959ae2cd851cacd3034407184e6accf07440d75665859603fc1824a878b0615a42bf8a86acc7598c2b885851955598e545856d1551598606b85fcacbf080c0d8565d81d2035c18247bd835e1ef40d9565b895e04042744bfd8e6a1cdc5fe5659a3ee595e06c8600acab179ca238be0aca71de43ad565183f20ed2b27c71f0a2e1d6ab26c6690cca133c21b55ed8d9657b2b25c16f0b4d59260f181aeac471d94b1155f5916e20ec1cd489189ea57d2441c8831121591e35c83d8ac8b13cc2d156438bce300aafac58d2be91b8e3c086e30cce0b343834d3f8e8a18843944b49969234fc2e48b529693170c2e78b48ac8359042e185cd19c5590667585c71a812c2e58585c3161950b6395942cac7f0f5c291563da3561d32b1dc6c5284558e63a18728965f58e42e685cf165d58e667285d5169958deb1b8ceb0baa2d52b1bc5cd0b9e2cd2b1acd530b9a33cab19c5d709ee015429156318d7222da4a2c945115d58be0d482b0ac0f581c3a6562d91362162b15c6b707c6542ab14c57307c21442b13c8ab1079589602a8410ac4713c4a85562187c65172b0fc2390cd1587611391ac99c317142e885cb19c1586e5b48baf026a297aaaec1052ab93e0e7c188aeac331744467464f883a19f42b6922111b622d432752a78c261ccc95354458c8618f42039444ac2f210c96156158e7e48d2a85c72f2a1505b643e87dd02d9584e09a887d0fba059ab04c7332c11584602880ba87a70f441e94b398aea34a2596c10d06012cae59696111656173459c56118b9e17546684b2d8ba2172c2e98b2cac1f014405a560d83da49d2b05c2df05593e0e43d85149edb3db47c181951d694b5e0f692d6ac1319c43a754638d6e0f626a8d4630a2934c66a8855f1a6147ce3a186629dbb47cc3174ed3810a021c76e8ed32bc2021c0428a232a0a1934763560791aa223c5f0560583da079c55b56038e8619b2b00d1930a3d562eac58b0eabff17742028522abfb0dd4ae355fb800a26faaa5c7352a9557e60eb838aa88f223ca2355e78d62579aa1ac575286a1d4a26dc4db01d54b5e96b9220abef05bca1054358bc223744519434abeb1cfc2a855f390f622ba050c041014157c611082130c7957be391871d0aa157b61fc9422abd7075408b8188abd3042c27455e78d06579645b95e391aa1d4aaf0c6152bb1577e309866f0d6254a2aeec73f0b1e1542aedc10d0611576639e8662993f15a42bf8c9eabaf140439455d58a020514a2b55d3a8ba2352ae8c2c90141573e446889c8ea304943a855cd911a5082ae5c2f9056513ae2758752ab9320ec91155c7a576465aae2c1cd01d529fe53d841d14fd570e3588776ab4f0bb4a37559987c2532aacac2cb0611563646a874cab1707a453e558988be199a656c5730aea157c65655758ad22a6aab4c1cd0401552e2b48ec480070aec00152c1837e4b023c8c1c30f214d2e07f934aa61b115498643d98ce20f6248ac0f112293f0eab4954a9de33f0c778519f8cfe467a99ec0f5267953ee26194faa81b0724a0652d5856e4b5276bc08d1dad067e1b5819eaae7044cae1556380be5722aaec2cd2ab945d6ad39174aa6f1714a9b553f838a54faa1ec5d92879528608094a0a9df12eca7754d38ce2534aa71c2cf29c540be277902eaa73074c301540980825022a14c6b3285109d61608274a9d312dc23b54d1896623b22fac1cb0be9239e16188e691c7018447148e182be238246cc03b11b14a6e10d929a940b076450254cf808257128adc78522b5259e39f8966a987073c0a554bf81ee53a2a58c66f29a152162e59484a7ef045c9fb544b8d8a50ba9aac10126a946de39591b6a8071afca2545b183b216c28d7c2d3235d270e2e185cd13854ffe26893e985ae03aa9e6c4cd0a76505a9d6c76513f94e3e108824a852f469c14b53738b1614729b1c675044e1ae4a434805859a09423dbc26b290e22a440240018f6e00040089402a61b114422591110bfe445a94dc333049d47a6108824ea2fb1ac431651598c2e1afc31e51538e3214428a8d4bf0d4d453e37b94c30ea5444e1d392b888470eec211510d820202e2836c4d12535415e1069538a04b2d141b58c3a9dd7290451f8579149908f611e8eeb20491a3e3a38745087519e634286790d1e358a80bc7450c2a198a80ac6910cf6330a807c1050611402e34986911979402666283df19e93fe633786850d06330a7d1ccbd299e32e2794c6b10c6a46c437945b1823e16c276bc06301f647a2761c46b2a5d3a2607d93fe9cbf084c11b4deb89ee16e20cfc5c9033d374631080389b9f0f0c9bd4db5823e16d41c44a05899256324f1c6c10c4611f435243498cce198c1a4874302a125ae166824c928f15942b585711a1d241603f807d01ae008c21b48f58d6e18b21ecc7330c2654543a7423b8d6e46b2015c0d100364fa4059400580ca018c01583d90882001411d89051bb908ee220844d00ca24147eb400580560f64002844103c623d4223844d140a08ec4eb896b00ca038c068806900ce4054274877f0dfa3b0c7f390170cce0664326894692d70194251900a84771104223844d00ca08ec80548f58882038c06884e3000a00ac032806312d636940cc81e307b2110407180d113ae405427489e3094623d24f1c06300ca019c6f080690efe) (q (ReplayFast.packedGroup 6 0x2de2a5ad37529695f161658b2ca553035c1804f0f8f0a1b149f587850d8a1dfc01586c51e1e07e40fb97c505f60abc86d827b255257ec07557c5a8961784be152a98dba12fca014f0fa89608c463f944b0f0a00ac11a807d1e1e0ecc1db82f7035a48ec9544f0f8b3a17842e08353035a4fdc7e98a7514d2297c5678a990ece1cdc1b4872b1e1d4ed606a93b4af871b1430b97c1a7425e9abdfc1d707115ef61e28038af7712fc2424fd39fa63df46ea81591ead5e5600688a4ae2f044409c537185f60aca015d7950f0a1b14a25975f046201443c286c500561dfa537c57514dd00ae3c2808d0bc200ac05b80d501a6035c07f971726e20ed27e9ce1b1be2057c7e94e1b82a6055470d57b989e6301abdbc3d109095ed627a859aaf675b0cbd257b186da0a42b61d7912d8532d61b68cb4a25b398c896825b21f559860699660995732ac2de57af899a10e2bcad7950d8a4efabd6c17f035e073c09057ab98920dd460f57a9aa0e1902af2c72b2bc95e9e30b86c528061aac109978eaf4b0c44a8857a38e4a5162bd0c4451d015e7e0c085b8af0b5e143835767aece3e9abcec36906da30a2bcdd78d063d5e663a297830e515e5e35d829aadeb19fc662566387865e32543ca872cc50a461728290ade35bc4b7a5795aefe4b62bc9c5350a7a0852bc8c7472bad5e3e35586df05015e36189831500715e2e1fa976e9d8b1cacb378ec4af070c5cbc152d980a64b62bc4c3350e515e1e27e974caf0b13142715783863200e2bc0c4c309c55dfe1188c6caefb44d4739825b221543be6fa852f1d09396672c90ef04ce38fa72cc25d04be3962ab6ce932ada4512bbdc2db04995de6894917106ba417abbbc4c30c055dd63868510aee707c4bb8c5cd0c1d4c7698e87bcaedf4104191831300715db62e585cd19b15dae1ba83672b8d3d565038f5513f55da67339675a25e096c87f56018e8e140418c8728995b177cb004c7facea5da2636c32506460c441ad4c53995a314c636857318fd32b665685790aea313abb4cccb1a4a15cc6af5767a00605547375765956a5d8e2f38ab28003018400057618e921ca2bafc1ab0efd5d765fd8c3706be31baa2bc14728ad5d6e1b38364aeb30464394575786320d2ab9ed73d21ce097c72857558bc24feaba9c38903595d4680a8cc10cfe331aba7c77b035d5d362ed85b6ae97080c0d65749946219fc5105747adde10542ed8484ae8b30741ba8c46ae8704642ab4d578482355aba0c5050b715cfe39a87331a695cf612e82671c6d5cee3599526989b20343fa4561ae7631342bd856114f55cee6328c4b0ade29e2626ca770aca3132b3bc051016d59d6b3b9674ae7315f4547573789321dfab50c4f10b8a5a82b9ac7430cc95cceb999735151e158455957358af615946575733995234142b78aa6ae63155c9e58550ae5f1c7c28e572d81aa034c1c6572b878610eab94c6731ad95c9e88d914304b63a42b92d66f0e995c8e3a28664ae431cb4af356a1ad422392b6fd6df05355c7e1ad831cae3b0d641d95191915223048c84d29956e15c469457198ad25c62b8dc55b08621672b8cc5831555552e395954aae2f1e1490a83b6ae2b1c8c27c964cae271d0c3948dd18c3e374269fcd3f00715c462b88abeae1f15f455f570d87e2148ab85c4f5289a148c2c5970980aa103cb83c037046d3eee7dd862eae0b162ca2645a589e61692b81c05526d55c0640b883aadff0b9c13756fdabe601c2b7dc8450f593eee4568fbaadf315f42b18aa88b4b1cec09a85e70b495946b2880ea91070f8cb7c45a591061692b7cc3e119295bde458880b23155bd66a085c51a215bce05689d6ade3172c2e18d06914322ac45056ef8bc25b82b76c3e119b123163c0874111895bae39f858f24695ba62c78760adcf227c30756e582aa3fc2b71cd4925a234e2b70c6c708295b7e40e88b09193232437b56dd85d24644b64d6c9072946c68d886f6adb7040c0da547d8b2251f2b6cc2410ca1220e441853089b7134c26d56d7806e141a42ec13502d5115e457885d08ad5b568d1840eada74f9421f56d187c601c4af98634ad9f15542ab84cd0c015b361eb9404ad970b6c3da56c98f3620fab63c0e709c55b16172918aad8713fc8dc56c18d220bb48a756bf82360532ab7d56f0c115af608582032d77039c27356b985da2deab5bc46f085313fc21483d4ad6b160cb5456b384823f92b0bc36d03e2585c3bb56b18e7e5abe1aa8760ad5b0b9c37956ab89fe1ca2b54c6912d4f0b9c8a755f788de57dab52d25910a55a8e1aa923aad4322342d2569f83e21c6ab4ec75d0ec61cfc2ca569bacfa5a6602981b2ad2f13cc2f39212ad2b0ba43795693880218fab48c2110cd15a3e46d88b50ca15a3630a9686ac9305bcb2456838e865a0ab45c2db04955a2630a863ead0f10c48f956858d8a5682b41c4310cd15a060f8839aa41b4834910567f89e222f2b3ec1af036603f405b567b972a19f45e15679804200dc20654978c2a525ab3bc5750af215f454556759a2215fc65456719a22160c5534d0f85ce0a4a656ccad18cd32d61728394995b15fc6254cab8992180a651c0cf01ba13a264fcca3195a327cb384ca3994632ac65a4ca399fa343c2b68ca29957158c2bc8caaace710dc33354478b86511a65accb50ac234b2b38cd030ace329ab37c7370e66) (ReplayFast.packedGroup 6 0xf9a07dc04b01f5630e028946ab1631cdca9d55d78c3a575ac56d8c3315a62c2c63c6cb0c854dce27a9372b18b1b6ca03580f81220b5cc0758c3833262c2c60c19903263b1a825c089010e412ac5fc52d3029196e1d3865ab0471ce41209822b17b130421e50c3a1864334897825521fd430e861826304b2439a861d0c304ba42cac5dc5dd0a4962e61ef88f4a0431cbc2e988b69dcf40840cb81931dcd4086768819920413d9e7b38eaa9ebb3d7474f58b7a71a1ba2c5ad37b1efb008c03d4f699d5e3da40ca8f7cb1673d940ca8f789ecf3dec0ca8f669ebb3d740ca8f6eb1633b8c0c98eccb15b065c80e4d6db15a35b2814c199032e40a2c57c20d0fc962b633f868b0d2235826b6cd6d1ace19ec6b14d6d8cea1a1c6b658ab8d1a359a4e7c9cf01d562a612d8f04a4870944126833f2485629e018840eb14b00ec04e58a3822a04e210fc21f050162863e38130b13f1324aa1582d83760564c16589d8b3e0622c4dd18104ce44ea1e4c3c9081d373e22c8dceb13300ec03a58978d6a1ac45c85895830e624e00f989286c30c3c1b04f4f83b2061a6e4c1dd029d26e67a789b91b913b2604480871d91624e01a840eb123054c75253e7820e4f9a5a7cb4f149207c458852dd82064b72c47c1dd238d623610c82d30495622ec248251023603940a458898e7a1cfcc43c25101ca053ac42c7bd3107073c0d757cd822e5f326a6c14f029a034c00f807a9613353468985751ac529ee26383cb087d290e53d81f103da290a53dca7b03d22c22c40d88119022a0c0f48b16b10362045aa81e7157d62060f881ed149d473616892f7239958b6b1686d2b0ff12f43044fd58d7e3f52c3ec4bd0db161ee02e805f065d61e63388652b0ef1b24156587588fe5062c39c2db04a161c60ed814eb0df15f42e9966ca8c3179ca3056e98e7e5ba2c36c5d3024a1452a40c355290161ae30f84330cd161a69fb855ab0cf176c20a56e790ea5b9a0b6c16d0a292ee6264848497531c9c390855494ab619c52b857514a929765d48bb90aee2972c33c5830afa2e92c32c6c12905618e30e8664b0c312fc36e86a4b0bf120c2db585d8a02155ac2dc353247561661b588b6b0af0d4c9ea585585f650963c283b48fd70c3c2e7836b284a0dd43f5928906c1614e02a97bca8eb126ca3a585186d6242ab3ac06b2e7a59d2c27c5a1206d49c60e6808f021649c2c26c1a5039a061c013941ab0971b1c3678302b093490c12757fd807a044c0c980f502f25ff403a5847839214acb8b584589725552c21c09105a603aac20c4b3077e107ac1fc459271160f608981b902f1088614082210d494cf630381bf26791f1601e87c4b0770e943bf536783924d9ac1cc3bb088614341f25837820212fc24d80b5004612127a7c15f02b23d3aab8d08120fa14bc7e64fd58c2e1a9a6f5c5d71bd53dfe36694229eb30194ab88fd51efe05647ac4fd582aa057c7ea50ab8b9a22da732cffd21563992c1ac46f0d4960ce2e68608b06305d4968582f861e0caac16c0f503e64a4c03a582b8d7a1264b34582987fa501291ec57f255a48f2c13d0f70a5e43f2c12c15502a6387ac11c30f06ea0caac10c6c90f0a0bec383581f826a3f9ac0ec6c530370ff4a1158198d921bfc15958178cbe5deac0ac15330295f6e2ed97daabaf1af4aeb575581625d5276bc1df1dad50f6360943ca81303c4a0454298b9a50a2ba0c5db2e8108ae366822aa8f3175ca3c529782ae4a5a741c72d1d05208602e882086ff06f41bf53df82024f7a3f0c0f50fc160560dd9716ac631cb4b1855098e5a5422179c2f905e603aa2e3c5c71195604e17691bab0230c5418f580f82164a82c06c2250c694aee95d874e8fdf172427881250a261fbc0cf580b83da173c3054fa19f42398c0aa8ffaab970294ae558098d4e46bc336565f811e0234b2f57a1811a024c2574e79a2ea39e4bd08e90b00f5ebc2aa517fa30e45fc2268e8eb00b5e0cbc85803811e023406780d92e951b8621a86e123e5600638f8721024103ee07d80b6afff18641fa863a800703cc00145f78bb617dab11c5c52c4526e60af81531bc9245e48b857f0b06241a48bc9170b0a26e24d9c5710b0a26cabfed2630f49197632e8728aff7077c1c545f7ae9a16f42fb81d901d55fe625f84e2af171d143344f0f88125e2a015c02b04623c3c636554b8b9a552abfbc4f709f60e22115c61b045618f2bfac0d527d95fce0e68388afe30c641c457abaf56323abf7c1d103595fb6b638600ad571d1cb5557eba1b23a4412b911aaf3708d4bcd57e986225262bf3c58319a156061a08728aafb55f470895811b955f9620e8d3aacab170cb2a57c38eca1d9c61e402b9e1e5f0c01581b328e206d2bf1c3f509f2148aaebc6db0d4d447e3a195d692b71b1431e48ff91fe01cc4ad50bf83c606d2778cef1223e3c3414690beacbf033c06c965eaedb5db468885d119d55ef604997bcafc35e0ca8857dfa65e5ddc2dd57dd819e036c18057db830606cabecc6672e6a47c2ba0c1832e81544627e9510ace75cd4b3952a981d24aa2bebc2cb05a21a9abeac6170d8a568436d97d3a9ae1a9abe8c2cb05015f0636286172f82512abe7c04f00f95f0ea2585e10bbe5f0ab63c0d32d8d5f360ea814aaf97015431d4f618d8a3d82be4c2e504dd5d4e18a97529003039440057c786ce))) (q (ReplayFast.packedGroup 6 0x17408a879091c7097c1338f8a902b0074067807b011a024415588e311fe25ec40a492f81b2033c10080911dc23dc447e893703e2250a471c091011a0aac0478dc11b86238c4978da2930326044cbc3591f112606012843108be2602356c25f0d59260639e80dd01b603640678093003a00bc047875b0ec24d04301877b06aa0c248eb85bb049639644ea89f092f70a241438f8492db1b0c4ba49678d9e46d249ac7210e4a198a433c6b5298d05ce04680912a55025e0aa8f9e804b025c0b98a1b004a219c499c74101b6033c046809129020d541848a030eb9219e01287411436037406d80cf01260074048802f06020c44a408355063a1d74b3a82370ef209349d190168d5b036406781fb011a023c4c080db01b20e14a878937126a24cc47e83751fbe05547c740259436036c06c802501ba033c4e786ad13a6259c433938d1449219e4e9950f01b603641c6802501ba033c4e78093011e1914340897b0b7a1dec2ed86030402204c4b689971376219a4bdc9d301ba036427e86028d5b0094049802f011e25ec2df872323361ab24bdca1b004a036406e80cf01b6273c12f8a1f071a024c048808f136a40d487090df0b4226644d3837512f526d650d802501b2037406780db139e097c50f950f011e0e347e3805b0126023404189b5207a40ec7638fc1207212d422680ef0a5e0b043cb9840936b543c50d80db01b20e34133825f004a037406789cf0126491c8828fdf220643a42d0852f089a0c244da96eb13bd287e06d80d9071a024404790e32212491c81f4a1b86ae24747c489709427097c13382652161283e06d80d907151e362e7836b0ece07b4afa417381223d1450986750d0e287caeb8a2682e305c40b9878c812f3d1404b49d18d9627424f4c0cf09cd274665183f92f41260e3258e86930354b47ae81931293065c76f49219dd23d9a471c08d012226044718dab050a36c2471c28705123892433c9490d0224e240ac08d01223a8474e82851d4509d674e862b1d51025e7238275012e20545078a1f118a1a1c50d48659c72096471448158cea286213ac097124209d406d802f04a60364048808f1c6637e41c792471c711ab606e80db0126024435642758c96289204bc0db01b2025c13a8745071d09d613a861d0cc509d640a938d012e260c13a4815812e036c06c838f290228d213ac0dd01b6024c04893a30ef21d744f4417b8c3a5e2a04bc92100c2024c04680830122023c51a89d12a1e38046f68fc711c6376c6d28de31be637bc2d084b9077e11dc16085a106ba219c4328869102a49a43e0953f02f6025c009827493a70374b2b48e393a2543c7008645011a024404788e31b76381c727835d0582274c4299263296e065c6eb49d381263a2c1df84b3011e381c0468dbb00c2037406c80cf006200742108441088a39ec207848709d2375cc848041040623bc70e48e38e7a19140498031003a024404784b90a5e238c7018e4b06ba274c21384250776110473b8411112227c24e9c08f0126380c046885324c64ceca5b48e38c8a023404788e310a6498c6d789d31b4e0d7408a953e9b5f238c42b88990a5e12e40e38091011e4bc46fd49d38c8a238c93b84b9038e018406e80db0106023c1608daf24f603cc6fe89d30cce1c04c5b4e018c8a024c0478e6d1bfe37b46f48daf1ce137b604980dd01b2033c04793310c02180c3bd85d91026138a6d7c52f0b4253e24e8c73d01ba036c0678093011a0074048802f06ae0d543ae87790f024e8c18495d9055e2742501c779055d27a65098687144d26066d78e23051a3912490c921130228d24c1c0db01b20cdc1c749818e7a26043ae877912e926061aa891d01b600bc1258e3b011e38040488e4901b200b40a483851bda39ac1ae92fe924324844f486751306036c017824d1c7609041aa898093d319d450949bd89fa16fa4c1c0910126037406d8eb90eba1de43c0951e9243287c4c18e81141e1a3434389bd14365bac4f48a030ad624824c1ca0f01b200b43468687137a286cb75814b13d224847308ded026a1d5ca408982a88b1b2ca2259138d9618eac88c6c90829643e01a850328323d3c2db4c759696173c6a04b0b9616173c2e48c7481ff0ac407f80b4b21b0dc42e788b6a4fb0a7c93e590ba40a0edac84d0db0515641e08881c9027164162d991e2b2074c0c332413b822204eaa65c6b129955946428888685e70bccb285901ac5a1092989d313308163fe24d8101097e1392c7ec5cd152163ee3d794ceb1f311b4c7bc101094e5052c7ac1c72e2d63ce08482b2b1e31cdc95d58ef9a16160c5504ab98aea15f455c58ed8aea15f455d4d1d9a2e34843378d1cb1d719dc3418d129a2b34543388d1ab073011cc1c5765aeca2afac74c74506a1639e2ad85550b165532c72c6c331c7187435358e18bba6192b6cc7392db1582ec3988050e0d0e561b3837506be0e54138960ab1bf0bb4c6ec37531b71d9c1b391baae875d0cb9858d985b2492cc6bc24b04360c72c6ac53b23e1634ea2e958cb1a31b44378536d80424db2c67c3130639633618198cb8d9a08c4ad0582f8d9a18f2c02d805007146c627b9448a17746c431a4e31848260ba4bed0bb12fa38c285dd0bb04b6095c86450bba176098487858c989ee61d2907c7350bce483aaa8c199008203c404e86bb299d0f9e1de84752aa2) (q (ReplayFast.packedGroup 6 0x17403781d11d4e0b240e98eb1097a073474c8087036e1f0441b8eb303a23a9c16481d31d6212f406980e51dd21b5c37586ed239e3a8a774c0e701ca1914323824d2536490c755821d0a823ba210dc21b049523c60088ea1084e1914a8240079b4603d475381b701ca037c06c90df1d6a43841328e9d1d4a08449c79503220a0cfc19983270c8a195c7558729089a440c75881d91d32528c478925d0fae47e4754885b0f523e2c03a8505000e108425994a8a1c343846d150df9b46437c870c2671d45437e6d180f521be3a640ec8eb1097a438475381b701ca037c06c805b04ca3a747528211271e440ca818327067e0ccc75586590e52047c7c58ea925ca4974bca87a2a20b039432f94fca20703d40db80d301ca113429784b900020b2415d82c11d6a3a8c750870121c70a7418250dfa1c2368c8818eab0976437c87151039b46440c86fc21121bd440e08a90e11b46438c25b8ead21be0f2c0db80e701ca037c0128da3271e0c9c92e8ea900aa17fc22c97bd2f061964bc88436a1c7045404381b701ca1eea870cda305860af47508ea329ae437e1328e9ca1b30c9c12550cda3ae368a7e0c1df1f8142c6267843e84330864c468ef9027940fe15b82c31d463ad408684c5260504f608282cd049a475c74b804f1d52191413a8e9b020a3acc19393e71d5e113c0ad807f08c23aac296813d23f6108a32dc24b00660532283c109264d0d0e03383430e52468c08d91930a0d09d675290b11d2e40fc755906d1d6600940818063263e47648e18e9d04ea00841318ea3059a557432d93e7281e09347578553202e14b469950b1a0da3be43e8503f820640fa7bec4611efa4712836ce9f1d663b7c743ce871d4540fe230807ea07b19141698ea1059a3a8c16d8eb500ba0ad4a7f889b0dae1bb475947ff838e0174194800f24f64a2c3ff80130489003e006800f2af540ee15a82cd059e3a7c753820d065240e612287d32a790d160dd81bd1d2e0d14753503584ca3aca815cda31fbf099c7594fc780c604140754fc381120b0493d42b985720afc751930b1d413f0626286029f7b0f2c8df4f8ba346526a7c2cea5067a3a5a7b8c0d501ae1ba210dc21104360c8a7b4ce9d1ecf098c7514f47809e476277cc33d1d493ba6393871f0c8a191cb698eaa9dc30cdc7524edf84ba3aca75cc10f25f13a2e7598e8784b2481474e4e818c9a0eec25d84269cf70a8c96c4e77aa7a4b8ca5b4e6d814a06d2727ce4f1589398652c8a958d762a52725c6b91c95393e5ab8d1918861fbc6a14e4b8d6e2e8a529c6b714a5392627a98e69a1315f42c18d0892d362b44b44e4584ce38ce13090d89c4f322462283751831389660b8c8706ea310a2a0c5410a6e1ca2711cb8b16d20dd45bc4e2194d24ba45414e07a32e305a701c61330f138060ae816302ca3d1a6fec0f52519297652a8a5c9bf31d1c2aa4def8bb65e7a6f6c3bb292504f60dd852d0279378e02a84129bb70dbc2e78e7e9baf1cf46e9c6db30c536c600a841e9b5b284c86690ff04ae399a509ca1304be09647134a13a166099471b4a03900a6234aeb49b5936a280c6d8825d1b59280e12f82671df126d678f98a91b7914d6b9e976884431af43c08a030eb6284c11081ff136a1c1c29a93e7310236ea6e0c1d90b56062a6ddcfc32ad6387a512c10109525e024dac6bd0f021dfc380810d2f02125c35286a90e4a535c191435786ae418412f8e0a86af099412c8e0c84431e0435e8a030eb626d43bf859506ae28943839821021a0bdcbc0849704421aa2512c6bd0f021dfc26186df0e0228942fc85d91b5723cc7774a25a39241b41da4a1f8e4a0c6c189831507aa015c01c4a138986619cb7797ec8a6b1e043ad875d136a1b7c36d92430a6a1652471d56511c6376412d8f9491c7238c12e8dc692fb25f45128a13143e36aa6d7c5cb31f936ae4be8a251426389259bc24d06a12c766d58b370af62c726d5c56f0aca2c6a6d3c50d08862a126d2c62b19492e360b18da8944f2fec61b837518dd27c661d8c0306ea31ca4dac6bd0f0227c4261875b0b1a26d42fd96c703b26322512c97d04c6099412c8e34943f09747104a1b8d760a62508c6bd2fae1b7c3834a038e7e1c7c26191ef0c065b1c0ec987493e355fc8f749df98aa0dbc1b38af693ab1d9c615419b8336262a4e9c6b71719273e1b6836f15ad1ece08a87b10f5a1ecc93787df0ff649949798176936b163430149a7820a02024ccd3a1081516a624e85a9313d2606116915892f707b40cf494389ea58e249bc4590c7524ce0498091271524be2e6890a8d5b13bc2b18512804b3d1401286ac91ff13c40928512902b465c90d835e804b3d1404895d7004908f611e8f68804b3ef401246ad804a1ab43488a108d5b1a2c012ca35003a00b401280dd00621ab421f802f2a9e204c06d809101261de4b7586e90d511ab606786ad01b2265c101902a8f231decb2f46ad9302265c06e8031004a10dc356873d06220d54507834d0a86477a356c0db01b2265c017824b0f2200744c080cf00f60804046808f0d5a36a44aa4791803a2604067807b132e036410080dd0062009421b892f102a24cc27480db01b20e14017824b005a05249a0853b0d5a1e4240ac01d019e036c0178301102a3d1411b4791812602340478dd31b82370c6d18dbf1bae373425a80f1032a) (ReplayFast.packedGroup 6 0x3a9c1d18384848b02240458ea10d423ab20becedf1d460b442f9805f1d2e07242fa8eab0a5e01dc087885525166244193832923e63a9a00bc37f1d3e472400b8eb5004e00b400382d125fa005c2628eb4802f0dfc74f91c9002e03a42fa8eab06fe3a7c326805f1d2e0704087800705960b3c7508ea7041a40ec1ae83292072149c4738eb10ffa498c484817c802f17d4755837f1d3e193402f8e97000e195c00b813d0c0a3a8c1948ea70413106c752401786fe3a7c8e4805f1d2e0dfc74f80171d4a0ca4753865723b1005e2fa8eab0976017c74b81c100ee021c02e87c110b61efc401837f1d3e19340878821048a3b7c00b82091d46108474e844100e647446d146578bea3aac25d837f1d3e193402f8e970382021c03b810f004e00b400383270c0a4a2c2978edf0cae3ac2302c5f51d56017c74b810f004e00b400380ed01d6130c25f8eb1281a3ab21bfc0330c0a0dfc09e896b1d450dfe0b78605106a00cc45c82d305b20b347508ea71d4619841bf48b98c0a499241ac5f51d56017c013802d0066001c25884bb09723ad475882db04a603ac18c81210a0a1404b3046058c0a3aca32bd2ef1d450dfe02f8e97010e0704087807700ba1efc41a87b924c64ebc1ae934503220dfc1c881ff1d3518160b785f500be009c01680071df20b6c30284b11dc203aa302c05f0bea05bc77c82db0be6195c74b81c1010e3aac02e8077021e00d400f8027005a00cc00380cd23f222e49b3953d1d62149c26886050a0a5e641254ef9b00224d4331872302413a0608e811f057117d602f8e971d023f1c74f8ea506523a9c77c8da3064e001c7ef85f5207f106c75145f59df217d27efc2cf21bd3f1e77c8da31d020c9c01992b51d0d3be6230801f00f93a2e02f8e97004e00b400393a9021a3a9c98183291d3d3a06260801f1d023a2c03e8da29d173a2c743cfdf1d453a0602f8e8123f21ea42308da31d163a8c09e845f08b2530475992e51d513a0602f8e971df23a9c74381bb1d163a6c75182751b4652f416c8e809d0f017c74b810f1d0d3be602f8e97021e071c743c1371d0e368c22f94c09d0f09d42318e871d353a2e02f8e97021e00d474582d1059a0b3c1658eb51d3e3a9c7508ef908be3acc3249057100611843ea8da329824fd277cc4370872149c32295330fa71f4c82b4e8b805a001c4634e8180be3a5c01981c9037607047588e9b1d32504408e82b9049923b616688b98066436244cd28b0cc30c9c12741eb84b6433202fc05f0cc23a8c1668e9f1d1607ac6d14661a056017c06a93c280bf00b40138007113203ac02f8ea70cc23a7c76f8ea31d4a0ce41ce972c9133035c02f8ea70cc23a7c0f58da3278a3a920f5c25f1d65017e3308e9f00be045c74c808700ee070c0f585f3113212c426784d109961f047558eb11d5a21a42d088ec9133198474f802d1d66001c12e825f1d463f1c6d145f584b6368a2f9c027005a001c07692a083d7045c74c81c30cc23a7c03b810f004e00b40038eb50bea03b407584c109863aac758864d03d622e4c3e41eb89863ac425f8ead0b42030c934889902f217cc0c881eb23fe3a6a2faceb5022e3a640e186611d3e017c04380771df240fc066927b113249dc87085270bea3aac74094ef1d521104be78da3089a3aca2fac527022e3a6401a8027005a001c2a68eb10bea167c2d08ead27ba136c2ac50e1822e3a6404380770386198474f805f207e1efc44d90e11d62481c3248eb2a40f01dcc3e50e1a07e00d49e88eab1b92198474f864d00be045c74c808700ee070c3df8803064e415c1228ea104123b7c74e94d71d4540fe08c8117097a12ec25b8eb11d563ab49038a7a9df3001c77c87430e8a053a77cc11b0232187439446619df2497215cc6590cc21ca203bc2b500660ae403b824a9dc3043408390e080ef3b8475a80771d560ae4087802d000e0c9c18c928d0c8a195c372865d2f22046c2828e970c0a3ac4a068ead0d4240fc750528d85720ad4932c03304993b8615c82b50066092c1648ee11d4d01de15c926500ee0c6415c803505920b0475a8ea10cbe1a7cbc890b09dc33b8415c526585720ad492ec0330495197632b865c8573009c74f82c71d6a001c26282b8a07f40fc15f8e9ea0730b1c297864d2071491e18c811b2b0147ce16e91d9800e106a8e7c2d12541472676f8ea2a38b03d40b28074a37f043400392db1d49441616182769dd3041c03f4eaf9006415a743c15b1d5d001e0038e9f1dd2368c7598e871d66001c881c25d1d3d3ba67748eb2a1bf096c751503581ce034c2744ee9800e1b5e12f8e9e843b1c04274413d81f203dc74d82751b4501de7708ea6800f001c74b80d301ca01dc6d191d700423be41254077800e3a5c0728ea50dae0cf49c7400781ca04f419380771b46001c10e815900e63ad474d86d7039a074c10894fd29463ac4c0b86451d564d9c29784b90fae216c212413d81a6039412580210422475c36b8da280ef01dc069824702663acc09e8ea304c64d6474e407781a6039403b824c800f3acc6d180d301ca09941338e9d1d4a3a8c9c794fd067a0cdc74b80071d360e9ca798309053a575a36bd0351d39087675986d71d36073ca60821d1d491b5e0b28ea51d5e087636880e504be3a7c36b8e97067a092c128865b043a150c8f946d782b23a6c75281332982))))) (q (q (q (ReplayFast.packedGroup 6 0x418c705825b20c11e5e6f684bb0f2d3b86019801f046d3b7e026807c9d6b5b7c3174eb38ece0dacb364eb18bba5b82757c6bd289601549df4e2fa172097c7174ead8d7a6314aeb85592ab53aae40482689d531b7c9ce463faa0e18fa753c3e311e93a9638891ac9d471854b49466d8c3a008c010866d0496623407491509d431c3438485d310ed3a7e34582270d720b943178fbb1162210c40592c302ca09ba74ed14d22460d748274e9b8862558274cc4d919c51bceb6486f29d2f251c74b857d0b0633f255ccab931dd0a3604984c929b90a161468f1f1dea0a1478b4e97928e34b4681c9470aee340a745c5e71a713a1e6a986b11ab9379e7438abd154a157c5584dcb9f42372c7a881631bcd372e0ae81571b953a1e74396f915393a1e2ba957495272a445498575152d368ebbd86a692d70bec1d844e58d921b3c27243c98d7a500c1e486a492130c54a2c48f187ee62ea476c6cd0c81239e3688fd49173158c3dd48998e421c7cac38323106b0f5cc0648218d86639415686d1242d207e2ef966a8ffb166c28f47d38bbe147c23295868f7713bc1f185d10a211b5e34486348cc30fdc2cd4657803e59f230fc47f2791181611783228beb00e48c983f12b0d17ce08080b28a731d9439796a0884f0b74a70442180c611a4656434781f20d1a146c28d22420a24864428d851a0a1c860441b8ef606d21d1c1d72fdd0dfe7d194d31ff2331a1a4c6e909961aaa1a2c479027b1b04a034007827a368c743810d000d0b4e1e184368597130ca9c4219ab7e5e020f5c31b1f15001e003813d2055001e75180071d6505f624a84e4801f0b2c8714007800e191410c4007827a368c00380670dad001e012813d1b46003c003825f04ca3a7c74e8ea526064abc108833f09620ccc0be8f8b1d52130475589a503d6444c74d4219827a368c12f82651d3e540c74e413d827a0b4c751413d820e04f475a8eb3004a018c00384c504310b4e09e8eb51d6600940318007002109d602791d6843303ac16d9102827b3acc09e86450c8e3aac0838f7c827b41b410c8a2325323aac25d8eb323863aa422283bb0842216c03082751d36541475082c306920d143e0813d1d46540c16943499d6620148f48f6884334a6475584bb1d66470c75484450776108493b80610da2009413a8e9b00c6003c00386670432013410880390c3e198c1a487451d2e4abcc46924b03763a8c7508ea7027a3f0a10cc6d12532199c7598e9d05a608647b34347857a49ea169ceb323863a7477492991d5612ec754844507761084429880f020e00940038ea11ed2082c98182cd09ae0c141419104848b217c40f41eb82b23e120e3c14b029214e42a2978882fb03d474d813d237e3a8a03bc6c30565017e2269492802f06fca764011821a473a007c5f51d56005c74c800f097212cc7588a051d59003e0078eb10022005c74c802705a605f476f8e9e802300440be8e9f0bea3aac02f8e9700ee07ac0e38eb50c9a1ffc1bf8ea683d703a4008817d1d3e003c75885f51d56017c74b810f017e04f47518e8b05a20b2c09f8eb51d421f543268eae838f00440be8e9f00be3a5c03b810f05ba0b5c7538ea1038e0ca498a401182fa3a7c0078eb10bea3aac003852703d604f40088ea301d23a2c16882cb0bfa3ad4750864d20ae567412241eb80be3a5c293800f1d62009c01681eb03763a6ca0780e92a7107ae0be8e9f068e3a9c0f5837f859e47220f5c17d1d3e07ac7528327068e3a9c0038edf207d0d1e02f8e9702fa3a7c19481eb83d605f474f800f1d62005c74c80271dbe0b4e9948ea283d70b4c75180d502fa3a7c00f81ea85a705f474f85f51d56017c74b805d00ee0b441658eb51d421934044925520ad05f60be82d3059a3a8c09e805f1d2e0b6475381c720790b4e0078eb102fa0b4c750808900ee0b34751813d00be3a5c02e82d91d4e071c3e08869048a03a40878033000e4c3c44c4245802e3a642fa8eab0b3e16cca688eac84131324c82417d801e3ac400880171d32017c74b8077021e009c0168033000e503c2618e9b01d606ec0838da302b205f429385fd0b663ab404587ba82fb003c75880171d3217d4755805f1d2e01dc08788550002022c2238ead1d5216cc8e04011804e00b400380ed24fd003e019800f1d3e05f416c90d9001e3a7c0be82d900be3a5c0e485f51d5614bc00b8e99023e047403b810f00664d9c3eb885b04124a2c044808b00223a8475684270c8a094c35183470e510826019824482fb003c74f803302fa082409e8ea3059a091630286450499082675382090bea3aac087805f1d2e05f49b387d710b649bc0078e9f039214bc00b8e99023a017403b803325163f0c0088ea1084e0b4c322825328aa27ba104c5f51d56043c02f8e9702fa4d9c3eb885b24de003c74f81c90a5e017403b820925163f0c4784209802e3a6408f813d1d460b3492186450c0905f60078e9f11da3a8c09e832700be3a5c0e48033049e40f4125400f80be3a5c007832904123a9a007cedf1d4617d4755817d1d6a1934122805f1d2e07242978077021e1814007928a84133b7c75185f51d5605f475a864d048a001c1938208848b17d4755805f1d2e043c16582cf1d423a9c19487d326cd05f676f8ea300be3a5c0e485f51d5614bc03b810f000e0b442f98245251605f419383291d36) (q (ReplayFast.packedGroup 6 0x605e361862504fa1a9a04bc0971cb94ace39592b2b027141409053ff81224ffa676cc9919a60f84676580dad422c0ac01c5e7195d24ee49d9448adc35b848f345f9830a17e4a3f57fd89fa15521bfc37f22b92dbe1b88b6eafdf34942bb8d5ea7a7039406981db039e4f4c4005557aaae06b2bf6c1ad036a176cbdf57e7a4760e1a9fcd3f92c72037c2ec95912f19555eaab818eadbb04342744f11811202147885309aaea4c24c20422b8d9a5b741158fc49d6b0db435c82e5044e3ad27c1c5d107c63e0c7534dc18b62370428f50018a5214ac80057b38e421c943324bbfaf6633c435d8bbeaf671ae435b8ba0af5f1acc47257a98ce6184cc5c579f88fe04f2914d229072d1fbe0f485770fdd5e5639686b11111546e1ba93c7304521deb5a951b304514e60ec818a833f13c40ba87670a7221dc303819e90570dd441596b4af235f5caed578f87f24efaa9ac5752a695e26bc180390c4a544aa12c6890d6e5092bb4c01d314d56d6399867f0e9d567634495b52b395d1e2658484963715f42c28b1aae7b37340ae8f529b7f056c6df57298d661ac467956ddadba18eab8ec27b0d515c3639287232df3051409056e1af5e567ab6fc6e7280d5b76a1b82330c855b4e2ac97b70aad000e0cb8002ad435a8458b560d8b9e5832b68c37524e95b260908dd0ad8735cc1768c8ead6b0dd41b056a9967e173c68856a186ea2bcab4acf81304a3f5ab49cd230b963572b3ac57d2fcd356e6ad85771a4159ae351872885830b1416090dcaccb2aec54081ed1495598e51f9657960a07c458f4253a31e094c16d8fd486630cc41c350cda19a16f2b1cc11d031958a639b8c02ac4f17749d956218e76307aae9c7351a4d56be35a9694a6631adc998530b82164c2a47fc5c511fd438e0dc90e2a07b00fc81e559d8b9658a2accc3593005564623d990eab0b1d04c444e038e66380a6fec1bb1bf956060e98202aaf71af4c3054278b9e509a001c1c3000553ae12d94eaaaeb12ccac254c788be531a10ec10d04393fe63c28ff8aad71b3c90f5565853e5992918c2a124614ef608693bcaabb073c943555b8bba5c32a3ec5dd28f94c160469304aa9f03bcc4c553f85f661daa9cc74330d551d625f9474aa67055cc23552d8a526112a95c193307954560339842a8a7162ca2953718d924dc2a19c5d728654efe35f93beaa071af4c624ec9810a3b220c7c1d5031d53fe18896c2a52f044494b54f98d7a5e3aa79c6bd2e8d53be1b696dca9db1aecb54464f8e6a193aa70c73d0cc9537635b96d0a9a71ad4b5a4e1b82ae386aa1dc5cd287553461e183cd0a45531e26088f2a7d31a9435584cf27d103f607e9414a98b11649bb4a0d81fa2832a60c4c728e647c429b82b92ce552f60e098a2a9530a1cc5254a380a60f14250840e82fb12fc0be549b83ae52ba960c15b2581524e22f93769bdb11146f64f9783963e5a945c78325150b6616c8250a4cf0f0c93354818b9a0f8c2ba98d2a8db160c275923ea84b1cac465942d11561c2ca365411aba61d4a6edc1ed1bb5503639f858d0eb54fd636493eaa7ab0dd419646538d1a1cec20e86130482194a9e8c7391c614f1625193daa55b4ab4ad74457b1720f7c22b53c38e7a5784ab095a105b64e3a9d7c7350aea4e862e5920ca73b50b43a687112a294e3626180d30c054de69b1962725854d9e35986f0865b0c3c19653458e5e21da99dd4c50e9d4cc62e896208aa310c43a184f50aa14c5630996d8a61f0dc435a88caa6171314213530386de604a97fc4f72c664daa4b5c78512d5343e35a8d0ea5fb19ec59152f99a9205d45ad421d898a08722fbc5f7090203ac979c5f91bdd469e1b8809b0baa469c14d52f18e5a1cbc65252ef8d766432974c61700564b8e1fc9404a5b71aac35292c985ae1ba2950c0d701aa19743745299826a0cba949d0dd06ba43ca946c35527a94a2e1ac831d0e421d7a93fc2ed225d49a639384f909f646e4191526582ea0d8292ec6131d4d495618897b2a45348a419548c983da232290bc767061e2332903c4fd289122ce46188b32db147ce3c18359138d476630f872330e91e5e0308796a3a715a4ad751cf8abe1eea8e4cccb196e15a465751bf8bbe06d28a8d2152849448e99b938aa24314fcbe651138d0a1a0c66546ff86221ca237dc6ff0df61dfa881c16126c9438e0af97fc862f1c9418c83171f8a5012870c7832e392bd61fc98c695a72bd456a836715a52bd61b6836915e9437e1b8836b16ed436603496629aa31cbc6a850cd830e06340ec85b6a1834f9421b50b981aa474a836c033006e59e4a22841091131d9cc2c40c38b0e221c44488510ff2107c06580c303e9413e25c86070a52107cb288586a087214c3d2841f018601d281fc37518a917c625a86070be140f6228933d252647123e2c1130f8940ee25a92c8a07301440d9502b91961c443164d3f86225fa469f4ff98d9255fa3f8d437046223b20cfc36b0fe2067a7efd1ff11e53f1e82188dc9f871a2c65f4fa386d630c27d0d85b18c53e163be8f0f2f513df69bc875c9ed3141428191b89ea362040ff908c8cfb5e3439446798d560ac4265954686ff0dfc33c8f510d1219f46b04f518cf23d446b34f678d8256427a8c6270cf25ca277cc6b12b313bd601b828105ae278a705ce0b1dea383c12b90669deb098412a8e0c9c17) (ReplayFast.packedGroup 6 0x5b5a4b9d3312bc5258e1b488ca92a30d9caef494d8d661adc65d493f930e148a498c0bb130e014431f49298b062a3a492c67f2d89243e00297e930be00e2473c7290de7001499b46ad85da1bca1bed33111810d3e75395f30f750c061f18c4a85eb09c447342a58d82487a071c56924190386bf981b481a31d948d94067800a02c4c6282f505fa1784a4681b309aa402a032c1092b29018e123972280370d6419240058602006c1ac8005137e006c1a780d10602006c3c189c712ee3e244f3890f00ce018cac180651c6e037e0aa8f8c81a32674494813500360c047c48a2100cb019c032957680d31d7c014c721063d009e11886cd1415006eafd892900d200a4503991f23a6237445188d510ea15a4293801b01a2009c2cb80df12f225cc2ed86ac81bf019409a8ffb1be226a2013c5c1140e177c2eb8027127d03468e988dd1146234c43f85690bce13cc91f9213275e24c42ef897280d300a4293991f0036281c18080e301be019c0328063124a262409a806913f217f42f38df31ffa3f9412d8ff3074e3d62034ca07124a15ac29385d70bb627642cb8f57129900a6518991f00361704503892913da263c2c18737236e235446e8875114600a42f294b92b66376c2c58e0d13b601a44fd85db004e2542034c58311fe01c44a883d70646178411289c929ba2854a2c940512c6534c51440298b061704906402783d2183a00dc37d00d2038407180d100ce018c6d690ad00360fdc273401b80ca01a4033830100c614d41be8dad003600a40708237054a4f8407180df004e4dccc558603030e37ac7aa8e651251038618094f100d20df41fe946501c203440338063060a14d248cd905064504be19187272b0d03ce19187270a3d01a69fd837d0602037c068806700ca018c00d802900d2162c1a98fc712fa089447195b7046e42b4141960307ae2464c8b991d1b7607f41d58191055226d402080f3013a1ec43e3812f022237d4491c25b1fcd246649289191246358ca65560381c6037c03380630a4613dc2fe8f552ad956de18089132cd253c63c28940a7f70df4034858b06fa01a407180df00ce018c7e384650a4613dc2fe8f551cb13f1e18080691f8e4f6a034c0e301a201a4033806308da0ff41fb84e7215a4eec4be50ad86021e1400d80292b2e08da7e3c0e301c2034400d84650e065284c15830527f6139a6edc06900ca56c21bec92913b60df44cec30130b6263a1beca070b9628c42c1837d03c63f1c8cb437db23e376c2cb855d140e01a4033892906fa56cc518898f13b638344ce86d12c062884120806900ce01940318e411fce05648564e0dab6e5d224ced19711a6208c46d88b511aa172c39b872b2b6601a4033899d048253c4510499d90ea01a40328e0d2db228843a1855b09da485c4ce4e0d80ce018c38a87170a260cbc0a981551c194e8636186a686fb281cc8f8ddb0aba1794518898f0e6e4e844ed432b8d8e50fa11fc30f047e0df41954ddb9252281c6ed85830aee2762c8fd85b060164662be81251f0537c6180806500c664624d4c06500c626a46f85919874e3f4ac73c1251e955b9633a959aa97715944f04f5780ca04d40928f56a57b175ca2d4f9badca3e6a6edc06500c63f4a4d4c06700ca52ec7f8430181c203444d48301323126a6494991901be4ae4c9098e7257a281c4d482df1bb6254295ec0e13232037cc8f92b93242649c95e86c9004e648c0d698670711649e0338063324b0d5c8328e1f04ae41cac91c0e13232037c95c802718da4af40da81ad0bb60e22c90c9a9125207c4503591f81c203441849918b23b0194031815302be37d2c8dcdbb033226d2c8cc9291352037c068806700c6281c10181f11b75645e03280631cb605547fa5915b04a3e02097c5970a1204bac87c59f090964262cf8178b20b1c9c29158fd816e06b2c77c6cd27d5571e0f395c68d5b1ab449858e780ca018c70098d39bba055c6e158c98d861dfa2e3c7650b8d45a68b49004b18b02c436782b2b16f14bc7f8484190820e62c56c0bf00e9520635b9480ad6b0d9cb5a58aba34a561ab47c6132d1d62a62e48888b14f3d9c391944887cf0f9ca1058a584c238f2c51d1692005627e309866f0c59577e39695dea33b13dc8ce4d638e6a1cdc4bb4cc386d20dac5744cbd997a358c3468cc2997b1a0433a8cbc926b1c9439087270cd25b2c49a53f380aa4fcac4cc36906d62b5ac48c6a50d560b5c10f4aed96be0dc457649138d96100c2ee8912ab8b0fe4c89547b87fa16443ad87790ef651ea8c5c675231554662ef8524a4171c7438f859124151ab62e981250d59416630d824e9b833704090461b8c36084431e4e3186ea38c4a8c95b49f5b426c82c81931f59402e04795c4998f331c345900b0d2a32ea663d8913156331ac48c68720153b56042808b1da916be2d784c92f6d49fe348927eb1134bb45e358798e8e155cacf87271d2d61de17282ed178958a639a9628b00b1d2c6f356aba326148a74bd6ab3009379e74b8de6a27b14b4295913ca2d345a4297852b22cd45a68b4852d22dd49e603084bb24f15cde24b9736b0d7143482758638a1a011c1f4419f86d6067ac30c7292fd31414281803887a30f44bf456c98e465b22856d0ad214619348395859abb603a4b6e58478c2e6116b6f92dab0871d9c624583d883a2482877d0ef1d25))) (q (ReplayFast.packedGroup 6 0x6bab4cc5210a46162cb34c5d70bf551a63029468accf13dc394565b993649d2b01c4d72c053f0e7e187451a56009426c83110c3a575c36d8dd31d5a018c9d78605235d592e7e99764ac07137c07555fd8c0607642de55e78e46147aae3c36f15a53f0e34a8fc29d430dbc750545d8efa1dec3835459a8b234bc2c18ab2a8b315a4b88542d898243029f4c1df01d53a860928ea09453170c5144d2b8d1632c2505c76714152aee2ef8727215a0ffc2914aaf955e34ac2b88aba955f160c2b48aaea5e305149f451a78d76469a958c5710ac62a7a889c2472f15408630e92749cff177cb82492f8d6624ba377c6ef1cfd32ee9d48d3e99631a446b44ca5a15a1ca2650c36f204113fe27f930697cb3a44bf58e45256a450a5efc3d7044a04ba50ac0ab081d263e2e38cca925308bc01c45c797ce1cdc2e38a15125227546158cbf1652263c5ef8cb70b9e2f943c286b72c4e32725efcb29197e1cdc3c2872b1952174c63f92211d66235435786b710ea327490f8cb3135313c44d446298c52485a50ac92918422f7c5f389df0e5627546158cbf1652315450a8cb7239258340f684f50d6e20ac64e816f02ea61d46594be58d164aca5f1c5d511112f7e63f892917ce277c6108a1596523154ae38a8e925324a42e38a150f0a2f6e2ef9476942b171c4948be70e6e27546158cbf195231fc65b85cb244223545058b950f0a1a2c47a89671939282e1b4963092532f9c6158c55196e24a41b395fd03e22a3a410c0b10bc206c22e3cccb198e2f9c39b85c71042275465f8cc916521ac495985cf196d171e6638be70b8e177c4108a0b0aba51348e44a0b99921cdc65f89d50d621d34a1688d5115232fc8188cb70b8617346598c9d09ee57fcaad8a1d106a45f2503c78723692086410898e93db6234bec494da8b202c4a5748218b8e40c42ef8be70e6e1dcc6158cbf19922f6c1b3836918aa2e54a7f83d714160f64a6588db198a08943cd86c3064a2084ae593eb0752623403f897c8b8f332c6638c7f0b8e32fc66486b113aa2f9c6548737285a172c65b45c79996331c2e38ca10eea1dcc65f8be7199232a44f68737193a1d3446a88dd28ba228c65b83d70eea24ec5038723098a3d9a2e3cccb198e171c6508be70e6e4bc44a68cbe8b8f171c4c7cc2b06d62ca22e3ccc719962f7c65085c6929b27546648ca919661d3435885c52561171e4a687370e9a171c65492f113aa33244c78cb28b8f2354447887513aa329465885c509e201c4af285c707ae272450a494da5e227545f28be3129a579a5efcccb17be3286b9c8ca897bf32fc6158cb31952282c46a83690eea1dcca2e933109e20f5c64e88d5111e2e544e4c5e113912f6e65f91131991282e3a7873717cd25365ed85c517bd171e46b88d525e227544a688b7141632842e38c90942b2854c4b8cbaa07f1b9437380ea984357ec5e895fb207e3082afdcc2b06ea2f9aaf1d0031cde056484955dfb1260012adbd6f726c556ce11392a6ab2b160c759558d8b9e4acaac1c055193528a62b48a28997319fc65c55778c2209c430f45a582ea16929e3d3c727a9556664d851e963f2c9c51f8583163d3256aac85d50b9e3252aaccb1f0b9a2c62a7fc523123213ec27c822f045200e2a71ce5b0726387aa6fd8931f1552e60e7814e9443035c07381fa929b25345108c96a95f177ca2f851f09f60382a4dc0210501038607081b2a8b3177ca2f851f0a4a13ec27c840f28b2014c07054818a465ed4a8c54698452326a196c37503e255641965459ad32103a907c5c3241d5116663915ca7ff4ffc3de543783b6156aa0dd7cd3109503e9fb9884a7ff075cb33518b844e4d8c17288b11016462a002c0052d554fee00293fea017001480553e9800a61e29d7c00530c14ea600297e8a74b0014b644e97800a3a5a9b9c0052f1108ae002822aa66f00149f45269800a49a22fbc0050bed4c2e002930aa6530014a4d5123800a448a18bc005062d3da60028f688fe300143f8428d800a0a32836c00520d937460028dd0a60f0014b894f85800a3e1233ec0050cf934fe0028d3ea2a300148a84ea9800a3aa2939c00524e53e2e0028f8a83d700140f552ad800a614a008c0050021109e00284268beb00142fa42f3800a0bca93ac0052f3149c60029436943f001450f5255800a603a90ac00524e1484e00297bca3a70014a7f51b9800a5f828d9c0052f35466e0029254995b00146565193800a5e32787c0051e1d45f6002976ea15b0014bc144db800a136a7fec00528893f160028fc49fcf0014a344fe5800a4c1a7e3c00529bd3d6600294ae9eaf0014a714f55800a506a732c005281d383600293a49be700149d44df1800a4ca26edc0052429358e00291b881d700140754039800a00e264dc0052325324e002919a97271a2c4ed4b0583da26da518c36f03ce0e6a514c5e72559288635b86b11935273e4e78b0506e22dea50ac6b90d622e4a505c5c50ba2324a4e9c6b913a5281e360847f0bb2596a4fdc33930e127e69f885ba93db1a0c3ba83e313b61c2c386894522f9279ea85870d2cd923d62e883e329021c2c386894511e9276e998958c92e715f44b949d988de540a4e4c0b12eaa06cc237964a938f1874c0449bf8bc261924d4d2170c5201c24cec6cf01620ac24c7c5c52bcd262639b92b292f307c493a49778066) (q (ReplayFast.packedGroup 6 0x1a9a815c72d2055287e3938a1e8843013c21047b383861eca8e9c72323a546ce01e92968bef13f42fb4ea58ed23a92836c02120d917c60df85f08f8b058c3e24ed38bb2516a3ffc2c50ffd308e7698ec896fb3d1493447f193ca1fc25b7d1b306492c3e5878a4703e22d3257dcafb06d62dba57dcafb06d22b6a568d811029929ae1b58ad0947729ac1b78367147529ae51e836b14d52c1e8188f0e95b32b64583837116f92b661b6836f15b12be657c8c2306d62c1ab8dc367186d2be61b7836715f1460eb8d91e6a2f745ec8c184471d25655e8b58e73088e4592caacde722b95b5630296d4b2a71d0c21884f50b165cc2ca8ce250d72388a41ac8353155653e818994d825e64bc191551782aa404a983d51709fa4c1ab1fc2252c7e18d2ca5cb030b9230f2c85cd190b96354a63acc750b8617245aa521ba4360d925a3c5c30b9e2d1ac37c7272ab65c66aff9192a52b311c1b48bc696e74a542364afda63e642a4e4c3d713912b8e5718afd06e22dca571c36906d62b8a612d71915fa0dbc612561f8c22105cb0f571986ce0dac5874ea18e563a84c374d29ae3234a2ca4ce9b2d165a32ca3c3f729fd64160979587046a6412ca2c03502990c2e151830ab287047c6b18c93806e0f34649421b9d365a3416d821a8aa3162c2a85941804a61a2751c2351d4561a649a842b23251e7627e986887d31e748db40198032213c1f4586988621d0cc3489bcb27f1cd439b8bfeb27b177ca7f83ff07da45f41148465195964ee2c59450b1831c9c39087b52f655cbe33395890cca373cb9750199b9638848a44f5d86b6009a4a4cf5d3182252480c580987620ecc0fb8ddaae736024b9c59398e4a0c4c18a8d099f8a50125bac343182e19c460c4b6b8b062b1257fc68b16d52b9657f8ae506d62dd257fc37106d22bfa5c2cb8515ca0db45884b8586de0dc45c24bf7981615d45fb4ab79a122adac9bc37116f164d601b8023254964cea8c9501295d64c6c55831f325f0ffc1f69192b25b318cc95c37518612fd667985d11a312faec958beb0ba22fd2c95c5cd0b962fa2c94cc810b9631baba1c7272e855f1e608857517f55e76bce97c71715649e0fb83b49797035406980d703f20e3c8a84b5f97960db41b38b5e97972f2c1b48b60b2470dc41b48b02b243464c18f4f97897a3e5ac8fc31306455a46b488c92a65b1d0c218959f0cd14c2ea2e932d26160edac8ec3e318c53a6e3a18e9ab22f07b496157a384625e8cc175497a92e0ab2c82c22d193563b62ef97e301e6147c27d8d62b12f05d41b258958d9e4ec297cd2f9188d61e62248e6ab0cb040415758618202583ac2fc73724421e744f358538d96487a4f3c9e730571c4c288580f8ba6172c5aa5419a7520614a0c580986ce0db45b957f3902a321abecc5850af22a7abddc9350866464a366c6cd0462190abccc615004a5ffc31d964d048e342ab91c6372f31592e1f99912a66b541499a52a180a206d27e1c6152ac20f0cb264d0d89ea1854bd24d0b87ea3f0a673d74d27f92ab6b918ce70ba2342a551d8ed1a1a160c551430581ca034c182434386862ab49505335849a0b3415652a18d2219fc6b750ad82120c1282ec10d0609405606a80e909cd330634a874b202a19fc6604fc38c2a1024b2d43439f862ab43a586bf0685405e26084c5202d0d0e99a95ed088218543a280252b4218ecc0d8937254610041f78465202e558485684c5048e139cbf493af2f76042c9c692a10686379cb25811f20ba42947da88e11d1d4cd630a84e10d96644c251985b26695eee30b96009ea315d42b18cda955b3f0c7a88aad2f6b0ff49df4aad9f863d4426c802522b24efc11683ef1f8a2ab411898c32fb62d3ebdd97a6955b1d2c7e18f512f6a616c8ac80250c2e466c2cb822d277e3f1411882352db2136418b81ff01762ab408d97f30e520d04846867f169d2ab67e18f512f6a1d2cc2d81ff22b2009430b919b0b2e5cfc9df83d72db21364bec84671fa6488446a88750cfe2a844f08aac9b4754146d157f3af9a08f2bf4c0251f8a49c431d57e18dba550abecd7d90cfe5c8abecd7d90ba219fc67357d98cfe342abdec767186d5ed67e18f5109b2009418b86c528461d14b428615080208b49d78eacaf373f4c58cc23d149d2b5e56b86bb16315e6628b8728a693075c9a45497ac1e0aba7a8cf51292d5e3601292711f165012bc4cedf2f9e190abc1cd630c32466abb7c5e71ab15bd6c10930b12d55b8630c96e0acc7137426a80eaa92f1a54b7a4f519f861b1401287452c765a1430a80552ede3d44bff964d048e596a7a8d76f0e963f0c362802b2c765a14b318a870b36616c02a8745081a513c1e19561292e0ccc7a85663aede1d2c7e1985b2c765a1402a86150e8a00ac012840307e6164c64f964d215a091c95193af007217eca4b8343023e07fcb2590a51f6a41740c986952cc55dbe7e196850c2a00948cd52b18946250259cd2b1167233faba4d2a308d95ce65c1836918495c8e2e585cd19a5571e2e7860e956f2adc2ba8a9ea1571adc8554c838d72232a5b5c67f19052b4e56995c706d60dc45b55713806e008c11b4fc39f865c46345867f1ac95bde0fb85db030206ba979c4fd25e55b6633f8ab8adaf147c232852299731a2c34a8cb8ad934af4c4a8dea87070e0c1a9896aad8b4dec73c56ab83f2) (ReplayFast.packedGroup 6 0xd641a9928128f24bac116898ea8f3009c721928106b24bac1168211198e51e49b685dd24d612949ed85672e4d51e67218359250200dc93585672d894bae7219281006e0084ccc52d5a28639167228e90a503390c1ac835325024b544c7511984ce097c8a092b522314a060138e43250224741ac92d528f2015464d926b0a3e159c3bd85dd25d6663aa3cc0271c864a0448e904128f200e420284e0a8f3009c94083f109c14b569409997004d095e869910b04ae39ca194cdf506523902940c02724d662ec270526b9c860d642cd51c9841a4b528d2d5a501260f14c904e43864a009c72186bd0f0a51dc8d28519063e1c84392831506264ab4c4890c7adea456a721c0271c8601548634e43804e390c01398e109c1469601380291c87166c7215157ad8e4a041db45678ace47221d7d99f075d3f8ecd38cb91fc5431e27083f1194664827f1d479150e159ccd14a87a392600c2fd91868acf2a1c2b34e43a34a1482546c5c715190b1e16386490c96455a163d0f70c8e4402162c2c71c76191c72140279dd2009c3c29477058a615c00d91590b32327c7f1945d0db661cccd44fe3804e0b1400d915930ae0becc8f92b5218d0b16013878528ee0b147f1835306b20e9c2cc8c9f28ba1b7436d98bd11e6128c9df8e79131d3f8e16280270f0a51dca51945d07621b7c7f142c5804e1e14a3b82c5314a0edca2e83b50b32327c1a9831b0db649ac3a49935277e66a665c9726b26b015489242c5804e0bec17b94a306a60d64380938f193e1664a6a8fd50589528e0138701004e1af418f94d70e4a1a9a908ce5f3355009e0139857323e48442cc8c9f22b22f966638be4a423009c00d4f9bb3523a426a6ccc72e4d0d261a486a6804f3534013822d04624842013c97f004e327c6a683a706a616646638e912286096c88d999f271d009e6a68f9b004e08b4908d9352421417616b82809a9b25fc82e83530636353411682310c2e1afc9df92110502035416b817d0d4948469df86bf0c2e66b26a6cc9f0b320894663898f1d22429c7db8d4d1df2066479e805124624844a5186ab27921b0c05d54a38e3a18749cb99a2a42347c4a518e789df3292c5238a4d1472290439b8ef8a0bb3e6c013822d0c2e1afc9df905d075e4844cd6d391092a266282ec6bf0c2e5f5c82e4f9b9f3625fca22cc9f288966ae35386a901261bcac9ad99f05014b8606a92e0b14b0d643c183b6a94f429c74881592025431e64f8599058b263c38093bb058a39e4260843d2f6664d285bd99f049538b695a94a70769268e85b89a31c5a096c86350b7a1da629485b5935a6f6130421e963b32693f8e0e8923b071d3e6e4bf85989f273e4c12d8f9a9f273e4c0aa8fe280d31e141ac8068aff35b144c756f5a1b65bd2892c4a327c5260e24b97f8858f19244c142c58946102a144d0b31df60a2486e42bf857e0b1c1629124b35335347db59a786b24782b83d70708216696957924b0761668ec5e8e789a9b05546a659a19cf2138430c937ab33f0354ccf524d875e4a1481a924d09d1667e07281fcb33b13846518ffcb3371304b6e596da7ca47dc860419f8e5e067ac01ccb3300632dab48c03d0076001aad2c05506494fbe8ba95a4923b0d4c48e4d2d8e461c7cb484abd821a4fba558c3f132d9159e55e85810ace2ac255ecabd0ade34b2cccc353123a45f2ccbc40309c1665636593b0b3273b7cbe7999186461c9c290598f9cf21384cc6c4a527613a2e7458d5cb317357c0f48b5caabf5b74af483b69d173a2c6a4528581d24a127c1c10b09cd26ceaaf969692ff0d64014c02912fd244609a8fdc920f47fcaf448b391664d9a337c66f0c263e0a2b6c9b3122215b448345718ae22b12cc4d4991ba249d2330d45f0cc24af2633cc5b07c6319acc3cbfb0ba62bca815c74f11aa235c454902ab30b3a94959552581220234a9249a990ea26a2cc1c767131166062ba8f62a4bf1acc9b3977130661bdcc3f82bd037e497a4e4c9c900e165fea978e3686030f7c180597d80561e1acbdc375255565e6bf18919081245f269ecd3d0b922d32668ccd10ad23332cbbc5d1173165d62e68c2cb2e708c44f29465063a0fbc2009192b2e308a48be596f87e6464a7fec6191ac63ff2cb6d6e1063d65ae522857f147d65a611883fd0fe1659ec37831eb2cb656c9f94835906a0c92cb1c1e91701658630a8942b2bf079c47657318b3a5cc2caec7210b3a5d0a032d48d318a01944ce595bb15640c41fa8b6eb2b3276c61859318e9631b2c82cedf06495b6e03f952f2db563f6c9c831eb1db0fd48c953f3864a4fccc5558838b9e5792b8cc7212e853d5685c8f54ab17053ca4898829a9b404c0a78d4d039e2d467db8e9102be429a484c14f2922034c0e798fc84572794484822a91db2c4c0f88b508fe341043f888ed0e4a1812587cb0f2c0a562c63c56e18e4e5c6265ec6152dc10cb61b3832c8b8f1d2c2e3487786ce21da47ac57511e932e665c8cbc9c631ccc71856218e6a5882a54c0ef29513a963848ea4a0db00bc8364d038b06340a907c569241d3ff630c8ffc960f2c1cc4fd0313209592e8189930ab2340c4c7640638c42018aac0c6b1313d03ce2ef80f2aab71764ac854c18216560230cc6192c953b560438ed4a8b713e4aad54358b86182294bc5cb286905c60438170a4d30f2ca6046798cf2)))) (q (q (ReplayFast.packedGroup 6 0x61c27f8e812b3d35360af81591eb5106620c8e9287430e842a283591a9a56fccc6859c8833376420c8e1e9a9b0d4c034924b0742151418d891d06b2009c8aa8c7f1baa140477086cf1a9a381638384dd09aa0b7499f929d01d537561ac8545004e01a48aa8c7f06a6492c6a683a10d8e50fc90f84a91e9536e66ea8e051c7a39346dc98af1cdd3d2e92b818d2f3539e630b86bf266d326673c917522ee4fba001d14320be44a48b88fb700063cf25c6ce49149d25265c689211292001c7b6864d013632625f2cbe51dd615ec2c28d249d1f187427f4e49b236238a5f2cfad169f1144abc4b218c2a13fa558d96b149929265348241159129161208a48832b2484abc84471dce001c59081951ec915167ef83590a8a31fc2ce806906360d4c0138ab1046a08c49df93e301761cc420683c324122cac63f859d09c21e14b6383b5029253942a98fd3047a1794522920d14992ac655891e933512ac630e89ed09c113fe88f84ff00711516013806906360fcc55886bf2ffe1514a39954d2805151655880690d7e5ffc9df802709ea0c6c30b872904622f942a2945f169e13826e5c8e3136a36ec0398199149d2f960138be50a3650fc2704dabaa864b6a5f2d45f0aa65b1c8e3412d822204b2591cb2302aa057c7e5825b1f992c8e5918f7304b63dba591c9b902b2096c7a54b219ef2111c7bd4ab186a601a4013831b07e62474558871d16425b54a7f84e10ef61b0ca2e97850d3e6192590c6230e3a3b84b8592ff09c21dec3be945d2f0a131406981490c023922558c359004e01a418d8353156213843618785142255ecbc280d31b552ac627a872907e647a429397092e16514495e85410a7a1514270877b0efa5c4cb848ee119720894abd9785090a034c08088f30312238c4da902915622c845918b2715ae4a9a558c8e3136a40a46dd917b083219560398a4e8833382474684191be90fce30e894280d324740348655318e0fcc203917c8cab01a448e835906a60c8c189986f0b3a31fc32a878517c919561ac8069123a0c8cc37859d18fe0d4c189865493a300d4208406980d22742546cf8532f127461918353062642dc4be4655a16e268a1bfc7432a72374433e40698f0a1382013c069004e01f403f952f003e07e408280a788365fb41da4069804e01a4053865506b21654098d031156262aa053c59b00d3669c0348027014e19542f0813106fe0fcc4e88b6e86ff009c053865502623a3c2b38fb500aa01a42088031006a0f1c5468d3f06fd2a360988ad11b96029c7da8055004e19540988e8f08220f141e183c70ace01a454690352eee45fcba697649d1f40c455841319f6a0c6c48e8353004e19542f080a700d2159c6fe813111f23ff411683ab23425eb40d7814f03063f4c2fd9765230e446474741318ace015466397071f3604c45464dfd8bc252341d591d482633a447db803d1f3601542f08191072214241f8851f026232b438f872309f61f1c108964d029a1fe4b9590131bfa663c1d590a69f6b19547f18fb4a023275ca4692d89fc71b2ca174fb5804e03cc64f80a720da615c0348be4950f2f2c205976926da03ccac1851e814f616c0538069150e51941458e439c862dba543c0a7004e546464f891d1f6a18fc1188235045a0c6c32a85e132263ff499987232f5a06bc547814f03062a1a7dac0693341390e01a999c950f17ecc018e8f202205547da40a7804e54645438c9f00d21de43bd80a71cf2263c1a99444814f13848f884c1095e029c2744a87950e009c32a9519193e17848ea8e42950f01a40139519193e615c4c78e7909825b7466392d48cab1384034c0270f0a01a42cd83590caa656cb4e46558caa009c034859b0b2a2f2c1ac9031064a2ac4c88970880d301a45434bcb8bbe17842054a878caa1e140138a8700562f2c07994a30a3d2f2e013802b0caa1e149d9840a950f195401385df0bc200ac20546f98f0a4c2a32ac655004e166c1ac98ab0b291956c2d8a870caa1e1401386f90efe431c14586c70a312a1e01386f9334e62ac64f802b150d1be60138655334e00ac3c283530df2546464f95972e265fe237cc353004e1954cd3802b0f0a04bc64f877f131e39e419186c7317a4ddc37c80d53181195601385df0b2a009c32a99a70055195632a90c7334e2f2c01385df2e66390eb89937b150f39e4c2d898e8cab669c5e580270bbe5ccc2f085db06a6247418d8a87131e39e49bd96c5192619525e5c3252516615c01385df2e6617842ed891d21ae39e4b6284cf1796138a543ccb933462a1a28ccbcb26ed009e0138e4306b214642cd99928a3349ac7f1982500aa4a043c280270a32147c27c96271282103a28cc0271fc61464721982506360d4c1ac928128be1774a3c86370e5227b43a454798ace624cb84814d30421314c7b96c711e651e2c12c0271c860d642cd9541304a147a85bd0b71c5960960138e43123a4a047f1835906a61df47c283230ace166c3c28dcf126a582c65c97eaadeb60946fa4fe39c865bd4940835906a6009c2cd95530a421c8ca02937b1a5a3f8ab7ace4306b2159cb7a58738d1a35aab7ac0271232009c72183590bae166c86b8e792aa64deab62d45d05ee5b1c46350d78bf6166cc018a8721ae099474749ed8db6540c4f695d6a94713e402a9627081d51e60c4979aa5d71b6c4e352819c86) (q (ReplayFast.packedGroup 6 0x1d3a013cee9004d01a683981531f29009ec2d817300d2009c1cf87852b2e0bec8ad896b035640cc0fb82d5071d0e7e6518069004e10cc1cf8427076d10ce192822f3241109e0b981f7004e13847f5925513c50ede034924c873f009c0b9839f0ef60eb4a4584e0873f259c270402782e601a4013839f076e3fa401543b7851601a4721839f851605cc034839f08661e141d883b703f24a14213900d0e0d10ce034831f062a1c84393817300d2009c24b8fe92e6213842f084c109d257a498b439f80d20c7c034817305160e7c21997132326014424f80e70e4a1c843938ee1092e009c0a486e11fd21674c039730893f1e146ed83a33011025e04b8ff6892f05cc03493f2886701a4192417380d205cc7f4802686ff07a45a54173b0b605ca0cac9751d1d05ce0ca84ad06fe05cc03486f906550ece66190df160105ce0b9828a86ff0dfc25682fb032a127c1d993dd0c325c4a1d9c06908650dfe25682fb05160bdc3c2849f092e01a40138743086a376c9e9831f06fe1c9c1d9859d1f8e1552256c49f032a01a42569473098217fcaaf84e90ef21dec08084ae895b12b424f8069004e10d4af4924c895b666c24fc49700d2009ccae831e892f065403480270bba0cac24b8ca3063e0bfcade4497832a01a424b897132cd125e01389352756250a219c31d1b5a0c4c95a4195832a138220cc43312690e866b197ff0efa5f8a0cad85b03290dfe0ef859d17510bfead290d8832b065417f96c703fa0654b63878500d252241d942f989124c220cac78522ae01a60ca806906b20d4c01382f911f20eac80886cb0bc2627c2ce81af27ee0e8217cc19500d2178419582f90752259c1cf42f980d206542f0891d06b2009c20c84970b3a0be427a95ff1bfa3b842fa97930a3212b424f837e8a3301a40ca91b50756404224bc41906b2065403485e10656331c013922d18fe450c7488dfd11d238ca20cc359032a01a42f0832b198e0d4c01382bf0b3a31fc74891430832125c4c78c990956130424cd5e913ad125e6fe85e1236a0eac95093252b5510666638e44874332f431d435d9f6e545c748419580d20654270835900550656034819517960d721bfd43301c10d764e284e0832b01a40ca8359004e167415fc4f52b0d086698397be832b1384034891d06a614641ac835306fd01a60348195057e086217cc59d30de0c8a15fc4a5278908660ca806907520d6401382190c326654c2999130b3a185465e93dd311e57ba10cc19500d20ea41d3835904320bec3678cc72762167463f9179214e3a4407a805b007e0e9c853839d22e206f417c82fb0506121c274835d043a12c479e95d12311086610c819500d20ea41ac82bf073f5974b6e42bfac4e167210cc069032a086415f971306a60d641bf93dd043a04f21bfcc99131d0afe0ca806907520e9c48e835906a6009c191991f131e38b415f835d895612a49ed42bf862a1c9ca28805706fe4fe465c8be52fd5086624c849727b506560ca97a3057e08640ca806906b20d7431c93db0a3616721aec19500d2512c55e4219a77e065603482bf032a102c28d8906832b01a45918359057e01a4086835d04320d4c9579283074e247401385271dc22af49dd87012d8a1674b6389830cce4af40a48cb9031210646a6898f032a293a1aec069164601a4086891d157a44349dd87012d8a260c50f8322857f2bdc5588069123a009cc7b89070efa50bc18d8235045a18dc59085ff00d2009c1a9877d285e08c455e8701255e1704086839d074e0d641c897811306154ca6c93f7057e2a3c1d08b1f12922e5215fc39f0caa1154986844b20b60afc7d8916b2146449c1ae87e08cab08f432a4ab180d22ac457b970916470bec2704af7956201a4086802728a20d4c9579283074e0d645958c7f26ee138410e978119320bec333855327ee0e82558c06906a6009c191872115625d0a56bc10d29892ac60869376920f4eec270454586e2026cbcb43a193aa08f457b8ad7164e6264762439faaf236e455885810b0a2d4a034c54500d224741ac802707420e7c11a822d046250e4999999f0b3a241cb3184a31cca073c8f39912873f0e7c48383a091d30154b8344dd878647f21cfc3a107560e7c2a28069123a0d641a980270a4e1b1ca1f9627333e47fc26e84a3092e167463f938f1cca476c805898f11d22e34229913704b6443a474ce91228645c488d9185230e404c82f80f7096a23a21d0c54500d20c6c48e835906a6009c1d08235045a1b2ca1c8ffd0c322c842ce8c7f0a0247a45919727171a5d4422693dd31352e3672b825d1c792c8e3c28e0507690fc62d08e8c8743009c1d083b506b237542ce854500d256fc1f880550f0a331c3bd8779090e24741a998f7092a2c8c11482af0072043c5c693f70a7e263c6d4988d1b9536a67398e931c12396c6ec8e8d1b52070c25a85a1297e0aec0054b8d923a01a41ac83a1076a15146ea95bf00aa16741f8802706a61de43bd878531ee125459182290072043c157988d050614246638487171a353447189b513d636ea6a6cd4d2d292e367398df51bb236f470f832928152c8e81a8cc70a4e3b84992823702925e4c9f8841916462e326eac35907420ed43c28cc70a8a01a418d8225123a0d4c013915518fe263c7488fb7214e057c77c81930332417c79e93f700a25c9c924821123d2) (ReplayFast.packedGroup 6 0x1a2c69453e39ad6089c5e453d39faa500c14080e92a854f1697585592a054ece9b18baaa1db097c876516f81b2023cc2d916ea757034cb5d53a58646335c97f539d8bbe0c8c66b935b9dc237f28b7c08d019e5d2a6fed30901c201446fe479985ca1e620cac6c30329328e4788ca3193502ee05d80b9003e45ba999d1a315d94cae32e977aa62f51ccaa686a886530ca47394c8b86de58325c4d877191661dc5c4530d94f64c3214ac2e705292f1635a8bc4a61b42c4354530b855a62348965309a07259f2983c5db0306195a981d03129fe0ffc1f6997100712e5e2e685cb172d4b3e2188934960f177c58392a101c24b3c06983892d554b3e05b9501259d4b5655c95b314b90c2e028830a94df160c53752cf80a204ba950cee120812fde3b3836917ed4a7694e8cd50d762e9a94ec6b50d662e5a887c57529d92c1e0138b070bbe56442c5910e99d319d4a6e4cd7960e656cac8989f06365c8a415c36710552fde5fb95e482630d6c0984bf797ee4aca538c57d14e12a5e6748cd70aee2a5a576cde3064529ae576836914d52e261738b88a51707a446e88a32ee14a167519868a5031c949d24b6d86e20dac5b6512da25a0c6c4d1526b85025354c8f4adf844e2e7a56ec7371d66282c51b8add15bd2b865058ae091930bb44644d3d849e47a4c674d31adca34f44534d179a62345a92bc271102949362208026a4970dd4981521f8482607a908c605324147fe0f6882a9f0b1c8497f85d71f0933767a28e4d0c7d2eb65d6809b19b934261168d08a3ef1afc82c4addad2e2b728edc10d09c534269388d089a7b208c9e84cf79dc248425e2c2e726750cae2ec832a9743090409a98e696e333dc5d086b317892d1e5a38d3c95c32dc47598ae0a21f08b411a800519360ff43fe4c2781c2443cb4d4b15a082654a580cb01162a0dac6134aab948e2b04c1e8aaa96430c8c36085e10e4e1c84392831516426244056847f01c14766bf28ccaa38f0614c0949bb85ba4552481ccfb0baa2d72480c72d265523f648088fd1376240a773cee73166001a8d0c153214d4626c5e8c98a2f724842269578a2ef05348b0cde722c12c061b78367160145d61ff92bca2df034c0c351618b2e3f4a7b9c6a70d52188c2424cf78d761ad467b49b993723dcc70781551f99457e0aa80069e9305647a443c78c2e1afc7a28b6f063a0f141e387213121456e2cb9954a2af3aa435343d5a7520f52808ce4b20214556afc97fb0b7112b60f884aca01b54c480651378e162e7a893c6111b51447e26892daa233603cb544cff8b4659142788cfea0675ad4819835e97ef1ccc39b8bf6a21f014c6fe50df8ba230ca256c1e715c10ede1db84aca1b31cac2be84f12b45435e35b8776a16f30a41b58b16a0b71b6c829c61d2d0d2e6635b86b9173140ce138816f23b140be70981551fa1404667986bb1781330e3b28d4a8ce719cc6a64ae999862ba45c4500d8de6599a574ccc315d13fa61b388b70eee20ec41983949fc730a41878bd89f972a6455388f5157d3f1e3a788d5256658c43588bc69f6b1744b154fb1b25e14827d6cfad02ca056c6f44fad9c2605747e84f9b8e4210c4ba14f85b25e24627bdc7430b1610c4ba183f2955f2abca658d28860f04341834f799f563dbe8038153212d3db6c0685c918ee652c1ba8c069ecb34ec5678135183d3d2e2f093469df3147ca26871f2e2935366a696f51bb13bd60af8fa69dbb2c8c0a68fd296ef359c5bb4b53b0062d4a735ce6b32ad3a360c281209cd739ac734844d22bd39ae22984451cd53a061f08e272f56388471299512b3659bc2c2963c9c8b06142dc4b539f52425482988e11ce11a5e3128696860f5f5c1834a5994b239145a94a59a2be39a42259160876f0edc3588a589c9b1024c764e4588a2110c7354e438e124e72719ce2507c2289a716c40732dd381651095e895cf1ac435c8ae696470e1c59146978de61a5c04899aa9327264c9d485b89bfb37f40704ba99c222ea48434dfd816e034c1c44dd5881632626b3c36906da309a6a8c1f1190d3486b718d5c96ef2ddc1b38b88997b32f46908d668a17233c6a8950b115a142a6e5c6231dea287a558cc4119020dd460846978de61a7c34b80db1561146628c8d58992f348c35a8baa95d30dbc5744b918eca301a4e9c9d3192e1aec5c843d589060f52690c6b10d6e33da07fc0ff0559345668a8d209b7b1a0c47a4db9960630c404d8b789b531b049e4905d0d49356eb1497c32cd933c631f86bf2426624254ac6b9152933be396872f153d330e1b8836d162932f635986b119e132ae3158b0e97cb4584737845322e12ef60e7935a9753111c8444b21a3263bd45904b9f8e5a3b725cdc6bd29f21a92591ce2116452d4e737844722cd2c8e2fd976522dd2c863928a1f23252c7e9678d4286930a041a44af79a7634948178b5c95971c8439381df286d2af61b4934493430094bbc89a09563188ccd591f70dd1287e23e93c892d732ac2dc49498856468cba44907afde2b3a474cd5b15951f86c198cf2875b1dec1d681b08dc31d9c62146558caa1ad435986b11735195632a8bbd0d7633ba32ac6b70d722e7a2fac8db119e5c941d945199a8e179c69a44ad876e296a24fd66f2441125e6af8d4b0bce34ea213caeb178e2f04bca8b78876f1ad435c8ac2873f179c66f4173acde))) (q (ReplayFast.packedGroup 6 0x29e3a580fd30ae0c8c392806d064a009cca780a71f960f1c0b8837f17e233ac8db88d5111e33e4b948cd915261cdc361848f05be4f6c1ce83a707524cec2ed86d119c61a9c35295f71d41123e3618323329e01dc156928f19624c2c967859686ff653c35b89731a22348c5fd91b70b06236c8a7879b05be4d9c36886f2814f1d2c0b8802701fa653cbb6985700da0f1c60b8a1919e635a46a98ac5156e5ca4c5888d511ba453c43688a305be5dc40f18027329e615c1918725062a029c04a928f0156124c247917722fa0f5cb5b4171b0ae01b417d953f26e24a3cc46897c81fb009cc2b83c70e5658dc07e8171162a1d3c46a837f19f22cd4618972911110dfe1e3817130ae009c58a874f11ba228c28c96370d6e1cacc2b8027162a1d3c46a85bf17c623744518323064a1c9c48e8fb1325e15742c592bd27e64094bb8920f06fd16fe5aa888918811466b1b8b571aa642bc562417181fa615c1e38afb30ae0f1c60b8b571ad2354c68c98b111ba228ccc081e9158903f6b1b802730ae01b496a81711ff203f428c95410d6e14845f88ceb15322cd46188ce30aba162c2d28cde8a3301b40b88ff930ae009c96a82fb0f0a1b24b1b80fd2a821c1c36886db2f862c549598b150e9e236c45a88d52f861cac1918521061a162c81285190c264c54bdc88cc8a3314645d04171a5aa58dcc2b8fcb02e201b496a8fcb26e23a24c2b953f311a0bec3c286c917e233ac66c8a93166a1cdca3681e915ca1c1c2f28e0b0d42271413d85e309fa1b74c2685be82e31adc0b889730e6e344459f9595186d4b56c2b9637078e305c5ab8d530e6e1d3c46e8ac5114642ba58ad66f162a58a25f1ca4f17c629d25c9cd4916b662a46234afb95f62cae5c9873717f52bee5958afb17e233e454c8b3518621cdcb94857d1d652bee59586b702e20f8ca08873715f53ec67d883228de71b0c03b899b01564b5437994750d494b5601a917ca26f1c943524cb1aa0a25f24b1cea5226e4aca0b4c5d107c65dd44ed406db0ae01b4345816900da0f1c56e8cb080db1d2c036896295c71e1435e957f2815258e1e390112eda258c80c8fcb044e3a9496a8d110b062b8caf252d59d4a15f496a95e506d230c296ac8f513b61cdc6084963aeda0f1c808872b17822adc3a988d718861d9c4b14a938e9615f4549501997762e8c47a8baa97ef0f8c1ef8ca895c30f8c31a416982d21d2c036c027051665340364169878e5c441e390110e9605a496a8ab682d35db41e390112cde05a45e08bf7188505a63a688d5115205a45708cf49cc31cac80c88b6952b023c04985ba94a7398454a8a52a4eb54c427b92749d773aec5d1526b8e8e051428096cea48b4d9c24686d1306946ae30b86bf0d565f847ea50198eca2ec266ec87519b93efe07492449f0b177c00f80e09ddf07746f54ebb8d761acc5e34ea1835a0a7c1da4e3f8482347a07ec78505f64dc4a9f827b282a03f40698eee9ab7041415949f988fe3d9c2ec92db09a2039c4fc4cf188fe3d9c26292da99bb60ac45b49198aea5c3a3f8cc3718de347c7188bfa878f0f1c48c87f097432b245ac946d1ab124661e389e5123264c257dcb2b172615f454c8a4f14ea2bec5664b93965630dc66c8b3f1a462bee3b3836b2e752bde5d58ae386d230da1e3c63f00b23d141e38919804e10041f7917c878f1d2c1ad83c6920715f475047f3966a1aec57545f585ce1bda213c57900e10f069b087d482e32bcc5fd8a69323215f438589da82d3276c3a691ab276501b6036915902d202ec80881712c6e083a05dc0bb326e2c0a107c20f0ece4acc3858737173e089c5b4420f979e2de439b8227330905c68088ae3165e310ccc18c1682d35c4434a868b0d22171c82d8d6881770da41b58aea80df1af4975406d884e610c1d98323062a0c346248b5d19f62f24481809b00de01b40a68ebb0176261c95e8fbe80df109c5ae8cfb1792026c4818c4930860ecc191830d151a01b669d8d2509de1cbc60f873b145e2d745678f6515ee0494496856510e621f4411887f0f2a1f743f9823f065e14cc1e081690346083c25c806d00de05c2213c32319ba31b448c85f52c52109c3b39805188630dc5c98c3095cb1d3446a887515c9109e57d9805165658a456e842695f7195456ec78524d517d6189824f062a0534b1485f50ece5c44c028add32b230da2fad0110bea2b72572c9db166a337c4968a988beb2cacb14872b2e22601495985f515f62b9445689db15c34d8c5d14add9a3235945628d3316ae2e8460b491999e20c8c66e8c6d004e356c393992f0e4258a448c8521257a1df42e0855d202238fc5358ae315ba4f14a174adda442234c43f88d515ba2b8271fc5c127dd33c61918cdd18da009c393992f061a33c26adcf852f8533c6b1489190a424af42e0855d2022356c5358ae315ca4884953824111a6089c411961b065d33761918315062633740138fc50c7d337618a814d06261c943908727070e0d6c31f8cdd19e23f140278599193e4062717ce2f04ca096471f53b39a3e4ecc68c526b8c3a575c508926a884f109c9f74ebb96ba33ec5e48f6527c63aea213c427244150be53a8c4716f2534c6204ebb81363aea7dfcc4916ba352c7b293e302ea3efaa05c6db2bae540cc4693f98ab2199a213c8d50eea648c21353f3ac525f0c9f7d2b32cda) (q (ReplayFast.packedGroup 6 0x237c42188d3104602ec0d083791c4e488c5ac437991be210c46988230ca6237445188d5105a02ec122980d06ea07b461e8a290b7e20a4cc08a26834306846ac404391be210c46a888f10ea1fb41418c11180e263457981ed072e0e6c51482bb180620a45e78a272f8e05d41bc967f284201c4a1385e90085194612280bb0e5a322458b8c771902184c5ec888f2cde30a4c18921718e613c441487f085d70b8c05d8245075231d4b37874f11be210c46d88b511aa21d414184870c4e171c32880a105d6389c5ac92231ab10bae05d88df1086234c41181a10afe0bac329c39703da4f4458142eb91ba228cad6980c83432ac49e88c40814331d446f884311ba228c46a87ed1822301c4c68af3179e15fc0f6897b02ea602ca90839b034217a42f5837705d60282328c74b19122f6463b89ad152a109c36887f113c65b841ad92108753091426c83a88be732249b18b8a87530b8c05d83a92bae17cc56982710e1231d43a788d5105a19441af8b790d72089ca844651972258c45b445f381762b4c05d8b0b18ee2e2c38487650ca10ea605d8ad305c659bc3a788d511520ea446f884311a6208c2f98653145a2f0a329cc752f8658c4c118b788c9f3c143268f308be759bc3a788d5115225541d4d66f01762e2c2f989f885c7091426c824508fe540c1d4956b0cda189c2e3966f0e9e236c45a88d5105a0914171864f206630ec3298c448c9f0b8c31385c72cde1d3c46d88b50176322405d865318e50b8e122955b0876189c2e3966f0e9e23744518bdd1806306430980bb070e091423f86c10c9e1074368916b0d4a603455885cf05c50ea605d824508fe540cb37874f11aa22a41d48a6b0be74d8c5c243a98ea2091423f95032cde1d3c46d88b515de2e545dd8bc3048a17cc3b88aeb152a07b436883a924792bbe05d8b8a94d711fca81874f11be210c46a88a90d7227e42f98a2d96b2645c6ac45f388fe17641ec83d7287a17cc010801f17361c8c86649f98d72089c9b18ea518a22c447918c7a8ea302ec122847f2a0659bc3a788d511521d444aacb692cde1d3c46f884311aa22a49b192c315de07b4605475197ae4d8c5b0466d88fe1764aa284fd265e51240ec86c10dfa5c74b3145bf93e230ec9328b4487531794c5340bb8c4e02ec5988d2a832b187436085ed08fe556cb6f861f04fa00e41d484da8177091401380bb0e1a1cdcb148af31052661c5fd97c70ea6235443a8513024a29a205dc24501761b3c01381950bba0fdcbd094fe832b091405d8a2d0ee61dd43a788d51c0627e43b680270e5a2e4c396874f11aa16fc0ca8889187a30dc3a88a74832b234c43f88db0f3609145798b0312aa2cfc5278b4b061e4364b4b8613168a2d64c6887430862278cc0b866d232606524fcc74f11ba228c46a86cf004e1cb42ec95450bda556c53585bf2326089411491ad2752184449d872913f21d0cc024a2d8e9e237445188d5017609145988a2d16da3a9411297c314d7009c2ec95450bda556c8be4a2d90ea20b401382450c4e1dc43588e871a462a8c60e8b5b145a352447f8acc945b28b436785ed08fe0b8c62386ab061e09c413e8365275205bcc3a40bb81761c2638587090e6e2da46088af314d61ae42e78ade8177009c1228cb11d4202ec17787690e9e235463a8ad91cc13a8665882450f0a589a658c0bb1961380e26c802699632cc43b48b6d0ed6083a5b6d2b3301e2cfcac68d108ed31da43b88fc69663009c26c824495b3089c4b146d580a20c8a316c5dd09ee11fc76990cd07ae00cc893862c8ca31ae495945ed815e0feca1e42ef88fe13dc414943330ea0764bbb42e38e4624ea122c68b05c609146758bf1166a318c0f6836f325663c2122c24505c63e8c59a42459cf2089417786b1072217b41418e79044a0b8c5f880a70e6e03f43a78cf511b609043098809116a1944134826b1c060af407b84bb0daa091417845ed8d1639e411282e30bda2b6459845ed85c617b456e8b6d1cf20894313865505dd17b61718e79044a17b4598ce4b05dd17b673c82250ee64a9c59842e38d160b8c2f68b2b996242da4a7cc8906de2d622f6ce79044a1adc177d63712c50b8e0138ea116561adc73c82252c6e258c95382e306d631045e78c4714ea62c42c1928a85c72d545ad8af3129e2d644a98a4f31621cdc7bd858313ea483446d8b4505c60bbc2f685ef0f361efc9b3889b30f92cae35b8e79044a4094385874f11aa22a431a83e316553a867d88ea0a04b1adc11d8fbb0e6e5f1a7d8c9c50b8203f435b8e79044a4a9c4b18b5906d631127cbcd5911ea347a750c6b71cf20894b1b8b9d8176258a213c3e1084d2cc65ce837116612db65b68b349cf31d2c0368c6c9c8744dc1914e0bb102183a672c5d512c532c61b7836716052f8ec4698e497671cac815870b0e1254a25d0c7230b712b962bf8ae4962b339435d8bb295cb1adc5724afb82ea486a572d42507be390a2d2c56b0b492a5633a93149327176c4c94a939e8a39e250fc02132e125461889940921f0c44b8c43a9803e0ea21bfc6bf06fd23363118a1e8f2f482ca3d46f3ae6a5cba36ed81b2f3116962e785a48cf30b247cb45198d8619e2247c4450f2d0ea606c9418874f1d9c4a8439d952a243a1bfc0e9308d05c62ba959c814f1adc3588cf880db01b41e380a72e2234ac07ec6db3041) (ReplayFast.packedGroup 6 0x3c3cb9989a297373924c064a89b17a0e1c5444b1d99361482544ca59301a38847138a2713e21074092857b1f5d29b65448a3f14c205d453645619fa615847008b1d03ce634a5cbc9b91a9a238c6dd826704ba054c6f04a77acae07a40f38c4e94c329845458a7714da47fc51f4b938ef6106c0d981cd27052e4626286e8970b43dc25c90fc96db04844734b61a8824b2c1574b4185ca48ca598c2e5234d24860f68f62880f3b9c11e8443124108ce11984070c7d17ce0e692b886330c642f94b218d96185c6784b1184e246a2583c6d11607185c7b34afb8d6a5434b564aef8422368a56fc1e7168110263a084090a2e0fd46524aaf87ae240254ac6751ae129c639690aa94df4b44ae7946094d713647564a2d8e8a575c8d78dd293f31d9c5bc49cda662227cbb9450b8e5a142a4d6d5f3125926a61ff9586931b357c2e58d2492f75f344b54815af9a3bbc40a497589e23ed24b9c14526e5251665684050a491c4e9bf840f0a410a9633682a48a17142c3888713128a18ca4aaccfb07c6349248ccb9732ee2e9245acbf72dd920562eb87508fe351247b3861f30ea4e340ec93fa8ed347646b8475189ee25aa171c6c1289211fc17147099abe173467d46539ea23342328cbbb0b962eaa037d50323e201ba316c6bd22ad17ce28096f88bd7024404682ae8b7f02ac7c243d1a6ea0c221cbc3d12a050aa63938e968263010c09882a90bc202ec3a5896727761bf44cd89e3072d0bae1ea8cb88263189c3a5804301760aa426c85c70d120d6c09882eb07ab18744f6439786b610ca175c627070e45347408a2685c7447c35242a981761b04021874b140d05a636085e12f425d5423e843281771a2c05d8785004e010c3a581690aba0b8c81885df329e517c1d494af05522c1a171c5bb02d302ec3c2804317b605a2122c4f72c7d05a605d87850086380c036822528ee176ca05966f0e9a2354454872d1f96091410794870d6e336467189a905c502ee05d806d05d608bc1148225004e010c0b490310bbe326c002970507ae58a4a65874f11aa22a42df963e82d316ec1cb875311aa22a405d806d05d608bc1148225004e010c05392a71f7618d4308870b07ae05a42f582e282d31d4c46a88750bb655141ce85e50be605a467a84311d1e0f548c945f3aeda483468845eb817601b411280a71f761c2c38b875311a6208c17588d51f960914c3d92a7072e237445188db0f3621d411782290bd605a467a89cd2f763a3a2f5d76d1a22336469189dd1a0e4d9cbb8987f306608fc2f586d903de3ada2dfc6b719f10e5e05d806d0ea62354469887f10ea0bac117822900863f2c122839729f60e762ed974107390e5e1cb816919d6337cb4b8ce2872f344468296971a0d0bae3138043017601b411282eb0aba16ec2ef970b2a3258a41eb8aae85d702ec313865500da089402180270ea62354454863507ae0bacb25889906364af49ce42eb8176189c32a875311aa21d480c82eb02d25a9c67c42eb99b253b469140bb804e010c3a585e1017602c42df93470be60bac6f383968be7023c1d6899a872f009c2df839685d7009c21485e1268e0bac219442988fa0fac31184288b7f178481899468b772464b3843978b2e1b3c2f0915d0efe0bae1d5948c8177189c02185e1004e02ec46a88d3111e21fc360934705d6592c41482ef329e0eacb1496f3035e33dc0b786d1072e2f146904397975e297c5dd8b692d2e2ec2175c74b0b7629742df874b1bce157405d88d5004e18747cd87430e5213f41cb82ea8b7f1d2c52e80bb11aa22a49b18ab88b7716fc05d88d50be6348c6ae85bb188d17ce35c96a68b7f02ec46d879b0516010c5e38bbb17561ac43608627252e02b459098d119ed16ee2e58a0a884f17840d797f7143902ee3a9874f0e6e02ea1d4c6c70f0a46d21bcc6c108fe3d9c1bc903f25b50e5eb788a0a86f3178423f81810b750bae5378a7118650b8e53a8c3112e630da122cbf112e62fea107cf9719e902ee60897c70afe15a45f388291805028635c8ade8087189c0218d2b00861d2c05d8245041e1e1cab587090141083e05d8b2b00861cb4be1820f05c61cdc3a788d511be20b442182eb0d620de445b42eb988e4be4b5a42e381762cacbe1820f00861cb460e8af3180e1ac417685c928dd083e02180bb17b21cdc17140a18176010c3a788db0f36235441688a9048a028430e861f04e23d9c3688b2b0ed218b4bae82eb072e40cc58185d3041d0e5e6468bc517150bae60e8bd92b5e2da20d0cbe32e69028605d80432cde1d3c469882311aa091459581a101425f0c63a82e325661ac417540a181761d2c0218787048a55ac05043799eda4aaa175cd6f3046311a171cc8d162e31dc35885c92a4d0686454872d183a30645798bcf0d62566cbca98a907ae661c7698c06814302ec59580432cde1d3c46f884311aa22a4122872d0be61da405081a12f862e4c7e3997b329506863a788d5105a1b0467890330c2258745bc40a198324d8c5b440438d16091405d86c1090e189c17183a90506010c4ba86db2a06575c4f1846f04e213642e38b2b03420bac2bf875311aa02844168875111e205461e842717c230dc2df96e107e50bae5958ab118226204c7841a196562c5c63b8c8118523f8c57d9198808702ec595966f0e9e235405d824507520b8c17586510086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd43894519ae66009c28c4673870e30844fd8a8e8ac3009c1ad818d0e7a1d6c3bd832303fe1c9c18a89350a3e05348f889052e661584522456f84c6099c7144159a0f63fb40ac8e528a2f1ca4649964c880f42642268e14870b0c0caed810d17c50b8e07492f6831b009c1ad818d2b32063406c802701b60e14016814d003a01f4017824f004a033c0fd8d4d11f90636013835b174a0b8c3c08517031a5bbc20393f50bbe5c2428dcee1257a37f2203c59505c6145c013835b031a5bbc5d2840b1dbe462428b8edf23d2009c61083872e6639bc883825f22e1063628b831b05c62e94013835b031a1d5c203805523464e5c758840e880f3b7c01385951d624af40ff867303fe30844ef875130060e1c2fd8a6d27ee40147d481532129063628b831b1dbe009c1ad82e3174a101cb95851b1d62517cc49936d029a06347c5875103fe47bc1c398f7196215bcbb28aab1c421a348b9451bac4a102c1ab955b029a07fcb9985611645101e28b8edf004e0d6c171851b1d62517c290955309f610ec0ff818d0ea261842038387301a29623a8cc21070e2c9228dc5171dbe009cb998a890a3307fc61089df070e424c7378fa702be238228bc02706b60b8c3c08a3917b63ba451c8519004e0d6c1718ba514c21d5c655851b0a2e612475898f7317a624cb63814d030e0e1c3a885fb17ee0e1c0ff8d4d22f660344324cab804e0d6c0ff8a390a320b8c5d28eb10ce762f4b63814f070e39ac7108e270ce63892530c02703fe28e41ad82e30f022e94cc8945f14c232ac658d8931db9298651c999128be1464013835b05c61e045d28a611957593c9bf4a61b1264db4530814d049e0e1c2b78bf79c425d946ad4b539fa615be1c38b8d0ade27c2530d6612f0128e6013835b14720b8a522d0cd164528e62ca84269327291451c4519804e0d6c17187810a32565c4c9832318420e1c94d82fd14c2176c2fd98031ab5298618a814d004e0e1c61089df03fe5ccc2ca85611f4e424c73788e191c2298217ec6c9251e01fc17e82b293f72e34bb34993804e0d6c17187810a32565c2ef89932f9e146c610838716a5264e013835b05c61e0428c95970bbe2e94610838713f514665d2802706b60b8c3c089930a322f2ca3b451993262e945fb8357029a165401397cf0a312fde0138ba5070e30844c997cf06b60b8c3c0964f16a61d5cc24897d10024aa43018d5b300646c4b644b8dae7a058c0ab8de896a7517c01383232c722c960ff85fb16a5264e4c98b25025e1652592cba51326009c61083870b2a27ee95e81ff0bf6600c8b1909522e632ac8684993804e0d6c17184278f020c8c390875a85c72e94013835b05c6109c4fd89451796264a4a2c31b00aa08a44a287590eae259ca6f494597962a1c4a289670eaa4e5a4fdc2e3174a109c01389fb00ca13822f9c1b50be606ca4fdcbcb004e264e96c8bdd0369109e1718027164a3b7c4c991890b2a138481a9287084d264e1718b251dbe009c5fb8229045e2e349fb8dc9029e27ec6108993039e2d4a5c6c2e3164a2fdc652802723d20d6c2ca8b8c994b177ca7f4b8d9dbe009c6289733151e2e347e98c33a57203946524bf7974a0b8c592831b1dbe47a4013835b06063b845478d21029a2e343ab85952a924e948f198031cb255b25c6c8e317c22e340ab81631bca09746f04b8d9f262e325f0c35d02ae058c6fa4b25825e040c5f08b2497c703a42724be1ae661654cd14b25820604bc0138a3fae6616545fb49d1b11a20141554103a51e01fcb6d832301a6040c2ed975285c72e94013835b18660b8c02a831b13a2102cb8393970d9e1d54251877e93a30b8c619805523d22e94013835b13a208a464d8d6126fe13824e8c02706063b840a697cf31ee2f82171cba505c62c9461997cf196241b412797330b2a5faa1abc01f13a10b8e61997cf174a009c1ad835705c6589418d8035234605343ab851983fe158454742e388165f3c013906d049e0e1c4be830330960c8c3938725062a5f5c1718519029a3294b1c9565147d0d5e61997cf174a009c1ad835700aa07fc690822919363584389994517c535863ac851b31912f8e01381ff28be17ec5f14d21a3d20c0c7708a8f029a2e5a1abc02718665f3c610838703fe0c8c94d988106ad30ce6198d210b290f4e1e98484964b1a4c340868d1ac128fe6108ee5164a28fc97e8f7886af0d5c84b4d5b9c5e45ca690c02706b630cc3ac8cb123d23b7c27090352762053c255984b17c133468848e7104be45ca658c32330de1382619c02706b630cc76f8c51231207fc2708a8f0ac24fdc6e4814d13f6046c610944916a53296084830898a31484292871f0ef61d6a619c02706b6664461983230e420c543ad814d0ef207fcb998c51251e356c03f4c51870e2fdc2b08e2117c930cecc8802706065ccc191929b1dd244b25fbc387184245c486782651cdd2e96013835b277e2e943ab8bf70b29219603988651a992fde726972322b12e96013835b174a1e0436293bf0eb6519c38e822d046210545088bf72f8212746d44bf78462100ca2f94d523552f8ec018a8f1fa638048384be183fe39245cb8a4e97bb5524af44bd7aa0e0c8c31e87212ca52e969df802706b62e943ab915906365c8c2ca4ba58c2e2e94118982e974b1afc30b8ba5045a4b841a44ba5804e0c0c8fb93bf2f9e) (q (ReplayFast.packedGroup 6 0x7a4ae34cf181124eda658c59f0bf507e68a881f901d532ae554895a8b5716ac2fd4c93804e0e1a642c1df1eb1309e35a96ac980b185439e964d271e03a416d84372bc12fde11883c6978b0d5408148198d222f12403c80710312f5e30e950323e257625cdc7810e0d2d063c081030eb928e65a08c8505ce2e0a4ccc1ff0bbe13ec27b80e09303159cc148de6920f0d0c665454fad2201d229ece5d21e6097c8a644098b76241a18bd097030b384c12f906a82834efc8ac83c5097e550c29e8093081206142a78981255a4efc8ac8055073a1d0438f861723720c5c26f982908ca119c36281412c063aa48ab8a112fae5174a8a87850b7255a46f388d194725c9c12e8bf682830504746454fa77e456402a8093078a185c2a74185812612fc30b9159277e550c1e28055030a153e7b4867c84a7535c38341858812137c3628617277e456425f95430a7a1c7c129822d08b2234438f84df08ca119c02a84bf2a86024c956839d31ee06142dc877b14226004993854f0e025f4a2a7c77b076a2e6c5d34185830a045cb01855314221e043a44253a55e084412992ad1ec2575c3bd8e452a29102636293bf22b201541e284bf2a86185c0498999276a13dc2eb854f0a3e4e3c20491b90b35153e5eb86c50c2e4efc8ac84bf2a86266427b853d1bd6153c3a0805501260f148dc85d70ff92f5e36293bf078a12fc30b91592a86266427b853d1bd6153c8fe88d109c604340838bd70e92517c3ab853497ef099c71e4be597ca2fdc742825d1c752fde1338f9097cb44fc72a825f21d52f8e4a2913a97af1b1430b93bf22b212fcaa1899909ee14f46f5854f0e7e138c08681070a6a2e66013835a8a9f1ca410a811d255914f69df915900aa024c1e2861717325ddc2d7854f0a7a19f22a7c4bf277e550c36286170a9e517c4cc454f973212fc9df95430b66456430b85af01261b1422c846509be580cbbb915704fe4ab45eb854f2eb12f5ec00985c97334efc2d48b990dfa25025d3d77d174b2e94133825f21d12e96729825d1c712e6607291590c2e1b14353823129a92aee16d92430cba0ccc49a49ed80c2022c259927a82b7056c9f389ec82b7056c5cc8bd704c6097495190b5067a2aea0add3e717322f5c5f1920502b60cf45d38ba504b227b25f1d3e7226205847cc4bdb84b243125ccd3e702b628fc5cc890f25460c8a5cccbd717320d6c230802697332e645ebcf9f02c24f9c8a44ba7a20e05847c74b99a7ce0d545cc928f174d155e2ab855309fa480a5d3c1e302b64fdc0d64ba5a19e05847c34b9983c64384c404abb9f0e054c7ec49eda2e205847d548ed82c205946e6415b91da054c0ad8fa691db3d4c0b090028dff23b40f4995f18f91bce83d825d20d511f63bc830306623f94158439789ee26a4656839d08b65a62037c5df28be48aca8c84fb184d018e379839708fa1d1430e893300c62aecb338aaa80c7018c30e87450dfd018e3a2861d12661b6c27b84f500de1874031447daa0611f430e86db1ece24cc516806380c616fcb2d46f38c3a575c36d85df13da62343794b538686258a555cead0e8a502a554caa909b22aaa592cd450482301258fcb1f1a652aae5a98e5f00a2084c1408aab01aa03943c28b2482bb056c0ae8e1e96a72aa40488213277e3f14bd3930723812aa65548213276a0a02592c20308352c565cc8b1496474f7464c4aa9955217840158e5f1dc248c402a943d01c12aae109828129ae1b7c35e8706880f101c22284531c2d2aa6554878104260a0407486bd236a138a554c0d529a92a262b4960695031b04678437fa7220dfca6a4a6d8d920bec157953f0d52126cc3044d38c2e4b8caf686cb09a64b6a530c72f2c31296e1fe989e94b309c46874097870e025a522c73f0ec112e63e688510a5e12e46d88fe0947f05340a7801f01a6475a51cd88120fd277e4a2914091c319cc4708a50928b44f47f985291fdd1ba6aa48f7127da1ba2198c0e5066123f67e98e0111fa386c0b08ddc91fb38046df8dc291c30bb41728a5a90cb219417682e716fd21965d382e518d51ef62b585651a2119ce17382e5150115867d695e28a3340048b4451794862aa2198c0d30611063613d82b08207009c1ad818d0e7a1464acc810319ae1854198831b11fa145c394877b2492650c3de43318ac22f5a081c02706b61464acc818d02060cc4acc873d063619cc02a8945046e4c9410b85168ce7561c62887230eb223f2198c323025e03cc8208313126a0f0c9e6803923e250cc0298f848207009c1ad818d0e7a040c18d94c91dbe14642ca875b11c21deca0786728207009c1ad818d0e7a0c8c3938725126a040c1e1964d13be10da081c519004e06340818323062a05342ca83308adf15bc869913504c239ca2b7c56f1ca609948624331926a0d6c9a083312e6628fc5f28e21098257a45a94519804e0d6c0c685190eb2219430e88fd86361cf47be85171a5a4e3c07490c090cb2194013835b0a32063439e83230e4e1c9449a88fd0786505cb2689df81d21ed247ec727143a138439289ec90cb165428c45618e7a18fc7e1906d04960b6c07494172bc11466013835b031a1cf42b0831b0eb61dec28c8ef918a2147c10880551a5a13eccb64519804e0d6c0c6873d0eb61de42b0831b1dbe219428c94c911c350b464c486586361cf4a1693c28ea3) (ReplayFast.packedGroup 6 0xfc87b802500ba002c3d080f5037660b497289a50f460b1c3ef88a51f820ad487980eb06ee0764a5b903685ef38dc005954f0a6a36b49418efa83fb130cac741cb90a21f3420f80150271069e243937682c3149c2958437099a43f206fc00b151d0126375802521ee1e840758ea9056a440416384bb320100eeb2885888033112c296800fa626553a005c0191c6e30fc0058efb003238dc077805b010a058483487a1007607f48e581b703a2073c87e90f31fba0124220845f08ca43fc87b8b8521ea14bc1dd841f24ee49ec16482bb058244048738a130e02003a024c16120d21dbc01dc00b1df6006471b803b01de1e840c880df009213a427084c1097e131424390f721f2440404f83bf0f6249dc02f90fe8093037c0b09069003238dc0d381cb298e178402441cba20243fc01286eb00163bec00c8e3701de016c042816120d20b1c29a926121e619e487e94c105ee39920d3c0191c6e08743ba40df8032117c23280df034e1c0429a41a78dd643d487b90ff0322002c77d80191c6e00ec077816120d2440416384bb1bda214c42c87af11360274a75828321ce284c9ec8aa921e60b0436940df88ca43d422f90f7077643fc012844102c241a40058efb003238dc07780850f4253ac8738a131866498406f800f03ee43cc81b82c10022069c8808f8d091e05540e58fdd11d243f206fc02521ee002c77d80191c6e03bc042816120d230cc93081f721e600440e19101058e0b2493c4019a7ce3e3487d91c321ea058483487a102ae14347ee81cf23ba4b74a8c80190ef617842ed81a7206e037c87c809324e612fc80a8ddb0df1037e87d800b1df6122466796750b422a5c87e91ef0ebd00668e1816120d243ec0ab8fdd23ba546496e90f500163bec0d9811727ee5f3491b852701c231fc2cf84fd0882118485e90f7140a0be487c400b82c241a406f81a503563e3400c8487015a126c25584a721f243d41de800b1c6e54bc03c844108c243ec47890f702ae12ccc1c8fdd108e62144289483128e107a005c019093643e4255848702c241a406f81a5206e3e3408981ab032205540b18fdd21f655744bd88e930764f8487e90f321ce12d42d082bb01ee002a024d3bb0ee9006600c8049061636b2024c5350033058483480df034a40dc0438f8d022606ac3d0952f0096470c07d844108d6118487a951921f643fc87b850d02ae01841dd8fdd0032073cc4290e7218e139c02484c50dda440206fc16120d21e8406f81fc987f43ec0b18f8c81bf4a3c71b816120d2073c06f8fdc91d3073c474497b82c241a40e781c521fa23a696f853f023625ec2fd476f804e07fa024c203154647844744019a40a539c85990dd009218ac105801882c31dbc71b8f8d02c230d687d846b00ff1e8403f4b07a1c640da55cc59f2a852ab6be790f4948340dc8908fdc931b044497a491188aa43fa453c1bf037a06ec87e90f31fba14fc7e0482f8a7e3f723d0c1071c6e04343bad4eb21cd1dbe0af8f8c8c37186cb454651953a07b452043798e5a1ac44724293aeda1b041bc828305265bc423f990b0c2e4e44af88da885275bc4149976d0ca20de423f87752a061dbcc9488a7206620bc45593628eeb1dbcb4982932eda19441bc877532520ba41ba87a12065230e3c089f285270a4c71448a79ab2172c68f429385264464328976d0d825a8c5034293ade22314149476f9882172c61b429385260d0c4c64293aeda19441bc91190ee21dd49749929131a642c1728227187e23542dd88171f7655dc1494651aeda616c328476b88fe0dfa328c65101761dacc8595ed004d1dae3b7876b0ca21d2c6b696f106f21dc4c8585bb044e02ec7dd835306221844a88915a8edf0ea488c476b8b8253c4b4996f1160e19441bc8691184e230c46b87532b6a2ae2328c98d0ca21704a418e3b0d7e0d647c48aad1b864464b78837905064c1cb7b814b0ed61dbc5fa96a30c264d8c5f58d3d114e0c3c39c82410f2a30d448885d109de336a488cc351c2e244467e4c358b9617346d78911199930be17382272b6d26fe7a693628ca3446461a89bf185d0de6b7891191c7a380cbb6865101621b3c2e0847f1c5e50f4aa2832b1c021314ab3899d0c3e4b6c1bc827d00aa32ea1bcc6cf065611fcc2280b1318a572c1d68df106f12676392871d0c4a1a7c7c5899c9c0302c4a1e8e2f08fe1b3c7b398170d521c8c392871d04f661d47008f8b00ed38f670186512f4638f4c8580bb131938f6bb68e031c7726fc88c4e03aeda19443678e032232281cb7891190ca2391405897db0b82597cacb8e3d045238ea722c22f00cd38f601c86fd13c538ee9dd98c4987f10243a94c35986a172c61f4e039c061942717c1830a0a61d2701d6f11c065e8cc858e2f1c76172c6914e3b9aba38be88c976d0ee21a1cc9482ed01620194a1e822507ae42ea714cbfb0b96304270dc62f044a0192617ce1b21be30ba70dc5cb32e9385e6d78a9c9c2b074c95c4e038f02380c2e099109c0744649d389188243288485c900b264e048237fc6ff2cc938062f08df10b6d37e697491ab277d37963bd8779014a63cc7364ddd9552575a4b9c4f512e637e2537c56b14dd370e8f980269b7f12542704db1af5604c471245198a32628a6d1c03b008237625dcc5b31771358626193e89ab71c8c39281209a8b1cccb4796089a43))) (q (ReplayFast.packedGroup 6 0x3a2488698f72c1e38dc00090f51cf203dc2868b3d21ce6444a7b40c38386013c77d819d21fa126c87d809308de0694ba09069037e030c1038e3701ea0002103c2b5009603ec01c828304f6081cc0b90dd04ee313466640c38c0e3e3400583b9078a0f2c87a90f70a1a110c29480c28387013c77d819d21fa126c25f90fb1f1a002cc1b95470ab212140d290f521ee0ee4834850d0886413a0cec49b0b6607645dc80350711013e0279069084a43f40ce804f20d2109487e8f8d033243ec08981b9128e077409687c722062a5c87a87f72382498cc84412d8ff20b52027d0fb01263e34005804f1c6e03bc09690f70896553c1399037032e1f140e1897b21e909ce0278e37001643ec09690f70896553c3d4888b0f4a21243d1885108de1b4c87e8f8d0b6647048f290f50a4e14341dd955508461624c3184bb0ce23512096c46f009e1b4c87e8e3721f604b40ceca05206d04b60778f8d032e1f1413990f4809f013c03fc46100fd013e3f190f721f606740278fdd088604b2027d0fb1f1a002c3d081cf00f6007c027814b21ea51446d3419da1ee43ec7c6800b088230fc87a90ff0a1a04b47ee819d21fa14a4a96885310ae496444595730b1240dc1a193f6833b53048ee91e12a322a941a180bb277e2a7a096d0f707763e3428681e30082002c6c58d8d022214b442f819d2aaa032c096419d8a1a010442988571092496444583e526ca161c2e6848b033a183242fd53323f654b2212c46f0da63e3402090fb00161e8407881bf0332181c9cc81f5090e30fc3fc90f524ee54b487b846108491b4e71b80ef000112f63d0849b097a118487f8e370bfb03dc873830b142512f624d8425898e138a0dbc45f23e21e243e787af0796131c22f91fd28e61e84a4985fd20d2374caf44001800243e2024cf8d039e075458390688003179487d8f8d1c6e00f400587a1097e36bc27184e7088201d43d187a910a21f3442f888b2a663f7425e94c521ee2e1487f8529009210940db81db058e000487986a1058112f625f87a109c6110427390fb1f1a002c87a850d2a5a43dc2ac945f097a41a43038a9c897b43fc375809300161e8499382b50dbe440425e86d30c8a29ec29396d90b1136be7c6803d0016121c24d84951df643d4228807506ee1e8c0c881970f9a40dca998dae917f4c4c03a4015802a1be2143c4a309c500567c6804100160ddcaa788d9090e1e8c3d2885124b20a1c00a805fa70240da00ad0e700aa00947c6800b1b86376c8808fd524ce43dc02f83b9002a22fc6f14ddb898a1c04a7b4dc3a1ce0a0c02a8f8d0016397c10986390c6e04a47c6810f0222484c7ee86a503aa0042143c28300aa3e34020800b050e437472f82130c7218dc094905d021e484c35247b3878a38ac2ac409f80ba3e34020800b0f42027c47787b3056a4fa487947899f1a002c2938543320e3f7234ec7a10942024c1e284332a0119e62328273097e12543b788f320d102063d08080850302147c6800b0f4204440e488552e2e0ad43e7900b0f5e533c8344273892a1e84a6241c39f1a065c08987a30f4a1f7c3d781c302f105de7c69037032e38dc077803d00b6044c043800b0f4243d43e290fb097e524c27390f721ca0eec46c954f21fe1e8c3d288510fbe1e243d7805f040e070c88081770d3a1bf41398a11050243720e1cf8d032e1e840e281c321fa43cc2648fe71eae19e26d6cf8d033201040058fdd022206ec66785271b5a1f1c09585091b86121ca6789150f5a157c42290fb08d6164ca23957521ee46f446198bc9b873f746d687c7199e3e3408881990016470c87a936521f611ac66dc7a126ee336a6d6cccf1f1a1e843d894cf090e122487a8467298a336ebc09826999f3e3408881990082002c9b498148edf12fc3d0876f199e38da3b7ccdb21ee3e34005806b1b5a1e8c3d488510ff61dbc0c881991df660dcc7b85b321ca43f425c8dafa7fa3f723b7c4bf00161e846d790f509ce43fc6f691010e02229c66690e724e623a43b74daf897e1e8423284e29b5b03d47c6803d21ee002c03a8cfd889a43fa66dcf8d001640dc08981930372336c71b803d01ea33f43fc87f70f4e498c03a817912f6439267ed0f719b638dc07a8f8d007a40dc0dc81930aba12fc237800b0f4207d4271844108ca01d487190f50f461e9cb2a88510f9a0b54a5e939f1fba07745c24cdb897e1e84667c46b09c52a5e7c681930226002c87d8a9726ca38dc3f1cc3f21e917f67c6848709360d1ea678efa85ab1e8493984bf1f1a1f8c99c82d521ce3f94167929285ab3e3408981b90fc605e42cf87a124e63334880800b01f223a40fa90f305aa17f487d834721ee0f2c22f94ad0c3a4f721a3c1b9010e018425d83468bfb470487a8f8d022612fc005894726ca181c3e190fd10a217f4900852721ee12ecaaa4ccd80160b4416e90e711d243ca61fc3c5009e119c73a4a979f1a251c07a933d0f8a43f487a983f238243dc2cf844b21c5251e0dc8f8d02263f744a38e3701ea46cc3e287e321ea05e44bdc59f2381251e7ee8f8d0226002c8e190f526ca1f0c3e698bf297a43dc2938fbc91d303e498c489baa5a5a949b247e78b421f9a42cd52f1df51dd6231939a807f00fc8e2476f83ae43ca3afd8f71df51be68e18e368cf34374a5490e6883f470c87a4377aa9e03bc96942f98986) (q (ReplayFast.packedGroup 6 0x240308fdd21ee04b477d81b7026e121c744951908c226ba09bc00121f20ef47c6804700160f94423884d108a1f24239812b0b3e06440c995eb206d04b624489ea8027000487c808b010243ec00a90f3037a0b2401f8e371f1a004c0db8efb01e2122405cd8fb0f71004e00090f90116020487d801521e606f4164803f1c6e3e3428683d721fa004c07880f91df6439c025935521fe027442388511bda43dc23091d1144a42cc32185251b49027600090f9077a3e34286804730c60f943158487061642ca009c00121f2022c0de82c9007e38dc1de8f8d0a1a011c005927b0f7250743e3884b101e1fd41f2848709123bec0258e8901f6064414188e926ca439c00994e7220a437201fc05b08a203d4928803e802b020487d90fd000243e47c687a103be130c7ac90dd002a43d4023850d077a027471b805b08a203d401f87a30f4a1e9c422884907ca122477d808d1c1a440467894e9037206ec2cf9037031e3f7204ecf8d010243ec00a90f50a1a43f400090f900161e8404e91011dae383477d808f091227ac04fc113206d02767c6801521ea011c87e81df0f42130c7ac90dd0102078c00090f9058602746f9808f011a40dc0d689691df623dc24488ee813b439c86e82c300021b4487d90f521fe113c376809d21ee11844a58cc8813b37b4323962c802b1be404090fb122203d47c6803d21fa077c3d084c31eb2020487d91c50f4a1ebc04f8efb03320274144801521fd027e3d292590f4620347c6803d03be1e842618f5921ba002c04692d931ee383414181912202441400981288103020487e80b921ee027c0bc90f4813f43f404080b921ee494c67e8e36810343f40968f8d00161e8404f80811c6e00f407a80750f4a1ebc26184e3090e129c1a34081813e04b4040409f825a027c05fc0f101ea65fc77d409f8986000487c80b921ee12cc1df812d017e07143fb87cf1f1a0184045800b0f42081c3dc82b504123f740888137013e02340758d6103b243cc81b837b2521027e3d080bf0986002c7c690f5008e000487c80b921ee12cc1df812d038a1e9403a8e3700c2022c10387b9056a08247ee84e309d21b1c2438efb095e06646d685e11272027a104c1dd2a39081e0dc81bb14810716430800121f21e8426184e3090e32c423940bf817243dc00090f9017e3e32096c0b921ee000487c8f8d0882119409680bf8a4e14fcc2080bf1fb904b6220800121f202e487b84b300c2022c7c6800b0f4243d4261846b1c6e43fc07a89a525ca009416387a3114e229415a80eb03b2077481b8fdd03260be205cc7a10075013eafe85fa807714ec266845f09c613a421b948f0bf61764a6888c30b250006000803b08be04b4c6a90fc807702e477d804f20d23e340cc803b21ea011c000800b0ede121c9f38e3721ca0dda0e1ce37036f1104a974177801623ea05cc49b017102fe8fd98148173013c8348001097e1dbc1e5845f28e647f46e998fe809f00ec87a800100161e840278efb097e126ca6388f309ce43dc23580611c6e43fc05c80e5056a06dc8809589058e37b425d8a23134a02fc0bb41b781263aa20bbce3724ee17f493d40b9800212fc0278efb093623cc22094c721ee00ec87a80931f1a002c3d0828d242a4c9c87e8b85206e3f74297811301723f82027c00127ce013c04a803b21ea00040058e3701de05dc29d90fd0f1247e43d4819da5ca43fa0bbce370a4e00ec87a80011f1a002c87b90e50a9e1e8c42887cd273e032c5c29717105d013e01d800127ce013c22091f121c9013e000803b1f1a013c81b819727ce38dc87a80470126002c1bb88d9090e0a0c0bb404f807643d47c6800b009e3f74088820921fa04b487b8b851fc214bc3eb885b273e05e622290fe825b06dc00040c39fc214bc05cc7d710b64e7a027c117298500ee33c8001809e3bec000804b007602e487a84a108ba1eca05cc12d032200ec1e584c7018640dc05c90fd038a3e34089804f1df643ec00593650f861f7c0bc859f09361212096c04f1df6000402587a1025900ee0278efb0002012c3d0803b025b126c05a403b817243f487d90f71f1a030c81b8113009e3bec005819111361a7487a4001817243f40278efb21f611bc3d08e37000203dc07a90e720d212fc24d84bd061643dc225803b03564eec273403b8a523e3400598f71cf243d4286803b2a5902e60278efb093613247c680c3206e044c0278efb21f6002c3d0819d21ea04b405c80b701f606440118e3726ca1f1424287c3017e167c9c3412d9f1a067487a80470992030c81b8113010e013c77d90fb00161e84141812d0046012c02884851c6e42cc2cf805b08a2438c834828d056a09ec86e820b04ee20443d3878f00ea0eec25e90f6825b067487a8f8d018640dc089804f1df643ec00587a1016a06449b287c3025a41a40d581c2825b3e3487d80c3206e044c00593650f8e04b40ee894683871b0c0c885af099240dc04987a1035e632414681d304f6437413c90f31c1a0e9435399ab1ee625acb868386833b013c34e8efa8187013c77d846f0f42126c0ce90fd038616b406181911d12443471b800101ee03d487390690d864f84ab440c3838616d40278efb033a43f424d90fb018637bc0e68e8931ee41a471b903d21e9030e0e185ad28be1e840278efb033a43f424d84bf21f611bc7c692730186) (ReplayFast.packedGroup 6 0x43d084e30d8e1784a9784ae8027012400090f9002a43d400484b5037e022c7c690fb0a1a00fc71b80b5206e01ac2cf80c100f657aca8c801300162a12060c00121f2022c00a90f5001212d40df8049007e38dc7c6850d077a002c2208461209e43da035c00121f2022c00a90f5001212d40df804921f600fc71b8f8d0a1a181c00580c1110e032c220806b0b0d032e87d80c1110e3e3400090f90012005487a80b5206e022c25a81bf009200fc71b850d0c0e0ef400587a100f6032c2f88587112e110c43090f701f3069c23940cb83aa179400085270a52524487b84c126f610f41e6949919ce5fc2060c00121f2022c00a90f5001212d40df8049007e38dc1de87a110a22114102952d08e617c487b848700d64dda05ac1130326168488195c12a55012600487a1016a149c0248e3700d60274c5a90f6813b00242948c3480d7118423590f70a5243ea024c0c1056a3e3400a90f5008e000487c8009096a002c04e806b088201d43d180f921ee269425c8fdd0196012487f90e7004a004416340f988823e343d0845f098243ec87f9533004a3f7402480ea80d7005487a812d002a01ac09580b50a4e43d400487a101f243dc260937b09c6516c2ca40f980163e3402380c100ea1e8c15a800121f212d420b89a5097219147ee80cb21ce03e43808b9081f30b1c87f4049800243e40ea984f009102d60608f8d002a43d4023800121f2002c05a8fdd01f238dc087812b026e43dc87288be826f150c657812d88a643fa095ce3721ea002400590fb0c0e1144545410f9f1a005487a8047000243e400484b50016110403a87a30f522144445939f21ee117c87d8607294903e600090f9002a43d41de80091f1a002c07c844108c211ac87b986b21f503e605a8fdd001217940008f8d01f2043c089903703aa063c9fe9787029503e605a8fdd0196439c07c90dd0586087488040f9816a3f7406590e7056a005487a8009000243e47c6800b0122087488082c921e6076c46390f701f2226c87d8ec31df6122487f94cf282637b207ccf8d0322066493e8efa81971e8415d82b7057a43cc86e910101224cfa05ac01521ea3e340049815013a38dc6678efb2a5e3e34088800121f212d4005844108c2030c87b409da3f21ea4060801521ea002c0ce4015801206fc7c6800b002a027422080cb1fba044405a98150f9e49bc92c87f901f20ad406092c103e643ec1c891c31c6e00f409582e10a12439c2ce95db0e0a5a7207cc00901963f7405a8f8d02220274220800121f212d40df808b001621543c580f521ce269c71b40b58a4e14bc05a40cb813a470c71b90ff08aa113487d90f70a86373a05acdcf21ed027600a80b5206e023c04e81d50df2000487c8009096a06fc7c6800b0f42016c01e80f500ea1e8c3d48851108a005c3fd82b503ea03ac26090f7077e61042f38476813b00247c6800b1fba470c71b803d01ea01d43d187cd0972027205ac009000243e47c685a121c61be204ed81521ee02062938dce802b3e340c881990ebd002600090f91f1a43f404090fb001212cc87b8015013a38dc01e91c50f461f3405a90f508b24e241e18fdd02c2605205ad0fd0102000487c8009096e440400a90fb1f1a027471b803d238a1ea43fd87a510921e8c40680cb09621e8428683bd07ca121c24484711df6438c046903703b24fec075801121ba33348738191292a583c859409da1fa020400090f9001212cc87b801521f63e3423091c321ea143403d81dd0a9a4e4c9bd91df006a554c87f8ca70686054203dcf8d21f6143400090f900163f74088952f025a3bea00ad0fb122238dc8e1801321e9002604090fb0012244471b841f010243ec0048013889e43fa004c0092202005487981bd010243ec87e800121f2022c7c687a100f638dc01e80f5238a04dc3d287a905760b043d787fb21ce4fec00981d91df640dc14f81930f8a4b6487a407b8012440400a90f3010243ec87e800121f23e343d0809d016a01ec15d82c121ce4fec90281d9216640dc0898193238643fc87a862b077a440cc31884f0f9502d604090fd00c243dc02e8fdd0a9a43ec7c6983f08c24dec87a95530a1a26ba04ed0fd09a2020487d81e31f1a002c07880f91df6439c046804b00221c049aa81d921fe4d2c8e190b30c8654bc87a94f70c5623c42868a9e80f743f4004910109a2005487981bd010243ec00090f901163e343d0927b0f721efc452884b0f5e1e4c3fa80131df60234025809d0322064c05a80b3206e121c14181d901d60b44873839305e21bac03d91bd08ce43dcc1c90f4813b06f400090f901161ee43d788a50fea004c77d927b1096002c47490e7043a119c87f809d21e9004e0de8f8d00160664a0488e903e60a0c87383912779002600a90f3037a020487d800121f2022c7c682c9001243d40098efb008203c40bc86f9026f016c09b41799f1a004c77d819901e2002487a801521e60b240de808121f643f400090f9011611040bc8e3700b6112c93d90f723664e247ee4179888200245564013801243d404090fb0026070c3d0844b21ee129ca624013802a43cc16481bd010243ec00090f901163e340098e3700b600f407a8137a4a24712009c00921ea43f43d084c3094e119c2714009802a43cc16481bd010243ec00090f901163e3400583d70a1a00fc71b801300ba)))) (q (q (ReplayFast.packedGroup 6 0x17456287710dd6014c46a8875111e013435880b11432350cbed943d07ae3804a5d899d1a66187ca4692f324a9013627889c880971ac4375804b00b6017402988d510ea01345ab88ff1a8501763588ab680b71ac468c404b8d6201340258d18809b1ac4562404b8dd61dc42be804d00a6235443a85130e1a012a029cd2b0ea50136358804c809715f491088d510ea1ac43b8804b07ae1454026c12516ad012e276857d2442237445186b10ee2012c092893b1699012e91086b111ba228c46a87ed0ee21dccc3a943d127605bc04a81a31699012669e8000808b508cad093c300aa4dba01fc45b278500ee35b8b9e802f4fdc6e496bf0b710056016803325e1004e71f8bfa8017163c39f800b0026007c280985d02321ca4191863716e5004e005873f0b1e204c3bc8013002a567c2ab82750c7500562c78a4510261de40098015009a475c069835502910056321863d080209d406792708027002c2c796eb0e7e204c3bc801308da10041fc84c309ce033c2ab8fc524e2152410a863c8027002c2c7846d07de204c3bc8a452bde154c31e83552a1e358a005c58f10261dec39f800b00265ff4a3f93f70b1e5ac2009d6eb10261de42168431277e185cbc78daa8017163c522873f0a8e002cac993be80231bcc84b400f81b207646ad80388017204c3bc84590c85002606a82d13205000600780110002116487a4001802211040098e37001e0024834800b098243fc13290b300021e94aa782f71df614d402894a127bd00067c6801521f6143400580131c6e000487c83bd002200f422090ff04ca42cc00490690f42212492c83e5090e122477d960f0322069404f9364802b004422f800e8023037c00890f5002604b471b4011801e02040098e37001e0024834800121f23e343d090ff0982373c0088fdd002a3bec077801708aa43ec01d94c721fa121c25a81c90f120a043e7903724c61f9a00bcf8d022243fc01280131c6e002caa787a30f9a04e4c7a81c921e643f46f98534802b129c9bb4011801e17fc26090ff004a0f0c009800920d2073c00a80110a69005630e9672802701fc007c00920d2000487c8f8d001643dc2598013002a005c0c8800f238643d49f390fb2a321434aaa8a9b10a643fc5229259154a4d941a18eb8801f43dc71b8cfd1f1a00f400b8191002a000487c90f7077e0024834800b001e410c77d9259034a017a00bc013002e00245de9068802f002483487a10026073cc2d81fa802b149c004906900264c6ca614013a1ee3f7400a80130a5a30d2009c013000243e487b83bf0966005cadc87ce802f000487c90f71fba004c00b984108820efc25980151f1a0444030808b00161e8409d94bd31ea0c9c81b90f3264242cc022847510c61e3c105941f21b9005e00090f9077e12ccadd40159fba43dc00090f91f1a002c71b803d002a00fc00b9840807f38dc67e90f6802b3f7487b85270a5e43f400482cb20d1004e7c68fdd0222000487c90f709660024834800b090e004c87a84891df6005471b90e5018643f40e981fd008e4e7c00bc85710b647e43d598ad2e2d00567c68111000243e4259800920d2002c0258e89141a01e40c8903721f60704221852d26ca072c3e140139fba121c87b87a100263bec00a8e3708ce5e0487e81c9001241a400a8e37112a43ec2968f8d000243e400597170fae216cc20844921fd005600090f90016005400c90fa802b000487c800b08ca336c67e800e80273f74243800121f243dc259800920d23e3400598f725b206940d590370382004c87391c31c6e00f407b801521f6119447984e1098a644433390ff005632e200ac44b0a5a01d40e587a2802763dc029935527bd002600481bf000243e47c6800b002a43d402380490026005c220846b08be38dc87b80f500ea1e9c4f640178026012400a90f5001206fc00090f91f1a002c05a80cb007e3bec0788489299e01ac3d887ad0f5e179c93780170172605402d90f71fba38dc260878903aa1dd201fc013002a00fc87b809d1d86439201fc03f0a12004c024800121f2002425a81bf01161e8406085430f123f748fc805d00f6033204ec0491f1a005487a8047001206fc00090f9001602fc4f692770f4e0272065c03f0a12004c024800121f2005487a83bd1f1a011c00484b5037e002c0658efb01f243dc05f89ed017249dc3d3886108e60f7404ec0753082027471b40f9800243e425a87a101821e243e7886101f1032e1de8489299e5bec23940c1a6f6008c26080cb26ee12a406040cb89561394a3540c18efe13a43c085928173012400090f9001212d40df808b00c202fc3dc40b5807e000487c801521ea0ef40048f8d206e1684a9587e910d240ec24483dd1df6438ccbf406b8912245201fc0130092000487c801521ea0ef47c68047001212d40df808b0f4200fc27084e9090e130487b8061017e49ec3dc884b0f5e0f94a6790e51d863bea01fc049002a43d400090f9001212d40df808b001600fc0358efb00f602d471b805b24f61e9c0ce40b580d6216203dc0f532fd01ae024801521ea000487c8009096a06fc0458f8d01e206642448177017100fe00981e300d600fc76191be80d706440248f8d002a43d4023800121f2002425a81bf0116002c71b805b01ea628493d403f802a43d400090f9001600fc26a952f1df61224548403f802a) (q (ReplayFast.packedGroup 6 0x6cc058805d26860ccc1ad940f263a0f1425094d12b620c7a1e4c4ab09c1007602e802700390f162ef922f00ba65f4c77401d8bbe48bc27a958700ba63243c381c50966007401183c508ee0f2200ec4f52b0e017400e840e896751c4a4644b180be010c58741439aaa0904606405db276162c22c890f0646162cc9d8459121e39fc1ff83ed10520ccc27a822928be4704b82831f04861df41ad891d0072017425885532bde050c23a86a504f6580c5c844b1b11e370202ec05d311e1542256c0370d86189413e847489571e149fa44a1942a561a245c62127b911de37e84e088eb1a9cba386aa803b007436193eb01563e14b198de5031a17da199c6c30e8e13d418886052f4a0fcc312862330b611d419981450632003c502847706a24d24a2086a888ef541499586a888eb13d4bd2862306220fcc30286c30e8e616c23a802d028a57544b9858b08724c5c073950528820d4223ac4f52f4a0c4430286c30e8e09e4473809113361c04cd5433391ce4034b2c4165961e1a1c37f415da94e05740b24275804a167413a408d804a0234048808f1d3a3c844ac427598fe045200ac43104ea3a6c30a968d002a0b8491d8fc506660cf406c9511253e154a050c6130cea0282239d6211a7511c623886750cf62b0a238cac10d0e2b1a236cec10a5a3cba233cdc704b23712230d6bf013e1ca2156d88d100a0ab20b2cdf502ca3f5a22dc6750f6d08f67738b4f0479115626292c885674a3c9ac82b288a7016c60b43b1894a138216cc2d9100a0ec2228c34f1531113e5aa8b450bce2d2a224cd1531d63472223cff102aa395a222ccc905ce5ae20dec3690ece06f2221c231063910f64cb98cc885b16342c88bc4884b0bb41728bb6884707fc5cb441f8ece0d9cb68441786de4d44518441182ea20aa200c367136d0fe61fc840084ab104412a906704c641ca12ac25904aa420a208d06320c20974832440786aa50ac2c68102880328dc52881ed14ad0fe6256996315a90f963288a78877f15acab743bd8efa58ba106d0311949066e1b686b9102e066ca844197a8be46743a8818882a305440d28a20822b4574293808f0122023482f91291e7a0454809833d0672446c8b8820d0fca3eda08acfb7064e023c82f953d0faa200c3e78115012646140468f3d012244a48ae8197008239dcbbc83372236558c82b83bf077a19148c085ff22f10f2e53a91af2ef1000e0478091011a283cbee8002877723140ce41fb83f606721dcc72d269901ee03d94030f0a0e1c0a043a586861d3a1c9c67505ca089c4df43858d621a141ef90ba86f711fc027944886ef00dca7940458af2504201fc6c52c7600fc0224139880e04e215acd0d0569069e36d81a682a307340a84015803e00521a3d2a32b410d1639a8a88866b1c0c1c2418d8d860632182d1e913a10bf62ef930285f324cc316428d86da0a3217bc5812ee50bc61938130813f046404f42eb8b8a4f5a170c62122250b560178a1e85a31b941a242cb811e2682164c72323050b1e651937e85871d9c92542c18e5e337215bc67b11650ad63a286dc833f17140cf429f8d6617d2146c6b528610a263428456850308d468442798c3a1a5a13bc36f120509d6ba4968884e715dc75383e32df9094ecad83550206090e917877b281907d61758cc682f30c6c2a040458d8a07d4b1d817907ea011203dc07b22b1082e6ab8c0e84133b7c17e4207a3d2463ca9f4205ac1639020fec6b30f3621bc45698b907be1844922404d90ea223c02641fb8e8a540c36d861d1bae4d043c095d909b21d74199926883eb5a1430c8c04834f18743c086bd034e1c1a0f9c305029d0756220868100e65e2472041cb8e9e235446d88170f3622ec17a95ae838b037c01541c387de508a0e0d8d12f3d06fe0748484837b1ad447541b98d7a185c65595671bf106de7fa8e5b02aa3e720d5ca0709c1069ebeb8b2c834734f402d419d8f021af436d8dd714061c1a0bccc052b4105de3278f4282db2eb45a141619cb245120a8c1a51ea904ee61c8a73026a2f3209cd0a32136111c70f41379a6e5a5c60d412d93665182095c6870c6903360668591159d033606680ef1599044e2438e78821f616c05d40ef81de5ed40878ac50ce2018c564410f81de5ed41a18043158903be06f80ef158903e62c880f786b6592a07ac3f70bba162c2c8994f264a3b843308a1d2836090cbdf93fe81df2afc2ae80ef09b203d473c82251d4a2a0c5278a9906de1adcc4140f589b2162c0318ac92e7e2a64309946317be08ea077c6bd157e15743a988d50b161e149f5888f14ea2acc527876706d660c45388ab506562a6206fc6173051033655f97b50aba033439a86910e9a2374451858b158a1ac453a80df05de2ad4bb2943481bf249c495874d11ba228c46d879b15321734b608eb324bd03362c58ab28197089402c40c3a0ba4f4a060c6db17ad02fea5c9871076900668b690071ce63c9c8b5801922e102e609281e702d9027604e8b1b1dd502d60138c6c813f0cd40a6409d949a2c9c2bd8b3c81035f2c31e407f80fe1154225916a80ff61e4739407b8d7a094c7ea4079afaa3d8203ad881214d01ae7fe841080c344fc88b825b1d09017e6478d5f03da2d7202ec4310e86654c2c5985c80b7090400040538e825aba025c6b10d6a2f0435986b119e61ac468c804b0d62) (ReplayFast.packedGroup 6 0x191c7834171944605c404280891e2e1a840bb419b810a19243258f330d423c420b8c08b010a4df4780412f805a00d49088ee081eb1b2c9748a06812b436c0c440638c4e1d2c05d8043026203dc07a85df03361adc03180ed206205c440f83d7131e1a2409785cd0afe02543a9412f8c4e03dc3a580bb00c603d4021813101da40c40b8881f131e1a240cd86b707ae0f643618bfd18821d3c46a88df115220b442186d7044a04bc63d8395181504be3a580bb00c603d402185df025e6322031c19b0d6e02b405d804301ea03dc0fe8b8116ca2e3c39b868907be1d3c1ec88db176a1e6c0318bb705da1bda0fec19b015a02ec07a80f70b9a07f45b1868916be2b920fec73700862e542e686b70bbe1a241ef857f0e9e025646a88dd10da228c2499771012a42fa0cdc0ad02622e8c021813101ea02ec81881710bbe189c3a580ed01ee1ff20b8c4fb09ee13e425685bf007104be031878681eb04c407a8ceb026203d468880f711060a4c31386b70b8e0116344804481eb03d41c680f70262327407a83e102e21c5434485750ea623544548631044a04bc46f88430526504441686af026202b45d18bf1072a30c207ac12f01ee04c407a8c9117d2066c7188c2c833715fc0988be9232e237c4218cd30336335417f8c2c8337575c92b8c2c81eb066c34480f4833703dc31385c681eb04bc14980f515c904be14980f7026202ec056874b18a604bc0cd8c5716fe2f4c62586b706021b0c39b868907b2488463488d511b621b40fe848d13b231aa0cdc1310176318c31388f50d12171a097c0f701761d2c62982930262316c6338d11189e1adc344941081ef066c1c280f7026202ec63180bb041e31ba07bc0bb025e066c09880430e96316407b8c7118ca0e3634588f4870b0e14021419b8086066c1c2c0bb0e9603da17fc36732f5066e345819a841f1cd445c85632885066e09780f5052604c439596290e9e235443a819b0ca6083c3b395e517e2336466f89e109de18a2107c1311861066e35b8bb325660f8cbde40f582620d9c1d780f4825f04bc0cd82ff070a083c82d838d18222fec6de8c1c871b189c695838d06ce0ebe61b88f518810e363138d2b0e6e0a4c35b838d2f7a4aca1c6c2930d6e0f8c5d986831546617a1c2c6b7015a5824a3192a711aa237c1f18225105a210c5d58bfb0d860e5461b420f85fe04c43139711041d0bfe73f80428337010c73f812f0176320463788f50ce21a0c644905b191904be05d813118c6010c73f8131025e2fc467a960911a6208cc118c30825f04c40568ba320b604c4053812f0e9602ec82d878705261b0c02181312ace1a2cbe1898917e104be09880f586ce30c2056c0f50262616c3a5812f01ea04c41a182ff0d720a0c1c688d5115202b2097c0f502620bfc0cd86b905060c4411392a716b21d14c2d8b1715a62d4c63a96670c223a7c52740f58d720a0c07a80431cf258dc1a18225173903d631380f5070a04bc67a85cd075e23545058c44875f2b248db858316ea1d4a097c2ff00c60bfc3138d2b025e0f5c1c688d5115228021c6c7530aba48b4a2c412f8c4e0bfc2ef82830a3604ba1c2c0f505fe1ae46758d5900c63574341822705ce0e1465b8e7f1a5e1cd44fa40f585fe1ae4b238bdf254d02b62ef86270622226463693a5044a3b840708635015a0f5ca8c80f529010e061ad996481f303e403742ff821e0a0cbce874b021e0a0c1c6804307020ebc17f86db2bae3774c4697b32e3d0e361a1838c875f1a0c1c6c2930d722b621c0c0bb05261ae40988381044e1a2c4b143818d720db4ad9862718f631a462f8aff11e90bfe05d82930d720a0c34582270262258c1b6919518fa23d4630419b844e064402182830c4e066cc2d82fe8337010c1a183710d72258c2e798570702235446f8843033632021c0c74f0e16320474f8abe85ff0dc435c80430686258c2e785c905264a9cb8982ff0e9e1cc497f8d4085ff173c14986b911aa237c45488430c5e18440cd8b0b05fe31ea0cdc19b25850bfeb1992748227044c11282ff00861adc1a1838d07020dc4672438185fe2d5408982250d6e010c2e68380871b0bfc57580430d6e044c11285d507032b4c5a942ff9782044c1128d53190e2d5c0f682e525865c042a242f78b3a37520fcc785324e07e215dc381075d072617b88a12f510626048809301b60374a8f40ed803a0ccc27a80ed039206242eb90cc83130ccc02e801d06b607fc25883c501da422c0e48189210e0d6c0ff96c7276a470c0a4838d2afa388484241899dc61224b63818912d233cc0218b3283930d6cc0840ed8666017400e83c9039212c40ff835b078a03b427a91c10a46260c0838ba9131d07261ad91a5257903b600e81ff00ba0ccc29385430a7603b4049855928e60fcc17f92bc81db3f3c84781c91eea04447718085211612d49bb80ed021a5cb40839079210a55f415d88548793017427a9451079212842a984c108ed128602e945131260cccb63814888ef154c26e855487930f1400e83330a4e0f240ee81d303b2077c1ad896909623dd48468ee3203a42147e781572d4252721e4d45f09ea147ca2885a90efa180494f84cd0792567c35243c986660174a28989327950f16199835b003a01741998e8903fe63dc258898f175204049bb401d8bbe017400e81b301620f2427a801d0bbe))) (q (ReplayFast.packedGroup 6 0x8944b280c7010a02241b68a1a827f21b40b889dc819327742be892a818f26acc2d8991018e003449591b71411031e4d580c7019204fa0b8c08b010a1adc248413f801a616c05d8a1681932354c2d800d17ee20b440b899f001a009c1e3822512ca021c042808906d20d9414c830f0d76261426c896e818f26ac064800d0176285c0068bf712ca235440b86b5027e0894063413f801a02ec07dc3c7142d0326c2d89aa818f02140448294818b0f1c006c99f001a254c50480c51466021c04287eb2d462642062c177135502f639690d6814b1cb4ae1400d946605dcb51899f001a02944d58387010e022c042808906ce25944c8837506c2414479288310352206c1468a2b0f0251da052c00d014a0214044979d1356259405e80c51076205c1468a2b15524a32062ca0905ca5a0449540bd933e25944d5979d010e26441ba8361105a20ec65a40a5814a281404380891356267c05e838713220dd482340bd810e02241aa9044814b282404480bd018a02940428f15034a41dc09f89aa818b02f400680c5144603ec043808501125e744d58965133e0d8c418881b051a575c51540c5817a0294063800d010a02244b2817103023c3406480c4830326ac0428089259a0b947844171933e1d9c006896513565e740438085011206a4917829313ba03ec3978363106220cc40d8777051a1abc20a8a2a81930d5478540c78c8a02f40528085011229ec50489ef0192031c78840c99356069407d80c9011241d409fc1f1125503eeb5180c481935a8c1c340c78a5e5f3475e40c59356267c1ba8990817b02f4351869b001a1a8406280c7010a3d040068a2b060e3c743768f3e817b003405280bd019203ec0068a0903024eac81a93ad14565e3cbce89fd142e170c0ee40fb8d461a848d794e11b6a1a8c35080fb1ece527c394873f071903ee6da91af202a087c39f8a7b02e1032634d800d0d42031e3c08707097e0ddcbe840bd801a0312052c0a50d4202f2062c6a328ea03143c08a11293502f6052869b001a46bcbe280bc818b126ca3540bd817a2e6ca3a40bd810e02147638edb04ba3b2a052cec9014a51d424d84bf0d7a3dcc35385db1741029676482ff1d92003404380890d325d7c80d9475093651acc6192d901f63abc81690491ebe412c6fd862b02be246a006c1c9014a066c76a808501160224789800d1e4a4dd4994400d8116066c04280a5017a3cec1bc82791daa063c75f81b11e6e35f46bf800d01920314063838d0a4e26ac4cf89cb2c820f141ba8367027e5ebc1e040bd86f2072413c80a503363b540c781b1011602149a48f25070a1cfc05e85530ab6163c280838a817b149c04580851daa063c75f80891e2602f496496eb087200d41c5d6c7071102f605e80c901160214322865f0ffe3c021c2c0a5010a022c0cd8ed5039209e40c78ebf03623cdc4f7852f0a563cb479a94171e560e2c1c28f7f163d0e2e042808b29b6118cbb2915f1b6d0e16042808b01123c4c32f8f011e7218ac77994d704ba3c6a1bcc0a5011602140cd96ef14565e8c0d88f371afe09e41c693431356267c4fe8a1705260d9c0eec3af06f1072613c80a503363b540d8808b010a3cdc04180e901ce0e2436181c92f46136cbaa835726860e320e4c085011602247898ed501ce0e2408f949f031e3afc79b81c9099e1a7c79687290a5e1cfc4f741c99daa063c04580851e6e500ca0386a5071a285c51191e70b1e28244d589cb13820724495419b836209e4052808503ba03a407384cb098e0e2c1e48395293e36d423c86a30e520e143a0873d0336288a0eec1dd07930214052808903623c547648d7904f20e3450489ab133e27f41c283670b860ebcbd196ef142e0de451541dd836209e405280850d42077439f87410e7a288c53d819ba31e0e340cd41dd84f20774a208395293e36d4b354395814a021c0428ecf1356267c1ba899106aa3b320eec6a1014a07742f081b3014a07344eb41dd836209e405280852f6e1564aa183d303ba063c1c289ef071a11b450489c3078a227430441dd836209e40528087010a3b646118ed103ba0e364f78a090bce27f20eec087010a4d0c56594572bba3b3c7198c20836309e405291ef071a034c07381d903a6077476a8821036217ecb69858f13050e3613c80a5260247bc76a8389293e16c401987290c020c06042808b01d21344266861d144650041268f0084f309e405285db3222022c042808908fe50f4b5180651e266234a6b91c31e023c6c12d8db684f3176cc8880a504f206c476a84811f0509e613c85db32225af473642798302176c05282030369029605286c930ce4eb43c093f5052602c44cf89ab139627741e283670e5e239435b81fdaf46285a052c0b1014a28ac043808b141227f44e5838d28524d0c43595cd13b9029605280b10bb651d49d597de814b07f43bc878106020e540c08183014a02ac13c86a50d5609f49fd839c878b27f41d7d289111a021c04580890b4e267c4d587192eb50e560fe8781141202c4043808b010a272c1c69343145627f44ee943b112650821c6c0870116021451589fd13de50ec44992d0870b063c2ac873f2b62156c1e980e71b690c060fe82ff8f0251d20fec1a93191066e7818f410c9a3cba0bbca330f060d644cb96a305b2288c02d899082e3288c042808902e2066c77b8eff0d42) (q (ReplayFast.packedGroup 6 0x6c60d28d43033a352c34a819b0ea623544548441064e1cdc178804319c61adc4ed8d07173220d20d2c19d1a961a540cd875311b620242208ab500e60f1c0138bf7044a31dcbe48bb0833b1104013819d034a02eec658bb1017604aa0d2c19b0882350c39681a51a921ac49268c7700ce341c0d88bc5085a4d0c5a58c7503fe62046a0836f1b12242a0d8cab500e6350c9268c77034a352434682ed08826414c2c8e5a834b11040d8819d11864d0439e8067080e341a0ced26d1a8e1a040ce81c908825a8c60382411a86184c0cd8d490512338c358802718ee0bb41c9826d08b62ec4404822500ca20fc0d28b4a83931e040ea8bb10392351c34084412d46301c1208209040907560ce8d431a8e1a04220822726c622c4405826f05ca06c20e4cd47033a350c30981d503922ec20eac19b0d921b3c6a4828919c507266a3819d1a86184c340819b03923524363845719c507269b188b11016089cb7f419d956a01cc6a386810882067460386bf2f120d54733419d956a351c35f819c8363009c63b419d84820c9c82c81d483372ad42c08d4080cf069c65981c9044a066c113868d176235042b9819d156a27340338ce2834f066c0d381fb0361069e0cd8045118a301c0ee96eb1a4e13bc0e481a70c56144443e87dd04ca350455a81f110b906c60d3819b008a5bac69384ef03ba144443c88ad0f0207240d88d470c260d3c671959b0d722ec44b3819c83bb066c02296eb1a4e159455a41b18e7a29aa022c1a70336352c0d88ce30d6e0f8c107804507b207720e4c1a7033607246a581b119c61adc1f1820f008a4a9c0eecd271966416c6a341c98336142431381dd19660f8434681c9169632cc3c08ab500e64e9c20590d51dbe39f20fdc3e31d3107760cd88c5180e5bac6938d41156a07661968c3c8393066c1f0868d0392076443c88ad0c6a18c435b861319c607ec6a341d98aba0f84c368ab483931a343c093412472351c6038613048218c4458880b24da09aa0cec225039206746a541c9836239e20cec19b044a2d2c1b78391251a301c0ce8d47187a1ce4120830f06ea620491441b19a8204c41a185750ea6237445181a710722ad20d3c5090525066e6a4819b1a961ac455a857d2d81066e0cd8d490d620e4434381a70eda1c446a081b116962ad40f8812b136e2ec441d88a91c3506c66a08391032207b455a81ff024a36020d3c5090526069c1b38c3c834f35046a482ed077220ecb408ab4834b28c455a419b9a921a1c1768ce307c61ac40cd82252175066e6a482ed19c21ac4396928d180e637461e418fa68210b446140898d6a07b4c868088825731dc14183031a92350435a836d05ca2ad40f896811076063c0958c7503fe36146c3961682570d54603836d05ca3504b40883b115207c435a812b1a0e0a4c397841f187904ae21685df0a4a03ccac883d7044a04ac6a1418f9b26364483c88b703fe659414940bb8506069a05bc327016e352c4cb818f0482351a05bc027064e02ec6a18bf7078e08d45d88225034a066c8f48d470cfe2ad40d48d4909b2137c6718d412c82363c05b86bb236e160c7628f0511b60a3c75541a985ce4b1cc58419b864e02ec6a183c7045a009caf699490335069619380bb1a86009c11c82411a8e57b474d819b9a4e30f45fb8bb119c61aec3b383692a9635020c7c359132e01220c0c18104b6099c88d4181a1da450a0bbd3db060505c608591ea827f097c7ed41378a960ae208ed2a3055503ee1208a6881933904742864d1d29031e0f88d10818b167c02e84970b3e01742fd8191018a07fc0628175209a01741a994b91eca3f22062c175159e409c0f48d5e800b3d1406f945307fa2a3411a822d000a1df4c0d996914b6326c58e80cd257a125c2fd80c50636031c1a987490c2e1ca2063c05f03fe2e241819080818b296ccb483b307fa4af4a2985fb092e36845a48cc3045a08d464d8005247628743be8b7130360c7c46788e500922c9418a879b10fe2f2410581372fd20a7c67d408ba5c631fa044c83b1279021e3979394810b0da457d408386da028203fc371014101860ae972700c22a3c03f844b29c629fa006c085001a021c46a8089074a1ccc511861d0e6a020c4f7919b078d0216045800d010e23540638089074a1c2c1a180851d6a285a045c965001a021c46a8089074a1cd41a1875313de0ccc0644089810e235400695b5144602244c88737232e1d3c34586951456285c4e0905b2f6a6012044c00d010e2354c588990810f022c062899f105a00345fb8a171152031c043808906ce5ad41b289910e2e0c343878343064618140068083044a08a4318823b19360f5c50e89ca818b04fc40b80c7001a021404483c7044a0314bd88956818b205c063808501120d9c14889648117277407d80c5111e021c045942102e204744e589fd0d86031c1c8800d0e96020c23f8229045e55ac9d49875289207643c3866d271a1fc43018ea9060248c4354411d9396022c043888f284227f40bb954108fe1764c3a90cd023a0c8a0bbc5d90d861dfc04180c7072202c4700981900c905c60628bf7001903164478087011604fc30b80c5044a05c4a10817712ba2584581861f05ae53520bbc225102e031c04280892f6105c640b80c7010a0224bd8895e827f285c40b80c7010a262c4b240fb801a04fc0fe80fb102e) (ReplayFast.packedGroup 6 0xac2cd856703fe3f4c56794cd159100b618880310c6e1ca4018822d004e015c50797cf247600b41aa80530c72474ca2781eb0b32327c08f84a3094e06cc0ff979a80af00b401886390c6e0c44577835080a708b431b805506220fd4029835129fa036c64d867c80a708b41888a0f19361ca2018c0550622468c2078495062248ec1aa80552346103c01882371cbe085c9e440318622532402a91a3081e17740188333039100b602a8311005a4e5c016802300a60154170823680a748ec0168031062208a4a6f8311033a0d54199859b26fd00c602a8027005e5da411b85dd0d9e47542f587052a4900b691d83550622009c1168639046200b468599612e460ad451a856d000500b631b80232f16092433182310c72015491d8355004e00b4048803101260374012840d2746022c13a859b000500b631b80230cc608b41888f8b241218dc011978b049208c431c9017094612548d7866b2745008e029806b00460f0c3478311004e00b402b8a0f1f160c8a02bc0230786009c188868f00d6014c02b80b3087200b41a8834d019e19641aa8943016a07ac04882cb146a16142bc890c80af00b41e1868f0622009ccb6805500ad00b61e1937b07861a3c1888027005a02ce0748fbf086a2cda016c3c32c02007c0168311087218541ab833302024102029c02307861a3c18880530166046c39440b381ae152cbd240538e46008c1e1868f0622009c02982d32e56035c7df82b90c2a007cbab83570e260d542cd40538a86008c035814501660f0c21c86150d1e009c07580530c2a1c8c199970318d903ae0298311004e532463640b387861a3c188802701ba02ca035c0230786122c03540d785a6039c0a5406b805e0f0c18880d7087210dc1f9806a81af00bc06b80e7098e2a4c99b86c126d901ae019802100d659e2059cf8b00af4a34636402380ae0f3c1e68023006a00c401b83111d2e6624c5e405786224dec9ee8057019e02cc12498e90a961874bd240cf8622150c2a0865931d102ce099937b019e13041aa80b301d6009408a8917146902ce099937b27ba033c01384c100ae0c4406c814731d2091c32c82b9128613fc2a3809d00a202cc0f0815103fd02ce1aa8ee9201623f45678343004e138c63f89d700e902761aa80b480af009c09993dd26f6033c1aa868f141e0cdc19c8057296a0b3c18487011be60ccc164973480af033c2608027141e04cc9ee937b062202cc02b809d03ae04dc0c3810100661884a8897be830f009c2728b60826f009c099835518d9027609980cf0166009c9bd809d06324e14bf6409d80ae04cc06780b3004e283c19c93dd1dd24dec188934f06324a0401c854105aa2b4c04e40578266033c0598ee900ae061c0138133019e0c4426080b326f604dc0a8934f1dd20d541178ad3013a14dc291859c813b0ce41b98355004e514411e88fd013a2b3c51b8a3d06861e620c3c0270266033c26080b327ba283c274818701d60b74a2e41879dd2015c072822f29aa575a0a8c323207206b42f088f2826f007c0eb97bf030e176c9c281b481670c4436a937b0166075c0138a0f02a20cdc9ee8ee906aa0c449bb95bd0952126c63682190066040405893f10a7631fc468410189fe185411b40b386aa009c9bd80b3141e0c6401c805118d902ce013802126ee12a49c282d5035e02ca067d3dd26f60c440138137019e05149ba98e8819f04dc06793dd26f604cc1888101331214dc2a583550349040609b810d0216040406980cf1dd24f749bd813306aa0c44013819f2f064dd4c7493b92aae51440c3823d013a5c9c1a19872834b04340858ee926f6514447e8acf068631fcb93419f82023ba402b4137819e4f749bd81330622091c32c960109fe250ca88854106460cf419b810b0202034c7748355045e23f45678343071206b411e809d079504ce34793dd26f604cc01397e682670c44a2a8137069504ae8f482ac81774e3cc6b40b79a4a357c5ae819f189101f6643991d18dd006e3c18afd0035019e0f69310808b01f46a596a3026604ac5d88ab5180e02dc63b807d1a960114659873d017635046a180671a0e49042c8805d28561dec3b095e71a4e352423081350ad61a1c8094133980e351c55a80b718ee01f46a58045196630f41ba83673046209c41e92ab1a925bac693832d1a8104ae55a8c07016e31dc03e8d4b008a32cc09596eb1a4e07646a0407d808a32cc4ff807d0e6e1cccae98c071a8e0c440998bb1015a350c1e3968d1d36474c32e413380fa1cdc60395d3008a32cc5fb805d034a350a03ec045196601f411283c71a86016407b407d808a32cc4ff807d1a8602b434580f717621d3c18888d5115204cc6a486b1296246b46a386110e8a1ca40cd819d034b341c0d3985b18ed06763028c9a833708a4123827d044504ce6a18045196613646718aab0d6e4a9c6a3407d80fa35240228cb317ee2ec46a080df0c2e4efc683829325c60f5c8d5857519c632ac91086bb169623541b882c080fb2fdc5d886910d6a27da022c1a51a8606746a58045015a2ec2022c19d0882009c63b81b1180e0c446a5869503361d4c46f884311ba1f6c46d88090c0a2ad403e8073008a2d2c51881e705be05ac0998c6d044a09ac11c8422808b06740d88c07034a350c220802718ee01146838333062218144ff85df06460726114859b2ab1))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4c6e8c2a811302241c885c1052657ec04b409d811201640b989d5007e094cc658cc9052632a45ca872f2bf6219a044ccb7072201640b989d5165207b404e8cbf007e632c21e8cc9172a111404481ff1b0902760f6809d0b9e05cc4ea8181077633220c0c9b702fb210c052409782e64d0cb6d8a8f178a562c04b405980b2331204ec36f01390166011802718aa060465f864517ce19d41208187070e05f402c4181804e05cc01f8c2b199231541768367030105f601191e9221501661c88023070e05f402c8322830f008c6104181aa3605f60118be682f709047ca417382e6009c62a8367185505ce0b98ccb0046171a0bccc2705ea343a0b9cccb004e008c5fb83c7044a05cc5bd8bd10e6e05e4664881931621b4446a8fd5102e29620bcc067199505ce66581731992019e5fb8023004e0f5403341738d220f1c1128bf700462e545f387370395024e0488093279105c63a58b09089219dc2ba8d4e82a30bacb228d008297238c0aa8923036d051e8c291870b42417a09cc7650b9222da09bd5c5198104ce275860a822f07fc6ba4115995637e2033c03f0056008c1e391f7044a045408b836d00cd045e011967b17762f0c5b48aeb048207b40ff9072822b008c8fb803f004632245ec835b233d019eb3782e5022e56d408a88df15e6019c6084117998a35645ac857f25ad045649292c52b6900fe01f84d9022900fe08b803f0f025ddc4098114822f00fc0ef814102650456110803f92fe231401f40c9858a032201fd3bf022e04549548781007e4ac48ed403f8f02045c08a8801296600fc2ff91c32572204c232814f11fa388428c8ab2807f1e04362803f26825a1430a89f302f24f0a099d159022a5e9a08dd549264d045e3628781022e519cb0a99a70eb61d8c3a0810309b204541c381412f4d045e3c089410d8a1e0438388c50c364f9c08b858f0b1a1cfcb4e897d063608d489293be822f1b143c08707118a186c9f38535020611949df403f807e4d0208ac2312895043624b805f214903ae00a817281bb3c9c77e825f1b6503661ad912e81af0604ad4400380065ed401140038c2a1d141a1874b078e008c1888bf7045a3a8c91d83530b2e379c7db8003275e25242fd8039230e491cbb280cf97c2404c98f91a080c33aec35d8060802b0d0c3a9801528b102d6188819b0339018635a8cf8802b018419983430ea6157405a80cf002a02ca067c06106660d0c3a98583019e297c0568ac4819f02d41a187530aba005205ac3430ea60e943998d590b062b2200ac015004502ce6a9806b815a2eea030c3430b761d4a02cc2410c8a1c8439398490cea009c610910a801b00342474055801a53d2029c00d0f8100b6c4482e705da2e2a011d6a30046241c0298055004601ac6648059151e27540168231197e1ac405982ed165228c40308277107617042e48ca91152091402240b3804602760138c54805b0164029806b1dbe008c02a8cc9151e009c4e78303088a396c7ce802d02c61d4c46f8843136e3152029c06b0e96016476f805280d75a8c0118cca80c31ac439682ed082d0156011805900aa01844628edf151e009c0ff8a7700d6241c70f90a702c63e02035c59b0666167202ac061118a0164011809d01660d0c0358055197d02ce01188c51995027646280231996008c03088c500b20d0c0139611139e3b7c54789d503fe29dc64a8e1f1dda2ca46a68f8102c640a485395e5011e045c2ce83a113a501ae01381ff1dbe2a3c489859d18fe2d42030c8c500b23b7c0298023118a241a02ac0ad1729014e0118a8f004e01540298567245a31fa02ac59b0b3a1d1c27a8333057e335cb8140539d2245748b7835d16a20cf4bfa95490a0e0602018c2271ad500b67ce815f1cb5008e018802d0046014c76f8c9880a7027491d4031a4760d5401680230622166c2ce83332a260c8c2cd859d1dbe009c15f81ff0272185c018402d80a6008c0168311063e0cf40bd4053ad460c44191831100a60184016923b0682468c01380552992103c0358787312901ae02a936b1cbe3b8439184a500d666aa030c0532f9e00b4b51923b067a009cbbf830300c218dc4be406180a648ec01692473339014ebe7802d0622009c46280530056018418f822d0c6e009c462802b2efe5f3c1888341067a02cc02f8343248e3e2c06c97dd122e071cb9340b3868208b431b8055004e231401581ff0622491c7c5978d01b228d448b81c7214d01860ff831106420f1c19e805f3249014e016831124760d048d180532c4a0c8a029c02d24760d04462831100a60ccc27a8057ae060c8a029c0272f9a014c2ef988480a75f3465c97cf004e166c0b898f70ace2d4458c403180be0fe40568b0e805b016491d83552f9e008c013802d0e3e1c743a3874506760cfc0188cb900a6015c0458061066a5e42045c02717b9014e2cd8cb92f9e009c0298061004e5304085856703fe080c1ae917f1bde5d92029d7cf00aa009c73d93bb021a0a1c5e584a301ce288417b819711fa159c58c4031a4760d540168745067e0cec3a397cf0062022c015859b0e02014a045c0310c7200b43a2871d00d73dc45c884c502fa6112018c2310c7248ec1aa802d0e8a0cfc19d87472f9e009c018830300ae06ac0294057a4760d5401687470b35014e011802703fe23f40308343159d00c61aa8023004e) (q (ReplayFast.packedGroup 6 0x3a940078cd914e23442057c00f1cf102a621d91f12a050226044827d1c5e00e200bc6cf09b2281a007c10d09b20434035813106861d2c00b800f015202bc09083d7026612743c391d4826701ac36781310622005446a88a906861a9430892b70c6104860909755000a07fc6f3859700e904863c39736815f1b3c0578005239a42c47b882b302423fac95f859731f1048613d8b90815f278c22a88cc815300141a9915a801f01ac098821930b601ac367818902620434214874b0686005446a88a9002e003c94780a9016202bc01c814506223a5c30881fb18da04841128d4d0c5e1ac4566400f8d9e062421480af007205141888e970c2207ec3a38133044a18bc3188b6d0d620f5ca1e8a0703fe003c37f853903165754072833108c609346dd413386224cd403b818d07a20d42057c22f015d005e0358131002e08bcc2d80af815e01dc0c695da802f01ac09883110d9e06243a2861d0e52066c747985b00d61b3c3a58a07021a04c418881890e8a1874394819b048e17ec0028293008a1d941a18de70b2e005c59598812e423a2c09942478bda4eba026c5c30aea01320fac5b7008901ae087806a815b37ac022406b815a01acbce874b0e5604344fc8bbb00c6005446a88dd11be29c4451884317162e8c0028293116e07d43578a0715cd01ae12380ad15d6091c035862702260434021801511be210c46e88a3015a2e2c0fac74b03ea00145d58a5d1241092695e8044848f02b44fc82530c4e018c1a1824711525e74188824904b6392c44c4249815a189c395824884b7177c9d2935b0645094e26c810c8493404448c88b6848f235400a8062848b005424f423d800a043211dc6b715c1030e1f786171e8a1afc1168d63260e030c23a4171852659b40b892b284670f7402c41a3864e068c6b84223824a24b42b29612843f1e1410f40f38066577a037d51901e648ac0378a87325e51a2110c32b0089087e364956680cb01940f1948c83bb230437b4065af4635ac0ee8065008907760ee84091abe34942e1804d113e3d8a0eec0b1000a0774a57421783e22b3a032c967016228d4700943d0da20f5c37e8d732d86019434382251e5103de10b956b0f0e0a9469d8d5f1892323c567832d183e008c002859701ed085e5ae8045191e357c02f8c4902ea20ac60f8023000a34943f78ace814b28d407380a5042e556c2ec821900724ea42fc837a843308a4c8f40a5804e00146928b5d0ba60fec11780af30b64dc460f8d730d9e02bc158827130863124119836b061e35aca1e80a5008a20ccc4b4217808a31245ae8027000a349456787ef1abd083e47e88e0840b296c086c02300cd03de26c8acf000a03dc00b8d0303fe1e1c02f810d2ad60c0c5c4907e81ef0014c218b010bca0a4c07b8de700be3a0c6b940f7802e001407b8abf040a083c6af42058c4e010c6e4820481ef005c91281ff2d4637245588abf0ac2056c10b8f76802f03dc6af8abf002e0014107c01511aa21d46888d2f125a2d5207bd6a3002f03dc02285d9002e0e1c0ff8ab1157e083cc4082179fa2055c849420f956207fc1c398811eed08161c38acf06b636c47fb914902ae3e7a07bc205070e07fc55880f6840b167c00283871a2207fcbb2844f156204947d38f7702b623b2002d47d000903dec40909481c31cec94c4005840a001407b80e105de20a4b1489131a522d1c107920d1aa5001607082ef008a08144148b49159e001424b84d91abe34ec2b58d3b09e618241df889f1836305457897951799038652d85dd07ee148c27d84ed0a4a1574102882905de01142fd820f042e0ea407080b10432357c2e184731a7635cc6b58f6517923124298872d110a06f210cc0f71c0e235446e888f1146354c2e188bd2c92182a10bc387042d083e1078496842f0d6c6d8914a841f03dc58f420986b6017c0ff908e840b5a8cc2d84d90f0e17749a34203839e06b20fdc7230551003e019960124d6003c8f341c78d7e185c0e340d98bb20112033c1fb03d62fdc013874b00ce080c646802706062f1c17280d8840707ac01381fb00ce1d2c5fb830304060d6c93f420386062e2c17380d883f71a5402c41f599d6645c5d141eb80c600720efc8b500b100760ef80270e9607d40f581fb03c2177c00e894d2c5215743a788d5105a305c10181e32ed6310a101c1af02de5ad462141fd8e4e06720fdc02703c2009c3a5838103bd07ae0138c8683c3069460b41df8e96009c02c97d906b62b14c8280730b3a398a0eec01d0b3507667a286170d7e02049d4877b0f0a45520cbc6bf0c36065a0ebc15b2109075601f84e08397164417e84fb245507262c0805883731e140dc41bf8c2e1afc23a8cab29aa06fc1bf41c788ea030c13f94d48207008c08141158c2e04520d8c3e100b1069e5769356834b0c9c0218c87064e010c5ab8c25034a191439b8e252e22581495d41a5864e010c5ab8c25034a069c69583272bae09c47128c4306be20b4ae48d528357044c67941a7864e010c6b241a58e6e0c9c021874f11be210c0d28c2516ae58141cd41a58e6e0c9c021874f11aa20b46b282ed1ad2575c138835f1885067e0028022832f6234c7141879672345a0b9c3e30a15027655b80ad14a9025e80888b68113176c36780b108f60fac25740598046009c62a805902e60eec044809d197e1cb45f38cc905da) (ReplayFast.packedGroup 6 0x2fdc30b810d008e2d645758b5515e6293c1208583236e00740d488d511b62cfc1498b5b10ea2024a0284d904d20f5c4c387f31e0a0a3c4f34047802e0f1c1128bf70c2e0434001804718222da453480eb0b060dc446a88db102e21d43cd8179183a501406f83d730da2fea023c017078e089400191f717ee0434395804714be2afc564824101d606a446a8acd0096136454c4047802e0f1c1128bf70c2e000cb37874b003a10243a688d510ea011c120804d177634440d4986d2d9a3572026c0032cde043c3a6404b890e24c4977809b1aed011e0018d1f0242356200ec00323ee2fdc1e38617021a1d2c5be80df000a03ac46d879b003a016c6b78bc3053e33d200ec31b28a65d8200bc003001e2d5cb888ac51aa603ac2c1810e8007000c0078079003a005c02584310c3a414cb4189351a5a197200bc0471cf2011c00b80790006003c0ce800f15ba37740d2811317d9012e73c8047802e000c0078079003a1d2c002804b030e381c46a88db111e1e6c026813d0da2540c023404d852611bc23f8045163e33fa025c0170006003c03c801d000a027436080170e86000c0078079003a10c44e386d120b6381c46d879b008f34ac04940178006003c03c801d0882020400282930096005c6218c171aa63464c58857511aa23744518609111e21d42ba8487001e179490380450bd20134038953516ae011c0ba83e6811318740d040178006003c00b80fd1ad1012e001800f00f2007404080050e96061c70388dd1146012c14986091aa5012e001800f00f2007400b80fd010200143a581871c0e236c3cd8b1f1ad21a4402581c08103000c0078079002e03f40368081011264fc0718d692a762354114800f1ad217943958c432c6a5ca41178889073a2d5a071c00f000601e4c9f800f1a66354cb1a80e28113005c040806d0006003c03c801d00ba0a4c04485e5182e354c39b8b6b2419022630e874309fa1ca410a843112da1e742ad8483023224a2040c003001e01e400e861d095a02d4b418003001e01e400b80fd327e35a4699953b0ae205da00bc0170102000c0078079155612b405a8e2501121b0c30e93f90d4902d630e988d04961b9c9d040898da202d200bc0790006003c00e874b002e003c0f0408192da000c0078079003a1874040861f0bda02240ca4081800601e40078e2501021b4436d80b5801e35a46218c871a565ca41b386ac8103000c007807912da007430e9817274209c4c4680810e86199c05a81a5072e2ce4bf98c42816b003c60b40818c3a01e49d0988d0cc901e618880790006020405a8145001e0676694800f19e62f04a768d688337003c32a801511aa1cac37088b68317003c0d5414580f228b205ac0810c3a1d1439484ed002a23544478003001e043400280b50db6540cbcf846f0526051205ac003001e01e400a88db0f360d0c30e818b016a3d9a0c5c10d000a0a4c03c80810c3a1d1439484ed002a23544478003001e01144bb8b1f0b4611bc6d44145828a011205ac6d101272f046138d6880f3020400a8003001e024c05a8b3902ee18743a287290a0a25b40cd8079197505de46e88a3001e2c7c3f08d52816b25b430e8745016a1ca20a2cb1f0b45024e040800312da1b0c30e87450e5213b400a88dd11462354447800f0e9604340cd80b530b6091c1498b39008a2c7c2d1846f2a06281c6a98c8730162d5a040c61d0e8a1ca40408093028a066c3028e96828b02040a286c1002a237c4218003001e1d2c086985b20b6281c6438d6915a62c145ab40818c3a250c001800f0102043482d81451a3233cc5e0910f1ad1051600180ae81031874a88896d095a3a5c03cc22f1cf1000e35f810d078e2fdcaf681c32846071c0218f450d7e04340e183c7045a00e48c98bf71d1e000c0cb808120ba4e44af69307126218749d7981b00f20514c0093ab029d051698385ad063e1dfc0bb96290e961e1cc0283ab2442165c46a887503161a440a2418ba286446c79e9129214e47247db408197ee04340218f450d7e070c1e3822d0c3a464c0018197126e199a03dc25f1cc501e635f8f450c3a5a14aeb86db0102084c03c810d327257b4001807a80f358eca8196852bae084c13d8079092a47040ec8140828b2d6c69c8d23125a2b32099cb2300b1019e00280668263354c68c8b57158a04862ba8753021f23744518d20815f003c6a94091801e2b12035c00f1aa6018e00781f125862f02001c1010005010e11a83c6801f01ac00780af00861c8c39384f909ee39e43618229012211d2021c063015e010c35b8343002a2354454810d01da616c0078e79044a18bc3089487062258fc2e0872912c61d144a740ed8bbe58fcca74043821e010a048c0910339010e03586c300861ac4341800f01da39e41128af912c61704375877f0e961e1a076c0af0bbe01ac02186eb0e961e1cc64404381da02bc007806b008604842558c62824303b4007810f18c1010e021800f1f4203b61c8800f015e189c3a5806b01da018c00a88dd114604842f28391021a337c67585fb0ad2602c2eb8b3505fa060c98e4121824208a473c4121802a237445183910622337c67586050ad22a640f88a29008a0e74b1b8e0a815f018c0578343002a2354454822530b62374451800f024208ec6318a990afa0a4c41c8cea8243616c637971b0686005446a80af044a))) (q (ReplayFast.packedGroup 6 0x206c9918297053618ac1388fd502f1062e09281508313018c2e780468277009c02f4107820e4f9c9ac8426826764946a6813302be054c6ef82591bc104ce23382651e9103f6841957120ce192c69a40efa6ae04ca062c06300e2322c02340bf8216580c0158200814b009c17d878501fa04dc26f818904f6062c0739505070602947fc84ab00ba01142fd80ef017e0654c2a900b018a013409d96b2832b4ca403480c5818a011a052c195031209ec0c5838303360294035419b890e03f40c4950509be09ec0c580e704fa271486d82fb0d9206542f1819b30aa402c0e981cf056606742cb8de70e92268c896822f238e4ea4473419b938a178c26f818904f6062c07390db05f61b2464293cf26520744159819b033b26f43509820833745840a8419589be062413d818b01ce436c17d87850d92649c0fb82b3279e065415083a2832b054419188fd0b2e117c565418ba1b6580a0c4c1890706136407e82070312039c07282fb257e137c86d87850d92525cbaf992702a20acc9e78b968313137c4e290db0d923aa417c8a6d0d52188c10f85e109ae12120c1c1830089061e51881508007000c0d14179800635aa032c00300c905de001821681ef000c07b40a5800602920b9c003331505c6001820882db000c0cf4031800600c205bc003016d031600180c482a3000c5674145800611ca0a0c003041504f6001816c8277000c09d405f8006017a09bc0031ae104c600187688243000c54a41198006255208ac0030e11044e0018b00821f000c574410d80062dc2077c003092d03ae0018cbc81c7000c7b240df80062dda061c0031acd02ce00183b2815f000cc21409d80065b0a04bc003177d025600197aa8127000c51a4091800628ba040c003180101e60018bee80eb000c5fc40718006323a036c0031ae501ae0018cfa80d3000c6244067800634ea031c0031abd016e0018d24809b000c5e6404b80062d9a023c00316b9010e2e6857702e500760018c1e802f000c5e44015a0aa45cc2d0916c80275d04022400f89ee0112001c01317ee003c56280af002e34642ba829300063594ada88dd1146005441c8c86802b003c56280031aca56d446988230e665c44621801500261b0cc2d812b182e114c120830f075601a41974017801e28640868017327a004a00ac00f1aa6005400b80130d864fac149800f0006359468c95b50aea2374451800f0c1e35440484015802e004c36193eb0526259c001800f012a01b455b824511ba228c00a985b202a4eac5c8838f05e612fc354829d076a078c03840158026005c4b386c32ace043426b80150d8609ec36f8f72802b000c00986c3002e616c095896700da043426f935909ae0bec00780952c0607e40fb81db172e2b12009c01d0086003c00986e1002a005c0018d651ad2305c62186bd1c620da464395b50f0a0ea446a93eb00950076021800f00261b8400a81eb000659bc00b86eb0d6a0074112994f18860da40b840438026003c5e0401d85ce004c00a8003001e35940238c168027005400b80030e963d1430b804303720f1c112837f08de00742f080671b9604dc3b58f4b01d6011446a888f16de0eac0d7816f2842004c5d58d2303522fea021c0170e9603d400ec017078e043406193be802b005c3a580430d7a00547a2861712b6045497481b919564e2c35381410bb63da44dd4015802e010c00e85e1138a005446f8843001e321c0358ac48097003c3958bf5012d0076007985b2e721b8400e801511be210c46a872b052622dc58a8a5300961aec0318b828097003c0358c5c8087616c021804b003a003cb9c8bf50335012e3a580170d82616c50340438096372c00b8f450e96010cc9088f906a61e1a025c003078e1afc30b8017009606fc01b90150691012e1e3837f1e8a005c24193071ac5007600e8017003e177c086994f000a45d46fe401d802e177c00e89c5047a005c3a5801d038a1af42ef83430006003c086994f1cfe40c4037941b1dc25c4c55493251bfa33dcb3e92bd01de448c98686fb08d216cc0a590ef1a65007600b85df002a236c4048343001e0074c2d830314720434ca78e7f000a089477093251bfa0244b3e945f257a09bcbe684690295007610280178006007402680170d7e185c0258e79045a2fdc02d835306925f5c15d405b809a005c5fb804b1262007400a88d70e560c0c02d8ad3005a58dc46587671b7235ea02dc04d002e012c5fb8060809b0074c2d804b009a00745fb800f165e016c007801511ba228c5878075066634a458f860b1aa501d60078b0f156e393a02dc00f009601345fb8b2f003a005446e88a303fe2c3c02d8ab700e3183c6a9405b86860434199881528be4af47eb80ef24a66452026c04b009a062c3a5804d009639e400e8343021a3d1430b919b01be26042cb81ff00e9013600e835324760072025c253001e012c5fb801d021a00141a1813080971b040c4810d000a007400a88d5111e235c1a1872b0526012c0228765009a185c1e384d3233611bc02d8071261e3a2c0a8407197760d145d7405b96aa0d145a2404d801e1cac6b48bc1261e2d5a025c10d000a0a4c00e801511ba228c0018a8116421c8c04e893b0165011e33f8241258e56d200ec003002e043400e867f277e5ed42dd8d1f16b230641eb8ac91ab20fa4c36401d802e0f1c112800323ee) (q (ReplayFast.packedGroup 6 0x174439780af008a0f8c038836714c2021c47588ad106621ecb7281372bae09c4050835f0039028630e80230622416c3a287291bce247a018c29300e203cc06f8045002e016c39782e50142540caeb81c704e21d948d482252d0a00c2050c017052601c407980df026e02a40bc80af014102a602d872f002e0a4c363804525d25e3c07a804718fe20ec160813907ae02a207ad2e92f1e04ec96140f381e6005c023805b0e5e01c4172804500d21e3403140f381be01ac00b805b0ba203cc0bc80310232016c02284090a1503ce049802a808b03cc02286bb002d00ae30b802b0372256c0c18281031e03d2022c04500d5060e30b8cab12b65e9ca028fd509962ae207ac1830cad03ce022806b015b1adc040d7a302f1011602280ad014a02040bc806501ed02b604081790d72005a040c045015a020426c802700463d740798071008e017c00e841100d103ce30b80f2815b5e8c07a83a901590116022806c8153071ca0186170d560b5ca6a864081030114036978f0b26327cbd18dcb0152008c01383d5012a065c1c38137220e459c12081d30101011635881792f460112079c1a503d5011637580ac807305bc0798045037e00e20fac1ab0efd07169e09580838307fc02f908c821b5dbc69a405d838e540a02bc24300ba015c0138387012a05441ad8ee9012f01cc72e407fa10a39740af8f9e80bb5ed403f8057086224d402e83231dc2654a03fc24300ba05e42c58137245a025c3b6807e812f090c02e80bf0b1648b41218179026e184c002805d012e04340e083d73275070631988b11086005c038805f25850436121810d0382162c916818902f204dc309800500ba025c557993a83831e143b281a928ed01fe0c4801700fe011a086c58b289a06a427a922b28a2514c02e824300ae04343a199532e064102086c76502f21cb40c483d7000a043409b8d6d2b3622b405988ce80af015c0e08797004507060b68056833b34fc09040578e8e0ccc27a83110046015cc9d418f8356177c02d84f10e5e01c403185e100d6063c3b285c1033a05e420481c12c4608cc11580172c2e05420e0c6bb2f46005a0cec05b08123ed20c7c06902ff0d9c03840f38382071402240c19f663ee42d08f6a817f00c400b40ad802e1ad403640599d260fc47044025817e009401f8208804b02fcb5180bf033a02b40fd873d00b2009407484c50f6a199a02cc0bf00b24d0c6e74025817e01640ce80ad0bbe07ec01280c11ba25b5c07984a702fe07d424c417f9ba205fc1019280818302fc0ce80ad03f61cf433196cb0cd102b60fd80bf0e7a0094391964f09ea003c64d87790f02373c4bd82e10cc619a4c4684c505b64e8a02cc19d017e07ec39e802500b200142328459222a50ac80a8779015a1c8c0078c9b0cc619a44bd82e1311a13149d140ad80b202fc0fd819d0e7a0fb4012861d0cf9016605f81fb015a163406080bf015a163402c84c3206a180a056c059098602fc0fd9341206a090c3014059817e01641218dce80b302fc02c8fdf0bba1294a4181fe80b30164013818f03f1016605f889100b2009c1024059a38602b44bd8215042e016484e85a12045085e6fb85a11c3108166e780bf031e138470283b1206a0674102989d00660b1c8e181f927621d6484480591c21085670e8059214108160c79035233a36fcbbb813c83f32c3c0e786fe831f02fc0c781fa83eb12943719662833b02fc0fd873d07fe10142708243033902fe05f806d017e08243438178827b06a40fa40bf83f600940fc800507fe0fb426b80bf22fa08a464d96d70352643ca8140bf83f607e41ff845912a202fc10982e1027a34b4191413d83f602fc0fc846507fe2544109862108b20814c7b80052386085499296830cce1c045f289b501ae04f429496d72cd2396210ac1fb03f20ffc4a8832284270ffc9524205804a32b4ca787d305c234b20fcc1f9017f07ecc0e802703f6607420193b52d8e1b1401596852386009405f805f056a4e3c6dd821d15ae199a0fdc1fb026e04840f083fd02f1080609b867502f107ee10981fb0cea35620fdc213040a1194cd381fb0cea32220fdc201042607ec33a8ac9065a3112100c21304021e04a0686751a69084e100803f158a08041028465334e07ec3c0940d007e34cc6438d5304170cb46214205840200fc0f081db1ac908061048205040108261fe999683f708140fd820903c20ff433a8d6883f7231401f820b334e16440fd420b8f02593ca06803f041217fc10a81fb0416084c26c846509be463410f821703fe4fd4c99421f8cea299a10bc56b03e2427c323864b21522aec8374215807e19d460442138cea2f52105c67517fd082660c82050412164401142098e8248d46b7420583a20ff41024207801e06a428f42058d0e19ec6b242019ad219d46b741fb83c2076c60941f983b605e20fbc0630bce019a0f5c1c701b236a402281f500663d3a02cc44d00b101ce039805883c31a0402c41db8d1a01620ecc57b00b1074e20e805883a31a4c02c41cf8d0a0162022c5bd0089071e23f8044838b120c02241c18a0601120dfc505008906ae2ed80448353175c02241a589fa0112037d59100dd046ebfa811a8013039400441a386ce546a097c315025d065e0cb91f6834300fc21e400981b600220cfc67b185d06760118b408337008c04a4195919e) (ReplayFast.packedGroup 6 0x1c0118170803b000c0028045001a001c02b801d004e489465c98bd22d5005e001800500ae40c4c378103063d0036019800d0006015c00b803b0062659201dc033002e000c0069031000e086410681fd0076592c1ff83ed20420d6a01dc00d000640c410c81fd2456015c2cd401780d205e409b861300060034057800700ae01c400b813102420d9c032994f022a01ac112803a8067000c02b804d026e00cc033404d80060034141996500ae00c601881028087659402b81028063001c0018005329e03e47708745006100ce001800d02f21ae400380c3050602bc30981d3000a653c1128ee100621c7cac383d7022a2402006c069006601ac0238007000601c40bc872d0086044c0c480af015a22dc44f88e5111a233c45680bd0fba015c03380c500c6017c04a878d306205442b5923f0a5e00340b5813702420984a43400d8e8a003c18887290c220032025c00700e1010e0198047002e01ac04d80bf000e01c40bc872d00be2cc400380030eca06a4007893f022d00ce02180330096005c0038003000a05e4038806d039e53ba025c043000e043c0c481790096005c0269363026d01360bc86b90e5a000c02b950308de071c0fb80d109e6019a025c8ab0096001c087818902f21cb464180168097000c00280570eca01740984045800e066a021c00701ee05e2019c007000600140cd402b800e000c02b859b0381009e16885dd00ae003c0e3804f003b071c007813c800f616c001802700ae00ac3a480070062007405280428063000cbda8005329e0bf4b25831b04b5001e0018057005625c401397b502a200cc9509041025e080400385df041a1084ac58d4d07566322003c003004e0014bda92a1014a03ac0bc872d000e0542015c031000600ac013804382a2000c00297b502f21cb40758007815e001a018c01d12da000cc9e8026803b000c01397b5000a0074ca7964b0636096c38f87d28057009c0028ae2803b02cc0238063015e000c01397b502f21cb4002815100ae07a4033806b003a01a42b5892f0b4a01b40d489c4801b0c8c1248225155d001e0c4800300ae019c023817300c601a42b59850800701a400180430cf604dc01880270d0e05e4af6806b00c6185402d872f000e005c1738293008a1d9c1b481bd010e22dc43d88850f3e230437a86d100565a1c0ca801d028a019c071809902a2102411f84ef077e52ec29985ef0019010e025805b0e5e001c00b82930086000a025c031004e012c026802b0436000c003801705ce1bac071805300b600ac01880270096013410d806702a2159407195ed1d46001c0928597008e242480940539f3a07cc7ad404d80961b44015801d000e005c001813704823f54138806906d201341129158809b0b9c13488071a1d012e015801d000e005c00181790096067c09b404b800e02fc02d872f0006005c1738293008a02bc03483690c3a2c4400380bf02f21b441498045295604648fa4043815e0214034403981ca489a003c03130b6016c01c823102f208940018687000e01ac11d88af10f6011408c85d100c6473c0338871091a11bc45488c10de21b4400e86c3011204ac35281370e4a1c741209333222100e60018039319605e4343800700b601ac021936708120df2021c00700d6632c0bc86450006018c02d85d1012201140a884092662227c460977130fe1bdc0f781e5057a014c41b86d88073001c0018045026e0a4c8ac81790c2600740358119056e0714368846f0d86390a003c0070e5e016a003c069000e011c0c4804500c6222444f815108123482003c6cf0062009c4b380b10072001c21983eb02d1001e04783ad0bd5000e03680070086000c6f3803130ae000c568859701c63fea021c06d000e00c43c2802b334a000402180030b2e2bf403d915a8087000c6f3402bb0b600c2001c03130b601e40188027063e4b3c26c8031014a05440158179044a1e14cd28001008a050400180750096010c02640798062009c18e92cf00060072015c031014a009c91d828b31f9001e02d806302a201b42bb8007024a00ac040404386d2010c03c402b8062247402380270f0a029435e905b1e9600ac0fa813700d605e405f8ce8810300c40a8806d000e04942bb85cb06a60514023801d00ce01a404e88812d2e020204ec4ef0e5e00c43c28875242e278430883d7280a05e47a58118800f001c01881510aee172c0528045008e005c04080af00d213c455e40078062009c003815106a607a482d801d0446019a003c1370062001c0a8891d014a011c00b80812a6e21e4456936302f20ea4015408183562712003c031014a05440c8801700d21fbc110806b0136443400340398756106a018c03100da016c01c804700e201140578ca110760bb40c34039813a0284038804500b601ac040801705d2030c0c780af010e210c40e893d03c600e4973829a8073032c01c408180e201a405783670ba21cbc04095a6814300c43608a06813b00c4036403980d200e403840818d0e020201cc293070e0254018804506b6367c04e98da806301a4050803900625e8c0bc80af00e2016c032840900d60d9c4ba40a18072011402d8047031602da01cc05b01421cbc0188293015e1b2402280a9012a05fc472928900e246ec16f85eb00d6036400e81c71fd25ad4114822f007102a6050802309b201aa050c0310102)))) (q (q (ReplayFast.packedGroup 6 0x25c2bb81392261022617380650d0e450c0f49134810f0194044808f010e15dc343812f22e1018606180d10036026408b811f01da0a4c0f1806117560db4961883b1a32348c64b82270d0e5422030c01b0132079407681b9215a0054032829303c6051c06180d1022e047c076806103221cbc01681eb2be906461db8577178e1ac437781912285018639780ed05ca0e6c41d81eb116e58c435a8060823f1dec3bc80c32b421854ae281c31ac6047c984406180c257b46b441eb9b36365c0f4c5770261079607680150526078c688872f00f230445dd8d5d0d6a107c620401b802a030c07695e925c21314260801b0ccd025652592ab012905ce0608d10821302b40b9810915bd075e359978f017907560d5811880db06240488fe5077a01b20e9c179291101969278064823f047c90e41cf818655820e5c023167d07160e28bf0839310941cc4107824206c409c40a5815606c411980a481c7118c071404b800e015c21f935f09f21472023c0470095006602380188007041c00141c7808e083a0e2c047325907060e58002837f0eec001403f807e000a03ec04700f906f602395228373011cbfa41a9808e17ca0d0c1a10005069688a8002833b011c470419b808e0fe2005c00b0005065e023847c832b011c4cc4191808e28e20c7c0472d79062e0238c328313011c1714187808e1ba20c1c04710c905fe023867282f3011c1984177808e2e4a0b9c0470a2d05c6628800282db011c95c4169808e54920b2c047165905760238ab082a3011c4f84147808e5e720a2c047147505060238b0e827b011ca07413b808e603209cc0471c4904de0238e268263011c710412f808e388a095c047201d04860238a268237011c80f4119b222000a08bc0470f210456ac280028227011cc40410f808e4e0a084c0471485040e023921881f3011caa440f7add6000a07ad6ef000503ce409800281db4d0400140eba46a000a071d1ed0005037e2c7800281a31d6c00140cd8eae000a065c7550005031e3a08002818b1cfc00140c38e7a000a060c591000502fe3c08002817b011c63140bb808e2c3205bc047185102ce0238b16815f011c4ca40ad808e31ca055c04718dd02a60238c5a814b011c62e40a1808e2c4a04ec047070d026e0238c788133011c0ff4097808e29f204ac0471479024e0238a828123011c181408f808e2e0a046c047171502260238a50810f011c5c34085808e2f62040c047191901fe0238c8680f7011c6444079808e320203ac759000500b6023802c80e3011c0b2406d92ce06d43bf80ab054d01ae0238e1480d3008c59d4067808e042408d4065808e4d72031c1d90392344202fc05700b5017600180570b22016e0818000804f009c4978cdf00870cb46184027808634e2011c047002a2fec6378d1100462a9c1968c368047016c68c80031a0a002c0118003008e3414005803f18de324c513805d05da011c01381ff30b241ea02ec003007e348a02dcd1100b6011c3588c6f06de1a1c464405b808e31bc0f68003008e00041aa8d051a465bac0ff8aa71dd2324c0398a271c25014e0e880731bb1013e5e78135187501260ad8de8808f25fc001402b9f56099c6e6402983a2076c561401b800609443da87232bb1000600196a3000600a41c3801b005602ec02980008037011cc6c8049059e006c29a4049870e011e015804700a6000c4618048808f000c06a802b009e1cf44cb97f50eba4534023877900a60004166912b11c2099c1598e5c80a7453411c825904ba14f486592052255013e001804f0f060b6400d802b0a79013ebfa804714920122026d763157d012e54182ed1599011e01581d700fd006e00d8002808b590c608402b800600a4015403399ea09045f8402b802a000c019803f00563ba4cb98303008a34f495190c2808b000c4f98779068d00ae0018e21006600fc1b9802b00e665cc181808d0a6a34f4942831e807757b48f48af4805700cc015946532e6110c4f28e2d007500ae0018033007e0c0c711802b1ca100ee00181d50067389401981db1dd2399c0398e208067000c7128ab12dd227c401d80190d0e389c4618e2100663234021c32d188d00ee0018fa52dd23884192831f062a05347ff815502a6399c98f90908067000c71280190d0e389c4618c1c806346449b1402b85ce4bb2013cc6f018e0f92012c25526b236ea00ec0030b1e4cb2006c0072d7e147a003c003334e177c0ff8057035232c43bd875b0e821c8438f85dd0a420c8c8e19861004a25ec6e78003334e0e1c00397cd018201640068146803319d471240178006669c0164015ad46000a006c01502c63882003c15d1c420062001c00300ae003400389e52f6a1b3472681030885001e006801700065ed40b6800700ae0d6c2b3802a802f000c00697b500850036001800700d20074023806300ae019c0c481790e5a044c00b806b0d6e02bc472888d3062003c0d496d700190076031804b00d20d9c057800302f2005c03586b700ae019c049800d0e5a001c2e68a71119e227c456801d012a009c0a8856b2d3e51842f2800f002626a40ce80ec804f05dc025401d815e012c0bc806906ce005c03586b70b9a000c049800d003a0334037401d809605e43968978801b000c006800700ae008c022838702a2040c8a38905012d005e0018057003a07dc6588017000a) (q (ReplayFast.packedGroup 6 0x43a498f8bda80af0114036800f0e5e0054037809d00ae0014176801500ee26e49fb81af035617840ae81170eca07140f8892f21060db4027812e80ef00549478ee9036a106c0d6815d035603cc0b781f114de0542037c04505da01b4003800f024a005404e813b20f6057c0ad8e5280db001c0078125002a05e40e980912f46062c029806d064604ec18a81491ede1a1c5ab406d802a001c0488219256a5e8c0e9800f024a481409d8317000e057c0388e7280a700540488219256a05e4a46806d00de0c2c03a9557009e3532022c01500a6005c022818b00eb0054003809104324ad40bc809d291a01b4037830b2aae0126817815302be0122037c015026641040a4406d82f206249478105240a065c03681ac808b005400b809d008a015e02e8057174d017600a805d064615bc0878935251e3ba4044842f0836038a02ec015000e4a8c924805d27ee04f40a7974f00d3178407984e080bb3dbc817815904ce054c0244045802a005c04e801b008a15bc8f48ba6808b00140f18015251e3ba498f8f47064618fc390829301f205dc03b81ab0bc203cc06892950aba011202bc15b0021014e003800f024a2d6a016c00501560bb4691400f800a003cbd180ab002a0a4c68881f11a462fec68c872d0d62107c61b4023800a072a007c005030602440558015000e34440f88023005a030c06280cd0e420c8c029800f2972111c0b189b0801f00540074053947e4c7c83f81571f9900b60028023030600b4029928f02ee11ac0684023800a02ac68881f10526060c0488023013201a46c38d850d6a585a029c005015634440f881830122005400380530aba058c4d880d100c2383a029c005015634440f880050526060c04880ab002a048404e97bd15ee44c46ca91bb20f601d4357929d236a0262016c005015600540168121052605c46884027800a02ac2b280ac801f23f4be6814f029a06b401a93ab094e03ba003c00f000e3ba40294007800a005404e800f000e009c055872f00f215dc04280b70ece0c3c02e804f00de030c02b80ad09de521409a873b10e6208c43f879501c2587c299406f800e0054037988d23d220149a9406f800e00540138085001e027402e804f02f604da02ec015010a017403d867b0482442c0a5928f06090176c65807f0d0e3eaa02bc0df1f6d013e00a86870cf604e4c658136804f00540078027188205741b3804f182234bc17693c6809f002c025c0051a221cbc149801518223a1cc6f4027800a0a4c00781f1004e5ef4025800b186e34641b3818080970054017c0051a0a30dc1968bfa804f07c400a800f0aee00bc013948510fa210c3ee8401009e059a017c00b01be00142bb872f03e20a4c00a800f005e310c3438fb6805f0bb404e876706ce57d40c086ef027245c2013c0050aee1cbc0f88293002a003c6018c3b05da63743b383670d62009cbc78d32805b0014031400f802a027400b802f02f202040b68015002e02747bb81f11ab9001e0258007001e024403f802d00b9003e048800f000e00b4002805700ba346202bc005052601746a98bc10aee07c435a836d00ae021c06f8d3280bb1a1c7ce400f8122005400740078096001c02e400f9dd2324c007802b05ce04ba02ecee9012200b40074007800a0244025800b00ba02ac056802d000e017c0a3805680bf0014149405d828e012c0058091002a00b402e8b69175e04bc9e38b7880bb001404e800b0d6a01746c18f99024213bc2b282932689017604e81511f31015e27785651b064d12025c015013a005c048802f8056056c7cc8fab1eee098c98f8f86805700ac7cc4017ae8a0202007c07303a2396a003c1d70d6201fa002c05700b6001406080070a3d0016002871f00ba0342006c11b015d00163bd80750a4a017c1ff80bf019601d404f8057002a003400780052f6a1dec103851f19621c9c1918237264a34b4017806f0122005c04d81090095032e02f877b017e1de403a816901960ffc10c955881971dec03a8524809703f483e400f80ea003c260804a801f017c00280bf085e27a400d877b019601d407f95e7032200841898729001e14920b0c09100e20a140cd400f80ae003c658801500ea02fc006809100be5ed422e832311fa071c992804d02c1064602f97b50ef601d4292992f042503fe02f80050ef61de403a81c101fe07f428f40ff804208a413e80fe831f03dc36486c701d61c840d397130e0615ba0b8c1f1108220e20a5d10b100a47a42b7413f80e639ca06bcba701ae045e09881210aee057204fc0070a3e1c7c0758005031d000604f8000821f4a6c00040cd819a0002065c0cb0001042e18d800080eb01d400040ed802a324a011c02315b502a67788a5e81372f8c4ef8945316d006e0df80010036026403a8f4b031d01163b28655021603b445b804509e220ec0ae81c901523ed404d410b8e5a1cbc68c40458eca1954076871b09e2542c022804d004e01f207cd28f021e07340d940ed8156060cafa40b191c6052c0aa8267027d025e0268cd08113005449a84190111023e0d598c8811310ac02d401b8186034404c80f90372006c3bd80ed031e042c058900b0365006e06180d100361dec0b8851f25b20652043cd991b3657d2030c0990ef604f200dc0610156030c068801b0132045c08f81e501da06e48568015010e020403282e70112) (ReplayFast.packedGroup 6 0x2acc01a8ac509b22a6435b83e30f7621e445696e5037e2b2200cc019000203ac0638063013a04dc73740198002002c07580c71d2200a400c8e6e805303ac063809c802f005c013c6eb0001005e00b8001012603b4774803b037e00a401f802701ea010403780731cd1009e01d81bf004e00a601f8ee9002a04dc00c813100e201cc73e804101ea04ec0928dd8802f005c010c1bf0001005e00a8021002e04dc00086c700922b24013c03f01da3ba403980510132076c0a08e12802f0054013802903c2005c0288acc805300fc00a81e1006e06c4014803f03c200dc36380150092014453a8a4f14d2462c43b8a5f02ea036408c405181da3ba409f403781da3ba400a8139027e2b12014c13100e6076402f80b901ea04ea013c0130d8e01240114021804e00a4009803f002a014400e801f0022008403486b71a6100a601380011dd2005401f804100520064098807100e639f2014c03f008203b40f0802903624592014c1e101da3ba400a80290482052a014c04101da3ba400a8a6717da01cc1198e68804f005409b80ed1dd2014c0138037007e01cc0148041201239a2029c015026e03b47748001007e01040298e6900e62b22029c23300a50036006808e800b00140c74077800a035a03ac005022d01c6002810680df0014052406d800a1ef2034c00503bd0196002807c80c700340d24061800a344202ec00d0efd016e002998680b300145f54055801a51da029c00519d901460028120809f0034b05404d801a259a024c00d2369011600680f280830014205403d800a2fca01dc005015500de0028aa0806b0014553402b800a298a014c0051a25009e0028d1a804b001468f4021800a336200fc00517f500760028d18803700146824013800a348a008c005186d003e07b8d32801b02fc000400b807e0002004c00911da3ddc0b18e12801339bc77a9092800f00144be824f004200dc20980ee800300140008015000e4fdc02b8a7502621d9c007800b00122e9c048800d05460a4c0c581ad1dca0514525809502fa291a004c00b001e00540008057026225f412b800d001211c2005c0050002001c02b801527ee29d43b38131251e3ba451f87d1035a3b94005814514960254523829302f9003e00a988d001e0044009928f0239004e00e8011801e001c08a801500ae543c0008131311600442b7810b249208440a78149003e0402008c001033a003c0038057002a4fdc09881153116006c83d988d251e3ba451f92a3035a002c0b0400780020054003988d026202740078011251e4a8c15580a88023001c0078015013a0004098856f0022004c00ec001002a04c404e800f0ade47a410880b48027014400a938f01aa036c10891e9021659dc99281010076016a008c005002a001c0008131013a003c1498077005629d4008819d1fda3654729907b1e3204440dd803d01e20664094925b0f8e636c3d89550802300540008131013a003c2b7938f01d20354c4682af0d9e139a007c005002a00040988a75311a0b7c0c4817901222014957930503420ac41498cef0d5e636c04940078002005409880070122003c947812b240a0632007c007001a00540e98001001e11c4524910a801f001c0488283002a074c000801b00120a8c06e800f1f56401c84b8da3281206644c6400f800e024400482a30036003400a81d302f206240008029003a180c04b818500e206ac0d44009818600540de817903120c8c39289350012231a006d7a30121001e0068001002a04c404e8ba700224a3c7748007003a003c0098fab200e3c9c89a811100820664078817f25f5004e0008ba7251e00340088071035a06d40d585ab009a44cc12e9108801f030c7748e47002a4a140e78347085e4f943bc80e2801b006c003c001002a2b3456480470cf603ec878400180ae0114003800f024a00540138017027600340008013027a009477481d101163532012c0df0091004e3bd80688003001c00a8017001e049409d805527ee52e40a78dc9000228fc0a69557027a014c07280d301ce0c8c01a80130bc2196c0129677321e057c027805880ab016c0228015002e003402a804f0d0e19ec048812f027204dc173928500360c8c95189b880ab001c00a8017001e049409d8045001a016c02480551a9a006c03b8187031604dc058845f0191015600280cd002a054402d815d022e4a3c2318055263e06b40da816f288e06aa02ac01506461c9c49a9849026e487c0424049800a005408b804901a2017402a8be080bb005402786870cf604e408f8136809300540618721026e0c8c33d80ce804f00140228007001e049402480630aee009c07980bb00ba015694781768093012402e928f1dd2056c02a405d80ba0114003800f024a062c03a806d014101760228007001e04945d3807700ba02ca024c0150092053c51f80e502f2196c5d34049808a02b400a8085026a016c024846b2005015607980df02ee02648494049800e012402a807703162e9202bc015013901567398155200d0116003800f024e04940918015008a0bb40368057003601dc032806f00c225f409b928f1e8e19ec78f863f2272367487890c90272143c1ed808307c601543d680a280c301dc032806f0036005498f80610cf604da030ce5b036e01cc03080f32971019600a806480ef006c00a810f23d20c8a037d135174e))) (q (q (ReplayFast.packedGroup 5 0x11c0d18a748027004c3758015007600b400f81a30021004e00586eb0aee01e40258c408013002400c8013159a15dc6ae4019802e03dc014801b006a157c5594009802e001c33a86130032002401d808101ee03d4056834f0179006600b8acd006a03dc07a84511565002600380090cea184c6ae80f500c2005c07b8d2f069e33aa004c6750c261cb400a81f100be4de40048c1d178e0134053841f188d002600b801501ee03d4017801701ee002436481d5009e32c4139839f00664472004cbaf069e2e8a003c00b002e005460c8ac9004a359403d8019001235bc07b800701ea34d467a84ef026a1cec3dd887310fa21fc42185311ab204340f881d525862f0a004c00b00f6359435882ed0d0e00240ee800b1aca1a1c00c8025266233d43608048801300246ac40198016005c012872f00f63594564801518322d642e981e7044634d407b8d6f0d620b0c6224007802e03dc0038d34801315740318ac90aee0092003c55d00c600942af8d58800b005c00580190aba018c00a800500ae00ac07b84d9000e47a4004402b80ae001400a801900ea394c023801900ae00dc5c64005802a027400c801500ea0012004c017001600dc00480150032157403180f700362b145648675065229942af802a803701b42bb801a800b005c00c855d00c6005440280091c7200fc07b800500da15dc69a82410079001600b803f01ee00642ae8063002a20140028e13037201ac04c8103012e0752002c00b002e00642ae803f00c6001400a88051c7201746e680f70012181c73885ab007232c40b28dff03aa064c4c9403f803215740318015100a00dc0c58fad007d00de00b8009002a006402b950f00ea00dc0338e130c0e39c40228dc8806f005c00a801900ae1574031800101ee621c03b4009802e005400c855d00c600dc06280f7157e010402b815d311638e40a180091ca60bb403c400980ae062c0044041802a027400c855d157e00540ae89fa807f2b2400a80fb1c72074c0238e34806f0064014c0611a5e159455f4019802e002c0148001003201fc0078d53002a082c60b4019802e00a400c800101be00dc0568079007e044c02085e719623a4c33a81bf00f501060d58054807f005404281350076088c0b580b30fb221d43dd80f5017900de01b8015002e00a400c817301be00ba01bc0170e5a00a400c805f01be00fc69781f1002a300c01b8cdf0d6e107c61d403f80be00a400a8001006e00fc1f187bb017221cc43e88751046210c3ee889f0082304457981f1258651840ea8b68808300a409a93d502d607c4620403f97e2010c6754037802e13640004029802e002c00c800101be) (ReplayFast.packedGroup 3 0x1b24120804f0021003600b8027000e00140118015001a08641278013183a2bcc02d80f70032079c601892d2dce3042009c67504820046089809920e5003600b8023001a462c5758bc703ce03dc1118bae801b005c0118015183a2bcc5b480f726c626b46014009802a29a48c58a5e800b002c0038675002a0014004801b0026003401d80850e7209040cf808d009a02f403285d10cde49749988155115e209443d9153065d003633a82ed001a00c400a8b6903462de2006c01b0cea184c00a804d0022007c02c8bf107c60e9c0064011809a0bb400d86750c26068c006c00d002230c41398c4080371bac00a809314d2)) (q (ReplayFast.packedGroup 2 0x7546a981f102590046005801d19e61744562872f00fe2f048088d530dc2585a004c00b002a305c004807e801b005c0058015182e2b1400e807f03ce088c00780099ad20bb40d18c42800b005c00a80050046009c00480930102021405980f7015a044c1114009804e00140038675002a00345668a690012) (ReplayFast.packedGroup 1 0x80030042002c0038015000a305c562800d16ae002400c80f50022005c005800f00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40374 : (runProg 6 (evenMask 217) (s40374,get4 s40374 0) p40374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40374 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7258,(R u1 Z4 1)⟩,⟨(R Z808 u112 112),(R Z4652 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1754,Z5479,Z1754,Z1754⟩,⟨(R (R Z2451 u112 112) u127 127),Z6772,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3718,Z7441,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1070 u93 93),(R Z4835 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u117 Z1911 117),(R (R (R Z5637 u63 63) u112 112) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u20 Z2676 20),Z6865,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z3992 u76 76),(R Z7596 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1229 u84 84),(R Z4977 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z5758,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2914 104),Z6965,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z629,Z4348,(R Z7828 u116 116),Z629⟩,⟨Z1584,(R Z5240 u112 112),Z1584,Z1584⟩,⟨Z2260,(R Z6111 u74 74),Z2260,Z2260⟩,⟨(R u126 Z3301 126),(R (R Z7080 u74 74) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3550,Z7299,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4706 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z5509 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z6793,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3760,Z7471,Z270⟩,⟨Z1108,(R Z4863 u76 76),Z1108,Z1108⟩,⟨Z1957,Z5664,Z1957,Z1957⟩,⟨(R u117 Z2761 117),(R Z6889 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4032 u76 76),(R Z7641 u116 116),(R Z436 u74 74)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z4996,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5786,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z676,(R (R (R Z4420 u63 63) u93 93) u127 127),Z676,Z676⟩,⟨Z1639,Z5266,Z1639,Z1639⟩,⟨Z2310,(R Z6557 u28 28),Z2310,Z2310⟩,⟨Z3341,(R (R Z7133 u28 28) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7330 u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z4741 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1818,(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),Z1818,Z1818⟩,⟨(R Z2611 u122 122),(R Z6816 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3827,(R Z7510 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z4889 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5699,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6914,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z531,Z4092,Z7727,Z531⟩,⟨Z1377,(R Z5022 u112 112),Z1377,Z1377⟩,⟨Z2223,(R (R (R Z5822 u63 63) u112 112) u127 127),Z2223,Z2223⟩,⟨(R u121 Z3048 121),Z7035,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4511 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),(R (R Z5302 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2348,(R Z6732 u74 74),Z2348,Z2348⟩,⟨Z3390,Z7175,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,Z7398,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z982 20),(R Z4801 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1851 104),Z5605,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2659,(R Z6841 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z3866,Z7572,(R u71 Z328 71)⟩,⟨(R u20 Z1187 20),(R Z4930 u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5725 u112 112),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z2857,Z6934,Z2857,Z2857⟩⟩,⟨⟨Z559,Z4223,Z7772,Z559⟩,⟨Z1470,Z5209,Z1470,Z1470⟩,⟨Z2244,Z5854,Z2244,Z2244⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7058 u28 28) u74 74),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z754,(R Z4594 u112 112),Z754,Z754⟩,⟨Z1726,(R Z5447 u112 112),Z1726,Z1726⟩,⟨(R u126 Z2394 126),Z6751,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7220,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3512,Z7265,(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4671 u63 63) u112 112) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5488 u112 112),Z1758,Z1758⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6777 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3727,(R Z7446 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4841 u76 76),Z1082,Z1082⟩,⟨Z1931,(R (R Z5646 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2680,Z6870,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),(R Z4006 u76 76),Z7602,(R u71 Z368 71)⟩,⟨(R Z1233 u84 84),Z4982,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2136,(R Z5768 u112 112),Z2136,Z2136⟩,⟨(R u57 Z2938 57),Z6971,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z647,Z4362,(R Z7851 u116 116),Z647⟩,⟨(R (R Z1602 u93 93) u127 127),Z5245,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2266,Z6335,Z2266,Z2266⟩,⟨Z3317,(R Z7095 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7305 u116 116),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R (R Z4726 u63 63) u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1793,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1793,Z1793⟩,⟨Z2566,Z6797,Z2566,Z2566⟩⟩,⟨⟨Z289,Z3776,Z7485,Z289⟩,⟨Z1121,(R (R Z4869 u76 76) u112 112),Z1121,Z1121⟩,⟨(R u104 Z1965 104),(R (R Z5671 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6893 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7683 u116 116),(R Z461 u26 26)⟩,⟨Z1358,(R (R Z5001 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2194,(R Z5796 u112 112),Z2194,Z2194⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7009,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z687,(R (R Z4466 u63 63) u127 127),Z687,Z687⟩,⟨Z1650,Z5275,Z1650,Z1650⟩,⟨Z2323,Z6716,Z2323,Z2323⟩,⟨Z3355,(R Z7142 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7335,(R u1 Z45 1)⟩,⟨Z961,(R Z4746 u76 76),Z961,Z961⟩,⟨Z1826,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1826,Z1826⟩,⟨Z2620,Z6822,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z310 7),Z3832,(R Z7520 u116 116),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R Z5706 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2813 126),Z6920,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4104,(R Z7737 u28 28),(R Z540 u76 76)⟩,⟨Z1387,Z5034,Z1387,Z1387⟩,⟨Z2228,(R (R Z5836 u63 63) u127 127),Z2228,Z2228⟩,⟨(R Z3069 u127 127),(R Z7039 u74 74),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4550 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2358 62),(R Z6737 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,Z7185,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R Z7413 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1859,Z5612,Z1859,Z1859⟩,⟨(R Z2663 u116 116),Z6848,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3875,Z7579,(R u71 Z332 71)⟩,⟨Z1197,Z4935,Z1197,Z1197⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5736 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z2876 u127 127),Z6939,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4316 u93 93),Z7779,(R Z570 u28 28)⟩,⟨(R u62 Z1509 62),(R (R Z5221 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2248,(R (R Z5861 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u62 Z3181 62),(R Z7064 u74 74),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z771,Z4604,Z771,Z771⟩,⟨Z1736,Z5454,Z1736,Z1736⟩,⟨Z2403,Z6755,Z2403,Z2403⟩,⟨Z3449,(R Z7228 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7287,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4684,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1762,Z1762⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R (R Z7451 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1097,(R Z4849 u76 76),Z1097,Z1097⟩,⟨Z1949,Z5653,Z1949,Z1949⟩,⟨(R u20 Z2684 20),(R Z6879 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4016 u76 76),(R Z7610 u116 116),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4986,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,(R (R (R Z5773 u63 63) u112 112) u127 127),Z2157,Z2157⟩,⟨(R u57 Z2942 57),Z6975,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z652,(R (R Z4367 u63 63) u127 127),Z652,Z652⟩,⟨Z1606,Z5252,Z1606,Z1606⟩,⟨Z2282,(R Z6493 u28 28),Z2282,Z2282⟩,⟨Z3324,(R Z7100 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7311,(R u65 Z30 65)⟩,⟨(R u90 Z908 90),(R (R Z4730 u63 63) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1799,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1799,Z1799⟩,⟨Z2584,(R Z6804 u116 116),Z2584,Z2584⟩⟩,⟨⟨Z293,Z3783,Z7490,Z293⟩,⟨(R Z1127 u94 94),(R Z4874 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,Z5681,Z1977,Z1977⟩,⟨(R u62 Z2783 62),(R Z6898 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z466 u26 26),Z4062,Z7701,(R Z466 u26 26)⟩,⟨Z1368,Z5007,Z1368,Z1368⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨Z3018,(R Z7020 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z702 u94 94),Z4478,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1654 u94 94),(R (R Z5291 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2334,Z6720,Z2334,Z2334⟩,⟨Z3375,(R (R Z7156 u74 74) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7364,(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z4771 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,Z5593,Z1833,Z1833⟩,⟨Z2635,(R Z6829 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),Z3854,Z7536,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z4922,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5710 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6924,Z2825,Z2825⟩⟩,⟨⟨Z545,(R (R Z4118 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),Z545⟩,⟨Z1393,(R Z5039 u112 112),Z1393,Z1393⟩,⟨Z2236,(R Z5841 u112 112),Z2236,Z2236⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7043 u28 28) u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4560,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5431,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),(R Z6741 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,Z7193,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3677,Z7420,(R u20 Z160 20)⟩,⟨Z1023,(R (R (R Z4819 u76 76) u93 93) u112 112),Z1023,Z1023⟩,⟨Z1873,(R Z5618 u112 112),Z1873,Z1873⟩,⟨Z2668,Z6853,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),Z3879,(R Z7586 u116 116),(R u7 Z336 7)⟩,⟨Z1206,Z4964,Z1206,Z1206⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6950,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z602,Z4328,(R Z7792 u116 116),Z602⟩,⟨(R u62 Z1520 62),(R (R Z5228 u93 93) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2252,(R (R Z5868 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u62 Z3191 62),(R Z7070 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z777,(R (R Z4620 u63 63) u127 127),Z777,Z777⟩,⟨Z1743,(R (R Z5463 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2423,Z6760,Z2423,Z2423⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7294,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4692 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R (R Z5502 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2541 121),Z6787,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z263,Z3754,Z7461,Z263⟩,⟨Z1101,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1101,Z1101⟩,⟨(R u104 Z1953 104),Z5658,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u117 Z2748 117),(R Z6885 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4026 u76 76),Z7627,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z4991,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,(R (R Z5778 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u57 Z2947 57),Z6983,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4392 u93 93),Z663,Z663⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5261 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2292 u76 76),Z6517,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3333,(R Z7119 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7323,(R u65 Z34 65)⟩,⟨Z917,(R Z4736 u76 76),Z917,Z917⟩,⟨Z1814,(R Z5557 u93 93),Z1814,Z1814⟩,⟨Z2605,Z6809,Z2605,Z2605⟩⟩,⟨⟨Z297,Z3822,Z7498,Z297⟩,⟨(R u7 Z1135 7),(R (R Z4884 u76 76) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5693,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6902,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z515,Z4076,(R Z7710 u116 116),Z515⟩,⟨Z1373,(R Z5014 u112 112),Z1373,Z1373⟩,⟨Z2219,(R (R Z5815 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u57 Z3033 57),(R Z7025 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4488 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5296 u112 112),Z1659,Z1659⟩,⟨(R Z2344 u125 125),Z6727,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R (R Z7170 u74 74) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7375 u116 116),Z88⟩,⟨(R u20 Z974 20),(R Z4778 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1845 104),Z5599,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2655,Z6836,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R Z7562 u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z4926,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2068 104),(R (R Z5716 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2851 u53 53) u63 63),Z6929,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z551,(R Z4200 u93 93),(R (R Z7757 u28 28) u116 116),Z551⟩,⟨(R u90 Z1433 90),(R (R Z5050 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2240,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2240,Z2240⟩,⟨Z3116,(R Z7050 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R (R Z5442 u63 63) u127 127),Z1714,Z1714⟩,⟨(R u126 Z2382 126),(R (R Z6746 u74 74) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3712,(R Z7434 u28 28),(R Z189 u76 76)⟩,⟨(R Z1049 u53 53),(R Z4828 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z5632 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2672,Z6859,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z342 7),Z3899,(R Z7591 u28 28),(R u7 Z342 7)⟩,⟨Z1222,(R Z4968 u93 93),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2907 104),Z6960,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z621,Z4338,(R Z7813 u116 116),Z621⟩,⟨Z1556,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1556,Z1556⟩,⟨Z2256,Z6055,Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R Z7074 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z798,Z4642,Z798,Z798⟩,⟨Z1750,Z5471,Z1750,Z1750⟩,⟨Z2440,Z6766,Z2440,Z2440⟩,⟨Z3471,(R Z7249 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7261,(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4656 u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1755,(R (R Z5480 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R Z2452 u112 112) u127 127),Z6773,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨Z194,Z3719,(R Z7442 u116 116),Z194⟩,⟨Z1076,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5638,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,Z6866,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3996 u76 76) u93 93),Z7598,(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2126 121),Z5759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2920 104),Z6968,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z632,Z4352,(R Z7830 u116 116),Z632⟩,⟨Z1585,Z5241,Z1585,Z1585⟩,⟨Z2261,(R Z6127 u74 74),Z2261,Z2261⟩,⟨(R u126 Z3303 126),(R Z7081 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,Z7300,(R u65 Z23 65)⟩,⟨Z859,(R (R Z4707 u63 63) u127 127),Z859,Z859⟩,⟨Z1789,(R Z5510 u93 93),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6794,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z272,Z3762,(R Z7472 u116 116),Z272⟩,⟨Z1114,(R Z4865 u76 76),Z1114,Z1114⟩,⟨(R u104 Z1961 104),(R Z5665 u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2764 117),(R Z6890 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z444,(R Z4038 u76 76),(R (R Z7650 u28 28) u116 116),Z444⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z4997,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5787 u63 63) u127 127),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z677,Z4422,Z677,Z677⟩,⟨Z1640,(R (R Z5267 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2316,(R Z6713 u74 74),Z2316,Z2316⟩,⟨Z3351,(R (R Z7134 u28 28) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7332,(R u1 Z42 1)⟩,⟨Z928,(R Z4742 u76 76),Z928,Z928⟩,⟨Z1820,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1820,Z1820⟩,⟨(R (R Z2612 u116 116) u122 122),Z6817,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3828,(R Z7512 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z4891 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5700,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6915 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z532,(R Z4096 u112 112),(R Z7728 u116 116),Z532⟩,⟨Z1381,Z5027,Z1381,Z1381⟩,⟨Z2224,(R (R Z5827 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u121 Z3058 121),(R Z7036 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4523,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2351 62),(R Z6733 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,Z7400,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z983 20),(R Z4803 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1853,(R (R Z5607 u63 63) u127 127),Z1853,Z1853⟩,⟨(R Z2660 u116 116),(R Z6844 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3868,Z7575,(R u71 Z329 71)⟩,⟨(R u20 Z1189 20),Z4931,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R u104 Z2078 104) u112 112),(R (R Z5731 u63 63) u127 127),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z2858,(R Z6936 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z561,(R (R Z4250 u63 63) u127 127),Z7773,Z561⟩,⟨Z1471,Z5210,Z1471,Z1471⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7059 u74 74),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z758,Z4598,Z758,Z758⟩,⟨Z1729,Z5448,Z1729,Z1729⟩,⟨(R Z2396 u112 112),Z6752,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3445,Z7223,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3515,(R Z7270 u116 116),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5489 u112 112),Z1759,Z1759⟩,⟨(R Z2477 u64 64),Z6779,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,(R Z7447 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,(R (R Z4842 u76 76) u112 112),Z1086,Z1086⟩,⟨Z1943,Z5650,Z1943,Z1943⟩,⟨(R u20 Z2681 20),Z6871,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4010 u76 76),(R Z7603 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1234 u84 84),Z4983,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2145,(R Z5769 u112 112),Z2145,Z2145⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4364,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5246 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2270,(R Z6409 u28 28),Z2270,Z2270⟩,⟨Z3319,(R Z7096 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7307,(R u65 Z27 65)⟩,⟨Z897,(R (R Z4727 u63 63) u127 127),Z897,Z897⟩,⟨Z1794,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1794,Z1794⟩,⟨Z2576,Z6799,Z2576,Z2576⟩⟩,⟨⟨Z290,Z3778,(R Z7486 u116 116),Z290⟩,⟨(R Z1123 u94 94),(R Z4870 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1966 104),(R Z5673 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6894 u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z462,(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7688 u28 28),Z462⟩,⟨(R Z1363 u28 28),Z5002,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R Z5799 u112 112),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7010,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z693,(R (R Z4467 u63 63) u127 127),Z693,Z693⟩,⟨Z1651,(R (R Z5276 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2325,Z6717,Z2325,Z2325⟩,⟨Z3359,(R (R Z7143 u74 74) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7341 u116 116),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z4748 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,Z5588,Z1827,Z1827⟩,⟨Z2623,Z6823,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),Z3833,(R Z7522 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z4901 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),Z6921,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4112,(R Z7738 u28 28),(R Z541 u76 76)⟩,⟨Z1389,(R (R Z5035 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2230,(R (R Z5837 u63 63) u127 127),Z2230,Z2230⟩,⟨Z3071,(R Z7040 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4551 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2360 62),(R (R Z6738 u28 28) u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3420,Z7189,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z7414,Z141⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4813 u76 76) u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u104 Z1862 104),Z5614,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2664 u116 116),Z6849,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3876,Z7581,(R u71 Z333 71)⟩,⟨(R u20 Z1199 20),(R (R Z4936 u63 63) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R (R Z5737 u63 63) u112 112) u127 127),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z2878,Z6942,Z2878,Z2878⟩⟩,⟨⟨(R Z571 u28 28),Z4318,(R Z7780 u116 116),(R Z571 u28 28)⟩,⟨(R u62 Z1510 62),(R Z5222 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2249,(R (R Z5862 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u62 Z3182 62),(R (R Z7066 u74 74) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨Z1739,(R Z5457 u112 112),Z1739,Z1739⟩,⟨Z2405,Z6756,Z2405,Z2405⟩,⟨Z3451,Z7235,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R Z7288 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z6784,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,Z7457,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1098,(R (R Z4852 u76 76) u112 112),Z1098,Z1098⟩,⟨(R Z1950 u40 40),Z5655,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u20 Z2685 20),(R Z6881 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4018 u76 76),Z7614,(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4988,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2159,Z5774,Z2159,Z2159⟩,⟨(R u57 Z2943 57),Z6976,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z653,(R (R Z4368 u63 63) u127 127),Z653,Z653⟩,⟨Z1614,Z5255,Z1614,Z1614⟩,⟨(R Z2289 u112 112),(R Z6495 u28 28),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3326,(R Z7103 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7318 u116 116),(R u65 Z31 65)⟩,⟨Z909,(R (R Z4731 u63 63) u127 127),Z909,Z909⟩,⟨Z1805,(R (R Z5544 u93 93) u112 112),Z1805,Z1805⟩,⟨Z2585,Z6806,Z2585,Z2585⟩⟩,⟨⟨Z294,Z3787,(R Z7491 u28 28),Z294⟩,⟨(R Z1128 u94 94),(R (R (R Z4875 u63 63) u76 76) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),(R (R Z6899 u74 74) u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z493,Z4064,Z7702,Z493⟩,⟨Z1369,Z5010,Z1369,Z1369⟩,⟨Z2213,(R (R Z5806 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z7021,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4480,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1655 u94 94),(R Z5292 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2336,Z6722,Z2336,Z2336⟩,⟨Z3376,(R (R Z7161 u74 74) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7367,(R u65 Z68 65)⟩,⟨Z969,(R Z4773 u76 76),Z969,Z969⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨Z2637,Z6830,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R Z7537 u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z4923 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2057 104),Z5712,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2848 u53 53),Z6925,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z547,(R (R Z4119 u63 63) u127 127),(R Z7751 u28 28),Z547⟩,⟨(R u90 Z1421 90),(R Z5040 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2237,(R (R (R Z5842 u63 63) u112 112) u127 127),Z2237,Z2237⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7044 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4564 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z5433,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),(R Z6742 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,Z7198,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3707,(R Z7421 u116 116),(R u20 Z161 20)⟩,⟨Z1028,(R (R Z4824 u76 76) u93 93),Z1028,Z1028⟩,⟨Z1893,(R (R Z5624 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2669,(R Z6854 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),Z3881,(R Z7588 u28 28),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z4965 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2900 u64 64),Z6953,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z605,Z4330,(R Z7794 u116 116),Z605⟩,⟨Z1553,(R Z5229 u93 93),Z1553,Z1553⟩,⟨Z2253,(R (R Z5872 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u62 Z3192 62),(R Z7071 u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z779,(R Z4624 u112 112),Z779,Z779⟩,⟨Z1744,Z5464,Z1744,Z1744⟩,⟨(R Z2425 u63 63),Z6761,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3458,Z7245,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7295,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4700,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5506,Z1771,Z1771⟩,⟨(R u121 Z2542 121),Z6789,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3756,(R Z7466 u116 116),Z267⟩,⟨Z1102,(R Z4859 u76 76),Z1102,Z1102⟩,⟨(R u104 Z1954 104),Z5660,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2755 117),(R Z6886 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4027 u76 76),(R Z7628 u116 116),(R u65 Z428 65)⟩,⟨(R u90 Z1316 90),Z4992,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2173,Z5780,Z2173,Z2173⟩,⟨(R u57 Z2948 57),Z6986,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z667,(R Z4412 u93 93),Z667,Z667⟩,⟨(R (R Z1632 u28 28) u64 64),Z5262,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6519,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3335,(R Z7124 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7325,(R u1 Z36 1)⟩,⟨(R u20 Z918 20),(R (R Z4737 u76 76) u93 93),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1815,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1815,Z1815⟩,⟨(R (R Z2607 u116 116) u122 122),Z6811,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z298,Z3823,(R Z7499 u116 116),Z298⟩,⟨(R u7 Z1137 7),(R (R Z4886 u76 76) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5695,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z6903,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z517,Z4080,Z7714,Z517⟩,⟨Z1374,Z5018,Z1374,Z1374⟩,⟨Z2220,(R (R Z5816 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4492,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2345 u125 125),Z6728,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,(R (R Z7172 u74 74) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R Z7381 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R Z4781 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1846,(R Z5601 u112 112),Z1846,Z1846⟩,⟨Z2656,(R Z6837 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z3862,Z7567,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z4927,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2069 104),(R Z5718 u112 112),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u117 Z2852 117),(R Z6930 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z553,Z4208,(R Z7763 u28 28),Z553⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5055 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2241,(R Z5850 u112 112),Z2241,Z2241⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7051 u74 74) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4586 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,Z5444,Z1720,Z1720⟩,⟨(R u126 Z2384 126),Z6748,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3437,Z7216,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3713,Z7435,(R Z190 u84 84)⟩,⟨(R u117 Z1053 117),(R Z4829 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1902,(R Z5633 u112 112),Z1902,Z1902⟩,⟨(R u20 Z2673 20),Z6860,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3973 u76 76),(R Z7593 u28 28),(R u71 Z361 71)⟩,⟨Z1223,(R Z4969 u93 93),Z1223,Z1223⟩,⟨(R u121 Z2119 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,(R Z6961 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z623,Z4340,(R Z7815 u116 116),Z623⟩,⟨Z1558,Z5235,Z1558,Z1558⟩,⟨Z2257,Z6059,Z2257,Z2257⟩,⟨(R u126 Z3202 126),(R Z7075 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4646 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1751,(R (R Z5472 u63 63) u127 127),Z1751,Z1751⟩,⟨(R (R Z2448 u112 112) u127 127),Z6767,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3472,(R Z7253 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3509,Z7262,(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4666 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨(R Z2453 u127 127),Z6775,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R Z7444 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4839 u76 76),Z1077,Z1077⟩,⟨Z1919,Z5640,Z1919,Z1919⟩,⟨Z2678,(R Z6867 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z366 71),(R Z4002 u76 76),Z7599,(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),Z4979,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2128 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2924 104),(R Z6969 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z638,Z4359,(R Z7838 u116 116),Z638⟩,⟨(R Z1600 u93 93),Z5242,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2262,Z6305,Z2262,Z2262⟩,⟨(R u126 Z3305 126),(R Z7084 u74 74),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,Z7303,(R u65 Z24 65)⟩,⟨Z864,(R (R Z4708 u63 63) u127 127),Z864,Z864⟩,⟨Z1790,(R Z5515 u93 93),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6795,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z287,Z3763,Z7483,Z287⟩,⟨Z1115,(R Z4866 u76 76),Z1115,Z1115⟩,⟨(R u104 Z1962 104),Z5666,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6891 u28 28) u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z453,(R Z4042 u76 76),Z7659,Z453⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z4999,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z5788 u63 63) u127 127),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,Z4434,Z680,Z680⟩,⟨Z1642,(R Z5270 u112 112),Z1642,Z1642⟩,⟨Z2318,Z6714,Z2318,Z2318⟩,⟨Z3352,(R (R (R Z7135 u28 28) u74 74) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7333 u28 28),(R u1 Z43 1)⟩,⟨Z943,(R (R Z4744 u76 76) u112 112),Z943,Z943⟩,⟨Z1821,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1821,Z1821⟩,⟨Z2613,Z6818,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3829,Z7513,(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5701 u63 63) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2809 126),Z6918,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z535,Z4100,(R Z7730 u116 116),Z535⟩,⟨Z1384,(R (R Z5028 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2225,Z5830,Z2225,Z2225⟩,⟨(R u121 Z3059 121),(R Z7037 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4524,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5310,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2354 62),(R Z6734 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R Z7178 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3666,(R Z7409 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z986 20),(R Z4804 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1855 104),Z5608,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2661 u116 116),(R Z6845 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3873,(R Z7576 u116 116),(R u71 Z330 71)⟩,⟨(R u20 Z1193 20),Z4932,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u104 Z2079 104),(R Z5732 u112 112),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u117 Z2863 117),Z6937,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z564,(R (R Z4251 u63 63) u127 127),(R Z7774 u116 116),Z564⟩,⟨Z1472,(R Z5215 u112 112),Z1472,Z1472⟩,⟨Z2246,(R (R Z5856 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7060 u74 74),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z765,Z4600,Z765,Z765⟩,⟨Z1734,Z5451,Z1734,Z1734⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3446,Z7224,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7275,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4674,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z5491 u112 112),Z1760,Z1760⟩,⟨(R (R Z2478 u40 40) u64 64),Z6780,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R Z7449 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z4847 u76 76),Z1088,Z1088⟩,⟨(R Z1945 u40 40),(R (R Z5651 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u20 Z2682 20),(R Z6872 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4012 u76 76),Z7605,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1235,(R Z4984 u112 112),Z1235,Z1235⟩,⟨Z2151,(R Z5771 u112 112),Z2151,Z2151⟩,⟨(R u57 Z2940 57),Z6973,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4365 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1604 u127 127),Z5247,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2271,(R Z6411 u28 28),Z2271,Z2271⟩,⟨Z3320,(R (R Z7097 u28 28) u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7308,(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R (R Z4728 u63 63) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1796,(R Z5532 u93 93),Z1796,Z1796⟩,⟨Z2581,Z6802,Z2581,Z2581⟩⟩,⟨⟨Z291,Z3780,(R Z7488 u116 116),Z291⟩,⟨(R Z1124 u94 94),(R Z4871 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6895 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7693 u28 28),(R Z464 u26 26)⟩,⟨(R Z1364 u28 28),(R Z5005 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R Z5800 u112 112),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7016,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4468 u63 63) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1652,Z5283,Z1652,Z1652⟩,⟨Z2330,Z6718,Z2330,Z2330⟩,⟨Z3372,(R (R Z7150 u74 74) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7359 u28 28),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4749 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,Z5589,Z1828,Z1828⟩,⟨Z2632,Z6825,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R (R Z7529 u28 28) u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5708,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),(R Z6922 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4114,(R (R Z7739 u28 28) u116 116),(R Z543 u76 76)⟩,⟨Z1390,(R Z5036 u112 112),Z1390,Z1390⟩,⟨Z2233,(R Z5838 u112 112),Z2233,Z2233⟩,⟨(R Z3092 u64 64),(R Z7041 u74 74),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4552 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z5429 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2362 62),(R Z6739 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,Z7191,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3672,Z7416,(R u20 Z155 20)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4814 u76 76) u93 93),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1868 u116 116),Z5615,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2665,Z6850,Z2665,Z2665⟩⟩,⟨⟨Z334,Z3877,Z7584,Z334⟩,⟨(R u20 Z1200 20),(R Z4952 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨Z2885,(R Z6944 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R Z572 u28 28),Z4324,(R Z7785 u116 116),(R Z572 u28 28)⟩,⟨(R u62 Z1515 62),(R Z5224 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2250,Z5866,Z2250,Z2250⟩,⟨(R u62 Z3183 62),(R Z7067 u74 74),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z774,(R (R Z4618 u63 63) u127 127),Z774,Z774⟩,⟨Z1740,Z5458,Z1740,Z1740⟩,⟨Z2406,Z6757,Z2406,Z2406⟩,⟨Z3452,Z7239,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R Z7290 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z4690 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z5497,Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z6785,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3750,Z7458,Z247⟩,⟨Z1099,(R Z4853 u76 76),Z1099,Z1099⟩,⟨(R u104 Z1951 104),(R Z5656 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u20 Z2686 20),(R Z6883 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4022 u76 76) u112 112),Z7615,(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4989,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2162,Z5776,Z2162,Z2162⟩,⟨(R u57 Z2945 57),Z6979,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z654,(R Z4372 u93 93),Z654,Z654⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5257 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6497,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3327,(R (R Z7105 u74 74) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7320,(R u65 Z32 65)⟩,⟨(R u90 Z910 90),(R (R Z4732 u63 63) u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1808,(R Z5549 u93 93),Z1808,Z1808⟩,⟨Z2586,Z6807,Z2586,Z2586⟩⟩,⟨⟨Z295,Z3789,Z7492,Z295⟩,⟨Z1129,(R (R (R Z4882 u63 63) u76 76) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z5691 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),(R Z6900 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z503,(R Z4068 u93 93),(R Z7703 u116 116),Z503⟩,⟨Z1370,(R (R Z5011 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2216,(R (R Z5810 u63 63) u127 127),Z2216,Z2216⟩,⟨(R u57 Z3021 57),Z7023,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4484,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1656 u94 94),(R Z5293 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,⟨Z3378,(R Z7167 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7368 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R Z4774 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1838,(R (R Z5597 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2651,Z6832,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z3859,(R Z7544 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z4924,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2059 104),Z5714,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2849 u53 53) u63 63),Z6926,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z548,(R (R Z4120 u63 63) u127 127),(R (R Z7752 u28 28) u116 116),Z548⟩,⟨(R u90 Z1424 90),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2238,(R Z5844 u112 112),Z2238,Z2238⟩,⟨Z3104,(R Z7046 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z742 71),Z4568,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z5437,Z1706,Z1706⟩,⟨(R u62 Z2368 62),(R Z6744 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3428,Z7199,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z163,Z3708,Z7425,Z163⟩,⟨Z1044,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z1044,Z1044⟩,⟨(R Z1894 u53 53),(R Z5625 u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u20 Z2670 20),Z6856,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3895 u76 76),(R Z7589 u28 28),(R u7 Z339 7)⟩,⟨Z1212,(R Z4966 u93 93),Z1212,Z1212⟩,⟨(R u121 Z2112 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z6957 u116 116),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z609,Z4332,Z7799,Z609⟩,⟨Z1554,(R Z5230 u93 93),Z1554,Z1554⟩,⟨Z2254,Z6043,Z2254,Z2254⟩,⟨(R u62 Z3193 62),(R (R Z7072 u28 28) u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z780,Z4628,Z780,Z780⟩,⟨Z1746,(R Z5466 u112 112),Z1746,Z1746⟩,⟨(R Z2427 u63 63),(R Z6762 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,(R Z7246 u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R Z7297 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R (R Z5507 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6790,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z268,Z3758,Z7468,Z268⟩,⟨Z1103,(R (R Z4861 u76 76) u112 112),Z1103,Z1103⟩,⟨Z1955,(R (R Z5662 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u117 Z2757 117),(R Z6887 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4028 u76 76),(R Z7630 u116 116),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4993,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5781,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2955 121),Z6989,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z669,(R (R (R Z4418 u63 63) u93 93) u127 127),Z669,Z669⟩,⟨Z1637,Z5263,Z1637,Z1637⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6527 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3337,(R (R Z7126 u74 74) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7326,(R u1 Z37 1)⟩,⟨(R u20 Z919 20),(R Z4738 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1816,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1816,Z1816⟩,⟨(R (R Z2608 u116 116) u122 122),Z6814,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3824,Z7501,(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R Z4887 u76 76) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5696,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6905,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z518,Z4082,Z7715,Z518⟩,⟨Z1375,Z5019,Z1375,Z1375⟩,⟨Z2221,(R Z5817 u112 112),Z2221,Z2221⟩,⟨(R u121 Z3046 121),(R Z7032 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4496,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2346 u125 125),(R Z6729 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7173,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,Z7392,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),(R Z4782 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1848,Z5602,Z1848,Z1848⟩,⟨Z2657,(R Z6839 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R Z7568 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z4928,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2072 104),Z5723,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2854 117),Z6931,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z555,Z4211,(R (R Z7764 u28 28) u116 116),Z555⟩,⟨Z1461,(R (R Z5056 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2242,(R (R (R Z5851 u63 63) u112 112) u127 127),Z2242,Z2242⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7055 u74 74),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4587 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R u126 Z2391 126),Z6749,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,(R Z7217 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3715,Z7437,(R (R Z191 u76 76) u84 84)⟩,⟨(R u117 Z1056 117),(R Z4832 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R Z5635 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2674,(R Z6861 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),(R Z3976 u76 76),(R Z7594 u28 28),(R u71 Z362 71)⟩,⟨Z1224,(R Z4973 u93 93),Z1224,Z1224⟩,⟨(R u121 Z2121 121),(R Z5754 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2912 104),Z6962,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z625,(R Z4342 u112 112),(R Z7817 u116 116),Z625⟩,⟨Z1564,Z5236,Z1564,Z1564⟩,⟨Z2258,Z6077,Z2258,Z2258⟩,⟨(R u126 Z3207 126),(R Z7078 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4647 u63 63) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1752,(R Z5474 u112 112),Z1752,Z1752⟩,⟨(R Z2449 u112 112),Z6768,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3500,(R Z7254 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R Z7263 u116 116),(R u1 Z7 1)⟩,⟨Z811,(R (R (R Z4670 u63 63) u112 112) u127 127),Z811,Z811⟩,⟨Z1757,(R (R Z5487 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2461,Z6776,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3725,(R Z7445 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z4840 u76 76),Z1079,Z1079⟩,⟨Z1924,(R (R Z5642 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u20 Z2679 20),Z6868,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4004 u76 76),Z7601,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1232,Z4980,Z1232,Z1232⟩,⟨Z2131,(R (R Z5767 u63 63) u127 127),Z2131,Z2131⟩,⟨(R Z2926 u116 116),Z6970,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z646 u93 93),Z4360,(R Z7849 u116 116),(R Z646 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5244,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2264,Z6307,Z2264,Z2264⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7086 u74 74),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7304,(R u65 Z25 65)⟩,⟨(R u20 Z877 20),Z4724,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1791,(R Z5519 u93 93),Z1791,Z1791⟩,⟨Z2560,(R Z6796 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z288,Z3775,(R Z7484 u116 116),Z288⟩,⟨Z1118,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1118,Z1118⟩,⟨(R u104 Z1963 104),Z5670,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6892 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z455,(R (R (R Z4045 u63 63) u76 76) u127 127),(R Z7671 u116 116),Z455⟩,⟨Z1341,Z5000,Z1341,Z1341⟩,⟨Z2189,(R (R Z5795 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2963 121),(R Z7007 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z682,Z4440,Z682,Z682⟩,⟨Z1649,Z5274,Z1649,Z1649⟩,⟨Z2320,Z6715,Z2320,Z2320⟩,⟨Z3353,(R Z7141 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7334,(R u1 Z44 1)⟩,⟨Z958,(R Z4745 u76 76),Z958,Z958⟩,⟨Z1822,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1822,Z1822⟩,⟨Z2619,Z6820,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z309 7),Z3830,Z7518,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z4895 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5705,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2812 126),Z6919,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z538,Z4102,(R Z7734 u28 28),Z538⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨Z2226,(R (R Z5831 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u121 Z3060 121),(R Z7038 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4528 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5311 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2356 62),(R Z6735 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3668,Z7412,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),(R Z4807 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1857 104),(R Z5610 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2662 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3874,(R Z7578 u28 28),(R u71 Z331 71)⟩,⟨(R u20 Z1195 20),Z4934,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5733 u112 112),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u117 Z2864 117),Z6938,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4252 u63 63) u127 127),Z7778,(R Z569 u28 28)⟩,⟨(R u62 Z1504 62),Z5220,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2247,Z5860,Z2247,Z2247⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7061 u74 74),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z770,Z4602,Z770,Z770⟩,⟨Z1735,(R (R Z5453 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2402,(R Z6754 u28 28),Z2402,Z2402⟩,⟨Z3447,(R Z7225 u116 116),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R Z7276 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4676,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,(R Z5492 u112 112),Z1761,Z1761⟩,⟨(R (R Z2480 u40 40) u64 64),Z6782,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R Z7450 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1090,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1090,Z1090⟩,⟨(R Z1948 u40 40),(R (R Z5652 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2683,Z6878,Z2683,Z2683⟩⟩,⟨⟨Z387,(R Z4014 u76 76),Z7608,Z387⟩,⟨(R u57 Z1248 57),Z4985,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,(R Z5772 u112 112),Z2154,Z2154⟩,⟨(R u57 Z2941 57),Z6974,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4366 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5251 u112 112),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2276,(R Z6443 u116 116),Z2276,Z2276⟩,⟨Z3321,(R Z7098 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7309,(R u65 Z29 65)⟩,⟨(R u90 Z907 90),(R (R Z4729 u63 63) u127 127),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1797,(R (R Z5535 u93 93) u112 112),Z1797,Z1797⟩,⟨Z2582,Z6803,Z2582,Z2582⟩⟩,⟨⟨Z292,Z3782,Z7489,Z292⟩,⟨(R Z1126 u94 94),(R Z4873 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,(R (R Z5679 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2772,(R Z6897 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R Z465 u26 26),Z4056,(R (R Z7695 u28 28) u116 116),(R Z465 u26 26)⟩,⟨(R Z1365 u28 28),Z5006,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R (R (R Z5801 u63 63) u112 112) u127 127),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7019,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4473,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1653 u94 94),(R (R Z5284 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2332,Z6719,Z2332,Z2332⟩,⟨Z3373,(R Z7154 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R (R Z7360 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1832,(R Z5591 u112 112),Z1832,Z1832⟩,⟨Z2634,Z6826,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),Z3840,Z7535,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5709,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4117 u63 63) u127 127),(R Z7741 u28 28),(R Z544 u76 76)⟩,⟨Z1391,(R Z5037 u112 112),Z1391,Z1391⟩,⟨Z2234,(R Z5840 u112 112),Z2234,Z2234⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7042 u74 74),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4556,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2364 62),(R Z6740 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3424,(R Z7192 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3675,Z7419,(R u20 Z158 20)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4816 u76 76) u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1871,(R (R Z5616 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2667,Z6852,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),Z3878,Z7585,(R u7 Z335 7)⟩,⟨(R u20 Z1201 20),Z4961,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u57 Z2086 57),Z5740,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,Z6948,Z2891,Z2891⟩⟩,⟨⟨Z599,Z4327,Z7791,Z599⟩,⟨(R u62 Z1516 62),(R Z5225 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2251,(R (R Z5867 u63 63) u127 127),Z2251,Z2251⟩,⟨(R u62 Z3189 62),(R Z7069 u74 74),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z776,(R (R Z4619 u63 63) u127 127),Z776,Z776⟩,⟨Z1741,Z5462,Z1741,Z1741⟩,⟨Z2408,Z6758,Z2408,Z2408⟩,⟨Z3454,Z7241,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R Z7292 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z4691 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R Z5498 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6786,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z261,Z3752,(R Z7459 u116 116),Z261⟩,⟨Z1100,(R Z4857 u76 76),Z1100,Z1100⟩,⟨(R u104 Z1952 104),Z5657,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2746 117),(R Z6884 u74 74),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4024 u76 76) u112 112),(R Z7616 u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z4990 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5777,Z2164,Z2164⟩,⟨(R u57 Z2946 57),(R Z6980 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,(R Z4376 u93 93),Z657,Z657⟩,⟨(R (R Z1629 u28 28) u64 64),Z5258,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6499,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3328,(R Z7107 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7322 u28 28),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z4734 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1813,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1813,Z1813⟩,⟨Z2596,(R Z6808 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z296,Z3818,Z7497,Z296⟩,⟨(R u7 Z1132 7),(R (R Z4883 u76 76) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5692 u63 63) u112 112) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z6901,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z514,Z4072,Z7708,Z514⟩,⟨Z1372,Z5012,Z1372,Z1372⟩,⟨Z2217,Z5814,Z2217,Z2217⟩,⟨(R u57 Z3022 57),Z7024,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,(R Z4486 u112 112),Z705,Z705⟩,⟨(R Z1658 u94 94),(R Z5295 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2342 u125 125),Z6725,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R (R Z7168 u74 74) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3647,Z7370,(R Z87 u74 74)⟩,⟨(R u20 Z973 20),(R (R Z4777 u76 76) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1844 u40 40),Z5598,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2652,Z6835,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z3860,Z7561,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z4925,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2062 104),Z5715,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2850 u63 63),Z6928,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z550,(R Z4199 u93 93),(R Z7753 u28 28),Z550⟩,⟨Z1427,(R (R Z5046 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2239,(R Z5845 u112 112),Z2239,Z2239⟩,⟨Z3107,(R Z7049 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z745 71),Z4570,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u126 Z2380 126),(R Z6745 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7200 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3710,Z7431,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1046 u53 53),(R Z4826 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),(R (R Z5631 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2671,Z6857,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z340 7),Z3898,(R Z7590 u28 28),(R u7 Z340 7)⟩,⟨Z1217,(R Z4967 u93 93),Z1217,Z1217⟩,⟨(R u121 Z2115 121),Z5750,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6959,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z620,Z4334,(R Z7801 u116 116),Z620⟩,⟨Z1555,(R Z5233 u93 93),Z1555,Z1555⟩,⟨Z2255,Z6051,Z2255,Z2255⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7073 u74 74),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z787,Z4640,Z787,Z787⟩,⟨Z1749,Z5468,Z1749,Z1749⟩,⟨Z2438,Z6764,Z2438,Z2438⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7298,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5508 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2547 121),(R Z6791 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3759,Z7470,Z269⟩,⟨Z1105,(R Z4862 u76 76),Z1105,Z1105⟩,⟨Z1956,Z5663,Z1956,Z1956⟩,⟨(R u117 Z2758 117),(R Z6888 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4030 u76 76),Z7634,(R u65 Z431 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z4995 u112 112),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z5782 u63 63) u127 127),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2956 121),(R Z6990 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z675,(R (R (R Z4419 u63 63) u93 93) u127 127),Z675,Z675⟩,⟨Z1638,Z5265,Z1638,Z1638⟩,⟨Z2295,(R Z6533 u28 28),Z2295,Z2295⟩,⟨Z3339,(R (R Z7128 u28 28) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7329,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),(R Z4739 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1817,(R (R Z5570 u93 93) u112 112),Z1817,Z1817⟩,⟨(R (R Z2610 u116 116) u122 122),Z6815,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3825,Z7503,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5697 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6911,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z519,Z4090,(R Z7716 u116 116),Z519⟩,⟨Z1376,(R (R Z5020 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2222,(R Z5821 u112 112),Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R Z7034 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4510 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2347 u125 125),(R Z6731 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7174,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R Z7393 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1849 104),Z5603,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2658,(R Z6840 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3864,Z7569,(R u71 Z327 71)⟩,⟨Z1182,Z4929,Z1182,Z1182⟩,⟨(R u104 Z2075 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u117 Z2855 117),Z6933,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z557,Z4215,Z7769,Z557⟩,⟨Z1469,(R Z5208 u93 93),Z1469,Z1469⟩,⟨Z2243,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2243,Z2243⟩,⟨(R Z3120 u122 122),(R Z7056 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z751 71),Z4592,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5446,Z1724,Z1724⟩,⟨(R u126 Z2393 126),Z6750,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7218,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3716,Z7440,(R (R Z192 u76 76) u84 84)⟩,⟨(R u117 Z1062 117),(R Z4833 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),(R Z5636 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u20 Z2675 20),Z6863,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3984 u76 76),(R (R Z7595 u28 28) u116 116),(R u71 Z363 71)⟩,⟨Z1228,(R Z4974 u93 93),Z1228,Z1228⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2913,Z6964,Z2913,Z2913⟩⟩,⟨⟨Z626,(R Z4344 u112 112),Z7827,Z626⟩,⟨Z1574,Z5237,Z1574,Z1574⟩,⟨Z2259,Z6079,Z2259,Z2259⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7079 u74 74),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4648 u63 63) u127 127),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1753,Z5475,Z1753,Z1753⟩,⟨(R (R Z2450 u112 112) u127 127),Z6770,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3501,(R (R Z7255 u28 28) u116 116),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40374 ok40374)
