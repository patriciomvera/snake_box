import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136352327852096) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1080973870188331080) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 999900281742016524) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856913489) (lf 972881980096708670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1138699) (lf 136351522717724) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 114359276273686) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132620) (lf 936830093333495828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260681)) (node (node (lf 14161191059) (lf 1035940076561678412) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 7969669054559328321544) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540282755513507862) (lf 972862188887408666) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3547567)) (node (node (lf 18143888236557) (lf 8855473083357955145782) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 855758702970912776) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397715736690848) (lf 8191210146121038413866) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 864785690750451723))) (node (node (node (lf 1597573) (lf 112157300195339) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1080990368634110054) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 972854492306014220) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153054011731607728) (lf 7969930297422576746566) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95118293082253) (lf 1035944472997576732) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 111063425695806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 101165136936982) (lf 16040730831) (lf 16040730831)) (lf 3227925)) (node (node (lf 12147990677) (lf 125359359426656) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 7305631303900850290696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005339) (lf 972865487422292000) (lf 14967005339) (lf 14967005339)) (lf 3490125)) (node (node (lf 8117414157133615939724) (lf 14228111418) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13356277955) (lf 909801898499457032) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 891809490222497840) (lf 61029942616103) (lf 61029942616103)) (lf 123157382692871))) (node (node (node (lf 2483134469) (lf 9060728918) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8855473106447699329120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819716) (lf 720657311219318804) (lf 972891882211819716) (lf 972891882211819716)) (lf 136905708208312)) (node (node (lf 1302663) (lf 1117004869317263404) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 5682227753418909384712) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595529) (lf 7305649328194964455450) (lf 132505178595529) (lf 132505178595529)) (lf 3490077)) (node (node (lf 12282224791) (lf 136355549446256) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 8781397851398063046664) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 8781415882289246978086) (lf 14832803997) (lf 14832803997)) (lf 3457387)) (node (node (lf 12819112095) (lf 1117004870659440704) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 6125012663782550487052) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 999906881764573252) (lf 61030076604459) (lf 61030076604459)) (lf 864791188308672523))) (node (node (node (lf 319495) (lf 15301959806) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 1080990362862747750) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495237412451287052) (lf 1071957876316946452) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17249018049)) (node (node (lf 5436219409) (lf 116561118920768) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 7231790284410349322248) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 999900282681540634) (lf 14295916691) (lf 14295916691)) (lf 3506477)) (node (node (lf 828750302433935496) (lf 1116998272918487094) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864795044384964764) (lf 792708308187611144) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025212113) (lf 972868785957175334) (lf 123710025212113) (lf 123710025212113)) (lf 3441023)) (node (node (lf 12953329823) (lf 1026932878648901704) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 828755799320117260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574823) (lf 999917876880851032) (lf 69826572574823) (lf 69826572574823)) (lf 131948912001035)))) (node (node (node (node (lf 548871) (lf 918844284475113544) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 1117015866581188684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 7453340366678639755276) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662138960) (lf 7674737355146901635140) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 614411) (lf 864776894657544220) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 114359947362336) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 828747003898052630) (lf 5436465227) (lf 5436465227)) (lf 3195149)) (node (node (lf 12013756563) (lf 123159530864736) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 6272586614173472079880) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904298930389) (lf 828759099197227040) (lf 136904298930389) (lf 136904298930389)) (lf 3211591)) (node (node (lf 1279038238836817932) (lf 918839882200645690) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 7674728314962298044424) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 8781541985277836836906) (lf 15369789603) (lf 15369789603)) (lf 125355868651531))) (node (node (node (lf 1204363) (lf 14228185174) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 14228111466) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 7305586274501646270484) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 8781623065464292442182) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 136349911859228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 130855037943876) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8191210135125922136086) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 14295670933) (lf 136354475704416) (lf 14295670933) (lf 14295670933)) (node (lf 136901614297269) (lf 6272631650169745866760) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060556353690) (lf 7010555471708161441828) (lf 122060556353690) (lf 122060556353690)) (lf 3424599)) (node (node (lf 2214846491) (lf 16644866106) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8191327221019652587528) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 882809992917844030) (lf 127008828350631) (lf 127008828350631)) (lf 126455917895782))) (node (node (node (lf 4630814725) (lf 1080987063388209163) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 126459138883686) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211803272) (lf 765693307493105684) (lf 972891882211803272) (lf 972891882211803272)) (lf 2105533)) (node (node (lf 1695903) (lf 136354744074284) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 6493884492663606050824) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353737) (lf 7674593216869081333786) (lf 132506252353737) (lf 132506252353737)) (lf 3277089)) (node (node (lf 14563860629) (lf 116560446832694) (lf 14563860629) (lf 14563860629)) (node (lf 2039993) (lf 7231889363602151653384) (lf 2039993) (lf 2039993)) (node (lf 12913288357382309134366) (lf 101166210678822) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3309935)) (node (node (lf 14966579355) (lf 105561572687936) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 7305604284502109274124) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018785882154) (lf 972886383511928902) (lf 199018785882154) (lf 199018785882154)) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 136354877718539) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 136355549003888) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 7305793440084505690132) (lf 114912724082829) (lf 114912724082829)) (lf 1157561459784024256)) (node (node (lf 14026940557) (lf 105565196730432) (lf 14026940557) (lf 14026940557)) (node (lf 16174817457) (lf 7969660047360073564168) (lf 16174817457) (lf 16174817457)) (node (lf 121510599237829) (lf 7674701303260138422298) (lf 121510599237829) (lf 121510599237829)) (lf 3359031)) (node (node (lf 972878685320429704) (lf 954875283403014198) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 69823350956087) (lf 909828288926007304) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345490641) (lf 7010555475006696325162) (lf 141302345490641) (lf 141302345490641)) (lf 9060401163)) (node (node (lf 15100813469) (lf 136353670561864) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 7969759128750899150860) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438291535) (lf 130854232637544) (lf 69826438291535) (lf 69826438291535)) (lf 918839882200645643)))) (node (node (node (node (lf 286739) (lf 125357748445256) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 16644735062) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 7453376395475658784780) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419363505) (lf 7969930296323065118788) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1663115) (lf 864776898818342940) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 130853293113386) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 828750302432985110) (lf 6375989323) (lf 6375989323)) (lf 3326221)) (node (node (lf 1243008891726479364) (lf 131955623886960) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638307581975) (lf 7231817306008113594376) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 909828290536620064) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 86322065875085) (lf 125357210992698) (lf 86322065875085) (lf 86322065875085)) (node (lf 7121298999747529801888) (lf 7453376393276635529224) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909316706469) (lf 936849889374634032) (lf 125909316706469) (lf 125909316706469)) (lf 105565196386315))) (node (node (node (lf 1597587) (lf 16644734987) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1080987063388209238) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 7305604288900155785236) (lf 119310502125765) (lf 119310502125765)) (node (lf 135255098540210) (lf 972888577166475338) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187979) (lf 136351522848812) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 114362765934666) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8191246163922941165590) (lf 53331750395977) (lf 53331750395977)) (lf 3195163)) (node (node (lf 117110136283269) (lf 16644866228) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515703) (lf 7969732104954111623176) (lf 1515703) (lf 1515703)) (node (lf 1843421) (lf 8781505953182282924068) (lf 1843421) (lf 1843421)) (lf 3408225)) (node (node (lf 2080595991) (lf 954873085050814528) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1071931485487693832) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 972881985465417790) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 131953475846155))) (node (node (node (lf 10000375941) (lf 123153758814219) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 131956697071722) (lf 11879620745) (lf 11879620745)) (node (lf 13893198019) (lf 792714905257377812) (lf 13893198019) (lf 13893198019)) (lf 140753327849660)) (node (node (lf 2214731789) (lf 100067638591542) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 7453115184498247565320) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 7305676349792728727578) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3227943)) (node (node (lf 10805747849) (lf 136351656132662) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814563866) (lf 8191120055436793167880) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 8781505954281794551846) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 1318945) (lf 1080989267780304960) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 828750301761896460) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 936859785516154954) (lf 16175177901) (lf 16175177901)) (lf 100064014286859))) (node (node (node (lf 9740205138888510980100) (lf 131948912394251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 81373255860236) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 7453376399873705295892) (lf 130306155323589) (lf 130306155323589)) (lf 3260675)) (node (node (lf 14027202705) (lf 109963243077704) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 5682272789415183171592) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 7453376403172240179226) (lf 990910679573217428) (lf 990910679573217428)) (lf 3473723)) (node (node (lf 10404224882845128286218) (lf 1008906378532274230) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 105565935550638) (lf 101164197412872) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709890896033) (lf 999900283755282474) (lf 123709890896033) (lf 123709890896033)) (lf 864776894657298443)) (node (node (lf 15101075617) (lf 136354744303688) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 7010555458514021908492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058031) (lf 7674737351848366751806) (lf 132507192058031) (lf 132507192058031)) (lf 1008911876090232843)))) (node (node (node (node (lf 1106053) (lf 109960223506504) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 15302557802) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 8781541968785162420236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011731837136) (lf 999906876395864132) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 42334217805837) (lf 900805695837372444) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 13960151120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 891813891356016662) (lf 7449862223) (lf 7449862223)) (lf 3260687)) (node (node (lf 14295408787) (lf 126455917625430) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 7969687068957837836296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 101165808025632) (lf 16711885001) (lf 16711885001)) (lf 3342667)) (node (node (lf 103914654638221) (lf 109959619084346) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602263833815416992) (lf 891787499989942280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062975421309026468) (lf 1071957878195994672) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 112162266251275))) (node (node (node (lf 1409359877) (lf 7114244107) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 131949851967574) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125705) (lf 6493974571253223391252) (lf 119310502125705) (lf 119310502125705)) (node (lf 136356019617974) (lf 999917871512141912) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695889) (lf 864785690750566444) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 130856782774366) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 828750302701420570) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326235)) (node (node (lf 10256777031044682629126) (lf 136354878357606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 7305658325498614562824) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 8191327236412815376420) (lf 15101305045) (lf 15101305045)) (lf 3309929)) (node (node (lf 6375596055) (lf 954875284074102848) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 828744804203675660) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365720617126) (lf 891820490707484740) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 16644472971))) (node (node (node (lf 13221798021) (lf 131956697071627) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275492) (lf 131956697186416) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 936849887495585812) (lf 44535388921869) (lf 44535388921869)) (lf 210015244501054)) (node (node (lf 3288473609) (lf 123157382692922) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 5534689829625983565832) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 855785094605422618) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3309867)) (node (node (lf 14564139157) (lf 864791189785149494) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 7010555456314998652936) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 8191246172719034187814) (lf 53332287299617) (lf 53332287299617)) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 1035933475868033088) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 6272640659568023879692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080994217999302828) (lf 972891881070067792) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 5771837451))) (node (node (node (lf 13490004101) (lf 131949851967499) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 114358605185036) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 891794097059708948) (lf 130305886822541) (lf 130305886822541)) (lf 3482023)) (node (node (lf 1812127763) (lf 109963243241544) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 7231799291609604079624) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7674755346455666966554) (lf 52232775721031) (lf 52232775721031)) (lf 3375425)) (node (node (lf 10671579283) (lf 1008906380545622070) (lf 10671579283) (lf 10671579283)) (node (lf 105015575691422) (lf 7453340364479616499720) (lf 105015575691422) (lf 105015575691422)) (node (lf 9445746397716005191888) (lf 7305766430581369323562) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 85769020735499)) (node (node (lf 2886000675) (lf 1080973869248757832) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 882806691430170636) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957436039342) (lf 8781541996272953114686) (lf 131957436039342) (lf 131957436039342)) (lf 1035933476740448320))))) (node (node (node (node (node (lf 155653) (lf 136352327884864) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 136352864649288) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 101164465848332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913457) (lf 8781623061066245931070) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 106507) (lf 819740897981153308) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 93468823470106) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 972858890352525332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293449)) (node (node (lf 10403111059) (lf 1080976072835465292) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 8191029983444245594120) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8781650062872800903194) (lf 1777753) (lf 1777753)) (lf 3227973)) (node (node (lf 15944730714125) (lf 1035927978309894198) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 8781505937789120135176) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746396616225063072) (lf 855777394668585002) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 94567060389932))) (node (node (node (lf 1204359) (lf 1080976068271767563) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 126458065305702) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 8781623033578455236620) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011597390000) (lf 936857581124190278) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 112711552868493) (lf 1080980469271363612) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 114361960628286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 1071957876451164182) (lf 13893198023) (lf 13893198023)) (lf 3326229)) (node (node (lf 14295474325) (lf 1035951071677956192) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719541) (lf 7969714090555602108424) (lf 106115288719541) (lf 106115288719541)) (node (lf 14966939803) (lf 7305658340891777351716) (lf 14966939803) (lf 14966939803)) (lf 3539277)) (node (node (lf 8117414155484147122316) (lf 8456421434) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 7969930263337716285448) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7969930285327948841008) (lf 57731273252903) (lf 57731273252903)) (lf 123157382692875))) (node (node (node (lf 4630618117) (lf 8456421387) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 1035951068054077536) (lf 11879637157) (lf 11879637157)) (node (lf 936859236700815496) (lf 7305658332095684329492) (lf 936859236700815496) (lf 936859236700815496)) (lf 140754200232120)) (node (node (lf 1433735) (lf 125358554054700) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 5903588682303826657288) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 6494001596149522546714) (lf 132506252353743) (lf 132506252353743)) (lf 3522845)) (node (node (lf 100615985488019) (lf 16644472958) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581241) (lf 6494019600652427411464) (lf 1581241) (lf 1581241)) (node (lf 14832738461) (lf 855785095410728998) (lf 14832738461) (lf 14832738461)) (lf 3506539)) (node (node (lf 14966595743) (lf 918839885556187200) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 6272586616372495335436) (lf 125907840311491) (lf 125907840311491)) (node (lf 199018987479114) (lf 107764488405060) (lf 199018987479114) (lf 199018987479114)) (lf 900819990092513334))) (node (node (node (lf 581639) (lf 126453166194790) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 136354877915238) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 7231979442191768993812) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17248952545)) (node (node (lf 9731940489) (lf 105565196566592) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 7305577260705321746440) (lf 16174686381) (lf 16174686381)) (node (lf 1728707) (lf 1071957876719599642) (lf 1728707) (lf 1728707)) (lf 3522861)) (node (node (lf 972865490509791368) (lf 954873084379725878) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 855785093397463048) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 999890383721447462) (lf 123710025212065) (lf 123710025212065)) (lf 3473791)) (node (node (lf 15100813471) (lf 8486421118188385828936) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 7010528436916257636364) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826572574799) (lf 118759604682840) (lf 69826572574799) (lf 69826572574799)) (lf 16644137018)))) (node (node (node (node (lf 155659) (lf 116561655423048) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 136354744336460) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 7674701295563557027852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792661942320) (lf 7969885260326791331908) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1155211) (lf 136349911302172) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 122056528871456) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 7010456384819777716246) (lf 6376005711) (lf 6376005711)) (lf 3244301)) (node (node (lf 14161240211) (lf 15302557876) (lf 14161240211) (lf 14161240211)) (node (lf 846776247694688404) (lf 6493947543058389352456) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272277) (lf 7305703374689027883040) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 88521223397525) (lf 116561117970490) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 7969876220142187741192) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 882806693846089776) (lf 15504007363) (lf 15504007363)) (lf 136350985707564))) (node (node (node (lf 1335435) (lf 126458065379430) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 136355549708400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 675621314945531924) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859795) (lf 999907975907491910) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 900818893063913516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 114362497499206) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7305793441184017317910) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 99516339626117) (lf 123157382938720) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 6493992579054663139336) (lf 12953526455) (lf 12953526455)) (node (lf 122060556288154) (lf 936849888569327652) (lf 122060556288154) (lf 122060556288154)) (lf 3277151)) (node (node (lf 2214846487) (lf 15301853242) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 972852293282758664) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 891817192172601406) (lf 135805726941351) (lf 135805726941351)) (lf 126455917625355))) (node (node (node (lf 9463472261) (lf 136354475335776) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 1080990369707851878) (lf 11879637129) (lf 11879637129)) (node (lf 12175202411205714526218) (lf 828759098391920660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1941725)) (node (node (lf 1695919) (lf 116560447832118) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 828739306377019400) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 8191102050933888303130) (lf 123709085524113) (lf 123709085524113)) (lf 3195173)) (node (node (lf 10805764233) (lf 100061329965110) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 7305676339897124077576) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 1071957877524906022) (lf 15101321423) (lf 15101321423)) (lf 3375473)) (node (node (lf 12819095703) (lf 8486511185782886891584) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 7453178237092054122508) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630363545428901930) (lf 999907981276201030) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035927978913873974))) (node (node (node (lf 1630343) (lf 136354878021734) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 104462731952136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 7674728321559367811092) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 14026940553) (lf 136352328220736) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 8191020976244990836744) (lf 16174686353) (lf 16174686353)) (node (lf 119311307415701) (lf 8191210137324945391642) (lf 119311307415701) (lf 119311307415701)) (lf 3424567)) (node (node (lf 972878685320413320) (lf 918834387998048310) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823216705591) (lf 936849886690279432) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 891813892698193962) (lf 123710025113761) (lf 123710025113761)) (lf 16644136967)) (node (node (lf 123708011454621) (lf 1080973869248593992) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 8191120057635816423436) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 7305793463174249873470) (lf 69826438291503) (lf 69826438291503)) (lf 105562176667712)))) (node (node (node (node (lf 548883) (lf 1035937874518523976) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 125359359688800) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 7969885229540465754124) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507191877809) (lf 936856481612562500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 24740957921293) (lf 7527172387765978988572) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 122057602613296) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8191075027137100775446) (lf 7449731147) (lf 7449731147)) (lf 3162383)) (node (node (lf 151734014066692) (lf 16644735156) (lf 151734014066692) (lf 151734014066692)) (node (lf 170428463505446) (lf 7305604282303086018568) (lf 170428463505446) (lf 170428463505446)) (node (lf 136904298930377) (lf 936849888300892192) (lf 136904298930377) (lf 136904298930377)) (lf 3244363)) (node (node (lf 103914386186389) (lf 136352327270458) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 7674737322161552801800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 129757741859012) (lf 972878686393663536) (lf 129757741859012) (lf 129757741859012)) (lf 109963243479112))) (node (node (node (lf 1597603) (lf 16644735115) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 123153758814294) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 693635713455046676) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130791) (lf 972891875701358672) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 819749694074175532) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 122059347443786) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 891795196571336726) (lf 62127843418185) (lf 62127843418185)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 15302295678) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622839) (lf 738665112659066888) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 7969885242734605287460) (lf 1810645) (lf 1810645)) (lf 3440993)) (node (node (lf 4228112411) (lf 900825485704495168) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 7010429357724455305228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 999903583229689918) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 131953476067440))) (node (node (node (lf 11074117765) (lf 126459138850827) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 16644866154) (lf 12416491657) (lf 12416491657)) (node (lf 927853687049044106) (lf 855785094202769428) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826438225983)) (node (node (lf 3288473613) (lf 136351657132086) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 7969624018563054534664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 7674611231267590848538) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260711)) (node (node (lf 12416458901) (lf 7379562420672666271798) (lf 12416458901) (lf 12416458901)) (node (lf 172627285327898) (lf 765686710423339016) (lf 172627285327898) (lf 172627285327898)) (node (lf 53332690018385) (lf 7305793449980110340134) (lf 53332690018385) (lf 53332690018385)) (lf 3449251)) (node (node (lf 53328528793629) (lf 125357211500608) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 7010483400919983849484) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 972888582535184458) (lf 15906676941) (lf 15906676941)) (lf 105557411708939))) (node (node (node (lf 1188989884648439812) (lf 16644137066) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 95668988559498) (lf 87970325725196) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724033677) (lf 7674737328758622568468) (lf 114912724033677) (lf 114912724033677)) (lf 3285391)) (node (node (lf 1204243) (lf 1008916279774150728) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 6272568599774962565128) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 7674737332057157451802) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506491)) (node (node (lf 10404224882845061103626) (lf 100064014549046) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565935550622) (lf 1071957875511640072) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345441489) (lf 101166479114282) (lf 141302345441489) (lf 141302345441489)) (lf 85770967367708)) (node (node (lf 8265006124671624773776) (lf 1035937872572366920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 7305703363693911605260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235982) (lf 7969885257028256448574) (lf 131957436235982) (lf 131957436235982)) (lf 125357210992651)))) (node (node (node (node (lf 1138821) (lf 109959619084299) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 131956697890928) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 7969903243938975268876) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731837104) (lf 7969903275824812474438) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 80999653353768227677749252) (lf 954875281658183708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 14497022040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 909828289865531414) (lf 14027448523) (lf 14027448523)) (lf 3293455)) (node (node (lf 99516339626131) (lf 12080463958) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 8191047997842755108872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554312) (lf 1071957877122252832) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375437)) (node (node (lf 6936696433977169445004) (lf 112158642372666) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4765294659) (lf 8781541966586139164680) (lf 4765294659) (lf 4765294659)) (node (lf 129757741613220) (lf 7305766433879904206896) (lf 129757741613220) (lf 129757741613220)) (lf 14228553739))) (node (node (node (lf 2483101701) (lf 131948912230411) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 125359358820448) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013061) (lf 828750302298767380) (lf 119311039013061) (lf 119311039013061)) (node (lf 140754200477912) (lf 1071975465952804952) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1302667) (lf 94566456180780) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 15972810856) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 7010483408616565243930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3375389)) (node (node (lf 84023517546408279781031942) (lf 131953475846250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184565) (lf 7453232278088559411208) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 972867686445547556) (lf 15101305037) (lf 15101305037)) (lf 3342697)) (node (node (lf 6375858207) (lf 1026932878112030784) (lf 6375858207) (lf 6375858207)) (node (lf 1459205866317692932) (lf 7305586270103599759372) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129454243913) (lf 909834889216999492) (lf 62129454243913) (lf 62129454243913)) (lf 12080701566))) (node (node (node (lf 1105927) (lf 16644866183) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 16644866174) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 972878684514615316) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884026638398)) (node (node (lf 5435957257) (lf 12080463930) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 5903624711100845686792) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609772716176) (lf 882806692369694746) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3375405)) (node (node (lf 14563942537) (lf 8265006136212335362102) (lf 14563942537) (lf 14563942537)) (node (lf 12685058221) (lf 7305703361494888349704) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 891803992664358950) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359103)) (node (node (lf 10625756950164884652048) (lf 1080969471202246720) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 7010510422517748121612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 999913478834339920) (lf 1957999) (lf 1957999)) (lf 15301959738))) (node (node (node (lf 1187977) (lf 16644137086) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 122055186694156) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 8781541973183208931348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3178761)) (node (node (lf 10134659219) (lf 1080973873812209736) (lf 10134659219) (lf 10134659219)) (node (lf 819754100241744018) (lf 7305586267904576503816) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775720983) (lf 7969930273233320935450) (lf 52232775720983) (lf 52232775720983)) (lf 3408193)) (node (node (lf 711654513434574986) (lf 1035953270835429430) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 7674701293364533772296) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 7453340383171314171946) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 136349911965724)) (node (node (lf 11208532131) (lf 136352864485448) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 891813890684928012) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080995317645164718) (lf 7674755366246876266558) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105560230330379))))) (node (node (node (node (node (lf 286725) (lf 105562176995392) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 125358554316876) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1071957875780075532) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 1071961172301643838) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 221195) (lf 7084369465202851627036) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 114359544709146) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 999880488116797460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326217)) (node (node (lf 12013723795) (lf 136353133527116) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571364) (lf 675614717875765256) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287348809) (lf 7010528447911373914144) (lf 53332287348809) (lf 53332287348809)) (lf 3342661)) (node (node (lf 18143888187405) (lf 136351656689718) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 7305793433487435923464) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 8781505956480817807402) (lf 15504023779) (lf 15504023779)) (lf 94563771711499))) (node (node (node (lf 1335431) (lf 136353133191244) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 131955623329898) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 8781650055176219508748) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 8191327255104513048646) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 136354743943196) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 130854635290686) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 7305766419586253045782) (lf 14966972619) (lf 14966972619)) (lf 3162391)) (node (node (lf 12147925125) (lf 123157382774880) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 8191075019440519381000) (lf 12416639157) (lf 12416639157)) (node (lf 14161633435) (lf 828755800930730020) (lf 14161633435) (lf 14161633435)) (lf 3178833)) (node (node (lf 8117414157133615890572) (lf 125359358738490) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161584323) (lf 8191291192222633558024) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 972874283515314224) (lf 61029808136231) (lf 61029808136231)) (lf 123157383045216))) (node (node (node (lf 2483200005) (lf 125359358738443) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 1117024664016519264) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 747678908983590932) (lf 972888033719779464) (lf 972888033719779464)) (lf 2105581)) (node (node (lf 1695879) (lf 136353670332460) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 6051162634893771505672) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 7010510430214329516058) (lf 132506252353741) (lf 132506252353741)) (lf 3211553)) (node (node (lf 819742003734659206) (lf 900819985864540214) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 828755799051681800) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3539307)) (node (node (lf 10671579287) (lf 136353670496320) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 828747003226963980) (lf 125908377182403) (lf 125908377182403)) (node (lf 199018987479082) (lf 1071964475802632260) (lf 199018987479082) (lf 199018987479082)) (lf 116560447463478))) (node (node (node (lf 1122439) (lf 1080990363466727526) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 136355548889194) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 7305766418486741418004) (lf 114912724082885) (lf 114912724082885)) (lf 17248952513)) (node (node (lf 10805715085) (lf 1008911881727639616) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 7453151213295266594824) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 7305766421785276301338) (lf 1728659) (lf 1728659)) (lf 3178801)) (node (node (lf 972878685320429716) (lf 900819988146356278) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356244535) (lf 882806691161735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 8781650069469870669862) (lf 123710025179345) (lf 123710025179345)) (lf 3506559)) (node (node (lf 10805813393) (lf 1117004871196311624) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 7305676342096147333132) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 122058139566174) (lf 69826572574767) (lf 69826572574767)) (lf 8456192011)))) (node (node (node (node (lf 286731) (lf 109960223178824) (lf 286731) (lf 286731)) (node (lf 1315075282931302404) (lf 1117024662674341964) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 40136939708425) (lf 8781505939988143390732) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 891820485338775620) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 85770363158556) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 12349390886) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 7305604289999667413014) (lf 7449747535) (lf 7449747535)) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 126458065748070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163456660) (lf 828747002958528520) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 136903762026697) (lf 882806692772347936) (lf 136903762026697) (lf 136903762026697)) (lf 3260743)) (node (node (lf 88521223397517) (lf 105558888153146) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 8191237149027105013768) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 891813893100847152) (lf 15504007331) (lf 15504007331)) (lf 94566456066059))) (node (node (node (lf 1597579) (lf 126458065109003) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 131955623444592) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 828747003763834900) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859763) (lf 8781650087062056714310) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 918833291573428268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 122059079008326) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 7674737329858134196246) (lf 16040845519) (lf 16040845519)) (lf 3293463)) (node (node (lf 117108525670533) (lf 126459139489894) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 828752500516749320) (lf 12953526455) (lf 12953526455)) (node (lf 120960373571738) (lf 101166076461092) (lf 120960373571738) (lf 120960373571738)) (lf 3318163)) (node (node (lf 4228128799) (lf 16644030522) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8781623031379431981064) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 909831590682116158) (lf 131407143297191) (lf 131407143297191)) (lf 126455917928550))) (node (node (node (lf 10000343173) (lf 136354475368544) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 136354878750822) (lf 12416508041) (lf 12416508041)) (node (lf 12175328513094792527882) (lf 7231916391796985692180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941693)) (node (node (lf 7600842271574581133446) (lf 1008906384169500726) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 7010393326728413020168) (lf 1450033) (lf 1450033)) (node (lf 132505178546321) (lf 828755800259641370) (lf 132505178546321) (lf 132505178546321)) (lf 3309861)) (node (node (lf 14563942551) (lf 1008906378532044854) (lf 14563942551) (lf 14563942551)) (node (lf 172627486793770) (lf 7453250292487068925960) (lf 172627486793770) (lf 172627486793770)) (node (lf 15101321375) (lf 7305766428382346068006) (lf 15101321375) (lf 15101321375)) (lf 3457393)) (node (node (lf 14966579351) (lf 1008911878103760960) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 7969687071156861091852) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177957) (lf 108864000032838) (lf 16175177957) (lf 16175177957)) (lf 1035927979182309430))) (node (node (node (lf 1122313) (lf 126452897923174) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 108860778528776) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 7969876226739257507860) (lf 130305886871693) (lf 130305886871693)) (lf 3219847)) (node (node (lf 11879587985) (lf 918844287226576968) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 666607518621007880) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 8781505947684724785178) (lf 121510330671253) (lf 121510330671253)) (lf 3359035)) (node (node (lf 85231410240267290920763402) (lf 136353670414390) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 972878683709308936) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 909828291207708714) (lf 123709890961617) (lf 123709890961617)) (lf 98966515712011)) (node (node (lf 12953329809) (lf 1117015866312753224) (lf 12953329809) (lf 12953329809)) (node (lf 56630687883331) (lf 8781415867995595816972) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361578709332299202606) (lf 7674728344649111994430) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 105558888153099)))) (node (node (node (node (lf 548899) (lf 109958276907019) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 136354475966560) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745223) (lf 8191246158425383026700) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057660081) (lf 8191327254005001420868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 42333143965709) (lf 900805693153017884) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511117) (lf 12752191550) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 7305658333195195957270) (lf 6375989319) (lf 6375989319)) (lf 3211535)) (node (node (lf 10537312403) (lf 14228553854) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 7453178234893030866952) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 972878685319921696) (lf 15101272265) (lf 15101272265)) (lf 3260747)) (node (node (lf 103914386186381) (lf 116561654906938) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 7969885227341442498568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129757741858980) (lf 999900284157935664) (lf 129757741858980) (lf 129757741858980)) (lf 109963242962955))) (node (node (node (lf 7158066364012550996100) (lf 123154362794070) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 131956697071702) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013063) (lf 6051252713483388846100) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712130743) (lf 8781623070961850581072) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 7084369473998944649260) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 122059750096976) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7969930271034297679894) (lf 62128917192781) (lf 62128917192781)) (lf 3277083)) (node (node (lf 1237015) (lf 126455917658214) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 6272640657369000624136) (lf 16711622839) (lf 16711622839)) (node (lf 1810637) (lf 891802893152731172) (lf 1810637) (lf 1810637)) (lf 3490145)) (node (node (lf 6375596059) (lf 1117002671636152384) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 104465953521726) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 16644472967))) (node (node (node (lf 13221601413) (lf 126459139154022) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 15301853290) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 891813891221798932) (lf 1679437) (lf 1679437)) (lf 210015244632158)) (node (node (lf 5435957261) (lf 109963242963002) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 8190984947447971807240) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855378520966094717072) (lf 828759098794573850) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3309863)) (node (node (lf 14563942549) (lf 7527136373262611120182) (lf 14563942549) (lf 14563942549)) (node (lf 12953559221) (lf 8781415865796572561416) (lf 12953559221) (lf 12953559221)) (node (lf 53332690018337) (lf 7453376409769309945894) (lf 53332690018337) (lf 53332690018337)) (lf 3187075)) (node (node (lf 53328528777233) (lf 1035933474525855808) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 7305631306099873546252) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 999910180299456586) (lf 15906676909) (lf 15906676909)) (lf 109960491499578))) (node (node (node (lf 1188989885118226438) (lf 8456585227) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1417261) (lf 96766418878476) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 7969885233938512265236) (lf 121510062301325) (lf 121510062301325)) (lf 3293443)) (node (node (lf 1543675923) (lf 125357748813896) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 828744803935240200) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 8191246166121964421146) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522875)) (node (node (lf 10671595675) (lf 1026943872557383734) (lf 10671595675) (lf 10671595675)) (node (lf 105565935485086) (lf 7231979435594699227144) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709622460577) (lf 1071957877793341482) (lf 123709622460577) (lf 123709622460577)) (lf 125354794778635)) (node (node (lf 2617548835) (lf 8855473093253559795784) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 7969786150348663422988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235950) (lf 8191246185913173721150) (lf 131957436235950) (lf 131957436235950)) (lf 125357211607104)))) (node (node (node (node (lf 1204357) (lf 112155958018059) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 16644866260) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 8781559983183671934988) (lf 57729796874309) (lf 57729796874309)) (node (lf 1085498367919390896) (lf 909835983359918150) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000833945388945089052676) (lf 8486421093999130017820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 15973417070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 936849887629803542) (lf 14027448519) (lf 14027448519)) (lf 3326223)) (node (node (lf 117108525670547) (lf 131953475846230) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 693629116385280008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832722075) (lf 7969885240535582031904) (lf 14832722075) (lf 14832722075)) (lf 3391821)) (node (node (lf 8117288054694580748428) (lf 15302557754) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033730115) (lf 7969903241739952013320) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 8781505959779352690736) (lf 1892455) (lf 1892455)) (lf 12080701526))) (node (node (node (lf 4630585349) (lf 16644104278) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 136354744500320) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 7010483405318030360596) (lf 114912455598217) (lf 114912455598217)) (node (lf 140754200477880) (lf 1071978764487688286) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1433739) (lf 864785694911365164) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 5460866824533992112136) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 7305631313796454940698) (lf 114912858317001) (lf 114912858317001)) (lf 3391773)) (node (node (lf 10671546515) (lf 16644472938) (lf 10671546515) (lf 10671546515)) (node (lf 1515701) (lf 7969741112153366380552) (lf 1515701) (lf 1515701)) (node (lf 15101304989) (lf 828755801064947750) (lf 15101304989) (lf 15101304989)) (lf 3359083)) (node (node (lf 10805829787) (lf 8486421113790339317824) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 7969669056758351577100) (lf 117111478853827) (lf 117111478853827)) (node (lf 197919140266056) (lf 936856486981271620) (lf 197919140266056) (lf 197919140266056)) (lf 12080627723))) (node (node (node (lf 73735) (lf 16644866187) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 136354877751398) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 999900282278887444) (lf 44535388872717) (lf 44535388872717)) (lf 17249018097)) (node (node (lf 3288604689) (lf 16644472890) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 6124985639985762959368) (lf 16174686383) (lf 16174686383)) (node (lf 1745107) (lf 891813891624452122) (lf 1745107) (lf 1745107)) (lf 3391789)) (node (node (lf 14564139169) (lf 1026926280371077174) (lf 14564139169) (lf 14564139169)) (node (lf 12685058205) (lf 7453277314084833198088) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315872) (lf 8781541983078813581350) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3383707)) (node (node (lf 10625756967207516225552) (lf 136352327614528) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412634141899923931268) (lf 7305658327697637818380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 114361558171728) (lf 62129856929895) (lf 62129856929895)) (lf 126453166161978))) (node (node (node (lf 13490069641) (lf 1008905283047260188) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 130851279847436) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 909808495569223700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211529)) (node (node (lf 10403094675) (lf 136352865091656) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 7453160220494521352200) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 936833391868379162) (lf 48934106488855) (lf 48934106488855)) (lf 3440961)) (node (node (lf 1286173) (lf 1080989267109216310) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 7969849198544423469064) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191840) (lf 7674701312056231444522) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 98967589584907)) (node (node (lf 11476967587) (lf 109959619362888) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 909828289194442764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 936853183077679166) (lf 131407076245678) (lf 131407076245678)) (lf 105562445267008))))) (node (node (node (node (node (lf 548869) (lf 105561572507659) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 136353670594636) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 7305766414088694906892) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454063665) (lf 7453376426261984362564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 352267) (lf 819740902544556060) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 108862389141536) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1071938082557460500) (lf 1695823) (lf 1695823)) (lf 3178765)) (node (node (lf 14161207443) (lf 14228553814) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571348) (lf 8781325793804024987656) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709622493385) (lf 7305676353091263610912) (lf 123709622493385) (lf 123709622493385)) (lf 3162439)) (node (node (lf 1279039888305635340) (lf 900825483422728250) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 7453367386077380771848) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 891806191687614506) (lf 15369789635) (lf 15369789635)) (lf 1008900880973791243))) (node (node (node (lf 1597575) (lf 112158642372619) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 16644735082) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 7231799298206673846292) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023635) (lf 972886378143219782) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 1035913684658733084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 108864805060676) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7969849206241004863510) (lf 16040714443) (lf 16040714443)) (lf 3211543)) (node (node (lf 14295408773) (lf 1080987067951743072) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 720650714149552136) (lf 12416639157) (lf 12416639157)) (node (lf 122060556353738) (lf 7010528450110397169700) (lf 122060556353738) (lf 122060556353738)) (lf 3244369)) (node (node (lf 1302559) (lf 123153758814266) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 936823496263729160) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 8781623053369664536624) (lf 131407143526567) (lf 131407143526567)) (lf 15302295563))) (node (node (node (lf 4630683653) (lf 123152416636939) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 1080987064327864416) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819656) (lf 828755799856988180) (lf 972891882211819656) (lf 972891882211819656)) (lf 2105565)) (node (node (lf 1433759) (lf 1026943871886295084) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 6272523563778688778248) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 7305658335394219212826) (lf 132505178579089) (lf 132505178579089)) (lf 3244321)) (node (node (lf 10134659209) (lf 918834384642457654) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 7010528434717234380808) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 999900283486847014) (lf 69825498701911) (lf 69825498701911)) (lf 3285391)) (node (node (lf 12819095707) (lf 116561118478400) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 7010456379322219577356) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545428901930) (lf 936857586492899398) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116560447496246))) (node (node (node (lf 1237127) (lf 1080990363735162982) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 16644030570) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 8781505944386189901844) (lf 121510062301387) (lf 121510062301387)) (lf 17248821441)) (node (node (lf 11879456909) (lf 125357211942976) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 7674512142180183867400) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530437) (lf 7453340374375221149722) (lf 119311307530437) (lf 119311307530437)) (lf 3211569)) (node (node (lf 972878684649324680) (lf 900819989488533558) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956091) (lf 891813890416492552) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179297) (lf 828759099868315690) (lf 123710025179297) (lf 123710025179297)) (lf 3539327)) (node (node (lf 12953329821) (lf 125358554284104) (lf 12953329821) (lf 12953329821)) (node (lf 47833655337027) (lf 7453250294686092181516) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324327) (lf 1071978769453793374) (lf 69826438324327) (lf 69826438324327)) (lf 900825487650652224)))) (node (node (node (node (lf 548875) (lf 1008916276754251848) (lf 548875) (lf 548875)) (node (lf 1315075282931302404) (lf 1080976069211586636) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933703852103) (lf 7305793435686459179020) (lf 48933703852103) (lf 48933703852103)) (node (lf 141303419363537) (lf 8781541999571487998020) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1400971) (lf 1116998271173656604) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 104465013653546) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 8191048005539336503318) (lf 5302214727) (lf 5302214727)) (lf 3293453)) (node (node (lf 1220629) (lf 14228553834) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7010456377123196321800) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 891813892027105312) (lf 14564368585) (lf 14564368585)) (lf 3293511)) (node (node (lf 103914654638235) (lf 1008911876090232890) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695665) (lf 882780300735184904) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 909828291610361904) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 12080070667))) (node (node (node (lf 1335443) (lf 16644735111) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 16644735102) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614661) (lf 7010456383720266088468) (lf 114912455614661) (lf 114912455614661)) (node (lf 1728691) (lf 1071965570348154950) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1008905284121002028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 130855172161606) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7969885235038023893014) (lf 1712209) (lf 1712209)) (lf 3162395)) (node (node (lf 117110136348821) (lf 15302295658) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184567) (lf 7453223270889304653832) (lf 136902151184567) (lf 136902151184567)) (node (lf 122059885199514) (lf 7674701308757696561188) (lf 122059885199514) (lf 122059885199514)) (lf 3375457)) (node (node (lf 6375612447) (lf 7527172407557188288576) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 999873891047030792) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 936853188446388286) (lf 135805189808295) (lf 135805189808295)) (lf 12080463883))) (node (node (node (lf 13221568645) (lf 123154363039840) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 126459139047526) (lf 12416589989) (lf 12416589989)) (node (lf 13758980291) (lf 7305703368091958116372) (lf 13758980291) (lf 13758980291)) (lf 1810621)) (node (node (lf 1140957193) (lf 125356540854326) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 7305541231908302716936) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 7010528444612839030810) (lf 132506252353681) (lf 132506252353681)) (lf 3162407)) (node (node (lf 14563860617) (lf 125356539854902) (lf 14563860617) (lf 14563860617)) (node (lf 172627486793754) (lf 7969759126551875895304) (lf 172627486793754) (lf 172627486793754)) (node (lf 123160269275294) (lf 855775195645329446) (lf 123160269275294) (lf 123160269275294)) (lf 3482023)) (node (node (lf 14966841503) (lf 125357211336768) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 8781343810401557757964) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177933) (lf 1071965575314260038) (lf 16175177933) (lf 16175177933)) (lf 136351656796214))) (node (node (node (lf 1188959098322862084) (lf 126453166358630) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95669055742090) (lf 122054918258696) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510062301381) (lf 882786897804951572) (lf 121510062301381) (lf 121510062301381)) (lf 3227907)) (node (node (lf 14027071633) (lf 116561655791688) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 8781316786604770230280) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 990910679573217476) (lf 7305793443383040573466) (lf 990910679573217476) (lf 990910679573217476)) (lf 3391803)) (node (node (lf 10404098780955983101962) (lf 116560447389750) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144030826654) (lf 999900281473581064) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890961569) (lf 936849888971980842) (lf 123709890961569) (lf 123709890961569)) (lf 85765799510027)) (node (node (lf 15100813457) (lf 1080989268317175880) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 828759097855049740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058063) (lf 882809987549134910) (lf 132507192058063) (lf 132507192058063)) (lf 1008911878707740736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352864723016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 126459139752038) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 891789699013197836) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419117745) (lf 972885278631592004) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 42333143932933) (lf 1117002669220233244) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 13289062470) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 7010528442413815775254) (lf 7449731143) (lf 7449731143)) (lf 3244303)) (node (node (lf 12147925139) (lf 123157382692950) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 7674539163777948139528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 999900283084193824) (lf 16711950553) (lf 16711950553)) (lf 3293515)) (node (node (lf 121506572230797) (lf 136352864206906) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933327044768) (lf 8191246156226359771144) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 125909249589412) (lf 101166881767472) (lf 125909249589412) (lf 125909249589412)) (lf 109963243511880))) (node (node (node (lf 872488965) (lf 126452897726550) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 16644866134) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614601) (lf 6272613642368306118676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781943) (lf 999913473465630800) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 819749698637578284) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 130855843250256) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 972859989864153110) (lf 62128917192777) (lf 62128917192777)) (lf 3293467)) (node (node (lf 10256632915856606773254) (lf 1080990366486626406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526453) (lf 828753600028393480) (lf 12953526453) (lf 12953526453)) (node (lf 1810589) (lf 7969930278730879074340) (lf 1810589) (lf 1810589)) (lf 3514795)) (node (node (lf 4228112407) (lf 900825487046672448) (lf 4228112407) (lf 4228112407)) (node (lf 1459208065542299714) (lf 666609717644263436) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1108012517094375590) (lf 1071961177267748926) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 16644472843))) (node (node (node (lf 13221666949) (lf 15301689355) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 136355549839472) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 909828289731313684) (lf 44535388921925) (lf 44535388921925)) (lf 210015244632126)) (node (node (lf 2214731785) (lf 14228553786) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 630578721601978376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906966672) (lf 7674638252865355120666) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195179)) (node (node (lf 14563844233) (lf 954868686333149238) (lf 14563844233) (lf 14563844233)) (node (lf 12953559213) (lf 828759097586614280) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 7969885243834116915238) (lf 53332689952801) (lf 53332689952801)) (lf 3219847)) (node (node (lf 53330676293661) (lf 8855473088855513284672) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 7010501415318493364236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 111063023288394) (lf 15906480301) (lf 15906480301)) (lf 112155286781963))) (node (node (node (lf 1122437) (lf 136355549110384) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 108861046964236) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 8191246162823429537812) (lf 130306155323533) (lf 130306155323533)) (lf 3318163)) (node (node (lf 1812111379) (lf 1035937877538422856) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 7010438362724686807048) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573102740) (lf 891797395594592282) (lf 990910679573102740) (lf 990910679573102740)) (lf 3350935)) (node (node (lf 10537361555) (lf 8486511180285328752694) (lf 10537361555) (lf 10537361555)) (node (lf 864796144030826654) (lf 7305766411889671651336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345375905) (lf 7231979454286396899370) (lf 141302345375905) (lf 141302345375905)) (lf 1035913683047514123)) (node (node (lf 2885984291) (lf 1035937873914544200) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 855785093665898508) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 891817186803892286) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035933476472012864)))) (node (node (node (node (lf 1335429) (lf 1035940071326973963) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 126458065141862) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 7969930265536739541004) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 8781560015069509140550) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 81000834017446539126980612) (lf 918820093004709916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 107764890763326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 999900282413105174) (lf 14966989007) (lf 14966989007)) (lf 3195157)) (node (node (lf 117110136283283) (lf 16644472918) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 828750301493461000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005387) (lf 891800694129475616) (lf 14967005387) (lf 14967005387)) (lf 3457357)) (node (node (lf 8117414157133615939732) (lf 16644735034) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033746499) (lf 8191264170624869285896) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7969885249331675054128) (lf 61029942616135) (lf 61029942616135)) (lf 12080300043))) (node (node (node (lf 1409392645) (lf 16644137046) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 125359358984288) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013001) (lf 7305631310497920057364) (lf 119311039013001) (lf 119311039013001)) (lf 1153058410315055288)) (node (node (lf 1695883) (lf 1026932876769853484) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 5534653800828964536328) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595533) (lf 8191075029336124031002) (lf 132505178595533) (lf 132505178595533)) (lf 3473693)) (node (node (lf 12282159251) (lf 12080627818) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 747672311913824264) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 7305676356389798494246) (lf 14832804045) (lf 14832804045)) (lf 3391851)) (node (node (lf 10805829783) (lf 918839884214009920) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 8781325796003048243212) (lf 125907571876035) (lf 125907571876035)) (node (lf 197919610052680) (lf 972885284000301124) (lf 197919610052680) (lf 197919610052680)) (lf 100059450884107))) (node (node (node (lf 188423) (lf 15301853195) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 1117024664419172454) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104460) (lf 101165002719252) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17249018081)) (node (node (lf 5436088337) (lf 900825490670551104) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 828743704423596040) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 909828290133966874) (lf 14295916739) (lf 14295916739)) (lf 3457325)) (node (node (lf 14564139145) (lf 864791191127326774) (lf 14564139145) (lf 14564139145)) (node (lf 12684992669) (lf 7969786148149640167432) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457250336) (lf 8781559997477323096102) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408255)) (node (node (lf 10805829789) (lf 136352327778368) (lf 10805829789) (lf 10805829789)) (node (lf 8412670170696942895236) (lf 8191102043237306908684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574827) (lf 1071971072872398928) (lf 69826572574827) (lf 69826572574827)) (lf 7114014731))) (node (node (node (lf 1646729) (lf 98966516351004) (lf 1646729) (lf 1646729)) (node (lf 1351106279510458404) (lf 114359142055956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707800064226900869260) (lf 7969930269934786052116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227913)) (node (node (lf 12013707411) (lf 1008918478797406284) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7674521149379438624776) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8781587012478017601562) (lf 52232641372183) (lf 52232641372183)) (lf 3522881)) (node (node (lf 18143888236565) (lf 125356540411958) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 8191210127429340741640) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 7969849217236121141290) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 94561892663307)) (node (node (lf 12013838499) (lf 1117024662405906504) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 936849886958714892) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 8191327250706466537534) (lf 1974385) (lf 1974385)) (lf 1080969471201902603))))))
set_option maxRecDepth 524288 in
private def p22419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a9a3aac0611d651d4e0688ec48ea306ac74f4215824a0852135c08704d51d3e0448ef68e93124475e474783563c423a0c1ab1df11cf60d58eb88e6f020c77e4729885239b2039c05d00e501c602e807082db02140b6423180c208c204fc083013d05be042816e82e702140b943f180c60fc204dc08301350fbe03183ee87eb018c1fa43f380c60fca0b8c08502e108d603082348277017c09d413980be04e209bc05f026d112e044844a813b020c04e444d8112113238ec7530e511bae3a986ea8e031d6438e46dd8eb21b7235ec7590d7919be3a8866e8d431d4435046938eaa1a4a37fc7010dfd1bd638086f48dc71c0437146c38e021b0a39ac7370e691c8639b87208d831cdc360473b8e9e1d0238fc74f0e3d1ce63ae873c8def1bdc39d47058dee1c12396c72d0e911cae39687388d9b1cb436646cb8e8e1caa364c7470d9119ae3ab866a8ceb1d5c36540178cea005a338c671002d19be33780168cd719ac00b4ea380c23a8a367c0f900be1b3a741c5411d051d6e047875a845301ac11440ad811602b2055c08b0155114e0488452848301a41204273811e09ca136c08f04d909be047826e84e3023c13843fd80d60ff20a2c067028902a604580a8814f022c053417b811a05ea1ffc06b07fd100603584009d0f18cc7434e69875239a271fc0691c7d3c661658ed29d97174c32846df8e9e1b7a0cec0d91d95066e0ce864f03353c5e2eb847a9dd306cc03083111dd1100e03584029e2b159c789c1c30a9d3b7607784d4872f191c327839287230e5c32483908e331bdc38c46af8d0e1d5435746d5802e3b7436a4f1181ea04da787c03107c13c3609f810c9c9b104475f42d7811e3932057c0af0c0a0b5a119c06104651a6634c80ae8d670184359488981e2127c066488391060da44444f0b85ba0332784c37d03b119ce339867a9e0f1a543844f05800601be02e806e9def0e7c77b4eb39d6602ba751c2ad1d453c0e38487118eae1c42780c08f0572033277dc05d1df53ad60578eb502713bee77d83ee9dff0c443564efd806e027a392c72509713bee00380708d3b1a740574ef980ba04e277bc5c108991b962ab84ba8d271a4c05742d78dca0b5a753cea704653abe1888eae9deb017477a407580ba01d277ac03b00dd3ae606b82a70d591c1e02e87069d5f0acc356c05d0d5a1cb436a82310022001475746ad80ba1a0c3568eb89d673acc11a46b381f206c4043834b062205b477486a90d6519b600b80af0cda19aa36cc72d0db13bce0e583189de30afc2fe4eed83fa3bb272bc0cb09b11c0e3a88702897702bc25d8e570d253bbe15f86188d3f1a7c08842c1811e0b02776c08f050a09c2775c67f0d153ba607c813684d70d2c1354ee7838e3b9615e83749dc7021c1354ee186ce0dfa76fc75f0ddf1d643774ec9838e0b1c1ba468f8db21cb434742938116039c1498ec88583080c16082729dbb1cb433a4edb8c2617e234dc69b015d3b6619883189daf151c32c4ed586d60d3a34fc69f0eae19f2769c4a101993b060718ec08da31d443684ed18d8e19fe3a8867e9d9701847654ecf80be02bc75a813a8ddb1d743764ecd81920de2765c03900dd1a263ab86889d433a8416a4ec980a6029a36bc7570dad3ace75986d09d8f07ac1cc4ec583520604761c0af013a1a4c3aa86869d83022c02580a6914f177c45346978d2e02ba75fc0af07e21a5c385c7510e153af61cf84ff07e93aee07c8eb09d7301bc001813685a7026c16986e78d121d5c3734eb78122126c0664eb19d6202ba354c7510d513ad63548eb38ea21a5a758c6991cd604da352c7550d493a7e02f803b01ae1c1e03780af1d3e19ea35ac7470d691b4e21783dc8d9f06c409b46b18eaa1b3a34ac7570d6119ce3aa87068cdb1d5c34a400982de1ac435a866d0ce61a5438a80af0012112a355c6ab0e8e1b4a757c13700de1a943aa867a9d5b1d5c34f4eab86620c72752c08f1d4919de33b86d49d531d7c39fc7590e7d3a9e36a80af0cee1a6a752c2c304dd3a8e0fc82309d4302bc372c6e51d3f1d543494e9d8746164a74dc0b5016e0de23a6c3330c7919e633c874c86e70884739437186e6031c1b84e9981920dd274bc4a10bf93a561e38e938a7e13ba748c0ef03e53a3e17883069d1b073c1ba8e8b8196153a744c65d0c793a1e32e863a8df30cd432046e98df21d743744e8586820c1a741c1e50246067a740c4af0c3139fe03f84469cfb042c73dc1090c610bb673d863085bf0bb416f80cc9cf700bc018858e8eb70b04136474b8caa182426dc75b0eba1d2a268c4d10172136a73cc5931cef192c2774e75803a00c41ed4e73866e0d541824e6f9cde2e8c2088b949ce3197c3214e6f9cda2e9c20a8b929cdb109c2078b9887f701ac1fd4e6b8e8e1aaa100c0bf018a00d20ffc1ff040218c2734c06b09460fea733c6190c460afc732c4ad0199398e33086429cc318cc3204e5f8a76121272ec0b3018207ca72dc5130c85396624f84d887170e2c07682ee9caf1d543924215822e085401a4e558aee15c43284e538ad215843284e518442166a21bc49d00d610bc1d083fc8453127421b83fa843308a410c80349c9f150c3284e4d858a09ba725c53b0ca139263ae875a9c8f197c19a8e458a2e18fa721c4df09c200d2720c365069938fe10182c10481282625984b71411) (ReplayFast.packedGroup 6 0xaac069869682db0d2c13c86b702da000c008868e8d6f1adc35a86d90d1a09ac002809a8d1f0a94347413b836203e409d4621876218c230ec61d0c8a188281cc107028940de0c9882ca06b129c1d884529def111477b8448a06718d4818c3330c7d40be29e857ea05b0c9c7e8502b8b0a164a814c2f5023e0c2a813c35f0bae029414f43cf877e0f3c01a5025867a01fc0b34f0f803a3c3a811c3690701408602a80aca03f18cc804501ba0361f1a80ec08b011e175411282a0a037022c04782e104360a6280cc21b0619405e33085110c7d1f1e3e3900b0fc540366b98c0304f2365a805c3430cc2402c722c5171f8d1f1e8068e45201a1a6c3e38343017e02f405d808f0f161dec80b8ffb10ee0de443d85f9200221ca80bc8250132405c1328872a02f022c0478be0a01b3fe48068832a02b09f45f0460989661822809c6330c7940461cf866ca01f0d0c804500d8cc20d0c805d0070c794026330863ca00f02fc05d8091011a189c2a7852e8f8f3fe43e34e458cc20d0c048808d0a6214b43138e449ff714ec7fd500583e20e62801c1f1072940061b58fce9fff17343284ffd8a8612027fdc5cf1ff93fd628384ee9a53087414c472d86ae022c04782e51fe91a6e1ac808b011a3fea2f6c5ed0e5a1a6a5f8c27b04ee2fc25ebcbd704f234a27fec091011613142404ffb8a7a07ac0d04ff98122023429984dd0a593fde3b287350abd30be1ad8c2e9feb174414f4f618e761bc265dc48f1ec130be10d82a097a7022c0468bb3985e2ecc61e818317a530be6178cba9fe709441cc4ff189b212027f7c08b011a14f40f481a09fdb00a405d8144985f30bc0c28bc6976705fc0c08bb29fd701540554fe9840a081c3184fe79f6e0d7c0544fe58a9e02d426b4f039e0611327f1c5670a9d3f8607884d69fbf124c1cf85a507e93f7607c8eb49fb702242488692974b0acc0dd86969587034c06e8ac28ab315542ac8ba49fb307d41064fd7824a0c327e9c1c101993b8e07681c30199366e25584008ce734746f98d9f0ce607047e94673871a0e1c6cd43ef8ce60fba347c27901361a3c7714fd5836203e40b642d581aa181402082d49fa70af41b74617819e00dc79a856b09a605f430b4eb580be3ad2373c1f704f63b8a16ac45904fa027c37382d4838b071408181449fa30bc41ae83069f9f09942ef8d849f9b150c05281a4911322241cc4fcb8a2e39c2444c8890b053f2639a87649f8f0d147314fc586823f0e09083069f83086c1824fbf82520ce41834fbd8cc219427ddc6351d1120b607e817a87c720b41f14fb989de21a63158592905b21a4288882c9d2b137474a4faf895a17ea3d5c0e909ad0f8e41687ab0c8e0f8c429c4dd09dd1eae3d5853310591eae1f187ab0c4e13bc41647ab8c7621a21f1c3e30f5620b240fc65d0ca11eae1e888528eef173431143e3876a020c044881f1f5e20b423087230d86043c042808303121ddc09787aa87b30f6401083e29f6f03a40554fb580aa11ac7d9c3a307b53ec631d86250b293ebe7d4882c9f5b18b42cc4fab86d219627d4c53309ba13c27d3c4dd09e93e961b383509f4708841844fa18cca0ba430d4f9f81da15e40e18e669f3b198c3284f9b80fe05aa7ccc6630992160a7cbc62b0b2a164c02c83a507b53e561aa86509f270bc41844f918e721b6a7c7c3d10b31171e2ef85c69f1b07ac1ca4f8b879639e27c4c58900693e1e32686490c313e1603f84489f07199417483989f030b0c1ba4f7f8b12161c01a4f7d89ba149a7bdc12f06153de609184f09eef0b441404f758dbe1bc27b9c1fd04d93dc604480831ed53dbe19b830c9edb0b841c94f6b896a117a387c0850106075c0c34677893e133c066400d80c21c3c38586770d2e00341194f698112124c3494f678c9a193c23d4f658a6a14b2675c3a108620fea647c0550151322e64581b11ec9322e6478c8b037233aa647c1b7036606ec6474f3581de3cd27b2c1b5036632a27b0c39f08323d827b1c53d03493d861f886738ce601c27afc04b01513d7625085f69eb70714081817a8b03175c241457b8b02191c2bd46c581361b140ed4f59821205ea7abce631ce207ca0ffc63103fe00d42c3822a9eab0cc40a24f53836e0c4409b4f5182f6042c2934f4f819613527a6c49f0a9d3d2e2a086509e930af41774f47875a0eac3184f4586ba0c12751c31101ea3a8c35581369e873a7c1ed4f41893a0ff279fc6250c793cf617883049e770e24328461788aa027230ac6170c2a1942790c0cf1e413ce606584d29e6f03b426984d50c2a395279ac56b03e5222615e81cf111139960e78e6481f703ec0a24f3380b20f6a78cc1cb00ce3c62798c1db013a1b1634486c49e5f3a7c1ef4f2d8952100a732c2cb1cc93cae25484008d430444350868a9da33b440ed4f2987423c9e25483fa9e4b127478d4f2388ba0272790c03700dd3c7e24e83fa8ce304e473586709e3b19ec0ce4f1b87420fea392c6930e493c4616585fa9dfb0e842014ef98cfe01c277bc49d08050a76264862285330a743268298833306640534ec58d163af633f806e9d730e841ef4eb38dfe0e02753c53b03e53a7e1d383a50c6139b616583768d3f1a7c037475d8cba190a3acc7350ab50b4e069804104fa0b4a18fc0ef09a50c5e18b8629063d0026044800885a7020c169475780c2)) (q (ReplayFast.packedGroup 6 0x2b0e145875380d601943a98b8508422e623a9c065081210545c7428b9ac631dc6388b970ad603040118019004a119423984711ca60c041a18753049e2d6c599813307a208ac145903715852cce061802506be064c1368ac380ca2b0c06180c100d2019c198836f20ae3f745808b3d16462b4c58c8b4f17422df23a9cc771ac631c45cb845508ca11cc23883431ca613142b580c3018202cc81e903716b60bbc14380c3018201a4032805b06620dbc82b8b33167a2c8c5ce8ad316622c643a98b7ca0af01ac034806700ca2bec59c8b21159e2c4c5a58b77174306043594b3380d2019402d8415167e2c9c5d08ad716662c745c0875385661d4a5adc06b00ca2d6a81ec06900ca40f23a9c089091e1d4a7eec06900ce019420a8b05167e2c9c5d08b1d09fa0a9c0d58089091e3f725adcb6116b610545af4baf86ae0a8a5cbc06b00ca2ea45cb8415175d3866013801908de13b41ed4c719ac631dc0328e1918e215940ac8b6e98e331dc70c905718e201940ac8b70a0bf0fa43c14c7180ca104463850579c32417c63b4e199ac631dc70c840d084a107c1da806b20ae1594715505780d6056482b4e199ac631dc0358e190aca05648348dc720d710646ee506980d6104c833c42b1b9938de2158e0c9c3338640ac81551a2d38660358e1902b2372a70cc4050826106471b856d0ae6419c2758e18a0cf386406b802700320f7c1ed85d308aa11cc328815920a6338465e8c00a0cb2dc42058b649ac716e46b15063884a389a82fc06b00ca05645b34c85990a10a42158e26990b38842168e2298ef01ac0328c8515c631dc6398ec5885631e263bcc850b7201940358ae318ee31e42168c750aca358e3e2884a990b3b142098419082e320c6408c850aca358a65ec1811979416e574840f15cd3b160328aeb00ce2b6456f85b91d8a2b6c0ae8ae9081e13f4573856b10693b160328aeb00ce07440b1905b0aca3b1282dc06520b53b166a38ae68b7301942a885b91d8a416e6b18aeaa09f1c343858e6b0d2e002c09c4ec5a09e15442dc806b00ca3b145b381591729413e2a8905e9d8b1f148278ec4a0a3102c5c44ec58b7201948288ec516e141462dc806502b2358c5d44ec5880a01942dc8b6d0f8a102c7628b649d8716142ca475380821d4a6acc54318c931ee032825a98e305645b54c439ed219ea3fbc0890ea116e62dc905b105601ac3fb8c43085a31c40ac81531a3931c60ac80d7084a10b420287c5018a02cc0358e0b1c42134c22a8473182600dc037867d0d1202740be80230032313c632c33d0265313e09487b498871f1482790508fef105c82d85b902b210640628d591c7116e62dc84191ac632122dcd05b105610143e280c5016601ac6398c7909b2134c420842d084a115463a8c6908ca11cc6388bb5006e033c2dc8c7b0c26313c060806b02ba0d0c1988c3f100239b41be8c648b7302240358c7900ce30a40348c4300b6176c15a85a1092616d47d0815d0fee30fc0eb81ab1d8516d62dc86250b69416e035905b18bf315420c8c5ea0b7416c0aa906180d6417282fc7c5209d417682e842d082e373282dc06700ca416c0b4505d9b9210646f1505b880a1f14035851b09d6416682c8425081a373282ccdb90832370a82bcdc7081a36f282ac61504bd414e06090369d8b13ac28d4cbd806e3b1404e46a1830a1a825ead053197a060c5ea5053830a05fc5e4505180d60564713504f8a0a20f2536c06500d629b2826c0270032173c2e683dca0970e7c22550498266058271ec0c301820e0c1bb46a18d4202726b2c06b00ca2d9c2088b709a8f01ac0328aed08222b8a3e5c33320851f163e287cb1057358c41547cb9a8e1f2c06280c301820d2482183771c7a20646b287e706d2153c6d94e3d8a321f2a6a3c3450cc21f2c3e2863d0c66358c4158e3d1a8e41226b2c5190f85351e0348d651a8d38f628c88129c5b17342c94bad86ae0b941cc432f8c6a0cbc804482b80d601944158e2b08562e5a415c41308222eba405c5d50ca11f2e3e583491ac637823e5c7c5095e019c0328349175a358c0b481670f9618fc3308e5d1c5a048c4158429101538b6406840f20912eb60358065088d21b60358065175a16945ca482b80d6019c0328ba9160613f45cb47c586921f146b18e2c8f9718d431980c30182190c731865d06ee20ac3e5886d1b6538b6033806b00d237846e58c9f1a8e13f43208633106e35962d18de49ac703146acc0c10a9d210606280b309b2173c269482b818a030c03580690b3a17ec4158d631ab2167c6b2482b905638ac2d08e2c9057168c2d28e3c8f8b0d2428890430f8a412c82180c1018a153c28c85030186412441583771b6621b482683eb1081413640c83690fcd21b63fb836910d9412e06280c300d601a4319863d0b7219742fc482b818203142a790490a22140c80486331082412c1f5882aa097144428c880a90830304062854f00d2210441a88370ab61cbc72486550b4a167c6b1504980d6372a823c659208b1d643b25043818603040348067062e18d48048374a0830dfc81fc6ff0ecd3f361af8fcca07b0b3412d4e4f86ba393a7d6cfad06093bee2c285b69df31a0438684131df51d5e153800c8d6f0a9c3ab46af81aa06d40c18f230d5e1ada119c1f5056a08ca393cef90e4d40ee25583fc8d6f03dc0c1816e8d1f) (q (ReplayFast.packedGroup 6 0x199c1bb473d892a016c0dc84ff0ed21ac606c82a70d263ad433d8f048d031a0420280c50166134c034806700b61cf420c83891b4a358465b846508e6036415381b91c621ac4610473d8d02101406280b309a601ac034806700b6367c6578d570ab203640dc82a708ca11cc70d8c130d633f6c01b867b00dd1a06035842d082e1a0441a855518f2054c68f46818a0a0d2442545b9a0c215a603580650ad21cf41c180410b721a040a986b100d6019c03287828d03101406280b309a601ac034806700ca016c5af8b9516022cf424a81b91756102c2d18b8b08ca11cc5ce8ad30e92034c3ab45b9808201ac03285b9172a151439e87a9080a2eac2058b8b08e2194432f86808b7301042a2873d0f5210143a98471106e194432f85b8906f01ac033806515f6194427d865f10791fde20a842117091ea632481530af91cf603580650f510e0e035806507061cf43d4cae315d21054576473d87061cf420c841719051cf60358c75085a31e22bbc06b0aee1cf463a842918e51cf620b841318fd15de035806520b62b8a1c1c041070608cc035857720ba19242a28405018a02cc035806900ce093c0a9857d09b2134c30985b50e7a106420b8d61196e38ec27f85a5106d1cf6035806900ce156423287a9085a34cc68e8caf1aae38a439e8e1a8f5301ac03480671c5e34d46ad8cb31a3e387439ec499056a1fda2bbc6490a8a101406280b300d6019c032857702a615f426c86130e7a2e543c1cafb164213ec2aa88348e7b01a403585b500ce01943588b01167a21b427f88368d63019427c8415106a1554593457780d601942b4cb6716da10545b84383880a0314059806b00ce01941c1828b20c22d9c5b684090c2a2d9426c84711caa05a2145c06b051615a420b84131bb115a66e484291b8d0e0e1c182328ac301ac0328ad70f510e0e0208383071e101406280c30166185426c84d5049e0bbc32f857708aa09d42b486810712106420b84731a4234ec2b08c208d03010403380650b722c0427f883c8b73010427c883c8ad302cc20280c509aa01ac03380650ad22e5457d84fb107915a622a806b0ab211cc2b4842d1a6634742b08c128ad301ac68f8d35182e158606b803b1dea3bac04f45598ab2382c2168e0c8ab3108c8314389881a106420b8e1687071514202865102a615f44208232852b1514035806700ca2c845ca855915f613ec41a423380d601941198729052a2c145c94295882a105c5d3423384662194582423380d601947378baa808310142dc8c771ac631c402083830826103420c84170ac21cf471984050826103420b8561083215a40358e1708e2194458e905d01860304059806900ce0e241278d3b1a42358465b803b01ae06ac037867b0d021ac436481db052a0bbc3098e3b0b4a08ca14ac295206e30840c08d008ac31e0c70a85611c211cf60208383082e104c63b8d6318e215a439e8dd902a6160a39ecc771ac631c40208383082e2c6458e841900d601a4033905d1a42358465b8da501ae06ac39e82a71dfe0c3c71e8e00963b15ac0a98de0963315a456b841708321034202865108e2385a56bc41710cb10642098e32870731c4020806b190a358c638804115ae15a420280c100d601a403385610ad62c646e48caf1aae347406b81ab1c4e109470584710ca22c746cf82a70e7a3bfc1878df3070639b430d85b51c5216843018864963b01ac1c4824f1a6600ec03580691aae030c059806f0cf619f43588675163a0bbc3098e290b4208ca58ec1f504ea083a58ccc71008201ac82e8041085a108c6b18c7115ae15ac2b08569080a01ac68f8e0d066211c43288b191c7a37da58cc06700d632cc0d580d700d23abc6ad4471818a02cc238904d09a92b5e0358b188ad301ac56b8b050ad22c66712842d1c552c160358c8495af104c20c84171c7215a47194acf836e3bfa020cc7100d601940208e6f173201ac03287a99cde2eac03580651cde103c5d34783804e006427683018a760f6a145c06b00ca2d9c5b6840f16d501066b18c71172e019c032856b02d2358c63b8c71172e15a42b085b9080a0314059806b00ca0a2c26a8041060210542108b8517424134567806500d6394c2b58b210182008c1a187831626064c0bd478381a20194035806715f606ac0348b39018603040c081db0d8e1aa4774837516ed1dce0348c7a860310142b48561060202cc06284d500ca2e8456b430180d2019459f804100d601943d48b99080a02cc06284d5209a394c041856b00ce019402d8b05164e13f40d580d10ee6184c5d882b5092e1694180477380ca019c58284fd16c21dcc58c8b5304f21e0a58cc0c3004a09b23b9c0650ad62c9c0338b0509fa03041af9037163a06043b947a980d60194362cb9908122e3a180ceb5209e004c1fa404180d601945ca8b3300ca15842b480b3080a031426a8ba115a6009c00c83dd175615842b48fdd060215ac0328b2301a2019c58081ab01821ea413a9037163206043628041043a2cc23d4c06900ca2cf40358b950b4615ac5918b4f16b6184c2da87a8969f01a40328b3d00d62e54068808300ce2c040d580c3004a0a9c81e827904da2d3a81ec5ff00b6417c7504fdd80ca01ac5ca84050ca22eac826840b17152e8605980191fce3edc561c5d10ca10a2e638806b00ca0a2c5618b7d972a2cce5c5840b1755) (ReplayFast.packedGroup 6 0x582146c28d0356019c03581af196229b40208065021e0a5c2b28162852f019c03580d70072101406280b309a611546598425195601bc239867d17761a242b4428d94da010420280c501660a34269884109b20a5c15684750a6a115406b803900d6016c32886150c1e124c212806f0cf619f4344856917e6306460782a708ca3da460844938072305c6d085691dd6067223ac0c50166101426c884109a611cc234847501ae00e4035805b0ca2185430785b9056a124c2128e07188601ba249c2b501ae01ac02d8e1d1b423da478e42ad818a02cc20284d314da01ac0208069055a2f742398d53084a356a156c06700d601a464a80f5018a02cc269845501ae00e43504297852e101406280b3051a134c22a8a6d0082035c01c806b00de19f4344856914ed0a5e06280b3080a0a3426c84d314da010406b803900d6030c012847308d201bc33d867d055a0a5c1368aa7007201ac034806700b610946ad8cb31c3a361c07a8572855b035c03580c300b600943b982e30c2609b424982ad0b723da470384251c3916e670784251c5d0ab615a82ad1b11124e035806900ce32546aa8d3f1a46357404482b109261d42146ca6d0082035c01c828d08ef3af4363428d8aa229b402080d7018201ac01181db02fa0a340bd8bd4851b05f4032810f080a02cc0338019015214ec2398469051a11dc0b1428d816605f400c80a702fe035c01c80c100d601a4033805b00460a3414b817b19e233046688cef198e32341ce8ef501ea07e433e45778aae20aa2b9c39d03f115a60c2856883f3021c0fc866a8ad3034404e438f8182008c0c7817a8603009c00c85390601011e02386ae851718ac27a42338a7e0f4400ac86909e900362d182a701ba00341fa800f002a1ada020c28b008201ac032823320ca2d9a119c28b046601ac032838f02b22b8a23bc5730ca2191406280b308ee2e8426a44e9882241421c7c041051608cc1c7806508160564570438f80ca056457642959da201ba145c38f084a0a2c14a84e900d631e214ac041052915862ba884089db38dc704438f80d601041458db90466056463443838b9a40aa14ac06b20b10a2e020806b20b208cc020840d0832056463740418466101406280b3004e00641c1804107b613ac14a841308320a2c640429580ca1014013801907b613ac06280b31a8e2b9c145c50b09a50106145823302b211540208383092a0a2c20282330a8a030c06080b300d2016c2b484ed0a7615dc0dc84ff0ac210646408c4508e2119423984c50aea31f45db8c4101120a543588c3318a20e3c1778fcd1ea115860dc8495018a030c034806500b62b9c56e856115da119423984c50aea168c5728abd15b61d24068870b0d2e0ad42fc8aee8aef0194033857689db01941c1804100ce13b427f857795b2106461544ed8ad201041c1840509da10642bb438f871e3cea2bbc4ed08aa125406280b300d2019c02d8c81188a30ac232847309b206e463e8bb7011215dc7ef8c870c261ac46284577819e02240348c450186016c01287090e161a2434b8737055a09d41368c4889db019422a849500d2019c02d8ae715b22b742328ae5073e13b4576456d82ba06922b4c38300ca104c2088aec8ac3020c0448abd08d62b921c1c06b00ca0e0c2b08c731d8a2b8a2b0c28b09d30564119441786d2195a1c1c28b04660104202838302b215b40358575004e006461f84170a160f6a20bc06500d62b8c0338c2901ae06e42a88545018211542328473176a00dc14a8c311ea205f47984383880a0a2c11980410a8a031405984d308de11941c184e70a4d0e0e1a4851a851710141198041018a02cc035806900ca009c00c828b070611c420b83db08aa119423984e918aa2fec2b084d90ad2414c82a45698a8a14aa2b0c06500d62d9c06785750ae6343c3289053197a3372274c383080a105c02084e900ca009c00c83db08ca2da422a8b71073e01940338af500d22cdc24a805b09db168c3a487090e22112a274c041082e019c20c8ca109fe20a220bc065046601ac2758c5f15bd0e0e0328383082e41ac5b544178706104c6b2438380ca01ac5b390671b8d0a2e2028233004e0064274853507b508ce20280c50166009c00c823305160e0c276841708de0f6c29c84d2882f01ac032841716ce108c6dc4417882e10245b244ed87060a2c119840500d6019462d8b6d1b9238642068dbe870708cc202802700460064276853b0a7a14e41ed838318ca15821c1c02300320e0c03580650ad22b8c2118c688ad3105c2048ae089db0a2c1198405018a02cc033806509a614fc2a184ed105e058c1a38e5c8ac301ac0328ae918ea103463644ed8466101414580c50166134c2a1853f004600641c1c133068220ba14ac0d719790a2e11980410a8a101403580270046006414585770706054c2b082950ad2388420f8e0b09da35641ed456980d6019c21184291c1232b427684fb10510e0e0a9857a846708cc03385690b72106420b8cb700820e0c2b485b90832105c3a9873d1b491d4e0348d608b7315a403580690b72355c2168d5a8b7315a403580670b721ab6657842d196516e61c1856900d616e4340cd9f085a36822dcc2a70ad2036402081b9070616e434085450d5a3bfc187875309f60d2441e4753880a01ac63a8df30f521d4c328875788e215623a9c0c30182)))) (q (q (ReplayFast.packedGroup 6 0x29b60ef80cc948308fc2da4a2587623a723ccc2070f31288e1e4902a944303bc26c4a1f894e17e24fcc3c90ed127de2c289da8eb70b843ad49f58bc21952436c86d144927ce03f844493b718cc2d849d593b617844ea486d8bc2287a432cd911a12155c6ca48418bbe179c4fa483d83c20d1c1ca48378bbe179c520482b8bbe179c51043418bbe179c49b430186020d02414c6630afd124e2498168804b009406182728f5f177451145cb8bce172a1c6c38d13f11ea626286228f3307f42ca47958ec6195a3c9c2270b311e0e2f08656837b06f4066477380321e4a3b4c21d0b351d6e10e82a28eaf06f40f947539ec2172a3a8cedf0cad1d3e16285f882db0aa40b64749839a0512020c0dd00811d1e06d8ef88e7b2fc45eb468f81061a3a39bc0611749156624f8fe4877312bc1dc44e9883213a21c4c3890ab105ce0da81728e5300ec7ec471181aa3c8a14ec663053909ae157826a8d9b123c3a746b180c61d22357c5391fe91ab61ae8fc28ad300fc2b446a58cca2eb2350c347202d1a7e1aa8fbe8d0f0d747e2468180be1d1a339c0cf0e6d185e32f8e5a8beb0d6c80e446d824240b2147c46d051e17d430b80aa8cdf114c26e83a309e9185e00f802104da032c22945f5816e02e4136803308a517ce2548cea8b73048c27a45778692190a2b9c5b90112020c2b987950aee1ec4259845f0e361ce404385c90f5d15ce3d385770f6215cc32586450112020c2e987af0f3217cc3a1873b0e421d8c7b8845f0f4612bc30285f50af2144c3db45f58a8a19543de45f38aee1ec404480870b8e1ef22dcc7990ba61e9a2bbc5cd0f4d15ce04480870f5e17243a286e30106021c140877d0baa1e9a2b0c3490c7913b6319900e833303940cc44bb8c5a16da249c0fb02d511d629c84f088e316ec52643b988260e2a1c7c38d13ee17744fe438d8bc2177c4f943878b0a16c2180c3011cdd0d061808ba70e522eaa180cad719090ab60fa82b304610a5e0718f5e852b1374294428d8c623a7c143c58d0069080e101875a8093012420e83b8850b1974117c3410c7907e629e835f0cc62b0a0cec1cb06ed043e0fd8240813f17cc06585f481370aa407086070975016e02a80a68083061404d40238a7e13d200cc01906920cf43da401980ca067400c8d6516d50066032819d00464194020806500ce067457a80f500d22cdc0118405018a02cc02d8019159600fc146845508ca11bc5b4848f073e043c26c8137163e027c353822f03622c341c79054813f020c0348065166e030c02d80250d1219ac0fc81f5168a2cb41368275050a027c0698b56845f0674032805b008201a459b806715ea101400c8acb051a1154011846516d2123c1cf8137163e03d406280c1027213f427f8b6d1fc62dba09bc03f010603d40d5856901a21a2c34386a90cde1a4c1178136821f0a5c020810f00ce0194143428d8082043c20280c50166019c03284d3052e0a1e2ba8166803311c406280b3003211cc26984d51fce198c1808650833b008c20280c5016601ac2098419033a033c06b905920ba37746018d1908e615d4269420f8d9a083a0cec041007201bc01184190826010401c8405018a030c059806b00d2019c02d80250cfa1a2482c905d1a9232846ee82970aea03d4269845508ca11cc6eb8c03073e027c0fc827504da35ca013cde71baa17046b8402380d629b40139059033a29b4020806b004e0a3401c8405018a030405980231b9a10ac6e3857509a611542398bfb019e01bc33e8689013a05f40c1817b19b90676536806b20ba009e1468a6d008201ac14384930d02124c1c6828d008229b4013806b080a0314059801908ea321414a84d31fce3952013c4ed01ea03640878405018a0304059806b00d2016c6428573004e0ab42168d5b1c3a0a9c0ce867b0cfa1a943448f531bee0e1c30b85611c550ab606c80c5018202cc035806900b6355c1568e1b054e06741c3867b0cfa1a2430b85611c49009e013801908ca3ea41ed4573982e10b4609456183723f6a276c06b00ce1ab2249c15d0519026e13e809a871b0a34536806b02ba1562156c0d900d601a40338caf1aae37cc1538ace850f0a1c1c6840500d60a542b082ad071713b420f84251c450ab606180b3004e006482682ef0bae17541ee4295880a01ac3ab8c84850f01ac0878405018a02cc0138019050e0574642855909a60f6c1ee857109e218ac1278594850f0e3424982ad059a0744035840501860304059806900ce008c0ae8c850aee15cc0f98f35098a0e2c143833102f60dbc14a8c8b085a356c6598d871d4637da2b9c35f0ae515de06280b31caa185426c457382fa01ac642838d09260ab416681d101860304059806900ce00941778615031e0cc4136836f052a10b46ad8cb31b0e33dc3598df6852b01ac0348067195e304c3398d57019e0a52156c06b055a057423a4493818202cc2a18ea688eb32142398558855b02cc00c80a901560d7c0358405018a3cdc0ae8c84852b06dc757428d851a01ac543428d851a124c536842b055a010406b8039052a11d2249c5510aed11d6035806719650a36156828d14da0104033806b195a03d406b80390d3d0ab61468041018201ac011817d02fe0ab40bd8cf2855b01040be8a6d08560ab401180c102f50ab60bf806b19ed0a560d58294852f0104087806700ca) (q (ReplayFast.packedGroup 6 0xf141eb8ef904010c8612483209df30cc409f8ef09deb17f42698f869de30c5c12185951dd318b4312831a9a8f0f5c1e28e8305d22cb41988d4705ee3ba4777c589042608dc1044ee987ae2cb41e28ed19c6e00d224fc2eb1226150476882230156127c73dc6630a41127e48985410b9a005448984dd0b9a0bac16e89131da2088c1098773078a164431c849f165a317c01a8e431cf53b4616e82eb122615042e6859b0b2a3fac315858904823b44324852105ba17342ca8589048218ac175859b1fd6244c1eb83c51da2127e324849f1c5d3b462a0812309e215b40d2815b04b93b160558fb71a4d3af60cd81c502c13aee05d854e8b5716ac3184eb5839e0dd26c9c49b09a5070631b85b683433e040e081c703412cb62a081231881277e31686251b2518562e686150c222cb224fc49f0c3212b42fe4985930a277a759c5891acd3abe05980c509a53aa66ea861e8a43048c0f4850b0afa066c29084f084ff099413f4ea78c9206926b3c5cd0b2934966b390151a49349e6ea861c8e7b1cf46b48be304fa349a72dc0911cb522ce1b4836711653a8e7a6852a9d3b189c607490382ee240a741c2b904dd3a062a7852a96db2db4229426d857209b2570cae10cad32be05a8cae9cdf3684736cdd50c351c4602c85928087010c3884e5d83fa09c272dc3a30069382670488b09cab13147db49ad8242059a4c2c9ad06ca2612729c367070132f6227847a90cb21941be8cbc97ab080401a84d301862f5271ecf412076187271bc53709ca05dc7178c7d0a5938be29b8d570a52114c0bb82009c5705d42944da18c46368430d49618c6e0bdc318495192a225824a2c367128938a639c85c49c3b0e846ba4e1b8e92058270cc4dd1aad385618e81070c61383e05b80b506e9382646e82651279381e208842b16cd38062ca862d0609046e08d80349aeb0bcc17a803485ef0bdc6ba4d4780d2030c6a34dd5816e02e42fe4ce389ba338a6d0c4a109a535d617c8034893f127c2694ce38a6e14b40ba854f095a127c30e46b399c635d46a58db70d66328a4c9cddf0aae346a3ccc7991b4218724b0c99306d625826cac31d1b2a0c626d0cf3904e5364e18c8d930639367e1b386591dbe0d426cac2c31b27072c1ba4d878b9a0b143cc82729ae715047218035023a13c26b2c53d1f39358e0528ffc9ac304841864d5d86ce1d441a8494b86ce0da44a5498b9b62364c1be8d1492af262c1b5895692a30da41b389509ab705d4296465b86ce0d3476f865a941f28042588a0e8ec31bac3b040ff81fe04043184d598c6616da2b6c5410ada13c2536c1e514d9068e0d081550345355e29b85269aa70cd418c478386ce1e0a6a3c06701820dd418b4d3f8966117a481c4e50a5123ee48184b111f534ee10e82a09a6b014c0554d3389c6114a691c4a9088d348668c8d9706fa36d268fc0b7016a0dda68ec237063934263138f7899ef0e841ff4cf384a6058a678c3371f050cee19d83948a2718cc32f85130c750a1e2c5828698f7163463d4cef878213d266ec211043e00d2640c2ab1d412d3e2a08cdc948f0da42ef8b4e906f20dc6408a4699bb13746604cd1867e1902663c3490c8133060918ace997b155c6d74cb38b9e207a658c62304a2110a62acc550a5932be06484d2995b032426b4cab864a0c1a64ac33d0d591956398875f0ca9323611085968cab151c32a472b8a8e27d22dec72b0b79321e2ef8416990b18a431e4c818bba290a63fc0b90a9d31f6252845298f708e42db4c798b9a3b0a63bc5cd0b3531d61a1816a964f173459340e5833e068c07280aa98e7007c01983da98e3013c12d4c6d8446166a50ac08b012202c405f8ff09423284450a4c6987f616d2508ca110a0a27a2632c4b5096e23b262fc54102463a0c7f581a298b717742e24c55894a153a628c5bb127131262db85b1047a17e2622c0b91fd5310e32285949883023404581a2987f03a426c4c3387a230c61d184529857091431e4c2980be3aea3acc5050eb1305e2a081230a1e13da609c637047e16142d94c11a082195a607c5b70b662fee25583fa9447174c5114bf38a3239825f8c5850b2d2ed61e885d317692f762e985928abb075c2ae4bd78a223f1a576c49b15d92f562fe861c9777192c30c4bb780a2039c05345b98a8216e25dac5890b252ec6125861c802b048c00a4bad884e108420a8e08974b162410985949743162410b8594973b39a42da4b978a1e13c25b6c5cd14492c862e68b2096472c8c7548b6c826f018409b4b0183d240ba32ac6551602156a5cac05907bd2db62f3865495c72d4c5714b618c5218b42d84b5f8a323f1a5adc5470ca92d5e2cd859507aa3e225a9ceef0c452d3e8208416967f3bc43114b3d8c6e0c7258cc5850c6e2c6259bc65d0e992cce262857e96630bac785474d8c6a1d32310c4c50c310ebe1d78620965b3b0c2da82430c392c9e1058ec29647179c2e14b218cba186258ec4a701992c6611f85b6960b0b8c56e4b018bb63a0257dc3b10b1d2bbe253861895d32ba42294aed944a114a574c49b094e187a573c49b08a52b9603f825a95c7129c2fe4ae19d661d9a56ec21d05352b6e00c880e95b314fc232885295af126c26c46f98c6a1be2569c0c906ed2b3e28884f095870d5c7de48178032205a3f3c0190fcd2af628884ee954f0b0c543c1c706e9) (ReplayFast.packedGroup 6 0x18ec1ef856509d22dd4009880988b6202275dc0bf1d7504e60d880f909fe04e43584fdb8c6602fc05d8091011a3f125a2c08f16893f6631983331e0d3f467e8833d0f713f4643d8fd10c6e3c1a7e8c7cf1f823db44014fc186d22d8a7b6c08b011e1f1c1ab82e11eda191414f4f6d86ae3db2783c23f0b6e18b418c4b43811e02345848af316a21ac4783817296532b1c594827d16852e6e5cd8fc110b93f361a58b769f83023404880bf017618cc1a48fc497373f0442e8349011a024405f80bb17363f1631e8fc38c8e197c7404b9b817e02f401586350bfa090459ccb9b0b422ce27e0c86b06922d9a7dfc0bf017a17e474385fc9723023c5a5809117222e6c2e0887313ee218a5abc5d316ad0bee019803105f53ef610d8cf09e03174440f428b8a7e0f441458852804b0a8415180251e013eee01884e31eca3bfe77f85268b030f0422785808f2717541eb87929f3f0a8407380a8842f162410b88529dd70d6c10d829a97772eec2bc46739dd619ca478c91d096e23c22bec1eb0af93e762398c8e9f1f090412b4c7583ce31d25d4cba90c31132e264829d1f3e3e620f7c4cb03de160a057c0e1015d3e261948fba9a93352465083111b693d2e1af8f4a9ef303fc01a4f698baa08947614baf843a17545d74f5f843a17542ca4f518a7e0f442774ba9895a2ea2649c5cd0c310b4e0d881a9036a324a055c37d05520b4a025c04b0155014e0298fb69b0f015c2774d4386d60d3265cc5d51b0d2f166a18cb917893d062e9859a820303f408085289e77150427a4f37864a3cf26a1c18517891e566d585a31a8508d61598234897309ec22d84b880e3033c03842c5858a09ca2e1c7950e76170a79ac49d0801387e11f82589abf40fc81145098cbe142431d4d559c3e35542cf8d5e9c3f168c2d08e1e978b2f440bf8bc49973060c65c4f31859617e2791c02d07b911de01b8476885f10bc7924f1d873e123c1f84f0b816a032426a4c31893630c2782c17b1df3007477c4eff839205ea057c2ab015d3be601883dc9d3f00cc01882fb1d3d3bd625183a908053bbe1d18c7c917f17347d048ad82520c3225cc8bf1159122624484b89183191481548bf918222fc771c33f0442310c182864d0c923cfc2ca4c438c5218b4621863c874f0cf41d34ed19aea00d408b83069d8b19342ca43a78b9a08845d28e510b2a0c241d38057022e00d2758c12f1fa13abe31585290a5a0ec463e4e7b8a6e207a737c22d04b1391e1aa82211c8d39562768345065e38fc12c432386463a3a723c3231e791eae23487aa9c5f16942d08dcc900b0e7c2478063011206c434e871908951eee73886430cba136214ac533052904e63868e6b02711e763dd88050f92151c3ce4caba07e394a402c7c50f691fae3e488010f8a20142a387ea972f0cc418b4adb8a823de2427c54102462e5a425c50f1f5120d62068e12901b006440685471031203e1e58e2c8fdf0d0c0b447c98f92212a3e5c50f19551f263e487c500d60064407883509fe13ec1a485191b911f263e280c30182019c3e587c9109e38bc56d851916be20d43f7837709f20da46534e2f869201ac0338c98800713fc0014e2586ca0c4a6b0c5d10cca0b9430d4d598b0a01ac0348d5899570f2c23f483d8b9a0f2c81546d586b60bc465542ad83ea1b54156475b86ae1d6a020c661107900fe01f804099e30d746b04cc186aa33c25d0c5411981240e2ea876890a7174c7c747478a6e240a3a0c5d5174111fe299885288fb18d472343ef80be3ac2009c47f0c9611f2001c747082639ac3a0801300060fba70ccd750d0d361e10e8ec29acb0d6c7e04d478b262e941e74d0986b61942671c05707b531a60a282f5060d30460778ed297ab142c23a4ba9857e3b8a59fcb3f0c312e7605b80b90bf12df606380c90bf100562e6801506ba088419e8e0095c30d9c60849df8116024424148d5811a0244296479987122df2050ce391c4a10645d440158142150c2e6891307a200523b9c13f063903162e683d518d902862e680c506be08741718b05054602846b28d870f31038e31b823f181d02ae07180aa8c2b161c1e285928a43056c0d2416d81a605b2273c59b0b2a161c1ed41ff86ce2352062c5cd122603142a0818f03fe198c290862283ff17340ff891307060f140c780c5174a139c30a87731ae518560588b2d0c923682273c91303fe0e0c1e2818f018a17345d284e70c2a17bc5b68ce31c5d18560ff8383122617340628ba5078a063c30d861d0c923abc5968ed083ff03142e681ff0cc6188c4898541031e148672a852083ff03142e68ba503fe192473741ff8b9a244c2a08b2d0f6a063c72186150b36164c27a862d0c4a04740ff461592262cb43da818f078a35cc0628913078a1504596818f1d8a13ac0d281e51c6e2f5224fc36715c1063e2e683d718d9031648985cd018a0e0c7618585078a090c0c785411a12303a0c7c0c50706244c27584e7093e1734761824f0486094410982eb1fd60f5c1e28585181e18a431b87731d7a063c0a6810d1ff200d224fc5cd018a3b0c121838312260f142a086510c2218546348b9d09523862062c2eb0b9a0ba416e849f13be3fac48985411cf603124efc59b0b26090c12789de818b127c74182dd05d6244c0628ef51a8d03161eb83c505ba0ba42e680bf018a032417b83751dde))) (q (ReplayFast.packedGroup 6 0x54c05f80bb01220234067833f0c663f12067c59d02a6024c036808b011e1f8c13f87cf050216d45b083310f8e1e2c157880306ca21cc1328be3006e033c048808f1af632ec6bc43318116023c10d8d6504920a62140c09300da054c13f82810bea2172140c7cf0fc61f1c3c588030bb621cc43d82651a863b7c20b427f8fc60c94178823f1aca16d412f825d0f16176c166820b10e609fc1328e290db5099e01b85bf00e21bdc34241a38116023c1408be50db6167c714415381261ee4805834900da068c7f6815f02a5068e05e80bb20160d241ba8635166e1be478387b30a321eb42dd879682a702ec058808b0052006c04686410c7a145c28886470c92068c0f990488277192431e413988320e2a068c0bd01760dd2050c48f2021025e2e980a08127025c05f80bb0122023409d8092814328541e489de8127024c133839b0142025c047887310d61e2c06887e304ca0cc409c40d18126099c1cd878b10e61f8c13280d102a609145a240d18116023c12680d084cf028404b80bf017a023c133832f05d20b84439886b0fc617dc43b878b04ca17745aa8d890496168c6a042678142025c049808f04ce21cc435826905c61e2c3f182650696092c12a8138869702fc05e808f1696167c2fe8b5484f309943f1426984ce02f405882ef0bea1ee2133c0bd0162022c047874d166e19143248d3b05dd04e669e85a31ad5028604b8b190125025e04980bf017a025c050813904a2092c63c82668273161409c8f5f0f8d099e2fc85b48273161405e80bb06de3d7c05e80b105de31e412783f50f9e200c7e0887a814309a41578093012e099c05f80bd0bfa04e40508b9084d3024c2ea809704ce02f405d808b0eb60b8c1b7813909761fe2133c08b011e09a42ea875b1ebe087412a86250542192431e826684d3094412a80bd01621f1c17785cd0b2a18947448267817a02ec1b7802b04821f3c40187e310d60d943ca40978126025c05e80bb01160dbc5d782ae82a7022c04780f9965203e45628277159103e613c827b1655025e049809101160204047808d0696054c284876b0f9e21cc4018fed0fc60fcc1b28b0f168e2b345bc8b5915ee099c13480d3091e0e7c0d880f9100a1a6433686b5012e05ba284c09302a60d2c28483f502721fe2284c09302a602fc05e83f50bfa04e425d865d0b9a186a09cc0bd017e17f4015824102722ce225dc0bd017e17f4433886f0f9a218c2ef836917050fd605f80bd13ee17e42e6865d04d50286050813910c50fce047808d16963f3458941398b4604e2135c5850c6616dc6158ec282a7054c135434b8116023c3e385d506ae0a7a135c8730f9e02f4047802b0696200c1cd878b04d609041238c7910ee0b443f1836504ca35a2135c39b0f160d2c40188730f9e023c135886b0b6a3fb43f185db06ca099443d883f1af2325c27f865a84d7200c13583650fc50e6e045808f1a510d2e1a18f6c81270d2c049426b8116023c3ca825304d50abe05e80bb055d0d2e0a9885c855f1f1c1b7426b85321cf43c541738c5212ea0afc091011a189c0b8900682a702fc05d8091011a054c313815f0a9e05c6298852c82bf054c0488627011a14ba0a9c0bf017602440468fc502be331a09dcfc30e9903461238d24812704ec04980bf017a02ec048808f02a621ac43787dd065e0dd43fc836716f22cdc2fd80d110c5054e09d80931736167c05f80bd0176217443087db065e0dd43fa836717062cdc2fd413b81262e6c09c85a310a904e605e80bf0bfa02f4015824101222cec04781391682167c43140a19fda02f40158241017e023c2fe80a101a204e42d187cd10de0dac3ee4139966a17045a040d1968e17045c140a1817a00ac120809116f22bf459d8d5506221f32049c093017a02ec048808d01a2028429740d181263aec05e80bb01220234298852d0143189c31585b7047e0de2049c59d1736018c048808b010200b400d808f011a3f447ec8fed0a12034464580a115e22afc5798b0315fa0abc24a839f02722bfc04986cd08962c1c22a845b1f7e2be421d83dc81270abc1a587170e2a1c6436c86b50d3a05cc0b88093002209aa09cc06301aa3932068cfd91fda142405f80bb1ff2034409d854f011e02445a6808b158e18cc016801b0cbe144c31d83df0aca04e45a4413b9ff218cc048808b005a006c046834b15822c5475d865f0a2618ec1ef8565162204e600984e91011034605f80bb0a9e3fe4319802d0036197c289863b07be159427487d481433f647ed8fed0a1206dc2ce80630122022c040808f011a04e45cf8ad516362d44247834b055e0284384870b0d2a1a5c7ea80d103062c940a98aea814302445cf839f091e00b400d83f507e213f4202840b01422e3428883de827306dc2ce8091005a006c047808d092a13fc09c8b15169a0d2c157813b07ea0fcc1cd8405170e3fe41ef413b8122023c5a6808b15a2125403180810e121c2c36b86970dce034c597824f16b904e62ce808b011a1ac43848695027604e4560834b01f205ca09dc6b10e1a1b2c73584ff092a06dc047808d161203e409d8b4306d6152209cc59d0d621c2c24a81b700c602fc05e8081011a0abc09c869701a603545858b1704923b6c2da45098b3a02440468b79161e142457b813916fd14260488b7901162b34319802d00363aec32f85130a12) (q (ReplayFast.packedGroup 6 0x221e1b38365110d29a60eb8e5285db3d64176817a893f075c24f4a678c9e193475785988db3087463b46d78dae1b62532c1050dc9298e31686290c5e3fa416082c50b65297e77f852c94bb0dac76b49f986d61962093c50f07f639a4254893e8233046409380348dcf14cc37342ad81de0ab2284c4110a1116062998580926b113c7dd407581b201d2497c02f126906ce315892e82db06cc0b649e1891e412a1c2c3851dcd15f6333857c93a7175c4fc47dd866a1f72386c0f10e19272629f8cee930b0cf47de40718cc2034201bc03700e11eae24d87aa8e9f129c3a7493f8a663df2432c0e91f3907460e88864927b0be470a493b8c6616ca49ac01d1c6d24be2718e9c8adb048c2b649258a6a32f248dc5d516091b467348f25090117b6365825e80231aa436880111ea506ee0dd86530bd92186312862d10c1243e7ab84928da70e843694759923624fc4c289250a8e1d6247cc547208d099e2a3826691d3144481841fd83fa0b12468c6331d86091477d48bb88923bf4223487f8a1a3a523acc93d0eb223e428c890f08fe0f2c497475991a224ec4c2891b124a24fc282893d0eb223a445d87650e6a15744878b4f10fd22ee49f8985117624923acc985124a12dc1a387590eca1cac80f89348eb326143ac8924938f0d7c78048d191a224f432e863b0a22243a468c8d1121d26de28c85be91a3189c49f88d110fe2e8449e48d1930a249449e865d17ae1d3447488d104cf075c133498f8b0a3bec2d882c9131d26ae32f863c93470d9c770903f0cb1268623e8144911340e407d84f08f2f199c29e835911121e5a4c8c50b15b5263e25685f88caf18cc2c28ec31856303a26dc65709b6182a2bec53d0af9261649e897f8a2e0d2473846e788fe1b9c7be42ad89420ab2402c213100925be164825e92bb198c29d8b3292b70f441c143578baa0d5c1708adc8ed70d5c332876a92b3256452f85e714c925662ef85e114b925465318a690bba299a14cc2c50531253e3338f94929b2ea431142fb85f63d1a4a2c2c70481245e1948f3c91e30c14314863e91b7090c30d48bd80960582374c6e906250b9e090816a83db07b417348bb923623a446d88b586ce3b5a308c41d11690b9e17383988c1b18443068650819f1974067433b8cc20d5419d48b987923d0245bc06b1c3922d622e89e0916700bc0198c7316ae0f7a366c0571e5d116e22e845b1bf509de61e8c35186e30e413b86cc90df0d941b589b681430224050486b816202ec0f945c584ca316a2a4c33d0a7204a4278862f09be13842a4434d8b8a3d841a640a980a202a2433cc85060d218e1948e8e90c33d1c1ff48559aea18c2426c94b12b120fe478891688e327c42388a568d0b1534342480d806609c2404c33d19e120167bf85969007173c3318e4a8ff3137c07147f59a8e2e947bf83cf18d91f7628c86350c810b9633285d105ca188a3edc3d300451f561aa8f6e8f9f0bc4193812506111f361af819e8f930d6c10d8f368f8f14e42c147c5812201a41648b1c8f67191432683928f5b189c317831a8f2f199c1ac8f8c8ed70b941c9475b89521ae239ec3cb09e618ac716472786ba3dea38bc0dd1d411bde1328d428d73073c2a746b58c8e191423d84830d5703a4053468d8bae358a225c62d0c4a0c62156c2cb1fa508d606e86f6830b32240c08bb881570614055416f81ea0c44156409d86221a043558234800f122c06a845902de1ae435a87190d1a112c003809c8e2b191c753470d857e184c177446b88d23edc0108ae686470d54191400381ae000a06dc46b1fd500f601e841f01b51bde1558696821703c437b41098212042c2d5470988a614d429445ab8b5216bc31845a78b4e16aa37bc2bf1da5100e25584028dcb072c0a2423189161b92008c01104611b9e2328c3080f301e422446db8ba20b8c77546d992fe274c1b289aa8daf1b5c4ae836b13211b5e1b48367129d1b3636688b511720dac45e46cd916622dc1b288ba8d97043c13046b192a2261234ac95b06d6263a342c5371c5512262a1847a81b7036c39384888cdb15fc28d413380ae04ca244c4570911196e0e3810c8bef0d9c1b4894c8beb0da44a245db92de26841b289c68b83268c4b98365139116fe32e85768a93337418445098826101c5c744bb883a38821fac01f00660f7a1f9c7c5101a1f221cdc2e904c10dbe097836e82c705ac7aa8162871708fc12f436f86ba1504620434b82423102198c15704c109fe2e9827e855f0c8c80d42818116023c617427f8a7e0f444ef42698a0e11d2133cd5f1f55024e7fc80931065068e05f80bb012202347404093812602fc0168403012602fc01683fb0c66054e28c8cc6819f0b8c30d409382a609fc049900b0501024e049815304fe200c723885c8127054c13f837b050221740498153019e09fc1bd8281055e21343f1832505e235943c5886b00da02ec058808f044221cc1308f4504ca0b34134877b03e6068c2ff81d704ce106468342af82a6024c067827f06f60a043f1832505e235943c5886b00da2174110887304c23d1413282cd04d21dec0d18ffb01322092140c2f1064a18d43a686f901a20c6c32481491d1d09fe0a9901b019e024c036827f067a02f40a980cf00560904049806d04ba088442e427f817a00ac12080b1067e097412f821b05de19740af863c819f) (ReplayFast.packedGroup 6 0x35d217bc01905ed0ed600c8cdc872f00645ab428d80320a321acc019079d0d1600c867685bf006473242d580320b7a169c0191ccd085600c82148433006410c40cd8032033201ac01900690ac600c8e42855f175c68442ab8bae2b0a0ccc055033109de2eb80a50541033e2e880ce80a302b4810805109e908ce7cb8526846312b42a7411b8e321132034c0191009019e2e78e5e80cb0064095811a80330064032834500ca019c034851907e60192034c0651cc60062032c019068601a4032825d10b608843da4229844a1754700420b86720d54333900283f7174c29d894e83db19943bb41bd8cce0d6476341698a8e3782033c5170032019c03281f102d106d63178474829714cc7d341358c5e13d2079ce051aa2168c6fc406b89f632a200cc019067a01ac3da40c386be02942eb82a280d70d2400cc06b003220bc2878c4f0269030633181b4816704bc1ae8f3b0c5e0c1a035c8170033410c00c81bd018202cc03380650a3226b44874019818603041bb80f3003201ac03487c3103220441b48d5902961e5440941bd8c2e1e720dac5d11a11052e03480671a9103ce3f3880101e6185c3f5412789f6329a079c3491001035634f87d5024e052c17a851101aa216c66e40d581e60d0c56e81270a221f5410f869f0c5e272406a850b0a1e082c51e8a0b119227c445284b1013206d423187230dc60a0c1328a52836b0ed429984f4830b0d0c0f640e581ca2e9c41a8e2282db2544702414b86aa04a4157413580ca019c0b3412782523ea2084c0cb06f103ce34f86290d4204a43ea8221135103961dc8509173103561aa812906723a3c2a080e503ce06940e288bc81a7174c119409b87922f72026c3cb0a1a18ec32286471f71012631a88e880871894313850d1f15009e287873c801316240fd8594800737946e684951b9a34646ee8ca100062dc2003c5ad000e08a45d8400787f612a424385ad049639a4114806500ee08e4003808b006a09342d485af072e091c02681090092009c0be800902b60b54093851b091218f402586470f99002601a80f317e239840218a11001236fc6ec841d13de18043038da68013385c6d28d011c6638ec71c8e3101c20aac0da84570011009e7348229072e009a024c049052e3b0429d8f16809307a4817853d008f19240cf4027848e0a5c7608f670bae0b0414d4007800e0fea009c08d0379001e11c823d047e092c03b824d0b5a0e5c1238065017e0804003815b008604240ad8151029612a4251849d090e2fc400980268087390c279401382b639840a8814b093a128c00984a9090e03245f88a110aa207c40f483771916010c1588abf0842258c43789948087336c0428043008e2fe2021c0431899011e0c188831b51010e6138c6f18c631ac02f84270135009e0098dbf004e307c5fa8c21177a308c60d8bcd0c0e038420e805f03620aac04484570e49009e0138d010c2233ea013c043004e18446414043810632d46d18e331c6a34dc56d805f0362034c13e8c80804f374c0c180430d161c0c22e8047073a38e40248d38800f08e403b8201019208fc5858397049608e403b80bf049a16a42d7824700ca013411c820101e6127425185ad0952032405f823d047e16bc5f8816505aa049c0b686490e2a04241518203056209dc57b801301aa08c45e28027030a0b4c09a800685a7184466d40279ade36f469584b91ba1001e00386111b75001e22c8007004e227a13bca71185a316462e8c3b18ae0b4c0c0800682db16b40b285af0c7a146c580857f0c9e0a8c1cc810904060ddc158843314e209dc6168c531896311c0c0816c88672bdc00980d504622f1444d888308b636a216ac6450c9618f427e866c856334b46f48d97180637746eb82ab05a902be24680ae84632ee460081b917fe30145fc8bb917c230045e8841d0c02017c158823081ab03545ff80e117dd035606980d51b210e5e1268b07047e10cc1d08397160e0fec06481451617041481c85aa960f10cc67b4397886633dc2198b070496013c1d0824700ca0f6c78d80bf019602e406482391c8604640938d7308ea05942788379072e07ca1edc3df07b62c262e98ec2960f10cc11f8cf68977102c25d4b059c2e389c2038e3295fb038457e4b03810602245e54aff810a30a257ec0df1a152be668b8c01030233822e1c5df0b852bde043808301122f9a27ece4309e913ee27e84ff09f637ca27ecdf509fa37fa579c063092e3afa279c11909e52bc6160829e95d718c40d4c4e509c600d20c2cc911912326c5dc8c9f030a06a40034135826a06ac16981b9197d187e32e861e95bb0d6c80c488d838e3d62442c0b501921362441c883110a2232026c065009a3de208ac11503352b6e71a86031b452b560df814480df00e406b806e95a3021c152869692b303c426c495192b22542566c08701062f92564c6630a761314311848101ce016a443c5d5110e1d041e747278c5e137c2708cdd0e4d2b1e27c84fb19491ba6314862d0b65016e240805b08f5132e32786490c9a145426542998c92193414c43818dd20e0214cc2e30c360d7c324864d043a0a643b449998bea2662562c4a109b12b0600d8f2285331d043bb88650531224616583748ef72f4c3bd48878b263dfc113859a9107220c442c887110a2242099ce75026522161b58884957f36bc6da861117ed))))) (q (q (q (ReplayFast.packedGroup 6 0x199c23e851711e209440e54003800601020accb7d0461035e2588a0c80830ce428d8a111535000e19c8e630cc21d3419c901f013e035c04f80030cc20ce41aa81c70082056419d8393061a053477682431332228c0ee86b2838f027c001866106720d545618ac51146071c0ee8de71bbe12dc44a8547113107762ee88a6838f25645108398800713b404f800301af20dc330833906aa40243148e73060e05540ab81490732346c5b98ca30526035c0d58c0508ee0772001c66106720d544f588671586027c330833906aa071c5628401201218a4739830702aa055c0a4839912b20a4c0018af9129e0e3c4c949eb9586198419c8355159218a4739830702aa055c0a481590732071c5628959052610040018af9129e28042a389ea9593198419c863c958b032c7664ac38cc20ce41aa8a6d10cf05644334a6d839e042435c4a6581de135a509cdcf1a96168c6f449fd82a23fca1c6cddd16d610946de428b871a27f2117c633045d008e13f81290045089e14583d1042e089c00c49999eb2266241ac33d1f451da617a82f30b320f0c1ea8034845332e43b4421984420cf403f843304c208a405880bd05dd008e1e8883509be0864011438b87160c1a060c5310181281650284b5142504b6096811d08c5293e15d824093931734728485387a23d0241ac85304fe20d4145499587fe0eac277438b8c5e0e2a0f5c50b03d5014e23680528d3f0c9434f42d980560b621cbc4f3072d03561aa80d4926b0dbc4ca47978cce1e5a033c4c500cd24be29a8934912300c449744f38b0e2242274c08516050c5618a8a6489bf137c4e4416f80c205ba0e8c54503a1028603180a085b3007c27940d5866e13a406a42a39bee2e042068dee85430a8c16c82a084ef09dc06182d985b209ca3dac73d08a6032441687b487c3015c1f0477381921dca4b0c2ef04c1138631784e109be0ed418447db828e095a3e1c62f13920e2a23cc4791ec515f61b7857c87731b541da830c87170bcc36a87db077101e6287807f02ce29b40df896110d603b4077838b04be01e452787c3207222dc2d54269879a0ef436a82b104d126b6143807c857320bc4d6407d8472096412e8209057201f41774abf8bbe2d6a538c3f3111929b619e8f9a8fdf1914324829a886708843f7833d06120c1408b84328fdf18b417982f506b232320e5c33d03e2082c24981cb0fdd293e2878f848ed7174c3b549ef8bbe293a4e1c0930c4e31ec15849ad894217e24cdc3cb18ed01e61e6850f00f10fde223844907ee0f82114c35b0451223619e807f02423af20e3c88d038e266641683068afb04bc2be4995825e0d740598307130f0f341de83b88c77048c287884f09c218ea4b3c9c306ca266a4b1c54d0a1101964b1821f04220192173c07f067a0b9a4b1c35d1e8a0c3409583b880cb0d7403283b9060d06ee24c81ba92c30cf403f81290a1e05ac0b381bf03e5212e094884a900b1b6c10d82e31c7e0cf412c43a78442359c31683a68ed3174417182990ed2087440282a28433138410c49538e7a3ea2404c221101113a611088ac827304e42748b85083a2e4a4a7ce0716d610646e3494d8392153a48dc221161123a63a38222917b186c1218619085e16d2459c1a902f23d922d7c6630b5d014e19e8c9506ba04840298808914b0a1c2d9415982aa05641ca489f81720bba44dc299123522461e18bdc910f161477d83a1181d220e15884ee90df0f2c03f850f1dee161c26f8e7888671934219486984423cda111c223042600d242dc2b1102d21562cb859b0c5639da41ac5870b121b52417c0b70196135a40ccb9d1589204e2988812902f04645ea48138a9a15fa402c865100920461e58c168807100c30c4805991e039c6934803838e2242400ccaf1d211fe6432861c8feb0f5c231476b87a221a47a842e59ac20b94156876a8fd7162408c47e7898e12fc06641ed85d207b23eac0b9019207ca3e7c4c90cc6145473f8f851dfa12a42558bba8c43198c31085cf098a2b8c56447c78a6219423e1c50f1cfd1ed614a84a50e791ea6278843b09e91e76269831f01e20e423cbc50b03e21f1a3b9c14b1e0a0a5239ec4dd0a6603f652f80fd0a591c9e05a8c7e8983130426680cc8dab04c436a458b8b1a162a392c54f039214b22c5c62b0b16046427846218cc6173c31047239b0e13c238ac64b0c8e186a371c05918e11b5608f80348d430be43b9469f846e084412e4327843e1f3a10ac35b05e21b541938215060907ae1a181ea80a70bd4029469b85d23e8430e85cf063d16be2e787a883f3198c262853b0b05014e29e81e91ec607e440180530096386c414457d8b5e13c22a4c66720090abe29d82ae83d707ac34d85490af917d62fa89530bea21bc4c345f593320d942fa89668d173fa413844fb8a1613ea06ac12901a919de05b8f4e8cdb142c0f9463b82d6059c0ef814484ef0d7c13b44fd8c561fe200cc01909f9004e00c80128c23006457541a9803206a22d7c0190e4d046600c81188b53006444344cb8032132a156c0190559152600c87968a1b00644a6450980322cc227dc0190a9113ce00c88b2850f006414344b980322152251c0191d6d042e00c810a88eb00644b0446380323dfa22ec01918210e9e00c83a688b7006470c445780323b42219c0190fe90fce00c8a6c879f006472d43b98032) (ReplayFast.packedGroup 6 0x1764328433780961482072c09f0166039218fc2bf05dd0a6e15c844684e70094356862904e63a242539035013e18a46244273804a0484404809100ca0e8c2538273007a27cc269831f00f605aa139c0250d5a26140488065074602cc01084a70712146c03f82730536110c7db870d099a223412f81df0f890a6e1d184a70bf620bc221427380fe26140b98443047a3edc53840e589a213ac07241e183c2170201ec441007a27c20f0c84d06d6252c4c641b5945a1ebc514403d836a2eb401e8e13081e38320dacb05097638442088e0a807b106c2048e22805303c41774025807a35943168f5f06aa00f40128d6505e6086c0da829b0051009601e821b036a35941798add06aa0cdc478864503c209cc05b80c7019602a40124337807a086c56e8d65036a0d5419b821b045e191453181e08537145c1ef420d8a3233420f0cf9f053505b6238816c807700ec039867d0cea083439481f71aa238fc6c241b5807a086c4568a1c807b00f40da8fcb03c21142198c07f0a2a13241fb41b587120dc40da84571dc6246c186c9510d62027c55241b5807a06d41c4837108ae08647718221061a0c14314862d0d620cc41c3c09f12a22a92198cbf11d86338c1d086450c963bec1c38c49131e08f45ce84a105de0cc42bc4457807a3f2c228c03d143a06d628581b48773176c13cc95706ce0da44a441b5825206d201ec38906e20ee413c8ee3007a3a2431483051cba10b636b81c6807b0ee413c8ee307121b5c01e837105761a6a1aac21f1fad00f61dc82791dc60e2436b8371007a0aee72e81c7951e071c50c403d84f20e24151803d05760c34182833782ae0bcc1c642bb8c6608bc3228647142a0aec108821f00510aee1c4830d060a04940ab862d04c209745db82bb05de02e40788c49116e1212151c07f17e614642df842d0926243c3ea80ef117500f613c8ee307720e241b8803d0b7e1b9201ec2791dc60ee44f3838904f23b8c36b86b31d1218a474281570c6618943138337043e08441dc83d906e200f46578f3513320a8c049835508ad00f636b85ff07b20dc40f38e6915422a7c551803d14d50d561d9835508a2119c2848dd50e291b9626886c58dae1a92359c389077209e477186d709a20dc4352ca1b140a2a8a19bc279060a18a419b8640871b0984527825c866f0c340ab8279060a18a474484d1071218bc3458ee307720dc4130825d05760bbc5ce838d1436279c6d784b7066d0e361ec838d0be91a6e18286290c81199e1c486d684f30ee441b827880530e2c497802908ad0e3e2688a091afa071c513427987720c14316866707120ee432d83050c5a0ee4333830505e60c3409283b907120dc43588a1d145609c44f4869b12360e3c5138951013e115c6c282790f151a6e26880ad141234bc6058d7d04f62312333cd671439196e10c8a1c8673282419c43b987120dc409488ad060e0844317862905ea196c358857d0b5a0ee232dc51109e2191c31f45ad89be14cc52f84510cdd15f6435877a8a9301ec6d041e184420782211c09f08451506294852f0c962104577870889d7091c0b944bf880e37ba219c411081637b2216c0c7073217b2214c6b1084725446db43df8cbe23c20dac1b5060d0e6e065889e8733031c05a82ee872b0bbc7c7438b925e14d40d18034871303541c48e47065e28721c4d01b000610cc06a8b5f14390d362f3834c86e717744f7435598aa14a219bc975134a28ec4639001147d0c8e64e8daf06223512072c3d901c906f6311861b098e12fc1658f190cb603320c2c1bd030a10b4210842717110ab63cc83890fee13aa0f3c1e7055a103420f8df083cf37b45ba84131bd506f60c281bd0846106c5d341bd971e10a4709413980620f7a001c1390d8a0cdc09c800303ce06f41288cf083cf000c1c58121066e04e4001835506460c34183825105ea079c1c886e502c904e600183730cc204e21b9c37300060e2c33381388717035428d436f86de04bc1c5439385fe15f41ec43738006048463a4185830a0dcc20e841f17550dce5d184251c650ce64ff89e5096a27b217fc5410a860f6209cc1e7024204e2172cf1f17f61862156cb77080e2dea001c0d50005046e08d869c85170b9435242859d2609fc158404180820a2a072c0e513e107862e68e00830b385c708842b1715055602b83de821316b46cd400380060d5419c815510ce0ce4332835504a227f42a4839907263a3c0f0901b02121874165837882130ab4084869a82ab0ce4001839b00060a1419c866506aa0bfc1b98cc1030a07840aa8f5714390a1619c866506aa0c1c3148285027207840f8851b0d6504e619c835502720e52172c72d05c9119e2338d9290cf0c340a88f828d673a3c359484188ce2b9a41bc22114391b1619c83551cc640240ab86291d09000e0018a2700063b8c50c46b398d2059a1c7c5d307863eb2001c37b00050c5631b8ed882730c1c18a816080830e3c02040e582720392275c3890d890e361c684eb085610745b244eb96e2107c6e1420b929e082a23bc4eb07170f041c5433b87a21342118c4ff1b9d082e5b88ddd082637320fdc62d0765071e4ce8265118501064208a008007000c02089e90006071c0208a1d0082082c1b183550672152416681fb145e281c2ef84b309b507762388de88397099446241c7945601061aa83390a92)) (q (ReplayFast.packedGroup 6 0x4d430b8515007605ac0b38f5b013e25443588b8318ce33b401c80f700e619f4756811103060664606403b804a006409a81310c2e01fc03c8389023e10141b8835b06ba0c0c02b80a7013e25443588b831a62303401d827b04fa36147418d9c826b0e24012835d06b6193c00c807f00fa0a8c32d407d8252143c0b58167037e222203cc019071208640128649045e01e403e8a1c82631454327864903dd01e61c480250c9208bc00c821906ba28741c4812900f101f600c8617023e00941ad8389077a05944c382690b1a08441c4830900fa1b5208fc019071200941ad835d023e185c151411f82da00943268e510c9e0e241ad8165023e02cc50e411f87120064012864d1ca20d6c32782fd0606059409a8a1d071204c408f89ad03cd04d6012864d1ca204d450e41e78262220a0e3c3af006904d62878019803204d401286490a2e190a09ac13502db0e241b8830c826b0064139813504422874012838906b6006413984fb02cb02f405f821a826b006413980250c9a3b0c50e801902520c243178bd4824b04d418440b389c213d2016c02d06d60da44c4402d928e0d9c4aa4019871200941b8835b0c9e193401683030422088410f8019142a09c4059842d05622b3a059c02506b600b4110821104e20e241b886b1038e0094016822104220e24327864d0032285410f8303056213c428186b113e2295c52d8a3d146e00f625b88f8803300b4110838906e2134436b86a5071200941ae835b005a08841818211043e02cc327864900322b041ee8ef9056216b200cc09f09ea0064313863d007902ce1ad827107120dc41ae864f0c9208bc4f886b102ca15f4158801907ba3be42d6402d804a193c326802d142a02cc184862d0ed200940598309005a193c3268a150f86049404f862907120dc432486d70c7a05b20aac7d514410496324864d045e3b0c50e40b387120dc40598129013e04947718a110a3625443588e02824b0094094838906b61b5c0928155101a0e4a092c02d004a0d6c1ae864f0c9a0494760807b090a2b5c241412587120094059812906b61b5c1b8812503ce279a092c02506ba0d6c092802d0c9e193435584830936256413040b387120094324822f02520dc4508851b0c9a3b0c059402d804a192401681fb005a3b8c268838906e204a436241e783ce10041ff80cb017200cc1ca41fb990a0c22016c389004a0dc41ad835d0c9e193401683090c5e18a417a868b0d620e1c76189f102ca13d40efca5f1dde1dcc3374165871e28aa029c14502c100b61c4802506e2193435883871d8604a450e4025804a00b40298025005a05947f7806482cb0e2401681df0c2e1ac41b881650845077e0b2802d004a09dc771865f09c61f1c0ef828115ba0c1c2ec8629089e18fc6ab81fb0ace11e2140c1210049077e0ef8f2b1aad09de0b2809f07120dc42144165804a05943564265973a0c7a0b2c38906e200b413980250a7a18bc4048985024233c47f781e900ca067c0e2816102ca01fc12389f102e620340ef83a10d62355c2b28db514a626a446482651aee10746be42738cbe08ba10dc5f9007902ce36b8db0811f032c569403d811e0dc4439878b0fc621ec43b86b11f9d00b60128389005a01941a5864b05022cb401588331dc61b5c14d402d84e600b410d82e30db60b0412c402d84e600b4059803c825f14643ae40b3877e272201ec02507120dc4016803304e200f449a81c6807b00940168389126a0ee2016c273005a359436d8a63100900b61c4802504e60b9c00a89f1007a1ac4016837101660e841d282f3143a0bfc09784f108ee0cdc13b8e051bf210645c140b3816627241738a1c84ef296c52685e714a509ce019838906e200941398277101a13cc1d4836f08590ea61398025006609dc279880d07120dc405981c704e613cc33341cb944e072c4cf439386e2071a0dac1b5105621b213bc21b04ed0bce5b086ac84e709cc1d683a1191a009405983890066199c4c2829b86e209c40e3427385e60094139839305360bcc13980250a320e4e0188033005a0d6449a8a1c86ab16842cf8d4c85e700944048025071209cc1d282ff07b204bc56e85d90ca22e84334427384e6009435681fb8c5e07ea139c03d07620e8c17989db04e601fc221849b1fc220bc2f6427385e63b8c01283a301660e24268827285e70bcc012429b85361902139c3710dae279c13984331bd610746f842739bee12fc6fe403d804a00f40328537069500f6012803d075609cc0efc0910752019201ec025007a150c0ef83550b9e32cc727860f09021224045836f00ca13cc50e435583be009404f86ad0c5e18a43168d57095a31220efc1df00790bce1d180b3101228720efc0250122113c032403d804a00f40ef82e79d120a6e314868684e714dc6ab852d095a2532100c0bd0bf9077e01e8ee304e600941aa86ad0c5e18a431682f305ea2e8410683d90766116c10080bd0bf103964d389cd06ca25e201ec389004a20244c28121007a039403f82e7204a39fc0ef8fed0e1a25bc22e40e58726039201ec025007a20241ef86ad130a0bcc090880901ca0f6456082ff18be18340e2833704be058416482410bde0fca072c0b3143900f6012880901ca00f403f829a807b13441c9803c81cb009440480e507bf143c50e40e5871219a40128cf1130a202435680e505fe) (q (ReplayFast.packedGroup 6 0xf2400a42378a222e84313864080d72b1c035422f8cbe0aba09cc01d0271088605b8f38843f126424b8dca84373e04772829e825b0f2c0968592843318ac3c982b0842314d4155420d87961aba013c5cd101e009c30a87ea841317345d280c509e600d2069cbb501a5080631b8383047e221a069c4f30232034a0e0c585182608fc0e084ab04020b6c2fc4201847e161431b8c13127a07042558e1f04460e842c98f310f6507be2a381ee83f7218467b859283df156c7e489f483cf1fd409641df8c6a18f4322902b1d86161411f8efb127a0e8411141c787860f5417b41298bc22952024c2f1009204a43248306837f39a4368848281af0ce452280d713fd06f62888e608377144437c41b1847e2cf20ccc3410eb105be06380c90bf9004e076801281c32dc40688c0281b3038406c8b6a82172df40858a1f0d1905b66fb85a51a9d05ae285813482cf0d0c14540f787a20a12034c01d00d100ae00f802a80230c44008404d869203da021c0430099059615b81ba828f01140b74069817622ca015c02b00d104fe0d88afe80230acc008413d8bc21822046c08d012214aa09dc0cb1d3104b6315812d1e7504d64a98fa908fe0e8c3da412b82e23bbc29441218a16254a08fc99b0029045e2598c6511e504461e5850710a903463398f20816b05ac56a81668163198c3e340798a6214a2032c0b51959016e3238eae8077173414e402381e2134a00cc01907120cf401140398d422292011c03905e218dc11f8b3d062a0c9c350814101a20dd414382cb0b650066011833f0032016c1ae8543007240b448b812b042202cc1a580650e9a191401d405b80460cfc771801900721f24178863500b604a4193820d022e1d34320864702ae1b3434f80b080b7008c01c8635067e04ec747403b8a8606a42278f651aae356c0c88f4d1ff9008e01181210075008e01188370046287401c803b003201e43e48d67018a16243108117071500ee011807900720c9401d402380f2006408880390f9200640118079064a217402d4079826a20dc09a8a1d007204d403c8951013e1f2417883250712047c1388198823f08dc2c4811f0412095c752813e826b04a403cc039064a3e4c1108a1d00720c947c9822112a2027c00c8079078e05b2098c5090c4503f614986228163191435a89df038d01e629f8e8f0c9a02c200cc079067a0062072cd23117500662368018816718d44d5407d848e0c5a03cc33d00f201f400c8635041901f619e801900fa193c2998869143901f6098833d00320bc403e8135106e0cf400c82f1026201f409a807907123cdc059864d046e04f407e862b064e20cc07240fd81fa2bec318413d9ca216541df862b027901f609886270c4a03f409e83a3191a01f209ec0fd08a631f4064882d0a5104c619e80191f26088403ec0791096287203cc33d003201e431a8ee305e204f40988211043e11f403e86470e9901f60d181a900fa1842098c33d003201e431a82f1027a0e2479b80b30c92193c11b823b20660c9c0a48131063504f600c81651d1d01e619e801900f204f450e413f828e0c5a09ec32705e208844348835022e04fc09e8f4280f30cf400c82f1025220d403c419983962a420c1c3cb10a905b62388aba82cb19243a6413f8c9a299c2cc808d08c504f631386290c4a0c14326864f0b3203f463983ce80f3212c26e853300f2052a09ac7b5075e1cf202dc1291f260844747864909be0c9c29f8eb10b9e0bc41c482b1076a04fc786805b098e1d5c0b0824704a206f418b405b8b9e18646ea8ae300b504c606881a9024902ce178831d1de602ca092ca871d6a14a2059c2f106320e247c98ee50165047e1cc8e831dca112c10440e58c2208dc6ca820881671f6c18e407d95f603f2039c0e50bee1a5201cc33d003100960658240803708e412d4019804a193400c803900fe006c1108c79023d006e012864f007201fc03e801900e6132c00d8ffb06621f3a039c0250c9e00e403f807d07120d741ad82a3143900e600c80250c9a01cc01c80b304420e9c00d8ffb09cd02ce01c8fcb016500e60398019071200941b8835b024a3b8c74486290dae00e415d830880730e240128649024a08bc77180730dae00643ae83710c9a0c0c0ab838d00660b641728db50072279a01dc03b1439049600c80250c9e02cc0d183a6823f2e941c640b3943a01ce00c807301ee02cc088cffb09f503de288875c816701cc012864d025200641c4835d0c9202cc07b830904a2186c31184a10222080409480250c9e044431c864d00320e241ae807301ee0c2410880b100760f4c26f84e10b1e12e2088c0250c9a193c09480730162192400c80b307120d7407b830904a2188c232861b04220f4c26f83710be21ac42be83b511661f9a07bc3710f861ac42be40b38712009400c8129007601cc26f835d016618e407b84e10f860c2431882110b1d03de7f6886b02c102ce012864d0c9e04a403980b109be00641c4837106ba1924358857d09c21f0c18483b5117a17bc2d3825f0a1204f40bc810c8163277c0594073803204a401d80250c9e0d74324864d00e62b0427080799df2077a039c129071202cc09284f7016202ec7f6850b0cda05841288548807708846b3862d061100e601c8b75083237aa01cc42508162dda00cc389004a0dc41ad835d0032101408f807f00f2) (ReplayFast.packedGroup 6 0x43e4bb8a4306d2272a073c929021e248407382e106ae087472a40e79242039c4918cb9021d039e08b812d12521674472810f0f4a2cdc49389210b7624ac479819913a616a444880e6825b24ac08b88e5011604b449488cd082e1d7c3778e4104c61674087834912421d0444d821d124e0e342dd807f11e504b604588e5119a24ac1b48117021e1e843d185e10bd217ac2d0817906d209d471283810dd606bc37e87171dc1045e494829d022e249c495810f0f4a248402188f3025a1d8c33c813d11fe14fc10b83d104322af2096c117124e24ac47287830115045e026829c821f248449487a5022e043c466812b8666077a087c92b0eb2043c4938929022e13b41408a4711c9045e49483491246043c49387590bba027c54e410f853a013449440fd8b9a04b400a40e7853a23fc43e837b0bfe039c45782810a66137404c805114ea099453e40e791fe17fc49489210086134408b8ab71972027a062c3fd19ee161c71640b18a7e089a045c01911b101ce319865d0c7a3a1c2e6838311a210c41d0865680b31984039403b8bbe060a01ac531011600d401d84c91f32043c63c8585070610c402c8627048616da02cc08b0a6200d4264803b0cc615fc2a5881311aa142201ac5cd00b2039c062853101fa00d40188a5e806b14c42e6805901ce0314293854b0a9a235407e80b10116198c1fd8019053214243bb861b0aca0d140bd82c9026a04c401a801d1cea139c1b082ad04a60e4201acba502561b8c01a4131803223ba062c5cd144a0312095c59b0b26161c111410f8a62022c2e686630afe152c59f40fd8a62022c2e6866301fa15fc2c1854b0c462cfc0878c790706235412185f30c4e3bea087c6630b9a14c404580fd0afe152c409813081fb173405880591122198c04584c9098600545b680e71aae1a140b885651342064c7d88cf31ce1039e26e8f96818b14c402c808b18fa2b9c41440a78e9a043a048c50b0a2e09ea046c01911f9019e388859480b3022c0fc895d098a17343318059164209345a984ad054617f202cc4c50cc6016400a8257038e09a445c405980b231e426285cd0cc6019c0738249018a029a033c0590116198c262895d0b9a31e429d8481094a2cfa02cc08b12ba15142628ffb0a761734331809101fa120403383a30a3e148c252859100b2204c2d782d3167e0b3404682d51c1e11d41b086b106062ecc0d440fd898a173433180fc81231734058408d8522202a045c08b0cc617342ba86230256093c1288019011a03b430c8b5302ba15d40f18515019a12ac10588fc811b022c2b785670119022e0ae812b0b9a198c0c7856b0a1a188c045809101263fec1278825037a37720c7c233031d05760ae85750b7d05762e686631642145c7df850d031d04ae00c82b3046607c40f486630562063c28a815b02ba0534285812b06c23ffa095c12b0493198c124412b9d6631e42e686630eee31dc1c68ef10ca23e5c1c2812a856708cc63c85cd0cc60acc05e850c856708cc3318c928467173426285710ad615d426486e715da08ca05ec0bd017e17f2158c56f0ac6063a073c0e71d510abe3348f4a854716142c98ceb11a109a63bb82510b9a38b465883ad04d10a7e315859109e908ae019802104550a7600c8908821f043c16488da85372a347178a1285271e546da428b8e0a1a8a142c65d202509e606e8f08849b1734590865d095a404c59f41c1865607020fec0191215071e5118014821718d46a940c381860afc08540c3818607f481341b389e6088c1cb40098ba618d48158a230b0a0f540e386310c2200240d94249843a3d7c3128853003215844894245814a0d7c2ea821d0e820a82118c2170432142c7a84229803224e2024c3290091049e6f38231194501ae0358126831f198c29885788307151c8228b5a822300643ac410d8c5618b408640ad869202b207cc279154902b613d801901f202b412283491272250c49889411172060c08889050a0624a425a81ef123d03e61a480191262006405682451336244a056c249049a091400c834911fa31444988941002a359c2c38e3d12260064440818f10a6241411480ad1162080c07c8099083229da140c8e5124e0b4445741ff806a0bdc68e41bd9bae1164601417b85be073c267854e82f30c4c3b08658823f32ac45a41038dee0dac3a8410189f213fc65b4079869206f2009c5cd0502004c142861c80b707fc46f401385d201e402d85230b9a289404888e900f2016c2e68a25012205e44168f5b0b9a289400984530faa0944127816080f3016c2e68a25050202446b3859b18f2162481a8453164218647c380b90cca04041eb811f08c6323c0819029054201e4475875911a623744a189391c120da41a64101850217346b39035144a114c0648f8716421624316859b00b614742918091020239d400a817a8203166c1ac81010616244a03cc6250c5a0c84774405b8b9a016c03c859480b71734512862b18fa016c2a0407980f21734142ca25094e114a03cc5cd144a0a04048861908a6191c252852909ca088a009c2810122173433187770c322d4c25390351c5a165402c80790a62148c009882880f3258c03c41a9911622a44d1888e80f301e410981a885031734576417982f2088a13dc019122509de2e6865d167d09ce0318089091e1a5a134c4030885096e00c893084af)))) (q (q (ReplayFast.packedGroup 6 0x397413880b7040e24ec1f18ef50302063c0c281870b4a11ac5e0418f84e2081c752808501062f3c6768171051e036c07c85990a8e217a0c3cea51d06080c0428083030a16945e08cc91986331414786050ca6187c43c418584e2081c752808501062f24672828f01b6194c2cc885e8303340c66585a519e905fe43c8547107505ee0428083010e1fc4428808b0f0e21247d28f751eed05c60428089010e1fc4428808b108e1d4c7d24135810a021c5414125810e0214074c3331999030e0418087014b0cd45f0408180320494122885f06be049405285d70a6e271c122813502ea086c04080890106030c3ac80e9181205c460e40e98a6e271c09282450eb2039c1af80a5026a148c0408537138e030c1af85d7048a04d40ba821b010603a460685df10b103a60408537138e030c04180e90bbe30942a380f8826b14dc0428083010e13a45e1874f03422f3c5e3885f0ca604d40b8c5df01d303a43ff4135810a021c3ef8d9f0ff504965a78125053903a60748878824b14dc4e3817081f31fb442183670fb102961af80a50ba239ea074c3670fc102960748135014a14dc0bd812510f21ffc042808701f1049629b80a5010a0224043815902fe060467c8cd319d20b0c7c08125019234ca0c0c085010e12d441387d71f4a1bd43b388b5103905fe052817f096a209c1b387d682ff0214044808719f2334c144874f19ae33fc3018cfc82f71eac0328ea282b300643c84135909221443f880850112021c0458fa50de21cec2e3884681d30214044808701d2197409a87f1108e2124428808b0b8e3d847d24135814a04d40ac87ff0fc20294042808702f621e44138f710e361bb41a9417b810a021c7d286f10dea1c7c3b388b502f63dc441d417b814a20720b8c135010a021c0ac87ff10f203e63f08fa506ce03e20acc0850112020c0438f6b0e361bb40ac87df0ff63e9443a41598112020c7b5871b0e7204f604385c8826b021404480870fd2208c41388210b8e1d1437a8fa50fad03a60cb835f01d21942098cbdf184a169460a41218112020c04387890fe6216442f88571eee3e442e340d5824220c409080d50f6d048600c8fc70a221e6a08dcf610b8d03e637a87671dae20ea074c0190ae502a600c87b681371c3c3b6407d84a601f204acd8d1b560df46874075816e395a019c30119ee0612012c3ff080200cc012403d8a0a00f202dc0191231010e0f5879702422b6409a403780322502004c01901cd000e0018455096a010c2f285e30aa2151c00485ff006e156402d81d503a601d435c854f154607240e6836b150a04fc5404075894a12a45588aab0112018c1cf811a80b7154401b800308aa17fc2ac84b5008617942f185e10a8e00242af8a890e621ccc3978f130d7a1c0438e8e49094a12a47b8865913f22ac4555836d00c60e7c22687130e321c2c354869d07e2025428286cf0a0100de0018455096a010c2f285e30bc215442a380090bfe2ad42688405006e2a2c532849d09362ab4559839f1e063c7201bc55109a210140ea81d3006e127424d8aad15660e7c0448af2806f134420284d71fc203ac0748a9314de29ec02e80370cfe1a3a021c5ff0a8e15445ad81830e961d8c3b285050cf21cd4305855f00862ae455a882f094217ec26b859d01d629bc03a85bd0d05010e0be85590e4e2adc256854f03922a140bf818114fe02a453c40098bfe177c004855902b22ada004cab905722ad2001c00303fa000c12d80090006010c43f8117096e141401d88f906ce13b44e7400980b600241148003008621fc08b8a49096e141401d405b8012000c50b400982e21cac3af85e10e7e000c08b859d008617fc0be85470aa2027c00485c516462ae429a892f03463cb455783ed13c21c4c38183b715520f1c50e890b118608541558a6d01f1002650c887f14a5000e02180030012026c31281528013010c0018a230bfe027c51182290e561d7c37783c900b600246a180491206072a02dca2304521cac3b386ff14d2288c11485e1009227141968a9c8093143c3b540098f9625b2001c04302620d9c1b585ff009212dc282803b030600240018758801327743fe89d50012257a024c04302620d9c1b580490ebe2afc4d98965065e27ea024c73f008604c40be83670aa205ec09e85f500b601244d841318a8e3b5c3af87650e7e1cd4098855d11f212dc0bd801911bd05ee00188fd0cc20d1c108901311561d642e288f682633b5c3b386ff0a061414534813100061dac47741318ed626c2021c17b0262010a0bdc18702f62d7c0bd81870a8e063c32c87dd0059063e3b386ff14d226ea0bdc17b026226ea0bdc17d02f613b40c34043830e05f4021818f135e12dc282803b137d063e276817a8087061c021818f1dae1d9c37f8b5f14d226e20c7c04306d60d9c4b4832f1371061e50581870f96281a0c3c5ff0aa2279406b850511f20d9c4e08003120905ee0bd818713c6178424f89af000623b20c3c4b702e2141447c8367137a000c480417b913a224c0b8c50502e1025604a81d5030d05e61ad8225122d05c625b81ee80b3197c02c415d835a09e2058c27f0161034e13f80d280d300bc034402b805e00aa090c1eb024104f64f68a03132e225c4da813183ae047a096c5cd174a087436c889b05320b8c15082c50ff1045e00c88f4819f1d0406782c51135) (q (ReplayFast.packedGroup 6 0x4d4127863d02be031404082090e8e0d82062c65d014e04d4127863d0c4a38b431385cd018a2cdc17582e9003200d41b88131002604946ab81c50eae04cc0b04135814e17340628ba505ba2cdc039824106920972062c65d04a2095479f8d66814f197401a85cd0c4616fc053843f01d636842b086270c4a38b4232846f0a4d029e2df80a70b9a197431184350c36128421783830189029e2e6865d04d60d2432e825f014e0982098c6150cba24fc14a80131dce2ba2092c541144a14ba090c89b05c6087409682c115ca005208dc35502d9044e00c88e0815306b4154815d0d9202a2000c0010ce1042e000816481f3000411a40e98002051a06dc0010e0d02be00080ae81ab00041f740c380021ada060c0010e6d02de000866a8153000434c40a580021a4a04dc0010d2d005e0008016813300043aa408b80023b3a044cc6511f5021e04786b8810b404c3228ec28107020c6cc86071bbd020e30086031b21020629a8eca801f37942d18dca8017241444080991161000606a81590002002c00c877c8017002c04180870032003c0408f770dc21b0438780e68103003c00c80a9010215cc07387b1013619742df86bd0a061ef432a879e801f25fc054400b8102002a000c00100321ef2005c0190ed9000606a8085010e0004005800f0fbe1fec4388fa50de61b04387884701821d62007c001001602a406a8085010e003c0458089014a1f4c3c883511a863e24098408b810a021c3f08fa50ffd0226042808701123e943f880c10f2102263c780c10115003e000800b0112021c37886f30e761b042e583e3001e03547b487f310b21c3c0608844801f020406a87910f62026c3d3803501cd002e0408089010e1de405b86f10e76172c3ba83e31ed21db2000c0810112021c000800b0ef2046c05b400b810a0224043800b0e1e1afc35d873b0dda171c7d287de8017035405480890fa61fec2e1836b02621fcc0bc879080030224043800b0b8e1d143a186c30dea1c840078001016f020406a8085010e1dbc7d28770801f003c05480d50fd21fc41178790801f022404385c70e761d8c3a286f5015202147d28c87011611f43df400b81aa02a404280870fbe1fec4238fa50de21bd438f87670f060f8c2898815001620841178758801702240418d3e8003003c0058001010a0224041846108be062425983bb0516044a052c089010e1c3c35f873b0b91020605480d512fe02dc1998081016e0294042808901062ff466f81950322218c3c84081816e18d405280810112020c04380c306c6036c1998bfd1ada06341018d1106320df4102826d1b1d036e042808901b5030e04280890186036e19a8cde8187022404380c3154e0ccc6b640c381120cd46d640b7814a02241b880b701861f943df83691541030e04080a5016e0dc404280890106021c061878d0fa20d941a78ce718121bc40ca81970dbe3ddc43c865d1ffe217a061c0a5016e0dc40448367154102de04287d3100e1fc43e08ed50dea1d9c52e87ec814b0214052854501b602dc06187d30f823b5476f89f88187006406d80a50a8a02140438d9f0f1d02de0528545010200643c880c3010202dc59b817a816f036c04080b704060294291808501d21bec3af8b3701f21f84168837f06c60cd40858cd5040a09b207cc367116a04f2074c0850106021c36e86ef1eee3e9459b87e081b7029429180db08da1ef206dc7e5100e0dc43e88365010a0d2466c40b7814a148c0428087016e201c3f2812506e21f441b28cce816f02942918085010e02dc07487d3010a021c1b887c106d6333a05bc0a50a46021404380b7024a0dc43df8369199d02de2a280da814b021c05b80a5026a020c5f580f9024236040b8837081f3021c05b80a501f21f4c0b883710f7e0da46c040f9814a021c05b80851b3e03e40b8c3331ae103e604383710f820dac6c040db810e02146cf40c3810a021c3c0877f1b3e1e32052c081014a030c06d87870a8e1e1206dc0a50186036c04585470fb1036e05280db07c602040428083010e0d4437886df01f205ec1418b27108903e605280c30a8e021404383510de21cec07c413d810a021c1a886f10dbe020c7bb883a81f320e4044813c8187021404480870fca0d44378873b0b9221d2052c0b7026a03e40b8812101860292090c195032204820b8c5470ca605c2098c7c106ce1efa052c7e5100e020c0438bed10062f8c1b280a50fa1036e2ce80b7026a020404180871dea036c0b881311086060456684f907d605fc5f441818fca1e3440380850106021c0ca81970322063409083510de21b7c0c08f7706e221e44318573103d06060438d051af215541f58d7f02ff146440d4131810a021c2a387d91aba1fb2090c8070fca0d940bf87d081b7167477a80b7026a04840ca819101b604c4329818102ff218c3de4131810e35e42cf8d8281b702dc09a859d1dea04840c88197032a02041b888630ae6207c0bd80db02fd04860418087159a16945ec80c31d922f8a061c0c3030102de09a80810106080c16b8aa704de031c0bb85250d1618d431981451dea0f8c05b8131024206045ed85a5180d060632988070fca0d943e84121981a30645df84ff03c1036e2f085dd10e902de040826f04e2081c29b80b71cba0a3c0ca80db103e16640904135810204d416b8081026a080c042808304de) (ReplayFast.packedGroup 6 0x9ec29984dd0126009c7d4804302ee1d1c29684a51e2a066c69a8bd50e4d010e13d825b0a66137446a8222804f09ec29984dd11aa09ec08e822304b5006e0218019003601a4013403b9282039c4a1827b123e0444053803b00d6140c26e8f8a8087010c013827b12b6096a035c91f128601ac073404384b609ec013883d040204ca013c0191262024c04682e90cca09ec02185cd117e02f46ea80271b41024e049827a811b0d0c13d809f12a202ec287808d03ba034c13d408d84f602ec287804312a2027c1a1808c8177010c4a8809f068609ec05d825b10de023205dc27b0ed6096a021c27b0a16010a049c0d304b5022e0638e8a80d332e412d403d879600f2026c33508fa0cbc0dd874d0c8a192432e804d16e2022c6e681810042370c268845508e6300c0348d97012634b405d8d97012634b412f821d01c208ec7b9900c817711cc00c8b9504562bc412f406989a211544ac80f1019601a2049cc0304fa0382045c74d0cba191c32283350df206ec23e8e6900ae37740bd8dc319d60e8467b80bf011501363a686470c8a0cd40dd8093009a008405d8b6716d639a40b58b650742022c67b40bb81261d343238645066a06ec0b281791b7a371c1d083ff1cd2022e045848100aa04ac75c408b9e663b0c1ec404d8e9a1974323864508fa0cd40268057152d01a6177827501a1015e09a84d0809b11f43a6865d09a2115419a88851e9a1be40b3817116ca2dbc239846515962da4026805700b613fc4f08af50e3205240a6869115be15a458f40578b3e168c5b98a8d05923d72026c3e510322902010c02102e2061c5b5402183222dc200fcda9030236aa00ec4dd1321000e00c80028037022c45840159282045c4824013802601e400a4013802a004c026801b003e007401083cd07a6013c02b842f1e1614e404988170a16162c313816300d216c200dc25b002a0f140268093017603c4075885b0426006a05dc01304b60f441e58015078a013404984d5093a12842da823910b5013600980c504b5004e00983d704b5004e0928015085e270c071825b01760884657804d06f23d3400985330a4d038e1e8825a809b005405d84fd009a03cc04983c105ee08fc31b842f01c616d414385f10fce050c75540f3847e18dc049842f110e05cc77c828c809b08fc21785b50c261b8a00ac0150326002200ac04d03260054079825b07a2031412d8221003223ac74b88be81e7013405d4015809a005405dc3cb04b50056026801904b60f440c980c5002a32bc049837b04420564432812d015b220400581d714e501ae07e8182809b01345eb81930176134429f8885018a03cc18780ad086e04a408a85111e9a22240358a34825302b40c980c513a203cc1b48a58822b347c04784d88177064c079830f017503ce0568193009a06ec062897c817710f4024843b00ca20bc7e38349046e124c05d85ec818b0f2c19d40ad8a2202b406283cb0df2006446740c58a2202b42ff8193023613441e886f912f502b62ff8193015a13441e8811b003224b2056c193086e10f421d83cb0bfe3f1c187804900ca20bc1bb85ff1eba0c3c2578115003203cc4968369018a04a405682cd0d950316062836901e5064e0c983cb12fe096a0c9c97f0452096c01a811b006d06460bf8ddc8117029c045404187ce01020c7c3e9008106262038040830f10440204185881e01020c0c40d008105fe209804082f7107c0204179885601020b8c419008105be213804082db1054020416b883a01020b3c40b008105962128040824312dc020411988420102081c3eb008103f6282804080e7125403940b1804603f2051c6f9121d000602f8000807b143c27740039262244c46e80a3120a250c26e80b101ce040c0b38941096a000c48f803d06d6234c427832d09a22a6201ec03d10220102001c0b101ce040c0b3894111ba250c00188808207039c46e89430f7223ac081888103ae047c48f41038baa03f415740b189ba26440b580a38146244c3dc8230814704843dc8913042e02c405181188117250c08888dd0206234c46e816511ba25044a1808b11d61ee40e0825a82cb029c4a18941013e2a74045832b11d5000e001891e8147175c024844f0b020f0449f80a31cb22492019c0330081057e21c8f2a82bb12c40204159806a03bc260801503e504b6096835f02b1049601a825a814f250c0928940811b035c053408981120232054c0dd0151056659680fc828f0c3c0168966821b0434231413d8032238a024c87f003201244984135837e127461f41338686173401a8fa10cca07b417484a11b423a6c3ce41318c6a18f2080cdcd02023792094c5e109b504962ef8758823716ec02041178966010208ac01911cd03ce00c893281db106c02040cf839e0dda05dc0ed03e5022604485e70bba2962046ca4906e6292a044c12914a1010600c8041011a01e447740418082006447b404181121674020809f011a0d2454e40a789a2377a044c0890119022e1688ae08113008c08b40818112039a039c1b909fe022a00bc20f002d01a62508edc80470064053865d006a17340118ebb0e4e3d34169402380e617344db802302de3e82011c0a70386072406480bb00e6033c32e802304ee0824040806906c211a408a402384ee197401a85cd09a6008c73640c5823603ca053c9b7014e0ba400c80cf0cba))) (q (ReplayFast.packedGroup 6 0x200a05bc2850005016602c8002816b00d408740b38166000a058d013000502b674480028157185c001402d806a00b2053c75d0005029601a83b881471d34001407180e2000a050c6f900050276621800281371eec0014093806a2a1a047c9f70005023601a819c810f00d474640839ce2000a03fce61000501e628c800280df190c001406b8c6a000a034c6330005018601a89ca80bb00d409e4055806a0dc2025c03505dd011601a89d6808318f4001403f8c82000a013c03513b100862888002803700d41cd40178086228a006c3490005001600180790a220012003c003025e00d4001851917e6054c03f8e7f0c4a112445d8ef50742032c05c80c90bda028c1778f5f0d1a3c3c1f080b4800b01fc31d88bb0172032405140018006000428c815300fe2fcc73f86430c4e039477a86470a4d00060018005009a000c01a800d1b8e006c6c88017000e2a341538005061e00040348517029e055c64e807d18b203d40398e8d1bb500360018005061e001c546800100d2145c7348dd1003636441538017001a2dac0a7815702b6327403e8c591a2603d43ad81ab01aa12446ed400d80060014036804c800b00d40038a8d00d201040a7815702b6327462c8d13000a167404e83711b5d0016001803500d201040a78c9d02b6344c0d58ddd0036364400b8027000e2a3428b8021080237446e3848f0b46003401f80048083006c003825e8037000c003800100d214441288b6b1bba006c0b28dbd19ee0e840148b94804f00d42438d91004e023c6d74027802e001c54682a700c201a401380a5013619ec0088c9d029e05240a68b6b18b201bc689402780d206dc0d68c9d029a344a00bc06901b203740ad8d12800b001c54682a700d2030c04c80050646036c0a78b6a800f00d4000824716d60174003859d047e090c6c880d91bba006c0b281091b7a377c0418f1b1e52023c6ed810b1b5d001e0018247009a091c012801a8003000c0348007050a2cdc00b814f02ae056c64e8c591a2606ac07a800100d6092c6c84001800600d40348017029e32740ab8c5901ea34ac022815b1a2606ac0038b37050a145c54681f5004237440138dc7073e03a40008daf007f13fc0438dda804f000c01a8a8d00d2005c0a780071bba2cdc14285171b36057c2008ddf1bb6023c2d08323004d005e02a825c800f001c116825d006a00fc6e88d2b000e07d40308069029e055c0ad8c9d18b2344c0d5804501ea010400b8dc7073e03a405b80011b5e1a9c27f82bd0d02376c18780ce802f000c01a804100d2053c64e815718b203d4695804502b6344c03b807b007e374400381f500c21444025859d010a027475c8daf1b7a3d241ce8275002d012e6cd886119ee377c2cb8088808339bc003403f9cd2001c116803f0043000c0348e691b8e14446ee8021011a168c0b3814f02ae056c03b8bff00b636f464e8c591a263ecc0c7804108aa04da01fc2590b6a0afc50f4007951a000c02a803f0c6608fc6ee8019009636f40b38dc705f6001a025c0030c6608fc03480770a22006474f83da807f000c01a805504963644034815b1a2603740a78c9d0356055c62c80f500be3774695806b061e1d3411d86810c8e1a9c35486890d8e00fc5ff808d1ba2012c5838dc7091e09cc07c8ad10552377c6b78daf1f5e2a9c295404b806a023432386451b2201a40ad8d1301ba053c64e81ab02ae36f423d8167052e012c6e3817d0f9a1fbc0af81db03b22a9c0e88dda811b000c03485111f6a39a46de81671b8d01ae00180dd1a5601146ee80690a2238fc0128d6f1b8e07dc1528167014236f46e882d91f6a25145ff80ab1b5d01560018b6b00d214440268ddd003605940128dbd0c6602141ec8eb90ac201543228647037d01a60018e6100d2376467b8dbd02323772034cdd91b8e05b46ee40538242283a00ac01519ee2652021c0350226014c0348043053a01ac1338019119501a60018333016601a4035c019122901a601a8113053a075c00c8053023e235a029c019120d010e4bf800280570b640154035806a2d7c0014035800613b40018fc70a06006401a8907121624340118911122a014402180e680a304840f740439c8a000a01ec03d02f205ac0c38b84807b00f45c78189173100f60bd817f1c1900ee6e28ddf0312373a01bc02100362d9a01acbd70005006e010801b1b9900a600186332026221c460402780b625dc2a38982803b22140aa8052803705e46e340158006191c2bb400b81fa3722001c0030032006c475825b04f613740498027006a083400a8093003a002c458825b004e00d401482d1006d00a6049825b004e00d413d84dd041a14cc00e8051003629e453a86770051009e049801d004e00ec13d853309ba014400d890501ce002c0ae80ad100229e201dc27b0a66096c407899b0b0e1ed414f4027812609ec26e853304b6009c01e80d6804f096c01382290b0a00ea013c01d123e250407388811286151c0eb8ff70e550076013827b04b614cc26e88d5008605dc0f38ec5008605d4049827b003a01ac091827b0a66052c0d28c4500d101ae13d85330036096c26e88d5016200740218175004e062c0c68fa90296056c2b681e500d2032c4b0406984b609ec619854f127d007600e827a8087024c13d853309ba0a542968eef0b71009e13d84dd04b6009c1e285b8804f) (q (ReplayFast.packedGroup 6 0x24795814f002a056c003806b015a019c00784a5090e03243d6831b172e01f4125809d017a191c29682ed02fa00446cc8d1b015236da007c00500f2001c03580ad0e4e39640008ebb0116033478a86b9034e05040e487ad06362e5c00a82f9001e01dc12581ff017a191c39283a30076004c01f80ae801f001c1878b73163e2d8c57a8b0d091a037c15b813e80130024003806b015a027a004c00700d602b40028079061e003c00e814f00fa091c0ad807b151a02ec20084d90536000402d81270012087c15a80df013206bc0d58c9e803b001c002801b80f2000a007c007000a01e40078003000e01ac00280210032053c125831d013a242a007c00700d602b40028079001e00445b98d99029e055c0ad8ca318c2346c07a80dd017a191c00d83ff0756015200dc0071946379c1878dcf024e01cc02e82cf1469005602f80631931004e6cb816b1b150046007800700d602b4044400f800e01ac00280790146000c04e82590c8a053c03b81570476165418d807101260432005c647008d00266878d1709fe3242003c005000e008401181fc800f002400280790122002c44290391e9a01d400381c50022097c07884a30a5d002e004800500f2003c0058011006d003e00380050122008403c8011001200a400785b516fa20640a28001027200f2007c009000a01a40208647038a01e400787490029001e0048007058e0232003c00700d20014004814d0292024403c81c5002201043238649033e004c3a4801d006e0056734852a80270024002800700d2008403c8011020a041c2d586310b0a04e40528012800f0014004809100f200440128007028a00bc1208075006d001e0028091004201e400880c7110a0904000800707ea00f2008c009029e0012007ce690062041c793852e80170ffc200803101920512004c01f005600b4011800b001201a4058858500521914323823d048e003c268888500ae13cc04b808f0092088a007c02d001202c432285850b26003c79486471cd201a4015800519d602fc1fc82231cfa14aa007c02d001200ac0148247006d0026016802b0012008c005800500360944123815b0066009c03a8001002a2a34007848b002100ce01180191e6a07ec00085d30101009e00d8005005a00ac0ad824704a20084004800b151a009c000800f09160054008c03302060a4c64c8afd00220302019c00b005a008c00c8032802b00ac00d8247001600b40118019158a3c4414d8032801f002c0078a6d1bca061c6e5400f800a00b4015801b02b6091c12880230016003c033829b008a016400a8094801f00ac00d8247151a00b4011800b1b66003c02c4027804622147a68f5d036a049a00dc01b006e00b4015821d0046002c03a8026803700b4015821d00460094200801b04bd00ae01680350b2a18940208647010a2e941c6862b003e008c005807b0086002c0028021005a007c0118019000200ac0738121145900ae002802d010a00d45d2838d02ae16542cd804f0016189402086470046007c04e80211e86025c0868463001205dc0028503053a00ac0288016806b007c016800b004600642e984d100690026004805c804f009c2f64009803e00b40048085016219142c285930c8e01a4011800b0032221c11e8247107e0004268888500ae025c0d9808f009303fc22e81608013016c0168023001600140248973146628e403c802d0046002c004811b0242174c0008ba500ea01341208d48809300b40118019123a007c024802d0046002c2f0811b0242000403a8f5d157501260168023001628c44b885e102360da46da80c31bd100fe04a81890189002600484d100a60002016c005004207f2013c0f10095007e03c8004802b061c6da4013803e2d8a005c091000b002c01f862700de191c05080ab000a000401680a70032004c483804909de019421e84928027005400c890b001600fc313806f0c8e028405580050002005405380490f5213bc39180650ab21b4c07d80130201002e050809b000a000403f80a700ba020c4428f4d0016018401380fd02d1002e04d805d0206020c00280010136017403f8f350016002204dc0b51d3600140008ac5013503166d48d8b06fa343205ac005000201fc79a802d016a02544c5816d1a4102d6002800101e2029c037803f0106191c313804280b3011405a812114c20da44c04005814212bc002805881872b147884045808a0484030406781163eba02cc07f00b233dc033816f030a3732033c07f00b233dc6e481871bc50166257802d00fe01646df8d15031237247958de10af6155c0044059895e00b403f80ed030a36e42008f2b0af606146dc84a91b82154c004403381ce048449b402d807e189c03786470142020c03f80a7005a00cc00280ef00b212f478985271dea11942224059905e01942ac84a30a4d00ce01980ef008500b601f806f0c4e191c00a8019005901567348f2b0a4d010e4428f4d09b2126c293403581020002016c15109e2242a00ac0a100aa01bc322803f0c4a019c2c98ba5010601fc05380430f9603dc00a80c5000200d402c815d0059010e05080a500aa2a5201acdab030a36c2016c0c3005a25aa015c0431141001e109802a800b0014003401d806a0072026c0350229000e0268002818700d40a340bd8262000a011c023000502160428002817700d409d40b9806a) (ReplayFast.packedGroup 2 0x680070166001c002801b00060014000814f02ae056c00380a3047e06c40058b9701721ba2000c00500f2000400180b701d6136425080bf0011000600180b7000a008400b8001003204840734009800e01ac11f80770071000e003800500f2002403680028013001c002807900060024043800500f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22419 : (runProg 6 (evenMask 217) (s22419,get4 s22419 0) p22419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h93 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4462 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5706 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z6998 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2884,(R Z7792 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z194,(R (R Z4950 u26 26) u60 60),Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R u58 Z6213 58),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1974,(R Z7165 u116 116),Z1974,Z1974⟩,Z3355⟩,⟨⟨(R u65 Z422 65),(R Z5368 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z6760,Z1326,Z1326⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7393 u116 116),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3620⟩,⟨⟨Z654,Z5500,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6854 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2505,Z7657,Z2505,Z2505⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4539 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5780 u42 42),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1832,(R Z7032 u116 116),Z1832,Z1832⟩,⟨(R Z2929 u116 116),Z7823,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z287,(R Z5016 u42 42),Z287,Z287⟩,⟨Z1127,(R u58 Z6577 58),Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3415⟩,⟨⟨(R u76 Z478 76),(R (R Z5397 u26 26) u50 50),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1393,Z6786,Z1393,Z1393⟩,⟨(R u109 Z2334 109),(R Z7484 u116 116),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3677⟩,⟨⟨Z702,(R (R (R Z5550 u42 42) u93 93) u127 127),Z702,Z702⟩,⟨(R u65 Z1689 65),(R Z6872 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R Z7716 u116 116),Z2620,Z2620⟩,(R Z4285 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4618 u107 107) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5844,Z969,Z969⟩,⟨(R Z1865 u116 116),(R Z7080 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z327 71),(R Z5266 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z6715,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2062,Z7313,Z2062,Z2062⟩,Z3456⟩,⟨⟨(R u76 Z525 76),(R (R Z5415 u26 26) u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1436 76),Z6817,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2393 126),Z7577,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3806⟩,⟨⟨(R u71 Z739 71),(R Z5606 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z6919,Z1743,Z1743⟩,⟨Z2735,(R Z7745 u28 28),Z2735,Z2735⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4692 u50 50) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5867 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7136 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5342 u26 26) u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),Z6740,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),(R Z7359 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3533⟩,⟨⟨(R u76 Z593 76),(R Z5441 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1547 u93 93),(R Z6837 u116 116),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2482,(R Z7628 u116 116),Z2482,Z2482⟩,Z3883⟩,⟨⟨(R u76 Z790 76),(R Z5657 u50 50),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1763,(R Z6972 u28 28),Z1763,Z1763⟩,⟨Z2830,(R Z7763 u28 28),Z2830,Z2830⟩,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R Z5736 u60 60),Z859,Z859⟩,⟨Z1820,Z7003,Z1820,Z1820⟩,⟨(R (R Z2899 u54 54) u64 64),Z7798,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R u58 Z6329 58),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z7178 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3373⟩,⟨⟨(R u65 Z430 65),(R (R Z5375 u26 26) u42 42),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),Z6767,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2280,(R Z7434 u28 28),Z2280,Z2280⟩,Z3644⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5510 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,Z6858,Z1643,Z1643⟩,⟨(R u121 Z2542 121),Z7672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4231 u50 50)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4554 u42 42) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R (R (R Z5785 u42 42) u117 117) u127 127),Z910,Z910⟩,⟨Z1836,Z7046,Z1836,Z1836⟩,⟨(R u121 Z2957 121),Z7829,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,(R (R Z5056 u60 60) u127 127),Z295,Z295⟩,⟨(R u7 Z1137 7),(R u58 Z6625 58),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z7262,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨(R u76 Z482 76),(R (R Z5401 u26 26) u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1424,Z6794,Z1424,Z1424⟩,⟨(R (R u109 Z2344 109) u125 125),Z7513,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3719⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5575 u50 50) u60 60) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z6878,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z7733 u28 28),Z2655,Z2655⟩,(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R (R Z5853 u50 50) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1870 u116 116),(R Z7116 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5301 u50 50) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z6720,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2073,Z7327,Z2073,Z2073⟩,Z3472⟩,⟨⟨(R u76 Z576 76),(R (R Z5421 u42 42) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6821,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2427 u45 45),(R (R Z7595 u28 28) u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3824⟩,⟨⟨(R u71 Z746 71),(R (R Z5624 u107 107) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z6925,Z1750,Z1750⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z7750 u28 28),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4703 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R Z5872 u60 60) u127 127),Z1041,Z1041⟩,⟨Z1954,Z7145,Z1954,Z1954⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z5348 u26 26) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),Z6744,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2173,Z7365,Z2173,Z2173⟩,Z3572⟩,⟨⟨(R u76 Z597 76),(R Z5454 u42 42),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1560,(R Z6842 u28 28),Z1560,Z1560⟩,⟨Z2488,Z7634,Z2488,Z2488⟩,(R Z3939 u107 107)⟩,⟨⟨(R u76 Z797 76),(R (R Z5670 u42 42) u60 60),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1770,Z6978,Z1770,Z1770⟩,⟨Z2842,(R (R Z7768 u28 28) u116 116),Z2842,Z2842⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4490 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5759 u42 42) u60 60) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1824,Z7016,Z1824,Z1824⟩,⟨Z2913,Z7808,Z2913,Z2913⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4990 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R u58 Z6489 58),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z7192 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5379 u26 26) u42 42),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1358,Z6771,Z1358,Z1358⟩,⟨(R u76 Z2284 76),(R Z7447 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3663⟩,⟨⟨Z683,(R (R Z5515 u50 50) u93 93),Z683,Z683⟩,⟨Z1653,Z6863,Z1653,Z1653⟩,⟨Z2596,(R Z7692 u28 28),Z2596,Z2596⟩,(R Z4263 u26 26)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4583 u42 42) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R Z5799 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1846,Z7061,Z1846,Z1846⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7838 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5206 u26 26) u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R u58 Z6653 58),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z7275,Z2041,Z2041⟩,Z3443⟩,⟨⟨Z486,(R (R (R Z5406 u26 26) u50 50) u60 60),Z486,Z486⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6802,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7538,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3759⟩,⟨⟨(R u7 Z716 7),(R Z5588 u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z6883 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R Z7737 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4303 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4671 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R (R Z5857 u50 50) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u109 Z1908 109),(R Z7126 u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5323 u26 26) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,Z6725,Z1197,Z1197⟩,⟨Z2077,Z7336,Z2077,Z2077⟩,Z3501⟩,⟨⟨(R u76 Z583 76),(R (R Z5429 u60 60) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6826,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z7604,Z2454,Z2454⟩,Z3854⟩,⟨⟨Z758,(R Z5640 u50 50),Z758,Z758⟩,⟨Z1755,(R Z6936 u28 28),Z1755,Z1755⟩,⟨(R u126 Z2813 126),(R Z7754 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4711 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u58 Z6029 58),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1962,Z7152,Z1962,Z1962⟩,Z3323⟩,⟨⟨(R u71 Z370 71),(R (R Z5354 u26 26) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z6748,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u122 122),Z7377,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3594⟩,⟨⟨(R Z623 u45 45),(R Z5474 u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6846 u28 28) u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2495,(R Z7649 u28 28),Z2495,Z2495⟩,Z4071⟩,⟨⟨(R u76 Z803 76),(R (R Z5696 u50 50) u60 60),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1788,Z6983,Z1788,Z1788⟩,⟨Z2858,Z7777,Z2858,Z2858⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4510 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R (R (R Z5775 u42 42) u50 50) u117 117),Z899,Z899⟩,⟨Z1828,Z7021,Z1828,Z1828⟩,⟨(R Z2925 u116 116),(R Z7815 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z267,(R Z5001 u127 127),Z267,Z267⟩,⟨Z1123,(R u58 (R Z6549 u28 28) 58),Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R Z7250 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386⟩,⟨⟨(R u76 Z470 76),(R (R Z5385 u26 26) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z6775,Z1389,Z1389⟩,⟨(R u76 Z2288 76),(R (R Z7451 u28 28) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3670⟩,⟨⟨Z692,(R (R Z5531 u93 93) u127 127),Z692,Z692⟩,⟨Z1658,(R Z6867 u116 116),Z1658,Z1658⟩,⟨(R Z2611 u122 122),(R Z7696 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4607 u107 107) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R (R Z5815 u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1853,Z7071,Z1853,Z1853⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7849 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5222 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R u58 Z6705 58),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R Z7297 u28 28),Z2053,Z2053⟩,Z3449⟩,⟨⟨(R Z515 u12 12),(R (R Z5410 u26 26) u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1432 76),Z6811,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2386 126),Z7561,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3799⟩,⟨⟨(R u7 Z723 7),(R Z5598 u42 42),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u50 50),(R Z6907 u28 28),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2664 u116 116),(R Z7741 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4683 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5861 u50 50) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,(R Z7132 u28 28),Z1928,Z1928⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z5333 u26 26) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z6731,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,(R Z7353 u28 28),Z2081,Z2081⟩,Z3524⟩,⟨⟨(R u76 Z588 76),(R Z5434 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1542 126),Z6830,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,Z7615,Z2472,Z2472⟩,Z3875⟩,⟨⟨(R Z779 u12 12),(R Z5646 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1759,Z6959,Z1759,Z1759⟩,⟨(R Z2821 u117 117),(R Z7759 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4727 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,(R u58 Z6081 58),Z1079,Z1079⟩,⟨Z1969,(R Z7156 u116 116),Z1969,Z1969⟩,Z3335⟩,⟨⟨(R u1 Z398 1),(R (R Z5359 u26 26) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z6756,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z7383,Z2194,Z2194⟩,Z3614⟩,⟨⟨(R u109 Z638 109),(R Z5493 u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6850,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2501,Z7653,Z2501,Z2501⟩,(R Z4107 u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5702 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R Z6993 u28 28),Z1803,Z1803⟩,⟨(R (R Z2875 u117 117) u127 127),Z7781,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4464 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5707 u60 60) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z6999 u28 28) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2885,Z7793,Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4952 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u58 Z6245 58),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R Z7168 u116 116),Z1975,Z1975⟩,Z3357⟩,⟨⟨(R u65 Z424 65),(R Z5370 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z6761,Z1331,Z1331⟩,⟨Z2242,Z7396,Z2242,Z2242⟩,Z3635⟩,⟨⟨Z657,(R Z5502 u127 127),Z657,Z657⟩,⟨Z1633,Z6855,Z1633,Z1633⟩,⟨Z2506,(R Z7658 u116 116),Z2506,Z2506⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4543,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R (R Z5782 u42 42) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z7033,Z1833,Z1833⟩,⟨(R Z2930 u116 116),(R Z7825 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z289,(R Z5018 u42 42),Z289,Z289⟩,⟨Z1128,(R u58 Z6581 58),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R Z7256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3420⟩,⟨⟨(R u76 Z479 76),(R Z5398 u26 26),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1421,Z6789,Z1421,Z1421⟩,⟨(R u109 Z2336 109),Z7494,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3679⟩,⟨⟨Z703,(R (R (R Z5558 u93 93) u107 107) u127 127),Z703,Z703⟩,⟨(R u65 Z1692 65),Z6874,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z7723,Z2623,Z2623⟩,(R Z4287 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4619 u107 107) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z5846 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u116 116),Z7100,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z328 71),(R (R Z5271 u42 42) u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z6716,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,Z7321,Z2064,Z2064⟩,Z3458⟩,⟨⟨Z531,(R (R (R Z5417 u26 26) u60 60) u127 127),Z531,Z531⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6818,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2394 126),(R Z7588 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3808⟩,⟨⟨(R u71 Z740 71),(R Z5607 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6920,Z1744,Z1744⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z7746 u28 28) u116 116),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5868 u60 60) u127 127),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z7137,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5343 u26 26) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),Z6741,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7361 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3534⟩,⟨⟨(R u76 Z594 76),(R Z5444 u42 42),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R Z6839 u28 28),Z1553,Z1553⟩,⟨Z2484,(R Z7630 u116 116),Z2484,Z2484⟩,Z3884⟩,⟨⟨(R u76 Z791 76),Z5658,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1764,Z6973,Z1764,Z1764⟩,⟨Z2833,(R (R Z7764 u28 28) u116 116),Z2833,Z2833⟩,(R (R Z4416 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4474 u42 42),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5741 u50 50) u60 60),Z864,Z864⟩,⟨Z1821,Z7004,Z1821,Z1821⟩,⟨(R (R Z2902 u54 54) u64 64),Z7799,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4977 u60 60) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R u58 Z6337 58),Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z7179,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u122 122),Z6768,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u76 Z2281 76),Z7437,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨Z679,(R (R Z5511 u42 42) u93 93),Z679,Z679⟩,⟨Z1646,Z6859,Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R Z7689 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4570 u42 42),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R (R Z5786 u42 42) u60 60),Z915,Z915⟩,⟨Z1837,(R Z7051 u116 116),Z1837,Z1837⟩,⟨(R u121 Z2961 121),(R Z7830 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z5196 u26 26),Z296,Z296⟩,⟨(R u7 Z1139 7),(R u58 Z6633 58),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z7265,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨Z483,(R (R Z5402 u26 26) u127 127),Z483,Z483⟩,⟨(R u84 Z1425 84),Z6795,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7526 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3754⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5576 u50 50) u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z6879 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z7734 u28 28),Z2657,Z2657⟩,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4666 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z5854 u50 50),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1893 u45 45),(R Z7118 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5317 u26 26) u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z6721 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,Z7329,Z2074,Z2074⟩,Z3489⟩,⟨⟨(R u76 Z577 76),(R (R Z5422 u93 93) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,Z6822,Z1461,Z1461⟩,⟨(R u109 Z2429 109),(R Z7596 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3826⟩,⟨⟨(R u71 Z748 71),Z5633,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z6926,Z1752,Z1752⟩,⟨(R (R Z2745 u49 49) u61 61),(R Z7751 u28 28),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4704 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R u58 Z5993 58),Z1044,Z1044⟩,⟨Z1957,Z7147,Z1957,Z1957⟩,Z3319⟩,⟨⟨(R u71 Z367 71),(R (R Z5350 u26 26) u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),Z6745,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2177,Z7367,Z2177,Z2177⟩,Z3575⟩,⟨⟨(R u76 Z598 76),(R Z5463 u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1566,(R Z6843 u28 28),Z1566,Z1566⟩,⟨Z2489,(R Z7645 u28 28),Z2489,Z2489⟩,(R Z3966 u60 60)⟩,⟨⟨Z800,(R Z5677 u107 107),Z800,Z800⟩,⟨Z1773,Z6979,Z1773,Z1773⟩,⟨Z2843,Z7769,Z2843,Z2843⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4494,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R (R Z5768 u42 42) u50 50),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,Z7018,Z1825,Z1825⟩,⟨Z2914,(R Z7810 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z261,Z4991,Z261,Z261⟩,⟨Z1114,(R u58 Z6521 58),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z7199,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z5380 u26 26) u42 42) u60 60),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6772,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2285,(R Z7448 u28 28),Z2285,Z2285⟩,Z3665⟩,⟨⟨Z684,(R (R Z5519 u60 60) u93 93),Z684,Z684⟩,⟨Z1654,Z6864,Z1654,Z1654⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7693 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4266 u26 26)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4584 u42 42) u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R Z5801 u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,(R Z7066 u116 116),Z1848,Z1848⟩,⟨(R u121 Z3046 121),(R Z7844 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5208 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R u58 Z6661 58),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R Z7276 u116 116),Z2042,Z2042⟩,Z3445⟩,⟨⟨Z491,(R (R (R Z5407 u26 26) u50 50) u127 127),Z491,Z491⟩,⟨(R u84 Z1429 84),(R Z6804 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7548,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3760⟩,⟨⟨(R u7 Z719 7),(R Z5594 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6892,Z1706,Z1706⟩,⟨(R Z2661 u116 116),(R Z7738 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4304 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4675 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1920 u117 117),(R Z7128 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3231⟩,⟨⟨(R u7 Z337 7),(R (R Z5325 u26 26) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),Z6727,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,Z7338,Z2078,Z2078⟩,Z3503⟩,⟨⟨(R u76 Z584 76),Z5431,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z6827 u116 116),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2459,Z7605,Z2459,Z2459⟩,Z3861⟩,⟨⟨Z762,(R (R Z5642 u50 50) u127 127),Z762,Z762⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,⟨(R u126 Z2815 126),(R Z7755 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4716 u60 60) u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u58 Z6041 58),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1963,Z7153,Z1963,Z1963⟩,Z3324⟩,⟨⟨Z387,(R Z5356 u26 26),Z387,Z387⟩,⟨(R u121 Z1270 121),Z6752,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),Z7378,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3595⟩,⟨⟨(R Z625 u45 45),(R (R Z5480 u107 107) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6847 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2497,(R (R Z7650 u28 28) u116 116),Z2497,Z2497⟩,(R Z4086 u107 107)⟩,⟨⟨Z808,(R Z5698 u117 117),Z808,Z808⟩,⟨Z1790,Z6985,Z1790,Z1790⟩,⟨(R (R Z2872 u117 117) u127 127),Z7778,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4447 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4511 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R (R Z5776 u42 42) u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z7023,Z1829,Z1829⟩,⟨(R Z2926 u116 116),Z7819,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z268,(R Z5002 u42 42),Z268,Z268⟩,⟨Z1124,(R u58 (R Z6553 u28 28) 58),Z1124,Z1124⟩,⟨(R u71 Z2007 71),(R Z7251 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3388⟩,⟨⟨Z472,(R (R (R Z5386 u26 26) u107 107) u117 117),Z472,Z472⟩,⟨Z1390,Z6776,Z1390,Z1390⟩,⟨(R Z2289 u107 107),(R Z7452 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3671⟩,⟨⟨Z699,(R (R Z5541 u93 93) u127 127),Z699,Z699⟩,⟨(R u1 Z1663 1),Z6868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7698,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R (R Z4275 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4611 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R (R Z5839 u50 50) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1855,(R Z7072 u28 28),Z1855,Z1855⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7851 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5234 u93 93) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R u58 Z6709 58) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,Z7298,Z2055,Z2055⟩,Z3451⟩,⟨⟨Z519,(R (R Z5412 u26 26) u117 117),Z519,Z519⟩,⟨Z1433,Z6812,Z1433,Z1433⟩,⟨(R u126 Z2388 126),(R Z7562 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3800⟩,⟨⟨(R u7 Z725 7),(R Z5602 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6910,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2672,(R Z7742 u28 28),Z2672,Z2672⟩,(R (R Z4310 u26 26) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4686 u50 50) u60 60),Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5862 u50 50) u60 60) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z7133 u28 28),Z1931,Z1931⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5336 u26 26) u93 93) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),Z6733,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2082,(R Z7354 u28 28),Z2082,Z2082⟩,Z3527⟩,⟨⟨(R u76 Z590 76),Z5436,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1544 126),Z6832,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7616 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3880⟩,⟨⟨(R Z780 u12 12),(R Z5647 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1760,Z6962,Z1760,Z1760⟩,⟨Z2825,(R Z7760 u28 28),Z2825,Z2825⟩,(R (R Z4400 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4732 u60 60) u127 127),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1082,(R u58 Z6089 58),Z1082,Z1082⟩,⟨Z1971,Z7157,Z1971,Z1971⟩,Z3351⟩,⟨⟨(R u65 Z415 65),(R Z5360 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u93 93),Z6757,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2196,Z7388,Z2196,Z2196⟩,Z3615⟩,⟨⟨(R Z646 u93 93),(R Z5494 u50 50),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z6851,Z1606,Z1606⟩,⟨Z2502,Z7654,Z2502,Z2502⟩,(R Z4116 u60 60)⟩,⟨⟨(R u65 Z840 65),(R (R Z5703 u60 60) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R Z6994 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2876 u127 127),Z7782,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4466 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5711 u42 42) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z7000 u28 28),Z1818,Z1818⟩,⟨Z2888,(R Z7796 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4953,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R u58 Z6273 58),Z1103,Z1103⟩,⟨Z1976,(R Z7170 u116 116),Z1976,Z1976⟩,Z3359⟩,⟨⟨(R u65 Z427 65),(R (R Z5371 u26 26) u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u122 122),(R Z6762 u116 116),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2247,Z7425,Z2247,Z2247⟩,Z3641⟩,⟨⟨Z663,(R (R Z5508 u60 60) u127 127),Z663,Z663⟩,⟨Z1634,Z6856,Z1634,Z1634⟩,⟨(R u121 Z2535 121),Z7659,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4548 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z5783 u42 42) u117 117),Z908,Z908⟩,⟨Z1834,Z7035,Z1834,Z1834⟩,⟨(R u121 Z2955 121),Z7827,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z5045 u50 50) u60 60),Z293,Z293⟩,⟨(R u7 Z1132 7),(R u58 Z6597 58),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z7258,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422⟩,⟨⟨(R u76 Z480 76),(R (R Z5399 u26 26) u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1422 84),Z6790,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u109 Z2339 109),(R Z7502 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3689⟩,⟨⟨Z704,(R (R Z5566 u50 50) u93 93),Z704,Z704⟩,⟨(R u65 Z1694 65),Z6875,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7728 u116 116),Z2632,Z2632⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4651 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z5850 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1868 u116 116),(R Z7105 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z5275 u42 42) u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z6717,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z7323,Z2070,Z2070⟩,Z3470⟩,⟨⟨(R Z545 u107 107),(R Z5419 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1438 84),(R Z6819 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3809⟩,⟨⟨(R u71 Z742 71),(R (R Z5615 u42 42) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z6922 u28 28),Z1746,Z1746⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7747 u28 28),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,(R Z4330 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4698,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5869 u60 60) u117 117),Z1032,Z1032⟩,⟨Z1951,Z7138,Z1951,Z1951⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z362 71),(R Z5345 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,Z6742,Z1223,Z1223⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7363,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3545⟩,⟨⟨(R u76 Z595 76),(R Z5450 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1554,(R Z6840 u28 28),Z1554,Z1554⟩,⟨Z2485,Z7631,Z2485,Z2485⟩,Z3885⟩,⟨⟨(R u76 Z795 76),(R Z5661 u60 60),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1765,Z6975,Z1765,Z1765⟩,⟨Z2834,(R (R Z7766 u28 28) u116 116),Z2834,Z2834⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4478 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5750 u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1822,Z7008,Z1822,Z1822⟩,⟨Z2908,(R Z7801 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4978 u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,(R u58 (R Z6409 u28 28) 58),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z7181,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3376⟩,⟨⟨Z436,(R (R Z5377 u26 26) u42 42),Z436,Z436⟩,⟨(R Z1340 u122 122),(R Z6769 u28 28),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2282,(R Z7445 u28 28),Z2282,Z2282⟩,Z3647⟩,⟨⟨Z680,(R (R Z5512 u93 93) u107 107),Z680,Z680⟩,⟨Z1649,Z6860,Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z7690 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4571 u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5787 u42 42) u127 127),Z917,Z917⟩,⟨Z1838,(R Z7058 u28 28),Z1838,Z1838⟩,⟨(R u121 Z2962 121),Z7831,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R Z5197 u26 26),Z298,Z298⟩,⟨(R u7 Z1141 7),(R u58 Z6641 58),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z7273,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428⟩,⟨⟨Z484,(R (R Z5403 u26 26) u50 50),Z484,Z484⟩,⟨(R u76 Z1426 76),(R Z6796 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7529 u28 28) u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5586 u60 60) u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6880,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z7735 u28 28),Z2658,Z2658⟩,(R Z4296 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4668 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R (R Z5855 u50 50) u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1897 u45 45),Z7120,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z333 71),(R Z5320 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z6722,Z1182,Z1182⟩,⟨Z2075,(R Z7333 u28 28),Z2075,Z2075⟩,Z3495⟩,⟨⟨(R u76 Z579 76),(R Z5424 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6823,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u109 Z2431 109),Z7598,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3829⟩,⟨⟨(R u71 Z749 71),(R Z5637 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z6928,Z1753,Z1753⟩,⟨(R u126 Z2809 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4352⟩⟩,⟨⟨⟨Z141,(R Z4706 u127 127),Z141,Z141⟩,⟨(R Z1072 u117 117),(R u58 Z6001 58),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,Z7148,Z1960,Z1960⟩,Z3320⟩,⟨⟨(R u71 Z368 71),(R Z5352 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,(R Z6746 u116 116),Z1228,Z1228⟩,⟨Z2180,Z7369,Z2180,Z2180⟩,Z3589⟩,⟨⟨Z620,(R (R Z5471 u42 42) u60 60),Z620,Z620⟩,⟨Z1569,(R Z6844 u28 28),Z1569,Z1569⟩,⟨Z2491,(R Z7646 u28 28),Z2491,Z2491⟩,(R Z4059 u26 26)⟩,⟨⟨(R u76 Z801 76),(R Z5691 u60 60),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1779,Z6981,Z1779,Z1779⟩,⟨Z2850,Z7771,Z2850,Z2850⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4499 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R (R Z5772 u42 42) u60 60),Z895,Z895⟩,⟨Z1826,Z7019,Z1826,Z1826⟩,⟨Z2920,Z7812,Z2920,Z2920⟩⟩,⟨⟨Z262,(R Z4993 u107 107),Z262,Z262⟩,⟨Z1116,(R u58 (R Z6533 u28 28) 58),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z7220,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5381 u26 26) u42 42) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1379,Z6773,Z1379,Z1379⟩,⟨(R u76 Z2286 76),(R Z7449 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3666⟩,⟨⟨Z686,(R (R Z5522 u42 42) u93 93),Z686,Z686⟩,⟨Z1655,Z6865,Z1655,Z1655⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7694 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4267 u26 26)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4594 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z5804 u50 50) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1849,Z7068,Z1849,Z1849⟩,⟨(R u121 Z3048 121),Z7845,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5209,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R u58 Z6677 58),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z7283,Z2044,Z2044⟩,Z3446⟩,⟨⟨Z493,(R (R Z5408 u26 26) u117 117),Z493,Z493⟩,⟨(R u76 Z1430 76),Z6806,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7550 u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3762⟩,⟨⟨(R u7 Z720 7),(R Z5596 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,⟨(R Z2662 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4676 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5859 u50 50) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,(R Z7130 u28 28),Z1924,Z1924⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z5328 u26 26) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z6728,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2079,(R Z7343 u28 28),Z2079,Z2079⟩,Z3505⟩,⟨⟨(R u76 Z585 76),Z5432,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1539 126),Z6828,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2461,Z7612,Z2461,Z2461⟩,Z3866⟩,⟨⟨Z773,(R Z5643 u117 117),Z773,Z773⟩,⟨Z1757,Z6939,Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z7756 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4719 u117 117) u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1076,(R u58 Z6057 58),Z1076,Z1076⟩,⟨Z1965,Z7154,Z1965,Z1965⟩,Z3325⟩,⟨⟨(R u1 Z389 1),(R (R Z5357 u26 26) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z6754 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u122 122),Z7380,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3596⟩,⟨⟨(R u109 Z629 109),(R Z5488 u50 50),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6848,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2498,(R Z7651 u28 28),Z2498,Z2498⟩,(R Z4099 u50 50)⟩,⟨⟨(R u1 Z814 1),Z5699,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6988,Z1791,Z1791⟩,⟨(R (R Z2873 u117 117) u127 127),Z7779,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4448 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4519 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z7026,Z1830,Z1830⟩,⟨(R Z2927 u116 116),(R Z7821 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z269,Z5007,Z269,Z269⟩,⟨Z1125,(R u58 (R Z6565 u28 28) 58),Z1125,Z1125⟩,⟨(R u71 Z2010 71),(R Z7252 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3390⟩,⟨⟨Z473,(R (R Z5387 u26 26) u107 107),Z473,Z473⟩,⟨Z1391,(R Z6777 u116 116),Z1391,Z1391⟩,⟨(R u109 Z2330 109),Z7470,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3672⟩,⟨⟨Z700,(R (R (R Z5545 u42 42) u50 50) u93 93),Z700,Z700⟩,⟨(R u1 Z1666 1),Z6870,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7704,Z2613,Z2613⟩,(R (R Z4278 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4614 u60 60) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z5841 u50 50) u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,Z7073,Z1857,Z1857⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7852 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5246 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z6713,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,Z7300,Z2057,Z2057⟩,Z3452⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6814,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2390 126),(R Z7568 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3801⟩,⟨⟨(R u71 Z733 71),Z5603,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z6913,Z1740,Z1740⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),(R Z7743 u28 28),(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩,(R (R Z4311 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4688 u50 50) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5864 u60 60) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,(R Z7134 u28 28),Z1937,Z1937⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5338 u26 26) u60 60) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),Z6735,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7355 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3528⟩,⟨⟨(R u76 Z591 76),(R Z5437 u50 50),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1545 126),Z6833,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7617,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3881⟩,⟨⟨(R Z783 u12 12),(R (R Z5648 u60 60) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1761,Z6964,Z1761,Z1761⟩,⟨Z2826,(R (R Z7761 u28 28) u116 116),Z2826,Z2826⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4945 u26 26),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,(R u58 Z6097 58),Z1088,Z1088⟩,⟨Z1972,(R Z7161 u116 116),Z1972,Z1972⟩,Z3352⟩,⟨⟨(R u65 Z418 65),(R (R Z5361 u26 26) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z6758,Z1320,Z1320⟩,⟨Z2198,(R Z7390 u116 116),Z2198,Z2198⟩,Z3616⟩,⟨⟨Z652,(R Z5496 u50 50),Z652,Z652⟩,⟨Z1614,Z6852,Z1614,Z1614⟩,⟨Z2503,Z7655,Z2503,Z2503⟩,(R Z4191 u26 26)⟩,⟨⟨(R u65 Z843 65),(R (R Z5704 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z6995 u28 28),Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7789 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4467 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5715 u42 42) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z7002,Z1819,Z1819⟩,⟨Z2897,Z7797,Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R u58 Z6321 58),Z1104,Z1104⟩,⟨Z1977,(R Z7172 u116 116),Z1977,Z1977⟩,Z3372⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5373 u26 26) u42 42) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u122 122),Z6763,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2279,Z7427,Z2279,Z2279⟩,Z3642⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5509 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,Z6857,Z1638,Z1638⟩,⟨(R u121 Z2541 121),(R Z7671 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4551 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R (R Z5784 u42 42) u60 60) u117 117),Z909,Z909⟩,⟨Z1835,Z7045,Z1835,Z1835⟩,⟨(R u121 Z2956 121),(R Z7828 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z5050 u127 127),Z294,Z294⟩,⟨(R u7 Z1135 7),(R u58 Z6601 58),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z7261,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424⟩,⟨⟨(R u76 Z481 76),(R Z5400 u26 26),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1423 76),(R Z6791 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7503,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3691⟩,⟨⟨Z705,(R (R Z5571 u93 93) u127 127),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z6876 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z7729,Z2652,Z2652⟩,(R (R Z4291 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4659 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z5851 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1869 u116 116),(R Z7108 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z330 71),(R Z5292 u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z6719,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,Z7325,Z2072,Z2072⟩,Z3471⟩,⟨⟨(R u76 Z574 76),(R Z5420 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),Z6820,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2407,(R Z7594 u28 28),Z2407,Z2407⟩,Z3823⟩,⟨⟨(R u71 Z745 71),(R (R Z5616 u42 42) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z6923,Z1749,Z1749⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7749 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4332 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4700,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1038,Z1038⟩,⟨Z1952,Z7144,Z1952,Z1952⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5346 u26 26) u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z6743,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2164,Z7364,Z2164,Z2164⟩,Z3546⟩,⟨⟨(R u76 Z596 76),(R Z5453 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1557,(R Z6841 u28 28),Z1557,Z1557⟩,⟨Z2487,(R Z7633 u28 28),Z2487,Z2487⟩,Z3886⟩,⟨⟨(R u76 Z796 76),(R (R Z5666 u42 42) u50 50),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1767,Z6976,Z1767,Z1767⟩,⟨Z2836,(R Z7767 u28 28),Z2836,Z2836⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4486,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5751 u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1823,Z7009,Z1823,Z1823⟩,⟨Z2912,Z7802,Z2912,Z2912⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4989 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R u58 Z6457 58),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z7185,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378⟩,⟨⟨Z440,(R (R (R Z5378 u26 26) u42 42) u117 117),Z440,Z440⟩,⟨Z1341,Z6770,Z1341,Z1341⟩,⟨(R u76 Z2283 76),(R Z7446 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3649⟩,⟨⟨Z681,(R Z5514 u93 93),Z681,Z681⟩,⟨Z1650,(R Z6861 u116 116),Z1650,Z1650⟩,⟨(R Z2556 u117 117),(R Z7691 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4259 u26 26) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4582 u42 42) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R (R (R Z5788 u42 42) u60 60) u127 127),Z928,Z928⟩,⟨Z1845,Z7059,Z1845,Z1845⟩,⟨(R u121 Z2963 121),(R Z7832 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5201 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R u58 Z6649 58),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7274,Z2030,Z2030⟩,Z3441⟩,⟨⟨Z485,(R (R (R Z5404 u26 26) u50 50) u117 117),Z485,Z485⟩,⟨Z1427,Z6800,Z1427,Z1427⟩,⟨(R (R u109 Z2347 109) u125 125),Z7534,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3758⟩,⟨⟨(R u7 Z714 7),Z5587,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z6881 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7736 u28 28),Z2659,Z2659⟩,(R (R Z4299 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4670 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R Z5856 u50 50) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u109 Z1902 109),Z7121,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5321 u26 26) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1191,Z6724,Z1191,Z1191⟩,⟨Z2076,Z7334,Z2076,Z2076⟩,Z3498⟩,⟨⟨(R u76 Z581 76),(R (R Z5425 u50 50) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6825,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7603 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3830⟩,⟨⟨(R u71 Z751 71),(R (R Z5639 u50 50) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z6931,Z1754,Z1754⟩,⟨(R u126 Z2812 126),(R Z7753 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4708 u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u58 Z6017 58),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1961,(R Z7150 u116 116),Z1961,Z1961⟩,Z3321⟩,⟨⟨(R u71 Z369 71),(R (R Z5353 u26 26) u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,Z6747,Z1232,Z1232⟩,⟨(R Z2183 u122 122),Z7370,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3591⟩,⟨⟨(R Z621 u45 45),(R (R Z5472 u42 42) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1600 u93 93),(R Z6845 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2493,(R Z7647 u28 28),Z2493,Z2493⟩,(R Z4067 u93 93)⟩,⟨⟨(R u76 Z802 76),(R Z5695 u50 50),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1787,(R Z6982 u28 28),Z1787,Z1787⟩,⟨Z2857,(R Z7774 u116 116),Z2857,Z2857⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4506 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z5774 u42 42) u50 50),Z897,Z897⟩,⟨Z1827,(R Z7020 u116 116),Z1827,Z1827⟩,⟨Z2924,(R Z7813 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z265,(R Z5000 u60 60),Z265,Z265⟩,⟨Z1119,(R u58 (R Z6541 u28 28) 58),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z7229,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385⟩,⟨⟨(R u76 Z469 76),(R (R Z5383 u26 26) u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1388,Z6774,Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z7450 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3668⟩,⟨⟨Z687,(R (R Z5530 u60 60) u93 93),Z687,Z687⟩,⟨Z1657,Z6866,Z1657,Z1657⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7695 u28 28) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4268 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4602 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1851,Z7070,Z1851,Z1851⟩,⟨(R u121 Z3059 121),(R Z7846 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5221 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R u58 Z6685 58),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z7288 u116 116),Z2047,Z2047⟩,Z3447⟩,⟨⟨(R Z514 u12 12),(R Z5409 u26 26),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1431 84),(R Z6808 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7557,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R Z5597 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z6899 u116 116),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R Z2663 u116 116),(R Z7740 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4307 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4679 u50 50) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),(R (R Z5860 u50 50) u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,(R Z7131 u28 28),Z1925,Z1925⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5330 u26 26) u42 42) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R Z6729 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2080,Z7348,Z2080,Z2080⟩,Z3519⟩,⟨⟨(R u76 Z587 76),(R Z5433 u42 42),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1541 126),(R Z6829 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z7614,Z2463,Z2463⟩,Z3868⟩,⟨⟨Z774,Z5644,Z774,Z774⟩,⟨Z1758,Z6950,Z1758,Z1758⟩,⟨(R u126 Z2818 126),(R (R Z7757 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4724 u60 60),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1077,(R u58 Z6073 58),Z1077,Z1077⟩,⟨Z1966,Z7155,Z1966,Z1966⟩,Z3326⟩,⟨⟨(R u1 Z392 1),(R Z5358 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z6755,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u122 122),(R Z7381 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3613⟩,⟨⟨(R u109 Z632 109),Z5489,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1604 u127 127),Z6849,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2500,Z7652,Z2500,Z2500⟩,Z4103⟩,⟨⟨(R u1 Z817 1),(R Z5701 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R Z6992 u28 28),Z1794,Z1794⟩,⟨(R Z2874 u117 117),(R Z7780 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4535,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z5779 u42 42) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z7027,Z1831,Z1831⟩,⟨Z2928,Z7822,Z2928,Z2928⟩⟩,⟨⟨Z270,(R Z5008 u117 117),Z270,Z270⟩,⟨Z1126,(R u58 Z6569 58),Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R Z7254 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3413⟩,⟨⟨Z476,(R (R (R Z5388 u26 26) u60 60) u107 107),Z476,Z476⟩,⟨Z1392,(R Z6783 u28 28),Z1392,Z1392⟩,⟨(R u109 Z2332 109),(R Z7472 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3675⟩,⟨⟨Z701,(R (R (R Z5549 u42 42) u60 60) u93 93),Z701,Z701⟩,⟨(R u1 Z1672 1),Z6871,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z7714,Z2619,Z2619⟩,(R (R Z4279 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4616 u60 60) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R (R Z5842 u50 50) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1862,Z7075,Z1862,Z1862⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z326 71),(R Z5262 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z6714,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2059,Z7304,Z2059,Z2059⟩,Z3455⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5414 u26 26) u117 117) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1435 84),(R Z6816 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),Z7571,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3803⟩,⟨⟨(R u71 Z736 71),(R Z5604 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z6916,Z1741,Z1741⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z7744 u28 28),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4691 u50 50) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5866 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7135 u28 28) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z343 7),(R Z5340 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,(R Z6738 u28 28),Z1217,Z1217⟩,⟨(R u121 Z2117 121),(R Z7356 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3531⟩,⟨⟨(R u76 Z592 76),(R Z5439 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1546 126),Z6835,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7622,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3882⟩,⟨⟨(R u76 Z785 76),(R (R Z5652 u60 60) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1762,Z6968,Z1762,Z1762⟩,⟨Z2827,(R Z7762 u28 28),Z2827,Z2827⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4948 u26 26) u117 117),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u58 Z6149 58),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1973,Z7163,Z1973,Z1973⟩,Z3353⟩,⟨⟨(R u65 Z421 65),(R Z5366 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z6759,Z1322,Z1322⟩,⟨Z2207,Z7391,Z2207,Z2207⟩,Z3619⟩,⟨⟨Z653,(R (R Z5498 u50 50) u127 127),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6853,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z7656,Z2504,Z2504⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5705 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z6996 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2878,Z7791,Z2878,Z2878⟩,Z4459⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22419 ok22419)
