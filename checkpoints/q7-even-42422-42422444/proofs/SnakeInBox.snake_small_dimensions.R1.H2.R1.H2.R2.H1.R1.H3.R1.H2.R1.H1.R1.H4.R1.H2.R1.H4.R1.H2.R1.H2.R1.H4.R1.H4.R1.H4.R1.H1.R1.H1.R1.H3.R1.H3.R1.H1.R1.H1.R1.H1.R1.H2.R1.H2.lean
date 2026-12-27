import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29126 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117657073008668) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 981902372551442460) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979607107) (lf 123151745450060) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303419363537) (lf 1103478677137915946) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 8412580087702768582708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 8855464093750886432854) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 134706147213416) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 83571339657240) (lf 12013723795) (lf 12013723795)) (node (lf 12685058213) (lf 9150611981338590085174) (lf 12685058213) (lf 12685058213)) (node (lf 69825364451359) (lf 1130525561388253192) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 6272586616372495335436) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 810742494416699420) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1026926274868314176) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 134700241584150) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342697) (lf 999890383050162214) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1204359) (lf 1035922481355735084) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 126452293746716) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 1080987063388209228) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1130514568956166192) (lf 2056437) (lf 2056437))) (node (node (lf 94567664820362) (lf 136348770959436) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040452267) (lf 98964502904884) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 8486529217773582450784) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 7231799291609604079624) (lf 3195139) (lf 3195139))) (node (node (lf 83572884127876) (lf 837753099212242968) (lf 83572884127876) (lf 83572884127876)) (node (lf 2039991) (lf 9150449853951027707962) (lf 2039991) (lf 2039991)) (node (lf 53332689952801) (lf 1130500272888872972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 81370840350740) (lf 3391797) (lf 3391797))) (node (node (lf 1946329101) (lf 864791188308672540) (lf 1946329101) (lf 1946329101)) (node (lf 55531042086981) (lf 9150611986836148224064) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 137999044902938) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3252619) (lf 114356189265990) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 963870384875814966) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 9150449846254446313516) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 1026938369496236116) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 134703730999366) (lf 2007221) (lf 2007221))) (node (node (lf 927837190414745734) (lf 117656804900950) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16174686383) (lf 8043618185729653817398) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 1053968765098475622) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 792708305905909768) (lf 3178765) (lf 3178765))) (node (node (lf 963853893275631750) (lf 83568521478168) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126003273486450858) (lf 1080966172667183162) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15369789603) (lf 1103473178103300116) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 82469278236694) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 1008911876090232860) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768226848774) (lf 963880277192114248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 137999447556128) (lf 1957999) (lf 1957999)) (lf 83571943637016))) (node (node (node (lf 581639) (lf 1053944574500093963) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9150638997438796218412) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1080989262411497556) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 138002266128458) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 136348502573176) (lf 10805715081) (lf 10805715081)) (node (lf 3557187603) (lf 1008906378532257846) (lf 3557187603) (lf 3557187603)) (node (lf 745557) (lf 1130493675550572552) (lf 745557) (lf 745557)) (node (lf 3326231) (lf 999873891047030792) (lf 3326231) (lf 3326231))) (node (node (lf 10330573015638421438472) (lf 963853891597418520) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8523358263) (lf 9150639005135377612858) (lf 8523358263) (lf 8523358263)) (node (lf 1099008066820014244) (lf 137998642249748) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359063) (lf 738678305724858400) (lf 3359063) (lf 3359063))) (node (node (lf 2886000675) (lf 123151745384476) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8486484168583169130568) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 134701181108260) (lf 131407411994831) (lf 131407411994831)) (lf 1080947482513244184)))) (node (node (node (node (lf 155659) (lf 126452897726492) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 1117010363385823260) (lf 12148121765) (lf 12148121765)) (node (lf 981897982089117834) (lf 131948912214092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837136) (lf 1130517867088445482) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155211) (lf 5637767175) (lf 1155211) (lf 1155211)) (node (lf 401455) (lf 900818889976905780) (lf 401455) (lf 401455)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007229) (lf 5903588682303826657288) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 8264916047727113371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 9150620988537844842550) (lf 3691307031) (lf 3691307031)) (node (lf 105785658223678075989245982) (lf 1103463281961631756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 76972793987084) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 94563637493788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8412679173491640680512) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 1130491477735243802) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457387) (lf 1071947978162110502) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 900818890580885556) (lf 1335443) (lf 1335443)) (node (lf 1368229) (lf 810742496564248620) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 1080989262411497548) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 125353386082388) (lf 647199) (lf 647199)) (node (lf 62125695688749) (lf 8855446060660679245876) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348809) (lf 8634112177562782056544) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 675614717875765256) (lf 3318163) (lf 3318163))) (node (node (lf 98966248267908) (lf 864774696976515096) (lf 98966248267908) (lf 98966248267908)) (node (lf 2039989) (lf 8043681238323460374586) (lf 2039989) (lf 2039989)) (node (lf 141302345375905) (lf 1130514566540247052) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 1071938082557329428) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1026920777309929500) (lf 6375612447) (lf 6375612447)) (node (lf 125357748953282) (lf 1035933475868033088) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411765419) (lf 1103473178908606496) (lf 131407411765419) (lf 131407411765419)) (node (lf 3449251) (lf 122052770775110) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1053942377423388726) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 981879282807177260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 1117010363385823316) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 16442392646) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 119856096591962) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 8043645207327418089526) (lf 16174686381) (lf 16174686381)) (node (lf 103971162662587912732344344) (lf 9150666053121420951658) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 7674728314962298044424) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 1008889885857841176) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126002723126591642) (lf 8412697184591615311930) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 1103478675661520916) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 8191291199919214952470) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972785569808) (lf 105561572507676) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166964805) (lf 1035937872303784008) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 1103475378200330276) (lf 69826438324327) (lf 69826438324327)) (lf 810731505138958360))) (node (node (node (lf 1122313) (lf 900825487650652224) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 819754093865517108) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134467) (lf 1080990361923141716) (lf 14430134467) (lf 14430134467)) (node (lf 66528440295513) (lf 1130525566220091472) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14027071633) (lf 837753097467166744) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 100064014532662) (lf 12148170899) (lf 12148170899)) (node (lf 794701) (lf 1103478674856214536) (lf 794701) (lf 794701)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929289) (lf 8855446045267516456984) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523309103) (lf 900825484228100160) (lf 8523309103) (lf 8523309103)) (node (lf 57731273252903) (lf 1103472078725873686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 792721501253402656) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 131948912148508) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 8486529204579442917448) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855513644349823500462) (lf 1130500274633703462) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 98965106622492)))) (node (node (node (node (lf 548883) (lf 136348770959388) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1117015860944044060) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1080981565829988428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731607728) (lf 138000118644778) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1155085) (lf 117656804573260) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1116991671688069172) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 8486511200076538052698) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640414) (lf 5903624711100845686792) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944596496389) (lf 7379508360984463310872) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282290327) (lf 7379562422871689527354) (lf 12282290327) (lf 12282290327)) (node (lf 123160269373654) (lf 1103469879031496716) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522861) (lf 720657310145576980) (lf 3522861) (lf 3522861))) (node (node (lf 119859250946186) (lf 98961684070428) (lf 119859250946186) (lf 119859250946186)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 1130500273828397082) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309935) (lf 96764003139632) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 98965375320116) (lf 1089541) (lf 1089541)) (node (lf 1368201) (lf 9150404810258172526636) (lf 1368201) (lf 1368201)) (node (lf 7449862223) (lf 1117019159478976588) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 136348502523988) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 1026919679543509044) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106505241) (lf 8855473108646722584676) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 720650711867850760) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 864774699795087384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2039961) (lf 1026922976333365306) (lf 2039961) (lf 2039961)) (node (lf 1153045214564843680) (lf 1130525561656688652) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162431) (lf 8191075027137100775446) (lf 3162431) (lf 3162431))) (node (node (lf 253975) (lf 102260219002908) (lf 253975) (lf 253975)) (node (lf 125357547602052) (lf 109956800544840) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 1103489671583268896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 100064618856502) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1053936877918912556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353737) (lf 1117012562409111636) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800631) (lf 16845176902) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957257) (lf 126452897923174) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 864791192469504054) (lf 16174817457) (lf 16174817457)) (node (lf 6107521051) (lf 1103458883646619656) (lf 6107521051) (lf 6107521051)) (node (lf 3326223) (lf 74772696842248) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 1116976278525345816) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559213) (lf 981886981804605498) (lf 12953559213) (lf 12953559213)) (node (lf 13134550210374361710628) (lf 137998641971220) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244363) (lf 1071939182069088278) (lf 3244363) (lf 3244363))) (node (node (lf 105563922038928) (lf 981894675969933340) (lf 105563922038928) (lf 105563922038928)) (node (lf 57729796874311) (lf 109959619182664) (lf 57729796874311) (lf 57729796874311)) (node (lf 110620845065368920025317422) (lf 1103489671851704356) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83568521052167))) (node (node (node (lf 9740205138888510980100) (lf 981890277923356679) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 7379535397975390371892) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 128651317035092) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 138003608223832) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1543675923) (lf 83568521084952) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8634058111277509328950) (lf 12550824099) (lf 12550824099)) (node (lf 630813) (lf 137997836664840) (lf 630813) (lf 630813)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321))) (node (node (lf 10805780629) (lf 8855464059666025971736) (lf 10805780629) (lf 10805780629)) (node (lf 1581121) (lf 900825487046672448) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 1130500273559961622) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 909815091565248544) (lf 3391845) (lf 3391845))) (node (node (lf 15235080355) (lf 119852807913500) (lf 15235080355) (lf 15235080355)) (node (lf 13490487432) (lf 8855473093253559795784) (lf 13490487432) (lf 13490487432)) (node (lf 1974385) (lf 1130514568285077542) (lf 1974385) (lf 1974385)) (lf 5100503047)))) (node (node (node (node (lf 1138821) (lf 94567060308012) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 1117018059967332380) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 1117012562409111628) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 1130511270421233712) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 125353386082380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1026919677798547508) (lf 11879702699) (lf 11879702699)) (node (lf 122060220809366) (lf 1035947769519194202) (lf 122060220809366) (lf 122060220809366)) (node (lf 17248952545) (lf 666607518621007880) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004465157) (lf 8486313005409049673752) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581239) (lf 8265006138411358617658) (lf 1581239) (lf 1581239)) (node (lf 1843297) (lf 1130494775330652172) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 792714904183635988) (lf 3260721) (lf 3260721))) (node (node (lf 15944730714125) (lf 1080962874132037660) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 8412724209487914467392) (lf 55531042021443) (lf 55531042021443)) (node (lf 1925227) (lf 1130517866014703642) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 107758045675588) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 837769595577647158) (lf 4630585349) (lf 4630585349)) (node (lf 1450121) (lf 8633913990591875072044) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 1117024657037197388) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 138001863344196) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1008923973335646294) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 1053941277307781172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332377) (lf 9150666049822886068324) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 738665111585325064) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834835) (lf 8265042148516679974936) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959775259) (lf 963872580610719802) (lf 3959775259) (lf 3959775259)) (node (lf 7181492323) (lf 1130488178797658132) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 747680008495218710) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 105558217064476) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687948871) (lf 1026930672914759752) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726061) (lf 1130517866417356832) (lf 15906726061) (lf 15906726061)) (lf 3383707))) (node (node (node (lf 1105927) (lf 981886982677020730) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8634103141776224976940) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 1080987063388209236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 134703731114058) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 128651317035019) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1035927976699068470) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868826) (lf 1130488177992351752) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211543) (lf 936823496263729160) (lf 3211543) (lf 3211543))) (node (node (lf 48929945329673) (lf 8486466127796380549144) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362559519) (lf 8634112156672061128762) (lf 4362559519) (lf 4362559519)) (node (lf 1099008066820260036) (lf 1130517865612050452) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342673) (lf 792718202718519322) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880453030032) (lf 109959619084316) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259986953) (lf 8634040106774604464200) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090831) (lf 1130514568150859812) (lf 132507192090831) (lf 132507192090831)) (lf 963853892201398296))) (node (node (node (lf 13490004101) (lf 109960223162440) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 8633913994989921583156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385237) (lf 9150566962934502342742) (lf 5973385237) (lf 5973385237)) (node (lf 2056379) (lf 138004682096728) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 1035911484024258584) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 8486511180285328752694) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701911) (lf 1130517864806744072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 666609716570521612) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 9150620972045170425880) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 105561572606016) (lf 12953559201) (lf 12953559201)) (node (lf 130857387704486) (lf 1130514567211335702) (lf 130857387704486) (lf 130857387704486)) (node (lf 3408231) (lf 1071944679627227168) (lf 3408231) (lf 3408231))) (node (node (lf 1351717) (lf 128649974677532) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1080973870188331080) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454063665) (lf 1130525563401519142) (lf 62129454063665) (lf 62129454063665)) (lf 9060384796))))) (node (node (node (node (node (lf 155653) (lf 123154631229468) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 1008923970718318620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 125351037141068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 1130500274902138922) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 221195) (lf 1053952273028038728) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8633941016587685855284) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 9150611998930776129622) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 138004682096744) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 6641602569237720039448) (lf 14161207443) (lf 14161207443)) (node (lf 12685058197) (lf 1026920779055136822) (lf 12685058197) (lf 12685058197)) (node (lf 69825364418639) (lf 134699302060040) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162411) (lf 693631314334793740) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 819749693805658140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1080969471202066496) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 137998776467478) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 91266445000742) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335431) (lf 1053936880133685292) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1117024657037197340) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1117015860944044108) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130517867491098672) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 117656804573268) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 9150548929844295155764) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 8855464099248444571744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 675614715594063880) (lf 3227907) (lf 3227907))) (node (node (lf 98966248267922) (lf 8043618169236979400728) (lf 98966248267922) (lf 98966248267922)) (node (lf 16711606425) (lf 864793391492759610) (lf 16711606425) (lf 16711606425)) (node (lf 53332287299617) (lf 134699570216972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 909808494495481876) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 100060658843676) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 1026926276613275712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630361895557480490) (lf 1130534358689366042) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375481) (lf 122052099637318) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 981884783385329718) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 8486403088396713525292) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 1035945568885194836) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 138002265882694) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1035947770123173978) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 8633913996089433210934) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287234073) (lf 9150666050922397696102) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 792708307113869320) (lf 3195149) (lf 3195149))) (node (node (lf 963870386017198214) (lf 1035911484024651800) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126003273486450842) (lf 102263037788218) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 1130494775867523092) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 999881586957139990) (lf 3162439) (lf 3162439))) (node (node (lf 87046200935750735069642768) (lf 1026926274868150300) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 981894675970031688) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 1130534359092019232) (lf 62129856929895) (lf 62129856929895)) (lf 83572212072472))) (node (node (node (lf 1122439) (lf 1053944576715079738) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458404) (lf 1053936879261270060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 1117018059967332436) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 1103512764146368586) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456905) (lf 774702701744455704) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1026920777310175286) (lf 3959873587) (lf 3959873587)) (node (lf 745549) (lf 1103473177297993736) (lf 745549) (lf 745549)) (node (lf 3408153) (lf 5534689831825006821388) (lf 3408153) (lf 3408153))) (node (node (lf 88520954929301) (lf 981868290106933272) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523358255) (lf 1053944575842664506) (lf 8523358255) (lf 8523358255)) (node (lf 1892455) (lf 1103512760522489876) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 747685504979615776) (lf 3408215) (lf 3408215))) (node (node (lf 3422871587) (lf 125351037075484) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 981894678385999944) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994799) (lf 1103512761596231716) (lf 131407411994799) (lf 131407411994799)) (lf 1116976279532273688)))) (node (node (node (node (lf 286731) (lf 126453166161948) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 119855223881756) (lf 15369347237) (lf 15369347237)) (node (lf 1053955576127045770) (lf 136347495596108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837104) (lf 138000118513706) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269899) (lf 9060384844) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 98961684267060) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 1035945570495938646) (lf 65427317907527) (lf 65427317907527)) (node (lf 1941693) (lf 630578719320277000) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1035927978309894198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195735) (lf 1130484879725854732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 5903633724897170210836) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 1116987273641295900) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 9150548936441364922432) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1130493676758532122) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539307) (lf 93464394514474) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597587) (lf 98961684070407) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 9150395803058917769260) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1117018059967332428) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 134701986414640) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 126452897726548) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 8486529193584326639668) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769431) (lf 1035951068054077536) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326211) (lf 5903651732698609958920) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 7896071238244798824472) (lf 1237015) (lf 1237015)) (node (lf 1581209) (lf 102260219150394) (lf 1581209) (lf 1581209)) (node (lf 140752589668560) (lf 1130517865075179532) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 1071938082557460500) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 100064014286876) (lf 2080595991) (lf 2080595991)) (node (lf 109964384813188) (lf 8855491103254022799424) (lf 109964384813188) (lf 109964384813188)) (node (lf 129207851638955) (lf 1130494776672829472) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473785) (lf 114356189331536) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 1053942375476805643) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 963864884029325356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573321) (lf 117656200593492) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 16845045830) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 8486367065097252634678) (lf 132504104607917) (lf 132504104607917)) (node (lf 103972048106303450790821912) (lf 1080992561886003306) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244303) (lf 882780299661443080) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 1026904284635758616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 8486484160886587736122) (lf 12953559227) (lf 12953559227)) (node (lf 57731139018789) (lf 1130500273425743892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 999881586957287446) (lf 3293511) (lf 3293511))) (node (node (lf 123705863905425) (lf 109956263641116) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259987013) (lf 1053952271081701448) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833871) (lf 1130496975964553252) (lf 61030076833871) (lf 61030076833871)) (lf 819738704125280280))) (node (node (node (lf 40133852209157) (lf 105562176585792) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 8633895980591412068404) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1117019159478976596) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484952) (lf 134704133898320) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14027202705) (lf 864774695634042904) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 963870384271835190) (lf 12550856883) (lf 12550856883)) (node (lf 794653) (lf 1130500272620437512) (lf 794653) (lf 794653)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 10805780631) (lf 9150593950447406153752) (lf 10805780631) (lf 10805780631)) (node (lf 8523309087) (lf 7896107289032050409536) (lf 8523309087) (lf 8523309087)) (node (lf 61029808136231) (lf 1130494776001740822) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 882793493800976416) (lf 3342687) (lf 3342687))) (node (node (lf 15235063971) (lf 136347495530524) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 8855464086054305038408) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080995317913600174) (lf 1103489671985922086) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 98965375057948)))) (node (node (node (node (lf 548899) (lf 837764092583575559) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 123153758814236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 1117010363385823308) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011597390000) (lf 1103512761998884906) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 42334217805837) (lf 117657073008716) (lf 42334217805837) (lf 42334217805837)) (node (lf 385063) (lf 963869282075836468) (lf 385063) (lf 385063)) (node (lf 122609976631447) (lf 1008926171754922074) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018097) (lf 7231790284410349322248) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004497941) (lf 810731501447970840) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577388711) (lf 864793388137316410) (lf 16577388711) (lf 16577388711)) (node (lf 123160269373646) (lf 1130491476795719692) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178801) (lf 738671708655091732) (lf 3178801) (lf 3178801))) (node (node (lf 981886983751221386) (lf 1008905279020367900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1017928978064244931) (lf 8634058116775067467840) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66528037642313) (lf 1130511268944838682) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 1071953475719970864) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 963869285364187188) (lf 872488965) (lf 872488965)) (node (lf 1450149) (lf 7084387488397454164012) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 126452293746764) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 134703328313412) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 136348770959444) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 8855473082258443518004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882073) (lf 9150621013826612281444) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 720650713075810312) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 900803493458673688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1116998272919437464) (lf 1053944574500241466) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 140752589553824) (lf 134699570495500) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211583) (lf 747680006213517334) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 981886979388424220) (lf 6375596055) (lf 6375596055)) (node (lf 125357748953220) (lf 963880277192048712) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224435015574619766954) (lf 1130511269347491872) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 864793387331960839) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 1116987273641623596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085524113) (lf 119855223881812) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 134706147213382) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 126452293746699) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 900819986669961270) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 999873890375745544) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 83571340115992) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 8412724206189379584058) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 1103492969312894996) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 720660608680460314) (lf 3342667) (lf 3342667))) (node (node (lf 123156108083344) (lf 1026930672914726940) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535120453641) (lf 8043744296414825070664) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361578709332567638062) (lf 134701180829732) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 83571944095768))) (node (node (node (lf 9740205143286557491204) (lf 1053947873035026443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915728511117) (lf 837768492375031860) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933445) (lf 1117024657037197396) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477940) (lf 16442523736) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 963853888912588824) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 8855419040162426601526) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 1103492968507588616) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 666609715362562060) (lf 3277089) (lf 3277089))) (node (node (lf 10268876937) (lf 9150611964845915668504) (lf 10268876937) (lf 10268876937)) (node (lf 4362477601) (lf 105558754033728) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941351) (lf 1103489670912180246) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 999887084515426336) (lf 3424613) (lf 3424613))) (node (node (lf 12013887651) (lf 123151745450012) (lf 12013887651) (lf 12013887651)) (node (lf 13960290440) (lf 9150620998433449492552) (lf 13960290440) (lf 13960290440)) (node (lf 62129856913489) (lf 1130517866820010022) (lf 62129856913489) (lf 62129856913489)) (lf 9060319260)))) (node (node (node (node (lf 1204357) (lf 94563637493767) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 125352782102556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167947789) (lf 119855223881804) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 134701986136112) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 126452897726540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 1035926877187506228) (lf 11879702695) (lf 11879702695)) (node (lf 135254360342678) (lf 8855491117547673960538) (lf 135254360342678) (lf 135254360342678)) (node (lf 17248952513) (lf 5903633718300100444168) (lf 17248952513) (lf 17248952513))) (node (node (lf 46732801187861) (lf 9150395792063801491480) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953510041) (lf 8486367067296275890234) (lf 12953510041) (lf 12953510041)) (node (lf 6510338129) (lf 1103475376589717516) (lf 6510338129) (lf 6510338129)) (node (lf 3309873) (lf 882786895523250196) (lf 3309873) (lf 3309873))) (node (node (lf 1946378253) (lf 1116991671687872540) (lf 1946378253) (lf 1946378253)) (node (lf 46734412161093) (lf 1008911878103760960) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 137999044771866) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 107759119417412) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 900819990092513334) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 837764097147093036) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 131949851967564) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1130525565414785092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 1035945571099918422) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333661712) (lf 9150666023434607001652) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865737) (lf 1080989263351119972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 747672310840082440) (lf 3260681) (lf 3260681))) (node (node (lf 118209782161559) (lf 8486403077401597247512) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 981886979388637242) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 1103469879568367636) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 792716003695263766) (lf 3440961) (lf 3440961))) (node (node (lf 53328528777241) (lf 105558753935388) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 1035937872303718472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 134700912541728) (lf 16175177957) (lf 16175177957)) (lf 3408255))) (node (node (node (lf 73735) (lf 1035930177937129530) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360086160) (lf 1117015860944044116) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130775) (lf 138002265997386) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 128652189614186) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1080963973643862070) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331803290) (lf 1103469878763061256) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227927) (lf 999873890375893000) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233353) (lf 8634040080386325397528) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523358267) (lf 8855473085556978401338) (lf 8523358267) (lf 8523358267)) (node (lf 1099008066820260004) (lf 134700107235348) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342675) (lf 909811793030365210) (lf 3342675) (lf 3342675))) (node (node (lf 1335331) (lf 5637767196) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 8855401035659521736776) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090799) (lf 1130517866685792292) (lf 132507192090799) (lf 132507192090799)) (lf 1008889888475185176))) (node (node (node (lf 13490069641) (lf 109960491597896) (lf 13490069641) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 837768495193604148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 981902374967394390) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105595) (lf 134705073422430) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 1053925882802176024) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 8486529194683838267446) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701903) (lf 134699301928968) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 1035911485635477528) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953460897) (lf 963875879145603136) (lf 12953460897) (lf 12953460897)) (node (lf 135255434215590) (lf 1130517865746268182) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457383) (lf 90165859631140) (lf 3457383) (lf 3457383))) (node (node (lf 29140078338083) (lf 131948912214044) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829174317131) (lf 1117002667207360584) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657386792662138960) (lf 134701315325990) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 5637373963))))) (node (node (node (node (node (lf 286725) (lf 125351036682247) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 1026938369496236060) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385855918090) (lf 126450682986572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507057660081) (lf 138000118366250) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 352267) (lf 1117002667811340360) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 9150449850652492824628) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 1026938371241181270) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105533) (lf 5460866824533992112136) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 774702704428941336) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8634112154473037873206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105784551419033653416149022) (lf 137997836943368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 720652912099065868) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 837764092583575580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570601027) (lf 1116998268757901376) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498697) (lf 1130534358420930582) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 999890383050309670) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 131949851967516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 123153758814284) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 134701986283568) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 117657073008724) (lf 385041) (lf 385041)) (node (lf 1071953480082866342) (lf 981883683269722164) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426882133) (lf 9150612004428334268512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 675614716802023432) (lf 3252619) (lf 3252619))) (node (node (lf 810731505810817156) (lf 8633913979596758794264) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581237) (lf 900822185156345914) (lf 1581237) (lf 1581237)) (node (lf 141302345490641) (lf 137998105100300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 936830092259754004) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 100061195714588) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 8634112159970596012096) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962059) (lf 1103472079396962336) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408249) (lf 6980042822) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 900814491930394668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 1053959967663112276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 134704133701702) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 9150422830154240180278) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 1080990362862747750) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 792708308187611144) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 1080947480969445400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126003273486385306) (lf 8043744288718243676218) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15504007363) (lf 1103475377126588436) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 82470351978518) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919820304) (lf 1053947873035026460) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 1008916274136907848) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 1103473179177041956) (lf 69826572574827) (lf 69826572574827)) (lf 774702707851493400))) (node (node (node (lf 1237127) (lf 1116994971498381370) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 9150666019036560490540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 102157552558725185994768402) (lf 125352782102612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117028512710705334) (lf 1130534361910591562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14026940553) (lf 810731499300290584) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 1035927976699134006) (lf 12550840499) (lf 12550840499)) (node (lf 745501) (lf 1130494775062216712) (lf 745501) (lf 745501)) (node (lf 3490073) (lf 5682263784414951669772) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 8412724187497681911832) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358239) (lf 1080966173606936634) (lf 8523358239) (lf 8523358239)) (node (lf 61029942616135) (lf 1130534358286712852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 747685506053357600) (lf 3277145) (lf 3277145))) (node (node (lf 11208532131) (lf 126450682920988) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 9150593976835685220424) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317913796814) (lf 1130534359360454692) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 83571944439832)))) (node (node (node (node (lf 548875) (lf 131950724382748) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 1026943867054456860) (lf 15369412773) (lf 15369412773)) (node (lf 1053962173398212746) (lf 8456405068) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1085498367919390896) (lf 1130525563669954602) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1400971) (lf 5637767179) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1008905279020564532) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 9150639020528540401750) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058959936815292) (lf 630578720528236552) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 15944596496403) (lf 6715425574329711493144) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388647) (lf 8855491097756464660534) (lf 12282388647) (lf 12282388647)) (node (lf 123710025195727) (lf 1103466580496564236) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 675621313871790100) (lf 3391789) (lf 3391789))) (node (node (lf 102264984453258) (lf 819754091852234780) (lf 102264984453258) (lf 102264984453258)) (node (lf 15235326147) (lf 8265123235300205346880) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642341) (lf 1130494776270176282) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162479) (lf 93465468403754) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597603) (lf 98965106884660) (lf 1597603) (lf 1597603)) (node (lf 1450151) (lf 819749695819005996) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 1053968763756265548) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 138000521297968) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 126450682986507) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 8855464075059188760628) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 9150666047623862812768) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 693629114103578632) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 8855301930079440338968) (lf 30238650343447) (lf 30238650343447)) (node (lf 2040001) (lf 981886979388571706) (lf 2040001) (lf 2040001)) (node (lf 123709957996704) (lf 134699570364428) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359035) (lf 693636811892932630) (lf 3359035) (lf 3359035))) (node (node (lf 253979) (lf 864793387331960860) (lf 253979) (lf 253979)) (node (lf 1026930679425286276) (lf 1053947874377547840) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498250) (lf 1130496975696117792) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3506553) (lf 122052770775128) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 1080963975187660854) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 1008900880974118956) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595529) (lf 1008926169741606996) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800679) (lf 138003608223814) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 1117018060974129252) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 8633941017687197483062) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 1117021358905032810) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 882780300735184904) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 1035911484024717336) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107381) (lf 8634058113476532584506) (lf 12685107381) (lf 12685107381)) (node (lf 1603338648727339076) (lf 1103489670777962516) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342663) (lf 82470352125974) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454617) (lf 109956800512028) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 1080973869248577608) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 1103478676735262756) (lf 69826438324303) (lf 69826438324303)) (lf 900803497418096664))) (node (node (node (lf 9739988966106397196292) (lf 105562176651328) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 9150404814656219037748) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 126452293746772) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 138002668781648) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7674638256168252833928) (lf 900803493189877784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 696397) (lf 1103489669972656136) (lf 696397) (lf 696397)) (node (lf 3178785) (lf 6272559594774731063308) (lf 3178785) (lf 3178785))) (node (node (lf 10268893321) (lf 1008889887871205400) (lf 10268893321) (lf 10268893321)) (node (lf 11732417493144888000542) (lf 8043681241621995257920) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 108203214782563847118798918) (lf 1130496975025029142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 87966836375584) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 8456339484) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317645164718) (lf 134701315047462) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105557411463175)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1035953265466703900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448843) (lf 117656200593484) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 1130534359763107882) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 119856096297036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 981883680853753908) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068439) (lf 8634112174264247173210) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018081) (lf 666607516339306504) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190542357) (lf 7896017195049270280216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 864793388674187322) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269340878) (lf 1103472078054785036) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211569) (lf 747678907909849108) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 1026919677798285340) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8855419045659984740416) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 137999044624410) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3441009) (lf 96764003287088) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 1035926879402246196) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 837764093791649836) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 1080992560946430028) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 138001863196740) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 9060728916) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126800) (lf 9150620987438333214772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332425) (lf 1035953267077333092) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 8191075019440519381000) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 900803493995544600) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 1080966172667117626) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 137998105378828) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 747680007421476886) (lf 3244351) (lf 3244351))) (node (node (lf 778271) (lf 1008908577555300380) (lf 778271) (lf 778271)) (node (lf 47834058006599) (lf 981894675969966152) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 137999447277600) (lf 16175177963) (lf 16175177963)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 864793392365174842) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 9150548925446248644652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178546321) (lf 1026943867054456916) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 138004682096710) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1117021359777448042) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 900819989488533558) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245001371) (lf 1103463281693196296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 74773770584072) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 8265105198911463276568) (lf 18143619751945) (lf 18143619751945)) (node (lf 864795044787683500) (lf 8634103149472806371386) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 125909316706469) (lf 1130514567077117972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 747682206444732442) (lf 3178833) (lf 3178833))) (node (node (lf 123158188531864) (lf 1080973869248479260) (lf 123158188531864) (lf 123158188531864)) (node (lf 57730333745223) (lf 8265105225299742343240) (lf 57730333745223) (lf 57730333745223)) (node (lf 110621361578709332299202606) (lf 137999715713060) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 83568521052171))) (node (node (node (lf 9740205143287027277830) (lf 1053947875249963072) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 8043618184630142189620) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933397) (lf 131949851967572) (lf 5704933397) (lf 5704933397)) (node (lf 2056427) (lf 16845176920) (lf 2056427) (lf 2056427))) (node (node (lf 5570207763) (lf 1008889885857382424) (lf 5570207763) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 981884782781349942) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173))) (node (node (lf 10805780617) (lf 1026904286380720152) (lf 10805780617) (lf 10805780617)) (node (lf 175926222913568) (lf 981890277923455040) (lf 175926222913568) (lf 175926222913568)) (node (lf 135255904018658) (lf 134700241305622) (lf 135255904018658) (lf 135255904018658)) (node (lf 3457381) (lf 87967910264864) (lf 3457381) (lf 3457381))) (node (node (lf 15235113123) (lf 125351037141020) (lf 15235113123) (lf 15235113123)) (node (lf 114362699776136) (lf 1053952272424058952) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856913457) (lf 134701315194918) (lf 62129856913457) (lf 62129856913457)) (lf 5100503051)))) (node (node (node (node (lf 1335429) (lf 94567060373548) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1080990361923141660) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1026943867054456908) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 138000521019440) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 79174300680324) (lf 126450682920971) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040468655) (lf 1080962874132299828) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145686) (lf 1053962168028708954) (lf 135254830145686) (lf 135254830145686)) (node (lf 17248821441) (lf 6124994647185017716744) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980732527781374738436) (lf 810731504266543128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688375) (lf 8633941019886220738618) (lf 16711688375) (lf 16711688375)) (node (lf 53332690018385) (lf 1130496974353940492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 882786896731209748) (lf 3326257) (lf 3326257))) (node (node (lf 18143888187405) (lf 98964502642716) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 8634103152771341254720) (lf 55530505183301) (lf 55530505183301)) (node (lf 58830516477995) (lf 1130525562596212762) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 107759119564868) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 100064618446902) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 864785692092792876) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 981902372551442516) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 134703328591940) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 1080981567373705302) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 7084387493895012302902) (lf 11879702701) (lf 11879702701)) (node (lf 48933972287513) (lf 1117018060370149476) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 8191102041038283653128) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 9150485864056349065240) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 1026922976333430842) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772459235) (lf 1103472078591655956) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 8781442895090918227990) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293661) (lf 963875879145439260) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 1080973869248512072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 1130525562998865952) (lf 16175177901) (lf 16175177901)) (lf 3441023))) (node (node (node (lf 188423) (lf 1053944574500093959) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 123153758814292) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130743) (lf 1130525565817438282) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 1117024658043895920) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 963870381587464246) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 1130491476527284232) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 74773770731528) (lf 3277079) (lf 3277079))) (node (node (lf 10330573015638421454868) (lf 8855401009271242670104) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4362526767) (lf 1035930177333149754) (lf 4362526767) (lf 4362526767)) (node (lf 1099004218327990436) (lf 1130525562193559572) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 84669375381530) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 117653516156956) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 9150548940839411433544) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 134701180977188) (lf 132507192058063) (lf 132507192058063)) (lf 1026904286984699928))) (node (node (node (lf 13490135177) (lf 1008916276754251848) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 7379562419573154644020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704818709) (lf 9150593984532266614870) (lf 5704818709) (lf 5704818709)) (node (lf 2056429) (lf 138003608305758) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 1080947480969052184) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 8634103147273783115830) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 137997836812296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 666609717644263436) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 1053925884144992280) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620096835744) (lf 981890277923520576) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 135255904018598) (lf 134700241453078) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211625) (lf 90166933520420) (lf 3211625) (lf 3211625))) (node (node (lf 55528894275619) (lf 136347495596060) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 117653516222540) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662138928) (lf 1103512761730449446) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 9328820252))))) (node (node (node (node (node (lf 548869) (lf 125351036682251) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1080981565829988380) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 128649974677580) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419117745) (lf 1130514568553513002) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 614411) (lf 109960223506504) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 900818887158333492) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 8855473100950141190230) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 5682227753418909384712) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 7895981166252251250712) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 1130534357481406472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 7453250294686092181516) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 94563100622876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 105561572671552) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 1103469879971020826) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 91266445148198) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 136347898544156) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 1035953265466703948) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 138000521166896) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 123154362794068) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8486511179185817124916) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 1026943868799320160) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293443) (lf 8191029983444245594120) (lf 3293443) (lf 3293443))) (node (node (lf 98966046916740) (lf 7379562404179991855128) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482905) (lf 900822185693216826) (lf 1482905) (lf 1482905)) (node (lf 123710025113761) (lf 1103492968776024076) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 81370840498196) (lf 3506485) (lf 3506485))) (node (node (lf 270367) (lf 1008906378532012060) (lf 270367) (lf 270367)) (node (lf 125907571875973) (lf 8855473088855513284672) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962027) (lf 1130493677161185312) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424633) (lf 130849266401350) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 1026920779659116598) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 94563637755948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 1080981565829988436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 138002668585030) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 119855828156506) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 864791189650931766) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 1117019159881777254) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 882780298453483528) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 963853888913047576) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 8265123232001670463546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 1130496974890811412) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 1071939182068809750) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 1116998268757737500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 1026930672914825288) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 1130494776941264932) (lf 69826572574823) (lf 69826572574823)) (lf 810731504870522904))) (node (node (node (lf 1368199) (lf 102263910547514) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 7084369478396991160372) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1053968763756265556) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 138002668650576) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 819738698689249304) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1080963973643927606) (lf 12148170915) (lf 12148170915)) (node (lf 794709) (lf 1130496974085505032) (lf 794709) (lf 794709)) (node (lf 3195163) (lf 5903624713299868942348) (lf 3195163) (lf 3195163))) (node (node (lf 10268893333) (lf 8486511163792654336024) (lf 10268893333) (lf 10268893333)) (node (lf 8523309111) (lf 1116994970625966138) (lf 8523309111) (lf 8523309111)) (node (lf 61029942616103) (lf 1130488178931875862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277151) (lf 765699903489130528) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 128649974611996) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1008916276150272072) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913796782) (lf 1130496976098770982) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 94567328481308)))) (node (node (node (node (lf 286739) (lf 136348502523932) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1080987063388209180) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173196812426) (lf 981902372551442508) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9445818464107209818288) (lf 134701583761450) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1663115) (lf 9328820300) (lf 1663115) (lf 1663115)) (node (lf 385067) (lf 1026919677798481972) (lf 385067) (lf 385067)) (node (lf 103367511432038939215151126) (lf 1080981566769725526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735135) (lf 5534689829625983565832) (lf 8523735135) (lf 8523735135))) (node (node (lf 29139004465171) (lf 6862999526919656341528) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388631) (lf 1053942376819408950) (lf 12282388631) (lf 12282388631)) (node (lf 123710025162959) (lf 1130488178260787212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 693635712381304852) (lf 3440941) (lf 3440941))) (node (node (lf 119857170497674) (lf 98961147199516) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 1130496975293464602) (lf 62129454227529) (lf 62129454227529)) (node (lf 3285391) (lf 96762929397808) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 98961684070411) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 8633895976193365557292) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 1080990361923141708) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1103512762401538096) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 131950455947348) (lf 1187979) (lf 1187979)) (node (lf 62125695672337) (lf 9150611980239078457396) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882121) (lf 1117015861346893920) (lf 66526426882121) (lf 66526426882121)) (node (lf 3482023) (lf 693629115311538184) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 9150449835259330035736) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688345) (lf 1008908577555447866) (lf 16711688345) (lf 16711688345)) (node (lf 140752589668512) (lf 137998105247756) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391803) (lf 720658409657204758) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 102259682131996) (lf 6375596059) (lf 6375596059)) (node (lf 1026930679425286276) (lf 1080969472141819968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498218) (lf 1130500274231050272) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539321) (lf 130849266532440) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 1116992772206690358) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 1035922479140995116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353743) (lf 1035947767908483156) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 16442523718) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473609) (lf 125353386295396) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 6376087579) (lf 1117024657439916144) (lf 6376087579) (lf 6376087579)) (node (lf 3293455) (lf 936823494653034504) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 1080947480969510936) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727339044) (lf 134700107087892) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195211) (lf 999881587628425238) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454609) (lf 963880277192015900) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852103) (lf 1117002666804412488) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 1130500274499485732) (lf 69826438291535) (lf 69826438291535)) (lf 83571944030232))) (node (node (node (lf 79791760533807327459983364) (lf 963875882433953856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 7084387492795500675124) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1080992560946430036) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 1130534362313244752) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 83567984214040) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8486484158687564480566) (lf 12282388627) (lf 12282388627)) (node (lf 696349) (lf 134699301781512) (lf 696349) (lf 696349)) (node (lf 3211553) (lf 6493920523659648335884) (lf 3211553) (lf 3211553))) (node (node (lf 88520954912905) (lf 8486529178191163850776) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719620588290078) (lf 8265042170506912530496) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 108203214782563847118798886) (lf 1103478675795738646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 87967910117408) (lf 3375461) (lf 3375461))) (node (node (lf 12013854883) (lf 117653516222492) (lf 12013854883) (lf 12013854883)) (node (lf 13960290500) (lf 1026930674659786824) (lf 13960290500) (lf 13960290500)) (node (lf 1076488969238724782) (lf 137999849930790) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 105562444922908)))) (node (node (node (node (lf 1106053) (lf 900814492534374444) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1080989262411497500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 1008926169741606988) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1103489672657010736) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 123154362794060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 909359) (lf 1008905279020630068) (lf 909359) (lf 909359)) (node (lf 135254830145746) (lf 8855473103149164445786) (lf 135254830145746) (lf 135254830145746)) (node (lf 17249018049) (lf 666607517547266056) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801155093) (lf 8412526029114077249560) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499317) (lf 8043645209526441345082) (lf 1499317) (lf 1499317)) (node (lf 122610177982670) (lf 1130493675819008012) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244337) (lf 765693306419363860) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 1035926877187244060) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 981890280339488832) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282196226605860044872) (lf 1130514567479771162) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457393) (lf 1071953475720118320) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 837769595309211702) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 8043618180232095678508) (lf 1351817) (lf 1351817)) (node (lf 16040730831) (lf 128651317035084) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 134703328460868) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 981902375571374166) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 1035926878798266420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 1053967665586847844) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 720650714149552136) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 7896107267041817853976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840811) (lf 102263037722682) (lf 3959840811) (lf 3959840811)) (node (lf 7181475939) (lf 1130534357749841932) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 8191102048734865047574) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 102263037575196) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 1008916274136842312) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906726117) (lf 1130514567882424352) (lf 15906726117) (lf 15906726117)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 981886982408585274) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 9150593961442522431532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 1035951066443415636) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 1130517869235929162) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 128651921178730) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 100061195894838) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331868874) (lf 1130485978969063432) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 936823495189987336) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 8412679151501408124952) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362559543) (lf 9150611983537613340730) (lf 4362559543) (lf 4362559543)) (node (lf 130307497435301) (lf 1103496267847827476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 765696604954247194) (lf 3244369) (lf 3244369))) (node (node (lf 123158188531856) (lf 1117002666804314140) (lf 123158188531856) (lf 123158188531856)) (node (lf 48933166964745) (lf 8412679177889687191624) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090855) (lf 1103492970386636836) (lf 132507192090855) (lf 132507192090855)) (lf 83572212531224))) (node (node (node (lf 10268778629) (lf 109960223096904) (lf 10268778629) (lf 10268778629)) (node (lf 6936768500368374268044) (lf 8412553066105004310580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385285) (lf 136347898544212) (lf 5973385285) (lf 5973385285)) (node (lf 2056411) (lf 134706147213400) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 1026904284635299864) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8412724203990356328502) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701915) (lf 1103496267042521096) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7674512144379207122956) (lf 3162407) (lf 3162407))) (node (node (lf 720660063086346376) (lf 8855473066865280729112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559217) (lf 1008911876090331200) (lf 12953559217) (lf 12953559217)) (node (lf 1108016365720846502) (lf 137998776188950) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 1071944679627096096) (lf 3539301) (lf 3539301))) (node (node (lf 8338730055520019054755) (lf 126450682986524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150666034429723279432) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 137999850078246) (lf 62129856716849) (lf 62129856716849)) (lf 9328754716)))) (node (node (node (node (lf 1597573) (lf 963864887317676076) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 1117019159478976540) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 1035951066443415628) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1103492971191943216) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 131950455947340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 1116991671688134708) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 1080983765792981082) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 6493929528659879837704) (lf 3187075) (lf 3187075))) (node (node (lf 810731505810817156) (lf 819738700702728216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499289) (lf 8855301948771138011194) (lf 1499289) (lf 1499289)) (node (lf 53332690018337) (lf 1103478675124649996) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 81369766608916) (lf 3375413) (lf 3375413))) (node (node (lf 2214830101) (lf 837769590141796380) (lf 2214830101) (lf 2214830101)) (node (lf 55531042054213) (lf 8855464081656258527296) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 134700510019610) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424627) (lf 114355115524166) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 100064618512438) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 8633941012189639344172) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978771065200842) (lf 1008923970718318676) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007269) (lf 1130534361507938372) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 1117010364392734806) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 837769591886659638) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865689) (lf 9150639029324633423974) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 765686709349597192) (lf 3326217) (lf 3326217))) (node (node (lf 819738705199775878) (lf 900803496814116888) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399583387) (lf 1035930175722389562) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789635) (lf 1130493676355878932) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 882787996242837526) (lf 3547567) (lf 3547567))) (node (node (lf 35736342700049) (lf 981890277923356700) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821732469624815622) (lf 1117002666804346952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 134700912672800) (lf 15906676909) (lf 15906676909)) (lf 117656804573195))) (node (node (node (lf 319495) (lf 1053944576446644282) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8855491092258906521644) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855446076609906933904) (lf 1035953265466703956) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781975) (lf 134703731245130) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 131950456062064) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 981884780365381686) (lf 3557187619) (lf 3557187619)) (node (lf 794715) (lf 1103472077786349576) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 1071931485487562760) (lf 3293463) (lf 3293463))) (node (node (lf 10330573011789929414664) (lf 9150548914451132366872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362526751) (lf 8855491099955487916090) (lf 4362526751) (lf 4362526751)) (node (lf 9003074083391570215076) (lf 134700107366420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 1071941381092212762) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 119852807847964) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 963880279876485192) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 1130525563267301412) (lf 132507192058031) (lf 132507192058031)) (lf 1053925884748972056))) (node (node (node (lf 7379382255801213173892) (lf 1026930675263766600) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 8043645206227906461748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544182333624451366932) (lf 8486529212276024311894) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056381) (lf 1130534363252768862) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 1116976278524887064) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 8855464076158700388406) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451407) (lf 1103503963624030216) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 8781316788803793485836) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 9150666008041444212760) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1008911876090396736) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 1130525562327777302) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309929) (lf 91265371258918) (lf 3309929) (lf 3309929))) (node (node (lf 55528894341157) (lf 8456405020) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 119852807913548) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792259289136) (lf 1130534359494672422) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 117656804573212))))))
set_option maxRecDepth 524288 in
private def p29126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bf2535c6210c6219f433a8a6b06320c5c54182f903f2156c86d4a6b8c4218c433e8675159a29ac17c81f921a9435e11f90d685c708fc19d82e321af0b7457e8fff19820d6c33a8a6b0cea2a0c18b8acc95fb096433a86791b1e023412a8253003a079c05982991b163644130809f1a1d08fe12c823f200e436486b835b15fa4344114823319b236346d08d9100b6033c802825d0dee343c3d88089009e1c4c15c85f92116366257ecd8b0c4218c433e86750ab6436c5668afd03fe29aa86dc319062e2a0c0ff8b9ca1af1884318867d0cea2c3c86d8d8b062e435a86dc67511b6096411983191b222eb412e83731a1e436c6c450d9a00e096433f867b0cea0d9c1ab88db175a43641198d9106fa097468790db81b6406a86cc6210c6219f433a8d8b064a435e55c81ff0ab632da86ac1ff0ab62bf2660c6210c6a18c4314867d0cea2c3c18a8321062e08a41118ccd1572156c6608647196e07fc29a90d38b063f12868c239046e364412d8d8a94d70c641928a6a9f7f036c7df4fcf9b1e166c6cb45019f9e33620c0c41d087610dc21e81811ffa035c7348e5709a636620c0c1810a023672867c6130bd5433631886290cea432e2bd85eea19310dc06050c7a0de379c70282190ad23842862c3870029430e8538e42a18310b46f750bf81b2404281fd03f00be1b3437e80ad0b9e086a85ec0ad203e1c126e5c7b10e052c366e58b0d1a3942ee1b882b8a133017c8029099043142e63d086faa16f052c0984dcb84c209746e550b58de21ae63d086b8a167166c6f850b1885e37ba857c05d015a411409b50ad81ae02b2855c0b303a142a61eb8e5aa14f19dc33a9086a14b034c0678cdca1473fbc3364d178e0a412c15a4b0d84b6345a0b7c04702dd2c1633a8b0f161a171c5824ff19fe219b2850cdf10ad6390a361c7b30d853fee7fd82b49ca315ac2b38e50a13f0c1c802509d9b1a159c6d0509b8cee034c06b8dab1f9637ca84cc56b1c09425e042805f03c241a484ac2470df2424e3d98704a087410c37d5091809e422a847c05f20d14236044908b81be026a844c5c51931421e047840ca10b1b1c3d886c0a1070f5c70550818cf219d45ae85c516b11a7e01986a900e2085435a80130d3e1d0c1de507f811e41f6219840ca0bf10cc82f5039885610bc72146ad8e9a02b435686d08d531bdc37f869f0d521ad43a59038a0f71b2c0565079a06a0a2c33c8677206e363c7028e0919ce10bc2fb8c9716b60604352c0ad0d8e1b2c34f86a50d6a1d1c81cd03900e141de05683bd0d9641d63d08746a0e709b412950718dfe1da43a5506f80be01846f7506d842a41ae0ed8256a0d3078410a5067886a414c02f867720be3884832c51709023874831c56b070e0f0a830c259013d417e04486770cea103282ec67f0cfa416e11b8279013d41661c3848d0785415e0148256a0ab159c7165053885e38727ffc08b1ffd41462fb85f51cd9413e036800302610ade06b8425056d40f681e842519f1413604a82b30d86412e3d98714a093023c21980c0a08341040564baf8f421b6a5d3c675175e2eac2e48ba6a08f19f433d860aa08b1b6c821c7a10d954106366903f9fbe04c281ec28b206a33e415bc0ad0bee1b3c15b903b8d521c6a81cc007077940de04180851b1d40d606b80cf19f140ce044809e9f7f02247df46d78f621b5a818c06d015a3fde7fb86b4a05f1e3c375502d8cf219d40f68256a057022404e5015a02a1bda814c1ab0261409e3d886f6a04b1ecc37350238502079c12b50218f621d0a80fc7b30d91403680686cea03b02b47fb86ec9feb3fd40cb80891a6d406e027809a8dbb1b743c786fca03304c403690178dae40563d886b48dab1ecc36a5013892e050a808c089201f011404f4fdd811e3f72806c21320171aa437f47858f6a1e12804c6ff015a1aa43674fff8cf219dc7ff50078cf219dc0c8c08b032140160f08212a00719e4800c67703213ffe07f81929ffb0acc7fdc0ad1ff31c4c7fbc7b10d8d3fd60ca81971aca34dc7dfc04d01351e5e2168e548d5f1abc3cb47b79f7e19aa0f8c6790cee022c0c941ef83de07c431d46b38d661eda7f9c66f1fe30bec7f7c7a50e431ed439046b38d661e8c33746738c7a1a4c3394fed8c8a19ba395c7b90e551e7e16d82fa8dcb1e7c30e46b18d621b923b0c63d0ce51c8e3dc876085e319e41a1834505e2094216ac7a90e450b0e16a82c301813fae14f82508f271a442fd87b70f721e4a7f4c01b00560eaa614cc291fd216042c68c309fd330e42c18c2e985330ac6148587184d3f9e7f38ed707a23b427f3c3e51db20f547674fe58f621c4a1a3c679068d1cc63d887309fc70d4434643e587ca0f3c76a416f80c603840b7807e9fc31d247efc78f0db907ae05c80bd005d07a60f481eb0c753f7621c84109fb703840b481d09fb31824309829d087a03027ebc4cd1f963f3a520ca41069e2c827eac6750cf22d8a7e9c0e705ad3f463a187b10ea9127614e85ec8933127431684988a5314a43464fcf99ea134c6804fcd8c8208342b04fc7811e0e247e34fcb8a4e10d42894fc980c603941f6807e9f8f10cc2044fc58cda153c7e1c7a50ee31ed43b84fc18896114c0604fbf8f463ef63dc87b69f771924259866e9f73192c3374fb78cde185c17c4fb5855a17fa7d9c1ed053e08927d8c2ad04c5) (q (ReplayFast.packedGroup 6 0x92a84bc3d90d4b016c352418389ca060a84ac4d11699421624690aea07340e472a84271cc9413e36380aca0870dcc19c8a32a05b40dc6c781e120053fe605683731ff20ae280fc3d30891407619c8b46a0370b241295019852e0a4c6ff50098cee381c34784d31931400e8048214a00310bc6da479d8f6a1e7430e4ff783c20ce412c824496ab19dc33c8b5506ae0d845a84ac98cee19e45648b9706ce2c5a69cc05b1a713fbe19c836c9fcb1ae438b4fd580b601d269fc4810a32144269cc03700d9332e0a780cd050e2e72660c5630bdd32de70a88d91bc92eb614b8e1497570dcc15c4ba58a4211225cec05b173a1da437f8213001e001480c4b9d80b61af436f904e8f2f10c43cb4b61a08608625aac6770cf22bd41ad8ac0961f10b46bb4af1885202b2566c3091ae12b0e00a80ad203e1a8255cc6cf048a1c2e3b4870a95070a742f74a6394c6368a46cc1e711b129e63a383ba94c70ce470a4a618532379a52fc7390e99296604486750cf209ac1294a3fa10a02b2517c29d0c1125f619c8e0291b70234411473b8e760dd246cc6750cf20234133825491af2c1c1b38cc490eb00cc01a8d3f1a1609c46a54873810a091242fc7030159217614c8256904719d433c88228e5f1ed4397484b975e1bc2362c7390d8909c604480dd04e2406a424c1cd0a651cee171873a904707b414f82568d4f1da435347a79afe1a3c6c2475d815a3fdc037472da03a0712381c78f0d99173e30185ea86b3191433642e38f521e9a15bc6cf015908fe3da875c830308fc17181810b9e400a0c0c6750cf21cb40c0837114b22a0c7ea4181847e1cb41ac82e31b220a2433f867d0302363c81b885d04f2363411b81e119b2091c06787031fca0aca0c0c67b0cfe0b8c396882306fa0cac19281810176364411f8675053e0a846c68da300be21d415b8ab912fa2c3c1848d67027e03e442f8d38856f0a2433b867506ce0dac347884b1b3a0adc7e58d98904719d433c88228e5b06041718d91051208fc33a8307043e363402f8319062e0c7c424823d0542368c3968d89034e0dcc06988731ffa10bc6ca472d9b46364414486770cea21d43968bad06d61a3c6ce8fcb1b3221cc15b48759b46364433b867b0cfa19d433c8fd50d1e36747e58d990c1e21862fb8b5e8e5b19d41ad8ab912fa0b7419d872d0f721c7c17d885f822e31c2424c05f1b1e40dc0f0909520090606171823f109206046c648498b9e19d433c902d10ba212451c8a6306b60c6451f48498cfe19f4424485d8cfe19f41ac8849845209e2411ca5916390d6633a867914be28e20c0c23f05c6173c33f867b04220d641b8837d06320cb419581808b9f19fc33e8675011a022413e88228303017c1718d91051208fc33b86750b9e21744248b0f10962bc451786f70f621c4c15980c301ae03046cc81811f96368c3478d9c90bb173c1718d91051208fc33f867d0cea19e41b3830914c6235c6668d67027e00a412b8d8f04f2425c1058da10b0632da2e7c2e31b220a2411f867f0cfa19d433c8a3910be2b0c5b083091ace04fc01482571b1e09e484b820b1b42160c5aa43599b1a0b8c6c88289047e19fc33e86750cf2173c6c483591faa28e44318861163a0d845618a2f0df60c7c3d087070492363c12b81e70502036c0e843598b9e362442e80651b1a0b8c6c8823f14b20c7c1ac80c303a10d6652c830700be0a2433a887506b60d6446d8a2f0dfe1bdc3b487b10d9e1c4c15a85f114c223640564a618cea107406085eb01d2368c2128d98945f017c33a8679145d21d602f86750cf221d415987170f421bec517d005042641ac6c745cf9b1a017c1718d91051208fc33a8679034e0dcc0698b1d10e62eb41598ffd06ce1c5c20e87a10df6086486685cf1b4521766c686350c5219d433c8d67062a0c2452c8ac285c708fc171867514c228bc16482c514b221741ad8ccb0c4218c433e867504660c846d0855b199a163465b485d94c221746d04a2f85c619d4531835b06ce28fc18c8a2e94c30b8c31a86290cea3ffc116831514b20b1452fca6306ce28ba52cc67514b20d5c1b38bac94b319d4587835b1599217633a86310c4208cc33e855b10ba08b43148a3f173a0b245d585810af62e9242ec2c5065a0b4452f8a590b1a2982171c6750cf228e416482c516be2c741718fff0cf219d47ea86350c5208b418a8a8285c73f5431086310cfa19d433c8361158608cc1908da10ab62d842c68b54847f0b8c11f8fd50c4218c433e86750cf221741198d8b0ab62d540ff8a79064a0c5c58e8a8386c22b0a171d00705c5217633a867910c6400238acfef05f10b8e6c8823f0cea19e44318259150602cc1718d8b04b609846c78d0f04aa007404f42e3847e364454186750cf2218c12c8229046e336406782e31b1a02fc6c882890cf219d4430885d1faa363c15281e104961c1c38287a10f661bec38a900520d20d842b18afd857217c42f24a83851219e433a823f10c2218c42e8fd504b2094c6c7825b21a2362c66c8229019e36346d081e104961c1c38287a10f661bec38a900520d20d842b185670572368c2f885e694d70b7417c42e383ce095211fc2590cea19e411f82e3060e0d9c1ab88db11ae2eb48038d8f04aa00a40f68d8d06120cac09f8d6685c70b8c39687b90e3e435c541835b14d52a0e11f8cc11ffe) (ReplayFast.packedGroup 6 0x399421e907ca2a743a41478083035a016c05686cb0f421d1c36487b30e0a1b9c36387b10eaa0ce426786770802453c8a5914d0a2e0a748a8c48121e60eea8a7c05b0cee0f4c8a483bb07fa1204125851703c210f46ff514d80b619dc33a914b0a2e12041dd83c307ae158c2f78e78a29710d421e8e6ea293016c33b83d3077634fc22250e9899e19dc33a90e9228f023c8965137811e19dc33a912d88721032874c4cf21d240e489b8297035a133c041805b015a1b2c3d08747225a236c7038e0511b60e1c8a3805b0cee145c24090830775451e46d84351c12443c2b28e10a25b44dc267913b225a450e2688e42a25b023414b8083035a016c05686cb0f421bec3a386c70f621ad433a8679228237c485082150432076c0098005060e0c2412b83c300da35e405d848122594506041805b015a1b2c3d087470cee0e1c8a09145017e145c24091430775451604686c70f621ad402d86750cf2095c0f38dc7006e01c48a1c3d71bed45061c3808d00b602b436587a10e8e19dc33a86790ad60f0c2408517017e095c89fc1db200544f602d885aa2770a5c04181ad00b602b436587a10e8e381c6f38e0500b619dc1c3856b0786443c2408e09227310d428b5137899e43a473290391c2a02344119019035a020c02d80ad0d8e1b2c3d887a10d6a1d1c8398e54a24312048575073870e41cc879c3d71cf141ce046805b0cee19d433c83bb00e2120401980370a2e34dc6f280bf20e532de36587a10df61b1c3d886b51c2a02344118dff2032016c33a8679196e0a640ee8d3904ae084c0a3802300520c1c184813f1b0943a60d6808300b619dc33a843d0a26146489088db054617ac70291330be243cc70887430e8e0f643d887a10eaa1b2c22480ad051243a2890d0ed225e44cc890513586122e72899d1311c86381420f90f51c8d44c621384211c0e43d472b512f85120a4c6f45121887a06b4041805b0cea02b436587a10e8e1bec8798e0520da0a8466051138cf619f433a82a10bd643ec309506d80b619d433c8def1c0a0234150906ca1e719dc21e85170902016c33a8dd9070e0f0c1dd856307ae17bc1508e0a9bb3381c87a8dd8a1db10f4868c6310c5219d483ec29d219538ee07b8b65861242ba267d0f3099e444c148912090b715ac801429190b6020c0d683390521216e06280d121d90a4673f82911c7619d433b8e4d085e023c42d8e290d4a2d9483e8e6896cb19ec33e86750cf211042fb860f16ca2d7e2e48b5e90b738ec73f8e4d085e0a4402d80ad0d8e1ec435a86cb0f421d1c37d885b053643f473490d12222159473e50d1811e19dc33a90d090b739fc1488e4d085e016c31886290cf237e42bf81e10ad6086c42d83bd07820c1c1848007090235fc037912d828e050a890d0f3099e39fc8898e4d085e023c0418e0d104637e414a856b224206b48965121899e383488980cf22420a64714512d9c761a947264e3b8cee39341e683d31c763f1c734512b8afe44962b58b5894b30a6452c45d3a24a17dc2e984f5811e016c33b867507a644a42e184f4a253023c33b8675225113d622484f5224544a68689110a1fb023c33b8675086603ac87e8410a24b016c1e99124a24f15a47415125811e19dc33a84fd22470eec868c37f081d38fe02d8e5521a238fa890c08f0cea19e406180cf018a03448758257004603042198e2314b234aa88fc033013144762b586a4a23712040a14b5d8d9e1da43c88e6505221e5c19c868f1c8639945ae85f10baa2d8e2b28e6096bb19d433c8b630c6218a45b285c30aea2d72879c6770cea43cc88951198d721c1a88bc43b214d44560678427212d444e26784d11cb9443e20f805b070e443a888c05b221f0f4c1de50e380b619d433c882304ae37e40f3829321c6377a886c0cf018a3482885c0cf085a15a484b51098eaa111a40ac4370cea17ac30190fb220e2054060806721992056710867f0cfa19e440a50fb8cea19e40468257004643ea40ac0891a5209f412e8814a20f3884703867f0cf619f433c80e901be36dc1be91059a5209f4821c25d208543ee33f867d0cea19e4046825304ae03040f390faa207108c068805b07a6112427a83c0a2030eec03790ff8902051c0a050fd804a0302862c0830cfe19f433a86790672383404688230542094c87c82571bf239740ed81e70526377c01b90c51cd210dc87e50c580b6034420f80ad0d921ecc35090c51c99403680680aca1fb17ac060860321f7037c14050f98cf2023433a82a104ae00b433b843b082143de2b190029bb3016c33a86791c0e395c0468823054203446ec50f5886e18c43148675011a208c15090caa1e7023c21d840c9bb3095c1e98df103ce0a4c6ec90e3815a00dc87150f19cfe12346c250ef8c6618a424f86771ada383470a848d0d1e31ea876cd3120be39a2875ce0d1a3a3824269905f1c0d43a670186031c11439e6c280f7067206221fdc3fb16593fd66e18ff5067209640c4800f04891b4636880ac8f4f40dc33b867921ce2d440c480f70f4d439e53183391ada3834347848d0a11439605690e38d8e1ec435a80709a8f36b40ca8d46a1c3052c09950df80b6053c09950dd80b600c403850db83023f3c6d150d99a5234dc26990d78b36101a86ac6770d1e134c5054bad851e2eb2868c039079a01c2200c28f0672004400981890802))) (q (q (ReplayFast.packedGroup 6 0x1ec435a8071000a400a166c6750cf2023412982cd01811b160b1818300b61b1464845098d1e14226a1c37b03a1324605f80b9030619dc31886290cea19e47268e550afe1a3c5a88c9d19320ce42e18e052036327a362c1ad083a02fc05c80830cea19e421d8e431bde0a4c05686c70d921ec43d986c10dce1c143a781850806001c20083b79c0a29641298d2504b202620c2c293016a02e40418413082e38d46928a5900a238147fb809e82c7058c868901907a610840c1808302f2016c33b8675035a02b436486cb0d9a1ecc3d0878f0dce1d1c3b3831b0902061407383b7011e1044012802b01820a643d3816b02810ede36587a10e8e1b243d9874f0c5218c42bf84210306020c1db91110d8a42842b584031653435c20b88759bce296468c46c59cfe120c73c43b78cee0e1c1db8e5d1cca1a3c64c418580b610841e990d10d961e843a3831b0d921ecc3a786e70d8e1ec43aa86b5035a18a4318857f0cee19d43629087088219ec29883d30842060c0418185222242842b584071bf236ac2e18ba48d8b110433d8531030619dc33c8e7f1b8632dc290901c830b060c041805b0cee001c0088387076e01bc0c28db70376324218dc3bb07820dfc1c39141214239920b1c3d308421104153808300b606b418d9019087e02b436386c90d961ec43d987a10d6a1b9c3a386c509022ca443a8d47028e058c0378007006a44446b2856b1a85351e05e80b90cee19d40a08be38056103a43ac0bd0306016c6a38141028e059c037803710e92ca604181ad00b602b4366878f0ece1b243d986e7017e02e40c181790cea19e43d390f121c6095c24681db227a35aa362c6cb0f421d1c05c83d30842016c33b867522450c6e0d684210106016c362831b015a0a4c6fc874d890637da18dc6c5063610ec0d680bf017a0f4c21084410306016c03486770cea19e436386c90d961ec43d987a10d6a1d54373874722aa44442b185e70be2112428c874d028e01bc1f9800316522f8c27c90c48e9b02d41bd81d88d8b10ec0d680bf01720f4c210808300b619d433c9157015a0a3c1498dd91bce0e1c52c82530776346412c874d082e1b1488f515780b61b2436587b30f421b9c3a3915507750c6e21d81ad084211040c1808300b619dc33d8531063602b414782931bb237e46f38dab14b2148468c8417182d0c6e21d80bd07a61084220818300b601a433b86790d921b2c3d987a10dce1d1c8aa83bb222212046c18d47028a05041f9831b16522f8c1ad8b6c9b07360c2b48df9091a35aa6c1ce7d091a360a6a3c1ad017e02e404186750cf200a407780f904ae06240c283391a8d45560d68183010600441c3818906723762822c0ad208a04ca8a8c0ad0d8e1b2c3d887a10d6a1d1c03780070775432e31886290cea0a0c865501f815a1b1c36587b10f421ad43a3901f077539d61518e74a15319d43a1874b0f621da43aa86ff089208542f885630bc939d621086750bd617bc2f885631ce93f4621786770a2e120402d8fd106fe0e1c8a090a121520f028a0c6770cea420604784109fa310bc33b85170902016c1dd83c307ae15ac6fb4e7587823f4422445118d961e843a386c70f621d541e9805b0cee0e1c88783bb0ad612046f485110bee39d25adc67921022d6a83cd0790106016c8a08e21219f17dc7fd507985160a546f444cf80b601a47018de70ad641e20c1c4cf0cee060c06680d1219e391c7e58db4a29f10d472350cf899e060c06680c501a2454404480cf229a451c19c80c30cee19d48679153081a453a8a9c06705360302867c4cf0872433a8a8c6771a563f2c689514f8cee18c431486750cf243442bf8e391f9636dc6e18dab0b36449271cce571cde166c71c514d8cee36bc7e58e22a28f19dc8958fcb1b5a2964689512b9a56296470450e99c2a296469b50cf83060344267843509a2395a71cc6310c5219d433c912b1be5060e26786770cea451c0c14b338546433a1fcc3d7079a38e20c1d0e9099e060c87b8e4321d2060c19c86750cf20fe41ff8b32a2870dcc58e50f78cee10742898519067206b402d8427084240e48548e571f9620546db8e5b053a056c710837300ea42d40e341838306450a71dc05b21ed2d8e0d680831c75092621e8e54830743a41478083035a016c05686cb0f421d1c36487b30672133c33b84d10492145c24090a907761b9c041801103050926874828f0492134426784351cae0f4c04181ad00b602b436587a10e8e1b1c3d886b520fa2d8c888507d80b6407e00380709ceb14642244249a1d20ce4267867b0cfa19d480f8e750492399421e82a30bd620543094249a1d20a3c04181ad00b602b436587a10e8e1b243d987050dce133c33b8401049202fc15191510a2d39d6874828f010606b402d80ad0d961e8437d8e751be241a42b48e609ceb43a41478083035a016c05686cb0f421d1c36487b30e0a1b9c36387b10eaa0ce426786770802453c8a5851709020eec1ec83d71ce9407e874828f010606b402d80ad0d8e1ec43aa8339099e19dc33a907d05360924732843d0bd6205428985f11cae146480f4249a1d20a3c04181ad00b602b436587a10e8e1b243d987050dce1b1c3d887550d6a0ce426786770cea19e4200914d07a645241dd83fd082e120486e88630492145c12c80b5087a027c69b507d899e18c4314867522a6) (ReplayFast.packedGroup 6 0x41a483648c782c63872267d08919290ede0d688c7076e236c5d6808300b602b436487b30dce1b1c3d887550d6a060c0b184410cf619f4307906b099e0f4c59486771c2a17dc64f84490d1e14642898e0c876f058c46384cf0306020c02d9019076e06b405643b78c5218c42bf9019088219ec33e860f07a619dc36386cb0f621e8435a87470df60edc240851720f243148788065214143162fb8510a143120402d8dff21e201c403a8005028e084c1838142a0f318a4318857f0cee37a47188e2919831a3c2b58c98918f058c22084cf166606b44634b338cf619f433a8b32918f0f4c041805b118e0a3c05686c70d921ec43d986b50dce2ca2530c08300b6058c14780ad0d961e843a386c90f661b9c36387b10d6a08f40c186770cf225f442b818901de004400180f7077601bc87f8d70918f058c8978a61099e0f4c041805b0cea02b453190f9054233044634a638106016c05686cb0f421bec36487b30dce1b1c3d887130d6a060c33a8de71a8e01c42b18003000a17940c482130be20d5c15c4a6182c6380c87c82a12189133e0d6818302c6133c46d8a61175a0f4c041805b015a1b1c36486cb0f621ecc3d086b50dce1d1c5318b298672060c041805b165141ae33b86750cf225f47188b4d16a2326e2e28b4e94c7110433d867d0c1e19dc33a8e031c2a17dc64f8c9b0d1e1724706910f0872381a530c1ad087610f405a80bf01720f4c041805b0cea298c14780ad0d8e231c3d885630d6a1d542f390dd0be211242238a611cba105c04e8d3094c30f4c5304a63887610f426788db07a6058c041805b20d63832267c1ad099d144633b8675193e326c2e48c96899f058c86a9019099e08f4041805b015a18a4318857f088219ec33e860f07a641e45318df91bfe10e419c851121422d6a83cc23d2032060c5318ff51bfd298e041805b015a1b243d986e70d8e1ec435a818302f2351c038856b0006298c0c450739fea38c2267c1630cea02fc05c867902f211041e990d5099e094c12b8259005a020c02d80ad0d8e1b2c3d887a10d6a1d1c86b843f20f241cc73250d78cee19d420744cf8c5218c42bf867b0cfa183c2678e14a1ab06b421d80bf218b11040b1808300b619ec33e8675225e02b446390c38ac641f630985e6a0d7380c14480ad22ae120c705501da14e395a80dc41d0842107c8614ff78cee3854704868f01d623240604e4da29e38147df8e4d1feb19dc33c83390d1e2d427dfce551cf310dc7234e75887a10dc7344e678a66144a725c49b0a2d38d62cd8e428523060c0418e7f1c1a0a445b08e5c9bab0f4c02d86770a2e144c24085191ce932de20b88949097212c0e34b61870e435a594c189000601c228dc51b0a0d29860c186770cf2455c19c84f916a1058e1168162918f1b2c3d087470d921ecc37391552221173e5b080ac85970a3480242718cea0a742e7416382c6107486881878cee107433a90872071058e0c38163059606b4041805b21a2406405686cb0f421d1c18d8fd10d8e1ec437686b50cee144c28c8e471f9636d4725815b038634e40cb8dd504e2349218dc6770a2e120402d8e5521e60c6a165c1830cee18c431486750cf202e405f8435087a10e48a5914f1be6395c2bf856b192a2d2c64c859b06b6171489d8b91192e0b2c129418782c6060c33b8679165243440c38df91be637fc34780eb16a2231c46480c1067229820c3c1ad0106016c59490d12032061c0564b5d9cd2383407586c0859b065c86a4187a032058c0c186770c6218a433a86790afe35ac0c3856b118632545a58c9906721a3c2e28e0d059a325a0c3c6c90f661c1437381ad0306020c7378cb701d60ce40f08187031209147fa80f304b235940cd8fbf1a6d2ca60b18b29203232440d6808300b602b4366878f0ece060c31886290afe2d746fc8dff0e9b1d342844b5d835a020c02d80ad0d961e8437d80bf0172060c33b86750cf22d742b58b4b19320ce41b3868f1c1a41ac10d4b5d835a020c02d80ad0d921ecc3a787050dce060c73f8e6f196e10cc5ae8df7867210040c384f108052ca60d681630106016c21d84371cae37cc7238387052602b436587a10e8e1b141de83d71ccd1b162b48e6c880b1d140c2c7b30e9d058e0b1841d084210948688e5482c7058c0c290d120321012360c08d05320302202c6770a2e12048688083035a016c05686cb0f421d1c1db86c90f661d3c36387b10eaa1ad428985190cea395472583e7088a10148438e42880b060c041907d082e435c6928a591c090ede02d83d3063506160d681630306020c02d843d0872406405686c70d921b2c3d887b30f421d543a78747030a37bc6f88dff070e2ca48a44185810606b402d80ad0d921ecc3a787050d8e1ec43608439017e02e40c186750cf21b141e982491c86061420284030b36001c1db46c5810606b402d80ad0d921ecc3a787050d8e1ec435a8629087a18c42bf8439017a060c3628e43030a41f420146c5810606b402d80ad0d961e843a386c90f661b9c36387b10d6a060c33b86790d8a0ce40c48b4b01de004400180f70ad60eec03790ff1b091b1604181ad00b602b488e8cb682c71b140b1818321a235aa6ecc0e70181350e0738d429ad719dc31886290cea19e47268e550afe1a3c64c8b51193a231c2e18339193e3814166c2990599351e02d80ad0d8e)) (q (ReplayFast.packedGroup 6 0xc5409d8319193f07442974c97876e298c2678291085a109c0b181830672325c89b90f6992f08f433f86770cfa19e472e905f04fa34c45aac25d146d0ede1db8e4705220edc213842d1cae44dc7344a6382c6298c70e4ac996aa2b22531c29102c6109c2168e21226e38a2267c4cf14c52d3e1b98ac894c7061c1484a61a0a638c2267c29102c61004702842d226244dc7064401883a444a18dce231c060a8487d429194c20edc0b181830106016c0d6831b11b60a2405686c90f661b9c3828401099e0a447268289035a020c33b86750cf20ce45a688590312298c00780f3048a096412e825b214e38d464b4291899e10041db81ad0106016c53081630636236c14480ad0d961e843a386c90f661d3c38286e7030619dc33a867906722d345a888590312004400780f3048a096412e825b14c62d3c64b8ff50b920a441e18c9b8902145a64bcd651a6e3794029908a969f19e433b8183067221645a88083016a10d4219829121b21a3c04d8d6500a63792531c6790cee2d4433a8b4d0cf619f43078c9b1cdd133e18d88db099e38123d3c5f5193d133e267831b11b60edc70484011c2a06b4041805b14c2058c14480ad0d9a1e3c3b386c90f661d3c3738067030605e433f86770cf6298c5aa8ac906fa3f2c3d3829102d6446c2844a6391b6020c33b8307062243bc6b6851701ee4482267c31b11b60edc70484011c2a06b4041805b14c20a2405686cd0f1e1d9c36487b30e9e060c21a84330522381c3478387080613a42834401876e06b4041805b14c20c6c14480ad0d921ecc38286e708020a8c03383b702c6060c04186770cea19e419c88590312003c079824504b2097412d84cf086e445c2f780c1102a158c06f8d35222a3492267cd591a56376c5998053016a026a200c2a311b619d470484370bde158c70290971c210c6e0d68a610106016c5319019015a1b1c36486cb0f621ecc3d086b50e261b9c37d831b099e060c1db823d1c9a406433b86750cf20ce45a690a708022bf68598dfe880306b404181830672062400180ef0cf219dc42b8b5100b64014834806d060e10040a3813f21cd1d3631886290aed133e18d8def063606b4041805b14c6406405686c70f621c4c5308163030619dc33d867d0cea1d342678e55080232742e1860b193d100633b86750cf217242e3840116991d3618d8e04899f023405686c70f621c4c33a86790b9e400c18381db16aa095412c82b286370edc0d6808300b6298c80c80ad0d921ecc38286e70d8e1ec435a8a6102c6060c57e831b067218a4318857f0306020c33b86750cf22d345a8885903122d2c00780f30b9209146b28e3f04b2097402a908b1a6d0c6e0c18a63035a020c02d9019015a1b343c787670d961e843a3831b1bfe379c2678fd10e9a37e2267c0bf22890c6e0c18a630c5218c42bf81ad0106016c80c80ad0d961e8437d86c70f621c4c53086750cf22d3c64b808d063617c47fd82b904b22d5412a830703b6084a18dc6290c6215fc0c186770cea0c6c2b584cf0a210c6e041805b015a1b2c3d0874714c20c6c73f910b1d05325e33b86791c2a42642b58b4b06ce32625a7c18302c60edc5318afd0c5218c42bf81ad0106016c80c80ad0d921ecc3a78a610cea19e405c80bf086a10cc64b8257169e094a64bce15052215ac8044afd8c5218c42bf86770cf619f433a8df30c1e39bc2b584cf192d298e0d6901b14c60a3c836808300b602b436487b30e0a1b9c1db8e7914c2060c33b867906722d4442c8189001e091412c825d04b6371c02d80ad0d961e8437d86c70f621c4c33a90051c760d8457e506d876e06b4041805b14c60a3c05686cb0f421bec36387b10e26406c73c8a61030619d46f981e1200a38ec183907894c70edc0d6901b1cf229840b182892226298c70883eb1c15406e80d906d051e29840c1808300b619dc33c80ad0d921ecc373870521060ce442c8189001e091412c825d04b6371e68c90911b8d420e36587a10df61b1c3d88713086e016c33a900520d20c1c2b190798bca17c45aa82b8a0db0a3c1db808300b637cc0f081ad0d8a400a80dca61203610dc87a90cb035a420c531501b94c20edc33a86791be63824149808d0542095c12981ad169f076c12c906c94c3058c5308e1c965315dc64c4a6182c606b4041805b165238c414b80ad0d961e843a383b703062d3c46d8a60969f38c47119079086a3f42594c1631c3a058c0d683b71c4643d4530ce0314c20f5c71343b7a0360eda463c33906122b02200c35b05710ede4638b2911b611040b1867b0cfa100430783b7030619dc33c8e551c0a17dc19c8b4e9653231c22081630cf619f4200860f076e060c594506d8106016c05686cb0f421bec0c18ffd04260c1c5aa506b8cee17dc3478c9e965318c43148e550afe4312463c163076e3872200c3b70882058c0c1808300b6231c59488db16660a2421d81ad1c86381405686c90f661b9c382874f080210542014b29835a11040b1867b0cfa184c59447798f3a1de2594c08300b60edc4638289015a1b243d986e71652060c33a85e520d60ce40c4800f1c7637ba835c3b7118e2ca433a85eb0542298c1f48e109653060c041805b0cea19e405c80bf035a37bc14980ad0d8e1b2c3d887a10e261bec59485630bce17c47fd82b904b22d541298307200a3812594cdef00b6) (ReplayFast.packedGroup 6 0xfec05f80b9030219dc33a8679052e3efc6ca81930052095c702859b1c8643f472343fb817e02e40b181810cee19d433c8435229610e46cc8e570326166c01482571c110a5e31482910c6215fc12480bf02c618cc14b90fd1cde36646f98e690ad63ffc3478d7b093e1234645429782c60c6c1489019200e107405f80b902c6060433a86791b4636346cb8fcf010e296412b8d0f03b6031489e4249845a058c14b824906360a4480c84fa849302fc05c81630302092421c8e3507f513ee068841d017e02e402d86770cea19e427a8fff032600a407780fb04ae38146f78d771aa20214184814b208113d60b18d94887f0f4c068841d017e02e402d818309f635e46aa8085006a052c3ae429785220a5c116840f8cf202fc33a80b90cee064c014825701f603bc7ff8163030218d43148315081e10e421f81b11b0a35e42cd8d6c887f2eb4068841d02c6060402d843f09ea021405686cb0f421b6c57e805b0ad636146b28309216d10fe31486310afe034420e80bf0172016c0c18e651be213ec6bc8d5503c20214281440f8cf219d405c8677032600ac220840f087d140e184814b207e2c2a27ace150ad6379a14bc0d1083a058c0c0805b1b460a5c28188db206e3f3c21c831b1b3a02b434786c70d961b343d887a10f1e1d543a3876709ea146a281c1631b460a5c1e980d1083a06046c6856b0a063f3c21c83688a07058c02d8a590d3e343a1b4c1631b4636342b586290c6215fc14b80d10882107402d831b087e367434788d3015a1b2c3d0874722510a46138816310ae0da414881630e9a19d414e85eb0a0643423a6c677011602240478d0f196e365a281c2d322a50da6148827110ea058c33b86290cf218cc05c841d087610f418d88150a06366473a8e571ffe064c0438d7b093e03bc2468c7b168a0da43a6481582c610f418d841d017209c443a829d00b60fec042828f015a1b1c3d886b510451d361b390ae8a0708b40b1843d063610ec20e80b904e221d414e86770cf2140c6f884fb1b2e397414980850e99140e0b1843d0636107405c829d0cee19d433c85031ffe064c0148257102a230e14782931bcd20561c3808707a609c443a805b030602b436587a10e8e360c1dd450382c610f418d841d04e221d46c68293030610362b48da0852309c40b1885702c60a448038d94852319d414e827110ea20542f585f10bde158c281828f010a058c02d8677084243446ea831b015a0a4436386cb0f621e843aa87472206367472e808b081921d60b180d110af401c6cc481582c610f418d843b083a02e4281828f010a09c414e805b0cee19e405686c70d961ec43d086b50db6208c40a8d991cea3ffc0c98d7b01de03ec24690e11ab1208e0b1805b0cee19e46ca8fff032635dc07d8d51006a052c036481582c6016c33b86790522365c72e8fff032635e407780fb091a43846aa474d9ffe064c6bc80ef06124212281c27102c6140c46d90071b1d1b161dd86ada0421ad2138c43704e1140e86886c5053a058c05c843b087a140c1fd84fb06360a4c35646c5818a034489546ad810e107414e816300b602b436587a10e8e0a446cc8e750d8a3ffc82c8d7a87f7058c33b86750cf236541fd8e048a07058c33b86750cf236341fd8de689f7058c33b86750cf2365c70383fba0ae064a148c16303020ff4148431b836206d46bf8fff1b390a4604383d300b619d40c180ad0ac61b1c2f387b10be244220c1c05b010e1ab4887416382c6034406780cd03060a4418d83fb229a41cc71443fb845a0fea267c73f0e7a0dd21fdc6790cee060c18d833905222d4433a8b4d0c6218a42bf8b4b0b9237fc8938e548637060c0b180cf01a20a440668677063644348a68e311c06022471488230d1e37a41fd905519310fee0b180cf06360a4488680891c06208c3a6431b8306058c06780c501a20a4418d80cd0c6218a4874914707f6019c46d829b1c1a43f47fb8e4d1c2215d42b2900887f7058c0628875019a03448a3829121d2060c1fd8d6b0cee18c4314856b0afe230c64c868f16b90fee0c18163019e03140688291063619dc31886290afe32442b58c9907f61a3c1ec8e7c87f719dc33a8c9519322f842e2844d0a210c6e33b86750cf2388c737912b06723fd45a68e690b36395c21c901c8523058c06880cf0186060c33b8679052210dc138831b221a022419c885701820a8c6f483fb15922b04566832b124604fc07c8e2702b2352a1fdc291086e09c40b180d1019e0c6c19c8679030619dc061910d0112215c06082a3019a36bc31a8629062a0c641dbc16b03a10a460b180d1018a033c06181830cee19e47118d2b22560a7419c808910ae03041168e790cee18c431486791be61b142bd8b4a830f0dcc58b41638522061c2678291076e058c1518675222e060c33b8679067220541fd8b4c82c7325c1db8a63099e058c0c1867f0cee19ec33c833909f63f2c1be8b1706e636d227dc4fb0cf219dc0c184cf0672215c1db8a631bf2140c5608ac9061235fc1958923027e03e473881591ab9140e19c8679030619dc18c831f162e0dcc6de80e903a113ee148841d076e429c26783390cf2060c33b8b51052213ec5a38503168a10a486084f310ae08f40b1867f0cf6441c69a8ac115920c241be81cd064a2c3c4d9892314ea04fc08980f91aa934d631a86290cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x19dc33d837d09f6140c3a1c05f035a020c36d833903c21bdc36487b30e0a091412c90be8def1bdc7118db91cd2034c57846f7883e02b406b80d51b5d1b6e33d85310cee380c6d68e0d1c12174e1b984d30a422e3227dc67b0cfe064c1be86770a0619fc33e827d0cee19ec33c85310ba60ce427d84d313662cb45a38b17146e024c0de8d128ba719ec2988e031a3a36b47068e09082e0dcc2908b76813744bc0d6808300ea339467c8ce719d6017c06b841f0672078405686c90f661c14122825904ba096c6698ce10112013c2e980db0135174e19c86770cf607c4281c43d1ccd07de0fb802e859b01d468385011a0233747fa8ce714b20b34669440d89a63fd420644fb8cf234c46de8e69032e105c4d741f18cf614c403a86770cf214046808cf919ba14845a3419383e201d40c941f1810606b427d903920de19e40f88675011a0a6412b802304a6096452c88d90ba6140c362c0eb0d3f10d406045d389f608e431486310afe01d433b8ce51a0e33c42808cc11a0113ee03a8193010613ec138867503e2023414c867904a6096452c88d9047a41bc8998503847201d467a807519ca33e46708cd3052600f420b80cb013328fc04c41f183e213ec0d690da89f706b4876831a89eb19dc31486331c950fe631a8629062a01d433b867919ca335c28088c683e30fe40f890da881b39fc33d840c888f00ac1d842bf857e0302208c2c10181103629884111cdd07c61fc81f104721032221ce391c8d104633b867906723fd45a385211b85103603a86310c5219d433c8ce519ea341c19c859b0afe449467843f9a1a201d40c9843d00ea10341fc82391a01103603a823919e90fe6837841d03e2230c81b840d0f661b243a280ad04720fe2207c57b0bcd0fe6269906f087a107413880750cee19ec33c8cf919e20ce41c38b5107f214ac5a343f989f20fe2206c41d05210fee72b80d51b6d0fe622183ba85231d3c38286e709a637da124c07519ba035467c41f180ea08e46734193847233620c1c245001e07840c48df109a637e20b1c43d166501d612481630cee19d403a808f0306019c46d84fb222e064c896831a832719d433b808f02c619e40f881931b2907c633a8677011e19e414881f103272f8c0c943698bee111a0f8c16300b619dc6c88d67206e368c067842f015a1b1c36586cf0f621e843b487550e8e1e440f8914106fe0e246c983cd0776120424685171b390a460b1805b1ffe364481b8da3019e10bc05686c70d961b3c3d887a10ed21ad43aa87470f2207c48a0802b06fe0e246c98039079a44020f8c1631b4610bc6c880cf0cf619f421984391b32183c6ce85d320d5060e33b807502c6016c0f880a301520c6c21c85172282060c240837f07123ffc6c98d9507f200e4362807083e30924897867700ea023c0b1867903e238746ca8def019e3ffc0c980fb052107c61248075225e07c433a8677011e18d431486790c660da47ff8193062a00ac208840f086610e46bd8df31cde39a424f83090d1e12345754369a25e07c40b1805b1b4636446c6909d085e033c1b491410712364c1e68d470d52002c10a436982c610cc21c83691b3107c60b1805b087643e48a0802b071207c46c98d911b2a36346c78039079a033c03886b50f621bdc206906880eb13d403a850311b6401c1fd451b9c42380c2cd8e308a0701d41249019200e18a4318857f2072058c33b867b0cfa368c6c88d971b1a15ac28181a7063636247e5860f1b322d6c2fb836b1989140e2b5808702c6364406790971b4101d603a84f4887f114430942919aee0a446a84075a00e01d2148c30902962e720c1c1630cee18a43198e4b063501d60c1824902c619dc33a8d911b2e0a24043807516660a8c2f785631b4244540d3831b1f96362203ac387084e09240b18d910512033c6c690cd0542363c0f082911b3619dc28985190a2e12040b1805b07ae0eec3a190a90f62366435a8fcb00ea056c6c4429182c636340438289063636748858da0830709240b1805b0cee19d433c80b9017e107421b843d10ea0c6c0c18fff032600a407d825709f60a447218d771aa2021c01a814b20610a461248679017e19d405c86770306064c014825709f603ec7ff8163087a0c6c21b82910ac610fa27dc28f0512380a21fc43f1cda382472b8e23010a4452148c67b0cfa19d483e418382c610f418d843710ea107405f805b0cea36446cb8d991b3a3654144808703060f4c05685630d8e179c3d885f10eaa112428e8d9a84930a4433b8675049213ec46d9007210e0fea27dc4fb09eb401c27a44fb85224064124816300b619dc33a867909f6145c2408503011e1044016802b06fe07c46d18d8d213a10bc1e1874b0ed21bfc42e816300b641a46c74503849219dc27d851709020a4480c86290c66140c7ff849a8a0740e40b1805b1b4636346cb83fb0ad60e1c46c83c31b161d2c0ee87690dfe085227dc629052218c42bf90190492058c02d86770cea0c6c27d808f082200ac1bf838903e2364c6d18d9d213a0f34217868f077a234c3a387a10d9602b4062887520be343a27dc291049213ec80386290c6215fc0b18d991b4636346ce83fb01d61a3c2b5808d0532234406044fb8522058c18d9019200e034481c81631b4636346cb856b03050fee0b190da849308b41244297810a42ba124c1630492) (ReplayFast.packedGroup 6 0x166c19c91428123064c024867b0cfe0df41c9809f0136061c19c83ff012209121ffc187013644bc3a1840d1bf10e4e33b86750cf2146c4be90948093064c33f867d0cea19e4024808d0542094c12b802303ce0a041c980db018210dc31886290cf619f433a8613081d0e4e0248679054219d4046825304b2064c89781ad01060e4c6f88e211b6e017c1b980d308023ff21c9c193009219f433f8675011a0a8433c825304ae079c14081db0046096489781ad010601d42008393087a030406c83ff19d50e4e33d867f06fa44bc0d680830cee0e4c1ff80d9018210dc298906f088a37cc6d585d31bf1111604181ad225e1bdc36587a10df619ec33e8675218608521ffc07519ca3374852805f06e63ff21c9c0750cee19ec33c8ceb1b5e38a406c84d3018210dc2988e230a422e345a3835b192509166fc84d309f5027e33d867f03260df46f380910db501260c9912f035a020c03a867f0cfa012467a8df11c0e017c0f083390726027c12243f981ae108c05642459c0e388433f86770cfa19e413e8d2904ba032451b824514761c143d986c9015a13fc72e8fcb1cae108472143939c0e0ce46f8805f00ea33d40318e210b8244bc0d6867f0cee19ec33c837d1b6e0dcc0698b2303ee0364022829109e610f428985190a6611041c98b1100fe051c0e386f10de61e843c786fb0e3241a45d5864d0b121e4a1c9c6310c5219d42288822852319dc33c8b17164619ec72e84f70a5e2c620fbce071c4219fc33e8679220901260c9867f0cee19f402481f71f9603a41c9844507fe022446380e90cee3f2c0c9912f035a020c03a8ce507f21404680805f03c210a4148816b0f661be439986cd213e2b22366c06501120ce40d6808306e23fbc183813f003603bc0c486eb0f1e1c24830824487ff0ce40c9912f035a020c33f86770cfa19d433c827d0d9a1d3412e80c9146e204c51c84d307fe37e405681e115711b3603a86770cf214045aa8cd2888b0ce407486771f9601d433f867d0cf233ac71484d310b208dc13c8dcf146e097c8078d20872703a433b8fcb225e06b403a867f0cfa339c7018de71c1a017c21484d307260224463439380ea339c0ba86771f96383407480831a3a032405686cd0f1e1d9c0e985190a0a382c2418e0483ef064c33f86770cf619d433c837d03ee379c6f48dab05570ce442f41f78cf619fc0c9837d009210dc89780830cee19f433c805f0122144c28b851910ba037c1c9833903c2234c46c81f71186248c40a88750556091438387a10df6084c1b084451475248e2138db4902b078419c805f035a020c40a48d980ea19dc33a867919ba217e1b98b1d10be2c5a469c19300920244897867b0cfe0df421b86770a26146442e80df011201d433e8ceb118f011482d48758cea19e443a43938cee10dc28985190a2e19ec33f837d225e01d433a867919ce380c6d6837301a607dc463887483ef011403180890c6a18c4314863315920c5409e813b1f920e4c11b81f6918f06b4041817f038a1bcc3c786cd226602b242ec05f035a020c33f867d0cea19e413e875d0672078442e8503118e344c12e80c9147209141ff90bc918f0ce428188c38cea19e41b98875963a217e1fe8b1290bb0ce403a867919d636bc6908197130a097c11b8dce8ebb06b404186770cea380c68e8dad032e03241b9874f838a27144df86f307fe217a0c1c6cd0159024602f867b0cfe064c1be912f035a020c33a86790136061c04883390e9e13ec2698dbd06e6034c58e83ff015a1b243d986e70e0a060c12d82371bbd13ee022867b0cfe0df431086770c6a18c4314867d0cf22b2458b831506e605b47e482370abe36cc6d384fb1b811d3e02286210cee18d431886290cfa19e471484d315920c540b68fc9046e38642af8dcf1c5a13ee2a58b488123024433d867f06fa110489781ad0106380c6d68e0d21d6034c5a78429015a0c1c36587a10df6431a0c3c67f0cfa19e413e8187067213ec28184d31b7a410c69845038cee19e458b8a3706e6097468944fb8cee19e46d78d211c52065c26989b2830f19dc7018d1d1b5a38340cb837309a626fa04dc0750cee19e46738ceb19ba140419c81868093064c33f867d013601246f3833909f6140c04fc445013d140e6f48de71be619fc33e867904fa346420b825d146913ee0248de70672064c6f4867f0cee19ec33c837d1b560dcc58b84d30a0637e2024c193013613ec3a7875d0091215e20f90ac813f011404480e1013d208e2bd85e4888b08dc13c4049887a19dc28b84810a26146402f912f0cfe19f433a867904fa215c19c80491c4634ac12e8a39146e0ff451a404980be06b4041841f0092348469780d7015a1b2c3d088231a49012620f833901c2017c03181ad010619e40658417015a2d8c51a86c704ba097c3d88d711b9e1d540b48049088a0f1403f4857887a19dc28b8481225e06b40418e031a3a382470580c9083e02b43658e050f42208e1c383cf14f11d3e3ae874e902b02b436487b30e0a09143c8c25920211d76022808901c241723a7c67f0cee19f433c827d0e9e0ce43a6875d1c4639a412e84d3146d1d3633f867d04fa19dc33c8d211a62134c3a68a368ebb19dc33c8417146a2cb412e84d31c511d3e33f867d04fa19dc7018d1d1c1a3824269841714921d3611b8b0c89f7064c04d912f0cfe)) (q (ReplayFast.packedGroup 6 0x107c06b809b1b46183c2fb8da31b1a017c03a8cd90c6218a411b8d8b0aee36840ee8567198a400c1b58b5a813736348978677087a144c6cd8517090214646c88fcb1b32035c20f807519b2017c11b8d8b03ba026c6ca4187830201246cb80870326061c6c68d9d00ea336431086310c5219f43198175046e02446c58d930abe366c6d0854b1b2a125c2bd8569090631fa0c3cd8d225e01d466c8d9904a60c6c6c8805f1b3a0fe436387b10e26035c1b88187057106060248d8d00be365c0438193225e36440c086750cf236240d3837301a6091486d8da3011a10ac05686c70f621c4c7fe8bab04b2170c89f8254848b363412284271b29091606981a7010e09b42f88187048a3662136c0d3034e017c7fc424580be19d421b85eb0bca0a842b1902c830f17e46d0409b870e0f3c85483ba8123012c7e440498106064c03a8677035a44bc0248091030e3f2c04d8cf51be238847328e5700be109406b85f7015a1b1c3d8871304a642ec710409b832601240488187013601d4122825319c9091604181ad032644bc0248091030e026c136824504a6017c21586771f9640d405686cb0f421d1c03a86771f9633e402f842b19e20e1c2b583bd079e33f2136c0751a0e094e070817503a1026e33d867d0cee3f2c307912f035a020c318862906e2026c122857720a2094c84d8df305721c6c3b486cf20de215a129c31904a6394466242538cea19e4129836716be2d6a129cb070b922c12122c67b0cfa19dc7e5860f036e18c4314914d0aee38b42f984d10a21071603a86750cf2339c67c83390b36218204dc3710cee3f2c03a8d071c6239bc0708237083e035c0e2809b0f2234da0c3c0490326061c7328e5d0d1e39947108df10c6218a433d867d04d9061e12280910092064c13e818704a637e431886290cf619f430585771cfa17d42b38ba716b60d6c66242538c6218a433d867d04a50a9603a8ce70a023fd4680427d80ea18d43148d071cfe134c5648fdb0629091602481930c6218a433d867d048a37c47108e651cba1a3c136c60b0aee39842fa85671989091633d81930122012431886290cfa09141368df904a7182c2bb825284db09140c386310c5219ec33e83190c1615dc1298e7d0bea159c46b8b5a84a719dc33a84d30d1e144464e85c31931091603a86210cee18c4314867b0cfa341c6ff8e7f02ea08dc26983190c1615dc2ad8e8304a60c241228d8484a72bbc579858115d9091603a8d0700c618a43199012838b379406482610135061e7188e2909a61a3c7188de90cee18c431490551651027e12d8a36813737fc02f8ffc812319ec33f819306fa012489781ad00ea024467a8df11c4239946db805f06e6034c04d808d030e397413e8e211b6e034c04186770cea34a404f8197017e27244e285130b9a146439641879b6e39940d680830cee19e43cb868f015a2e5c59186c702fe1ec437681c50a3e396a04dce211b6e0dcc03a8cf500c6399433d867f06fa19f433a8679054a381c0fb83390112036458e8b23052203042e284350c1e2c7a048c67b0cfe064c1be8049225e06b404186770122061c04d8245072636ac6e183ff04a6144c28b848104da0ac433d807519ba0364022853300c6370c6d586210c6218a433e86330afe36d424d856b02da01fc7e4823708a215646d98dc11b4e152c658425380be400404686750cf202fc21a82531b72096406b90ce87ff370c6d586770c6218a42bf8db50ad613445c8426d80be40040d6808304d90e4e046912f00ea0e4c13e8ce4872702341c9827d035a020c069805f085602b436587a10e8e0dcc03a867707fe145c240906319e10ffe04680750cea19e405f843504a6096481e4393811a01d4683827d81b2011404e4245a25e06b40418677013e02fc28985170a3212041228dab1b864004689805f019209b605686cb0f421d1c8318db4848b06b4041837301a609b468c81970fda0912136c1ad0106017c12281971a6e10ac05686cb1a4a1e841c3856b0e8e0f0a122c6770cea1d3a04dc67b0cfe064c1be80490cee091413e837304da37fc8588df909a621c404d427d8cf619dc33e8dc31b7a134c347860b0f4e3702136c67b0cfe0df433b867506e609b42688b93172e17148238b9484db034c02f912f035a020c73f879709a602b45a786cb060e1e8437d8237042607746f2424580ea19dc6838cdd0a0234041b9868f172d061e33d867f06fa44bc0d6808300ea19dc6758de91b5e2984718805f013638a40c382450a2614cc1368e1d0ad6419c838821484db023433a867903b6077412a826d1b9d085602f8214848b017c6d7808d0cea19e405f843504ae388c70e81db01aa216a0c3c05f035a020c33b8d21018e02b436587a10e8e027c05f9064813f023433f867d0cea19e48118252813744bc0d680830cee18d431484d30d1e2b245cb831502da258c0e081bf0a0e02b43818766812319ec33f819306fa012489781ad010618c4314867d054a0e4c048809b00c6027c04480d9018210d4307906f0afe061c19c844310ae1b243d986e70e0a091400784d10311091633c824b0b36370c1b98b1f0bf23a0a0c3ce151b5a38241b985f7174d027e0c980490cf619fc1be8393013e0ce433e827d09a2140a04fd12f0cee379c6d68d1d00be0dcc0cb875d09be26fa04dc0750cea19e46838ce719ba) (ReplayFast.packedGroup 6 0x3bda456cf451e8e159c799489d81e203dc772404f809e40aa43ac05d208921c602b802e90c3196c42fc6950ec12176330863a848b0a14159824510e5091e14281df04b6091a42dc42f0aca0ef242cc0ff0289215e2d0823d0599208e17582cc902b10f424e48138a6a153a34bc6970d1904a6233840e824704a400d81228fdb16d434647b98d261a323dac6190aa50ece2dd861287530ea400f83b28f670e241d547b18ec218ac22247a98b660be23d3c69b05a2182a3d0c69d0a551cb6073872c8f371a642288532871718dc22283f900ae0e2c1d547998a7a0d123cbc07d07e91e463d2866e8f1f150429f802e8f1b0d3c3464789913a13b44564783849a0b3219dc2dd06751e0604380850b451dfe17187868ef710d422b80c08b4714dc2d1477980be1d2c83a900b20f6002c10a47758112036c06047738ef215ba3b6c0df0ed7014481546eb81d21baa3b4c38707b21d9e1de86ad8d5a01c23b2c0e90d3d1a3e02e848d0d1e3f8409b475f85120dcc1b6475d8072033c1f180708eb70a241b982b703ee0db23acc6ad00dd1d4e07f818c8ddf150c2f545d18be615942e84095812a1bbc0e1474f82821d3618f81448e8f06c418481308e87119c28583fa8e8303ec0c646f78b6e1bda39fc18d0322041c1fd46e584b6077c372473d8106017c14981ad20191ce652f83ba8e6f039c0e84181810a0a3c19c81808e6b405410a4733871a0eaa04fc309013d1cb67ec852a8deb1bd410b47298a4e076238dc01720551c4629e83f8813f017c04f86df0e1b402c165460780ca0302302c6070c0a1a32384c5350aa51c1e073845908b6181429447058a8610322ecc5d901811c0e02b83aa8ddf1b0c37746ff842a004c1de46fb860e086237bc53d08191bd683883c08de7150c2bd46eda16a070a375c52703ad1b4e09986d70da51b9e246813684f7190431e833284ef09ec34582768dcb0a1468b82468db711e408e46cfa23201c21c6c38d071618ea365c0c9007a098436544d9829e136204ec04d01391b3610c907107791b2e040904c8133020404c46c980be400a2e7c05f0b9d1b1e02381248d57021c88a46a9850e442a353c0610d511a8e2118ba48d430a245d54509810e2d82218c4310a111a3e2149058813f069404f467b834a437a339c1a5199518d6210911087cb0f9c1f2407180b601c2036c05b00d901ce02d807280df016c037421380be084a123c085048d06260418188877f01841df43bd80c20ef204ac08101290eee03083ba878701841e143c180c20f0210bc05f042d086e02f821a8433017c10c413780ba04da099c05d026504d602e8134826301740984403810e100a04bc081012d092e042824a880f021c203463382d607c2318c7a90dc918863d487728c3b1ed438644fb8f4213ea307c7b1209d174e3d8878c8b9b1cfc39e45b38e7e1ca22d8c73f0e2116be3b6875e8b5b1e643c4457f8f321dea2b0c7990ee913fe3dc84fe8abf1ee43c144658e7211922aec7390f01156e39c876a8ab31ce43ac45218ed21dfa28dc78f0ecd14463c787648a0f1e3c37944dd8f661372281c7b30e8114063d986f489ff1e6c30e44658eb6119200ac6ab002913ee351801489bb1a8400a44db867206b4147836c8597017c16544d981ee017481444d7811a3faa204c08f0811111631f855a860b1904182440b811e102a221c6750b5d0896033822484af023412b424f811a093a128c08d04a10d0e33c8342881f19dc26c440d8cea16ca200c67709b50ffe33b84dc87f719dc26b414380ca050a0a2c065028901fe031807e81430224050414180ca05021fcc63f0ab10e4e31f856086fb18fc2ae436b8c7e157a1a4c6750b610d1633a85ac868319e41a4431b8cf20d12166c6790681063e045818e831b022c0c642ab87ee0122152c6590ce50a460338fb284fb01d467e427180ea33d2136c07519e1095603a8d0484a7056c0e1413f80ca04fa124c28901a60dcc1594245a0961c1204ec08901b602720fbc7690e6d0716149805f035a3fbc80281938df61e8439a41878e721d4a0b1c0150d4e1bfa04fc0f1029204c204dc08b0d89012680380750092026c1188cd88137012411881930672061c04d804911b607140b1822900ea33ac33f86770cfa19e46708279013d07c60338311027d058e03a85011fae058a0e2c07519d633d433b867b0cfa341c1528fcb0c1e07120c9c04911b601d41188ce6830f08b402440ad805a0ec204dc67b0cfe026c1be804911b601d433e86750cf202b467a8e211b6e381c0fb837306722c8c58e8291030e39942e2860b163d061e02288db0cfe19f421e8b33030e08ac13c418781ca40ca056c049013619ec33f837d0462236c03a86770cea19e46738ceb0556337204dc04900ea061c04d8049045e236c03a86770cea19e46838ce70b360ce484a409b80920a6c33a809b087a17bc2b185eb0be209c446d90370cee06b40c98e071cae0fec7218e61051e018421083d1015a1b1c36587b10f421d543a384491a7e0f020c9c1ad00920a6c33a809b087a17bc2b1827111b640dc117807519ce092467c8cf11a0a0a3c20f8061070e0f4483b409b809201d404d8187845e33d204dc049013608bc1664181a17a092a04dc04911b609c4117807519ce0ce40f840498cee19ec33e81930092365c6c8912f010e06040c38fcb1b32))) (q (q (ReplayFast.packedGroup 6 0x93e1278c190a4a0aae7d183eb1f51093e1e983d907ae3eb42928faa8047018c0118fe71daa018c7f38edd00c63f9c1e78ed8818f05c401080170606047a011cc9117c20aac5b083c500c6009400b8023018e0f541ef81fb87563b1a063c02317d6025603180819daa0f24766402380c63b4464a806301620f1405e845b0e363a340128017075a3b7427a8525196e0c0c29380631d66031c0328ea5034a008400b802304b20d3c3a0811f1d5e051c0cb8095007a082c75c402380ce018c75d8ed10ad213d42928cb70a4e3acc063808100ca3a940d280231932180c2bc8edf0466208441a8295085e3ae40fd86c88047019c0318ebb1da215a434580c70102019475281a50176008c15382870c160ed412e8ebf049e094419f85d71d5e065c40443b58be201644108ffb166a0ed265bc06319f63b441e2868d1dba2d7c1e58eca8e3702c438d4c9d80c633ec67783c919d932660318c9889eb02f403284f499333b1476083d51d85325e851879e903f009400b863f075d0aae0318ed31db60f547704271817a018c0129141055609c21dac3b5103d22a644c888b073a22a2649c6ed1a7132466488b610646232c03188a70976324c5f58c959d960f2c76e4c9396c20c8c46588a7097632441e28025002e0eac1ec83cd1f3932465b083231196018c5f588a709763b447cc8c7b87c63e9260ccc1907ce0fa47d24c199f3e0fac7d04be180c62f8474a83c51e3e0f845f18f1a97e3128c3e94be1878a2f841e683d7004a005c1d58f1c97c3018c5f083c91d262fae1e28be3804a005c1d54be180c63a5a5cec4ff0f452e360a884870fb12d8628c8b9d06462d845c683c500c62d2c76b4bad8a7611125d5c6370c56126a5d3c29322692e765b083c5173a2e9c1f58b4b1f3d2e9e1e280bd016211647d04ba58d362bba5cec3d7078a0f6405e80b116c211647d5457d8e420bfa2bcc57d0c5615e25cac3c516952dde00683c296c32ddc1f483e716c23e925c9c14f1e192cd632f8b34972319143484b7786462ddc5c6c4c1096a22c25bbcb6100c63b425b1c1dd16592d861e983d1079e018c76e4b5f804a005c2dd83ac96bb00840c74b4f8e420be25a4cb491d1206647554b49833a06547434767802600143b3432f8b760fe2191c32f06462d245a780631db60f4c7d14b498646110443e8331065e02c403280630042005c3e6832d065207643f48f2f1d66052c0928f10865f0c8c2208331065e21f603183f290df018c76f856b1da1165e7f282b486472d3c191432f865e1f6c3e684b50fa5130e033806500c63aec79a814f1ec50cbe19784bd097221f2197c8a7098621e2191c32d00ce165c7c280651e960c8c19780b1066207647b9814f064221ba2cbc32300ca2d247a4832d06620cbc0328f4307ae02c40ec8f31019a056c0328f4300ce3cdc33380bd01623f547a786bd0ad2148422e85f10b2d2d261918487065e054c198832100ce3e04437c3090f950cbe03280631db63a9c2438ed28647019424c88b9065e2d745af886f16c21f641918b4896c302c403181470382076475a4b5f863a2d265a4884096bb0cb45ae46ef8af61bbc2be4b5d80ca126446088b910de2d745af87d906462d525afc0b100ca051c0e081d91e612d76032849910de22e4058833103b21f640e081531ee50cbe03284991182019c0318f851d7a3cdc0a987d9065e0c8c5adc86f16ab0d844204b4f817a019428a85130cb6119c24d4b4d84361b7409b4b4b817a02c422c4b4980ca018c1848ea6968f139c45548698e420bea3f4c87d0f9a070443447c78fd21f1a5a2c7db1683139c3e94b3580ce2cce29d857a8b5716a42d585748ebf069c3af4b2d850e1b22353c6a704292ca61a783429633077458bc29504292c4e02280d900fd2c4605a80b30bdd2c3e1c48408961b134c0c440f7835603dc09b4611851a086a306c60d0d061842582c1b1026d2bf65a084ed1669245e29588db1f81169621d85a50722102a416c34b10451fe63fc882d11ee045c4fa482d8226046c4a547f9922e265408a8a988f8f1f043e9811b0f8d1fa641687e9022e1fe2416c115022620b2579c0650282009c0604af18f4a1dc42a64aef8cf20d2c346466b8c8e19aa576c6630c752b3634e8fe2959314dc2a6449f88ce127a55cc39d0b22153253cc6450cd529d629d83f88f6711141fc80570f65298e331849694c3170c29c859e91930e941d3802e888f006c2234705811e0234382488f854e17f2433c6210f291ea63d487768e6b1cd40384845811e022c20047f78fee2114278888e908b13bc3fbc7fd09da1fda418c5bb0d191fae25f81171fe51f5e27884e511291f262b087248f871f0c3f587c902361f5a3f5c115022620c23e1c7c30fd6045c3fe4769884e1da241cc83914c2009c0a288c910ce2112530c4e509c21ff2464c08f0116119c1ff486786ce232241cc027027e0cac41c485583323c1241cc85510720d844334a59a02e04c20f9c1f303ea18ea524c085050a0ada202c427070e0f0c2028406947f10ac1c3856b078528e62b583c0946f0a4c0da907a938b16442c68bf0930b161c2c5858317d525f67d78f870ad63e92491cfc30cd9236e032849891b314dc2a9489991b221dc1cf889891b30e841cd887e91af13b460c48d38bfa1abc3d547598eb20eea463cef902a63b8a461c0e901b6) (ReplayFast.packedGroup 6 0x16e4300424f849e09a2454c1af161922462178a3890e7160c4e2443f8d3210fa351c0d50d451a8606986a08a13109c2844431836a10c2201c41f0805204e2c08812903f0b9440f47998b6e1e6242ac01d003e20d612880bf081520ce2b586a6904310f415080c0903f0d341664759a2a200040068758901314f42db84448fff033c35347db87020efa050c0df01411d9e12d82488d4f1d9c353461183c21842029c053024d1efe27084ef09da277a3dbc11b122212ec48d474191e223b425d88fe8387070c42a8f528ca7194c324864f198d16262c785890b2632ca38dc5810b1e16345f946ed97da26145f446d38dba04d20b2c1dd0526084a023c04701f2059409046b38c8a1edc34844038706104c20144d783da135a302c43909aa144a2f3c1e5044917962f280bf0bcd18061268278895b129c25684b318b5074e0e98acd03a1156e323853515e219b2294c5350b062e74336403b8ad62c5a011c0230076019429483d7079a2fac79f452980ca018c1e28ea507922f8c7504505881e420222cc6b30d210ed62eb8578875b13540c74323834a034c43a425590e61c2c52441c3833a0654781402397d6008c127803a804700ec0e183c9079e018c0118beb1d91008e01181c3029a00ec243825508b20c8c29388db0ffe0cc445f84bb076a139445b4323864622e42608331117d0c8e032849909e60c8c1d684b50976232a22cc0650fb21264279852708b109560a684870216019403181770fb2126427984590a161c6c5ae825488b31f6c19184c10fc509560318b490f81070e011810b078a019403181c304aa05dc5f187d31d960e6c3e7425580c600ec12a8ed7078e2fac7654255878a02f405880230076070c22c80f10162018c01080170a32149c46d8edb036610b424684850dc2156c3ff8505099a063c757819920563a320e1c0630076008c1e280b1028e05247598beb1d960f1c76b81c303b2149c46d8edb091a09520e1c1c3169512160d9848d026500ee5f58269007507ee15683748387073419287c6823b069406681c28077018c011811d1da20f1401d8025002e018c23d81fa8077018c0328ea3029a0ed401d871b1d1500ee03180651d4603c45ae8ead03561b4c01d43b580ca228c24c84f30a160c8c1d6c8a7098222c208ec063078a0eb47678ed107b62f8c763403b8076066408e43ad8046018c0328ea3075a0ed4758814902160ed403180651da205dc5f843b580c6019475185271da6121476843ad80c601947518ed1090a12a4257832311950dde2b4828701a61de41e1800d00262cb2155c06704fb197c2bd426d878a22a212ac8a3073622420e1c14f0dda01b20b8c6b500d9031e18385ce812b08fc23f40758b8e15b202cc6490cdd008e0e18065012a09541ec83d71e9a0f140118171012a01d45ca8255079a0f641eb826d101213cc46d8f9d1e4e3e541d680c700b214a40a78f7484db019c7c34255812a019c12a8f7f07d63e0a12ac09500ca09547a083eb1e8909560b8809504aa3e3c1f58f9084ab008c04a8b9500ea13cc1e2826d02a6053c78f8e491eda031c12a852884db0a1c04a80cf004606cc89a4255875a09a202cc42d00b206cc24687bf019e0a1c30788750d6a000c0364095972a008c03180951da20194752848d00ce3aec67d827d09e6181406388db078a3b741e585691d9622ec1d685790d1a14a430086950769025601184f30c0a031c46d83c500c6025440f83ad04da0f5412a868d0a521a541bb426d878a025440f806500c609b47518ed50d1a121434a86990555025603180950e0f0f541ef8ec6818f1a14063852e8c0b018c30243e58d3a1a341bc852e82e3018c0b883e50c0b3a5474b83d51d310f960b883e508b70f641eb8f2687cb3c7c1f58f2082e3008c0b881c30d0a13cc1e280bd0162031c297845882e3070c01181710d0209c41e280bd0162181422d43b5804613cc46d806500c60ddc7528edd091a0aaa1bbc02300ca018c24183d5117e230475b8ea906b22e343d28327063e1c84419879f10810aae45e8593117d09a61348f9907d63e6a134c3e118f505c61e28171103e32741278e4907c238ca127c3cd07b20f5c7ce417189e60f140b8852f1696070e03181c307ca093c60c8ece849f0f541eb8ed88387070c1558c188387018c7f38edc82e309c405e80b102e20dec0ec87070a55008e5b08be11922008c13483d307b20f5c1da8fab078a0f341eb880907b2093c03a8f9d075a1a3406380bb0162019c032837704663df47ba8f871e9a00dc066814f034a01b435a86bb204e141c0e1874105ae180c7d7856b16311d061a782730e823c240cb8f5c8a4b078436443b597c23244011826907ae0ed406383d900ce01947ba8f871e9a3e5427ac0cd029e069427a43b5878a0f341eb8809049e14941da4809903e38da292c3d707b20f3403a83c50d1a0eb47ce43b587ae0aae1ec83d31f5509a60118c191922008c155824f00ea0f1403380650a4e0ed47a08f7f1eda3924066814f034a3e941f18f99075a1a341348f8f09eb0a1c89a426986ee08cc7bd803700ce3dfc05d80b100da1ad435b90270a0209a416b86031f4e159c58c426983ba096413482031f161614146c28d211d0ed601183eb19220aac2938f6f00ca3d140d2814f019a019c5d38f82875b02f40588b5f08b50c0e43682ad115d)) (q (ReplayFast.packedGroup 6 0x248e4918ac88f23138c60544df8f22138c26f8c00923b30142748c568f232ffc2748c4c8f0f2a542718a8a8eef13bc4e14553836e154c3b7d07f17d116ce27084ed183516b62e4864d0d21157e16d879d0f21154e0db84cf89c213b42738c16863b045448e42fd8c3e188c2ba41b785fa327466b81b705fa0c744ff83f70b7627d42de898903fe14dc4ed84e913e630644e6839d0aa61dbc3bb855f0b660cfc2cf85b113ee17045f089a4863b326466b81b705fa16ec1fb838f19ce13c40ff8537181a302c2678b73063a2b5c16d8c7b18321e1c5d881231282044c17d87250ac216b446c854f067e167c1f183cb180a170474a82310af1133e19084ce99d71fe43cf4c9999ae0bf40db85bb0d06339c278838f181a19140ff85371f8a16445d88c9918f5339e2de8ce589e2291a66bc2fd19a72a2c2788990992313b44f542fd85fa13bc3c5c4ed13cd0bf627682fc8f0f1a0c64845218a421d2a17ecce519ba06dc27785bb07ee1e2c17e8ceb07ee16ec3c582fd13c607fc4f685bb13c614dc2de83f719a619443c389a30b3e18862e08be085fb16ec4f181ff0a6e279466b878705aa188417e854f05b6160c4d1832113d51e2e4f181ff07ee339c3c58ceb854a27aa3c5c9e303fe27b432284790f15339e66b87870c4211f446c4ce5836e13b42de8ce189de261a66ec4ed09de263a66cc4f90d2131be2768a8e98331a0c64c49a789ce269a541c5350c8e434a517c2d30c251f263e482fe93c313ac54b4855945e184a41aca830c2520b62338a628f7314ec3dac66118dd194629b82db0ca216c4392871f0ac213fc23988d88f1b03c4191478b8cde1e943b8872105fe0be423e87b48e2b07fc34bc7151f71196e33787a50ee21c8446c847d05fd18c6273899288230b4c20845318cbe125a1c7c4f11805098e27689e283d7191c60c41b78f1a18c413189db09d227cc34c865b03d6098c3c6863113b613a44f989ff1322262464e867913ea14dc0ff81b7105a0d2c34b89a513fa19447e28591139a0b4421f41b78f1a18c41318989132227d40ff89db09d227cc4ff8c9d0cf20fdc4dd81b713fa18f43dc885508160e3c1c8840f067a18ec32e8361134906de29b86990c8a3f142c881b71399098e3c6863118f61a6432d878d03d618c463d869909e230345458a47193a19e41fb8263181618f43dc8aef196e2154205838f0722103c19e863b0cba133e1b08ad684c7300c0ff85370c8a133c65b882d0f161c942d68262899f14dc34c8fc50b222ec40dbc451087e182429882a70b8206dc267859e8c6313b427789e1131e1a64318865b96ba20d4205463189de13b44f689e70cf20fdc4f1853719b227ac31e87b910aa102c1c783910cb6103c4ee833d08c2193c31d865d0cb2268c3188cd699b313bc27689e30c8a13bc276898703fe14dc4f0869919a61e1c2cf8fc50b821644304845113951e2e601878b15ad335e4f6833f13c932460e6852e8f1707fc2d8c2db05f1098e131859e8b471a4c304441b975a15e4113860c867f14e42e4859e84cb114430442638b821e9a0fac1b70a6107ae3c683f7047a07d40f5833f19ae098c4c889f91312276c4fa81ff0b461e1c3c586210b62236420d826484c713c463d8c9d148e2a2c6018c0b0a6e168c0ff87870f1618842d8854f04c616441538c9099af0cfc27684ef13d6279c1fb823d0f1a07d40f584ed09de278c2d1878709da13bc4c78cd385c60b5427784ed130e07fc7db847905fd332e21d80c0867f19e442a840b071e1ee419f840e90ab1a4c41ac433087618220fac029005620d20f5c85516ba102c0fa81ea992b278463d89db09d227ca63dc4eb09e230024f0c4ed09ce13bc4f0478d98f632541a78ccb13b613a43c689f299970d3c27584f10f1a300264ac34f09da139c27789e10f1b1e3431382cc98f70fdc11e8679069e1ee463d8c9d192a33064fe84f1181532de5b984f11375327660384f113f1325664a89db09d227cc34c878d0c7e27d429b85a30f0e188455c89cd193311442954c9589d613c46008c0d0f1a18fc60185a30f0e0b8c1ac85910592324621f8bb098f719e41a787b909da139c27789e113ce27b44f5878d0c8a189430f863f13c6168c3c382e30cde129424b89dc98df088c2bd44cf899e1e2a3c6c6990f19319e219840a9833160c3364bf38cbe15d238ac2db0e291e3633c878c8afb15f43374bf180462212441c02311052fae015801f024911a6234802e8e771cec3374be98d3214aa5f0c2230af12e5634e852b088217ea5aec39107120fe20fac1f503ce111251cc58716ba1ef651c87bc8cd7161c3354b8d8c6e18ac24b4b6181fe063a5afc58d0bf92d7632685c70d212d2e5a58c6e8cb7196c24b4b4b8b8e319a5a4c5c50b9231a259ac11b022e240258bc4ab09822f022bec57d0f492c3601782f308d618ea3dcc63d0f7114c634c85308d2f18f434b4af18b8631b2524c35b16ad28e61718358946f288c08d8c728c630b6c318878691eb045c08d88f48d6715a43594829804620a24ebc20b072527564eb858d13a9277e3228fc4938b082c2224985804621e246dc2a10c15232e0f6829f04ad22fe07d8126917712d425b84a117b922e62558946916f0a842f54181835a06022adc5830ab501d632680748d1f017c51b4253819a094a300c1b30d1d174621785d084d3) (ReplayFast.packedGroup 6 0x212c0984da7850a0ae2659c0ff028132866508c5f096e32ca2aec56716321c042ae859497371de41de8a13801a24c600986c88377284c5cd893103762722509cda7142606e44b64da7838206f4480437d87220ffc2078d0106f921a62db8da68c33017402f830a880717ec2018d648c2b045c434454f8c3218542a746198c3219b22cbc0cf0b2e01c26e0c0c108ab115403d83f29ad70b04169822d018217742bb4ce1869a0c12526cce1148d1a4632385c90d210e4631b840f07fe0e446954909949a242425b890494af294c52b84b91215293626284bf14992d4e4838d6a90cf17ec433854c95ef2d4c1b38af69b7b150c2bb4db985a21a6c68986130c1611141c984370a7a17bc58882a304760cac02583ed00fd36de235849a9b6b015c5c947ff850e1ffa1b4c0d706d136ce02d90e48d3f0394031869e9b5f023414f80c08a3f109c1c383ba84a7147c0d482529b5b03fc1d646e783661b9a1d1c381079211ec1d148b78b5222da6d5c0df086640ac00f84089b4f14f42214da3819e01c26d0c0670af1367608d879e9b3713146c646b38ad61aca445c89709ce13a44454d9989ce225a453cbab0555225e44b84ed114d365e03380650cc21e0e68b8639062905961a7878282c707740b181649b2b16fc4eb4269869e09a2103c5bf040d364e02e90408eb7069c3ad4c93819a324a3dbc1150f6d36462eb840a9b1f03a48644d8d82263fca6c5c29d1bb120d641a86089b13022c04783fe9717093c7658b8b1db9361609e8baa9b0704f424d4b7d8bbe18325bac62d0c5e04222a9c55316ea13b45be489589c213b444a4d058726111429f83aa8ae715cc31d4bb7843e17ba2a0cd0509ce13b45db42078a82081c2224d7f80aa0492495d0870091194e329892a9af7177c2ba4bd397a6129425d8b6a9af3142c094455389c2154a1a3c08b011a0d1a6bbcb110c192e4e0478b9295db119c5764c8d85320a742214c7981fe04fa609cc79182632325c9c389005d052e0a58f1117263a5a078c0f10265052e0a58ea502aa3cba0a5c14902963aca657d14100912f167ba8edd1f2a3d343398f8697170f2c7684b21810e10ac3c64ac5958a2c82176c2ed05de00ba49cc939126a13145e24939897e12dc49c4b799f1a0ce47ae44598c8a1162590cb2106ce2b3a58bcb7909d22e6a497cb8b125d12d625a8d77162d31de5a18a6b154112d65fd8c77096a32ba6bbc4bb096e2f9a6b8cb8709c22e5a3acc0610eb12c5658a8367158d2b161b0835b158935b605a81d8938b14f42dc89c4991707840c0492b8c8e322a45dc66d06b222ea3dec7bd1721249e6b68927097a128c4954d6d96f62da42588928925f24bc5c24b8b971612945c584bf1255249e49384a716d530f61d883f08f2717143c94bdd856209525ecc4b3129d2e2e5bd84b3125124f66b6893d097a129c5ee492f9716129c4974a4b8976131c4a349079496129425f89069497292c259890497972f2c25d84a517b12f2e5e584af18892f4e5b484af16f52f0e5e184bb094a2f4a5e1cc3d095e2f0a6b6cc4912a212c45e7493d927a128c4af4d6b94a62954253890a9acf04fc24d4ab98a6e2ae2647c6450c92323a559c5830b1a2aca40bc023102d359629b859e8b0b161466144638c9e118a6aec45107e5304e1fe8c12969f07fc5a74c518b8a234c53c4bbf87422efa54ac5b31529235e05a85168f23235c270879091af235c6284bbf873e2efa690c4c51295308e2748ad694fb164453e454f9846153a2a3c5471a4135660ff847688c71c8c23184fd091e04ac18a48d98b1a1ef466b47a98f5223626aac661044615162a2857a9aa313a46064255850a09522afc64b0abd196e252869688ef196c23b84790f91352e16984550c19307625f84a512a91d8e2768c1c85f70bec3b1848e9a8f14dc2d046e38e421b8a69fc4e9180534de106837c9a6b171463d4d3191920fe22fec2ad0bf934be1d3837c9a5710e42054d2989d22ff2692c53b17e5348610e857a9a3b07e468cc53b06f9345e330857a9a2716ec5d64d0f8b760e4a683c5c50bf5137e025823a899f133c26f485d8c7e14ec42e4d05976213a45e24be589e616b25eac4b7097612fc49c4b9d8c8e14e45ce866a962f31742608bd0956f317426289529177191c55b47cd80461f32254cbd511762c5c2544bd59a0a2f545f24d05987e316c2578bc497ab129425d8bd497cb2f942518c7c895331242548bce9617191432586471615340621c8cf099fb14e42e185a099f315ec2ba82210bd50c6e045808d063533d614c825099e30e242054ce78c8a3fca66bc5c517212dce5b9840a90af14e42e48856993b1984111853b0aed326627e8b9098f7234c1ac4c4f8b8e161c2fd4c4d87220fe2612c1ff0b1a2d3e3228b4e8ec71c843b14b4f86b218667e287a50c322d3a611c6170f51306e117857898330b6c7f94c17933613c45484a758a8208142224a118b7629d23e4c7c911b127ae60b89eb09d2284260bc4f109d6308a506ca0d151f13a427589e2941b30742788a0c951b2a3461284f114252a3627484eb13d9264e5478a8d09e2264a547c4e909d6263a4caca8f09e226525b9c5bb16b9168e2dd85a295bf138c4ed476f95ae138c56f455389c62dca0dbc1b70ede154a600cc4f09c6301254acc5309c630322a9c553036e137a545c2eb0681))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114e71e83c91c9d0e8e0278e3d008203c423d8bc10c3e18940b6849a86bf0f8471e4253852a0a1c717404181e20d7c2658041028e093c03986b70d76140c288804f1c7a393c23d8253074506661eb8b9e808318fc01a8041182d03c60cc80f084a713a4264419980fa042e1f884530ed503c603e83c5028e013c681803500e603c435a90211cbe147c72740f180fa042c0788177078a051c027803500e61aec28382530332367c01a83c500e61adc36a80f30db5094e6d68dbf1a66067473d82531b7d03c630f862501e205ac24d40978d86025a155c63f0c7a1904155435f809e340a078c63d009e18fc320847916f631246208a930a9e00fc03e83c5028e340c039831f02d61ad456e8d810dae0d7c07841578c7a19040ab47d7912a1f5c3fe487b80fa3572328c6810d0e182a265c63f0751055e551863d1892046c504404f809e27ac0ab85410c7e12ec2c884c118a9055e027815707aa0f7c5f9415782ae229402789eb0ca222cc31f86810d0e132c23d8bc710f6160c4888bc9159614bc62b877a9597115c22786810d0e30f2265cbf3116618fc30f86270d121a0434386250936125c09d84cb12221dec29383a905820cac6bd8db10c16385c15182a11bd60b342b483731595055e02789eb18b624e4452804f13d6316c3e186510c8224440ab847b126a2a1c08989cc922322cc34086870a56215429986130a1e37620abc8a5009e27ac62d87c30ca218fc1d48911097e055c5e38db10b0631ac5e44911809e27ac62d863d0c82244449a811b0e8131ae45986230c3e1a043438df31ad6182a62dc63f09762e124f5c63f13d60f541ef8b9e987b37cc61e80c098af177c61ec2c10c15305e1d48cec97e718fc5cfc3a91c6527ae31e8479179d19464f584790c7e18f432849eb8c7e11e44f585910b2631825c2c4c70b22252a4f5c63f12f32f1c2c68bcc8ca3318c639858f179d013e45288b30c7e18f4320804f037a1f0c0eb89eb15f219444bc4af98c7e18f441c49eb916606f43e181d70c7a1cb44f54aa98a1e245a0ebc63f155212fc57c872d03ae25bc584c58712e12be625f84b712ce160c4b24aa98c7e28643968aa70b06348462a4aa798ae13144a646518ca22abc2c08aba941b18f43208a9f12a2044c4fe4967896e12fc4b3496993fa045c4cd41d7943216342c181d68f8719043e1491d896e12fc4b4483998c631cc2c08c6a8ca318fc31e8979022e25fc2c0897283af12fc4bb41bd916618fc311861f0c4a15d42bd849b092e088c151843d027e132c00d802b018201ec61e404f8c46187c0de804f044215ea027c8a5037a18f402781d708f231aa0ebc8b3016e0c7c0eb865108f22862328c0b700fa18fc340863d0d0e190439682c11942182c15185db047607e448e84b7154e32ac3288ca883af18fc31e8ae516122bec25b858d15f21cb4583404f914a06f44598a0d0dd62aa405980b700fa042c31386890d021a1c41c872d0582182c15082a3059a08ec19581d702ee1d4c0278198955318f423c89fc8dd718fc31e86410dd5283605b88b30c7e187c31285830b0e283425b849b02762aa43968aff19760cac57bc361173d2aa631f86270d121a043438ca30582182c15082cd15ee329a506c0b70c7e28643968d3f18a906f64528a0d0379286631f8a191447161c2c68c5e943318fc507cc610b0631a2506c07d138e22cc30f862509360fcc09d84cb1b823f041958a0d0b1a286450784b713f528663208a19096e046c5544a1995ce2e0c1b08c74941b18fc50649c78c3e189424b843507e506f631f863d0c8206f4375cc6305572abc08d8a18837b22940de807d1166188c30f863d0c4a126c24b83f3027610d45f984cb1b820aaa265c6270d121baa0dec8a5116606f426548b38c3e1894032849a85570aac41cc63d0c8220e42c08c7302362aea41cc63d0c8231ac08d8ab4899701f430f86270d12189424d849707e604ec21a84cb0dd70d1c41c44cb9b8217b2155ca1f0b02288a0dec63d0c820aac0de8c16855718f432082ab0996046c1958a8489970cac4e342ab8c7a0cac5c241bd914a189430f807d07e610dc31184970556051c1e2863d06e21bac23c89fd099622cc08c851101823f0435d80c318b601b40de8cda914b18f445284791891229623c863f188216342c88c4717822294451872d1a5230fa396c6810d0e1cb26fccd8b0c111cb6228843f0e5a1e6a6fbc4bf12ad25e631e864112f2045c55a4df38bbe363a6bdc6230c3e1a042978d7b0ef5114e06f80d907e5072e3408453039614ca48ac641122a23cc08d89469be3198418a4def8b72150c2214b5d96ba102a0f9c1f304a137a60ff854e9bcf30744a44de5841616fc2224d8b887a362a6efc5bb0c11375606785f91b4d1b2e1b982890d95361e6ea8d38995f19dc34644f789ee2e42215c4e313b9060619c842b0b36060458e81bf12493226657838900912ea604682a11b1d2c6e6448979094e31aa10cc29304311b362b482930d992b2e5d48b1b06ce2b2a419c42f1065344615082569a1b0e742a640e98a5603a429741998332361c0ce8d0c833306640ca8d108de717ac37985ec832f3be478781971e21376e6ed815b029e3cea6edce9f02a23b0a6eacfe50565373e2b486a69b8f10cc6784dc387ee0fea122c1df04b6091217ac02d00560bd41c6484b834a) (ReplayFast.packedGroup 6 0xf7c11b847a8a033bf42fa890488f73ba423d855c84370ce40c4400f83620174184850120f642bc85c800f04351406004800b169903de141829b1dd60784184821b0dba03da15ac997038d080e7798efd018602d405980af04063a1407280e101c63bdc7738eef0bf20a1412d82b50e3a15643ea8ef88407077c0fc8ef31dfa158c06180b5006e0f6403887690d6a1adc77a8dcb13661404777825b048e080c2cc8cf108f526ce0758ef70272039c77380c3010a0a3c02d81a70c1d265e0a3814f027e3b8a4c0c15b1fa924e62cc8256826708dc77440118022004c09986dd0429247e3a4874b1fbe402c099800f0429038e03180e30181154619a818c815705ac0558ef70273108477940ab827604e405580e50aa102ae0328147060e3be40b68e8506223bac77980a7015610741eb8427085e3bd477f808f01820a8477681e1042640547ea487186223baa1c6c38d10e124561888ee2922715a477e4911806e1da22eac42d0baa3bea486c00f042524262438ef892071cd477d451d81a201c20b4c7f701c2018c481800d00260e1c77a89090a3a10ec0b485691dd60a8c060416981c20f3c03184210782120424384831dc63bec0b48cb315e6362c77282a31dde06b477580d71659240e48189099dfe0da4482490381c20f3c210851d077a0eec2b48481090e120c7758ee31df60a8c0b4843d15e514763fb80e100c61d2c805890320ea1d5c1e78421087a3bec28e8449120b08e4777444981ae17e4224490381820a0c15082a31dda3bac0f0856904291d561b48efc879f0f3c77c452184b60ad21e5c5651de211ec1e5885b0a421652202c5650b36101439ac4831df11c4e02f86d10d92061c00984068a4b0214292469f8ad610bc83a90b9077a004c01d45f781ae0a541e988328bab109c2108ef51dee023c34f45d38002002c39a45d19dc6231c89a43698aca0f442fb80d7084217441de907506d117462fb80d707a210842e883698eae0da22e8c013000e17dc14580d70baa0ad412c856507a2108435c90b900e208547428eeb04563ba412d8eed09ae16642e885d30eaa0da22eac56507a20a2c2fb80d708421c5c389871d20ea174c2ac885b078217442ea844906fe0e1c27c85991dea34ac77d48e79dde0a2c06b83d310663bac1148eef07a617dc21080d71dd200dc03886bf0ab20da61b484e90891239677c83d51df9238e0b688bb9d0a22ce1eb8ef8914b00ec779489592722f5426384c1129121de25f84c518a9078e2de82c903c5218e5248ba0905f2e041ad8b3c9057054c0ac815b1e15204e4848a5690070c744a948019002200c4c481171301200e08981151451200648288e30236240a3fec14f02691ede6ee8d691ba61edc69e47d58842148c1e784488fa33a043e1ce4f0ad637ea3dbc48700811e3602880778c7e01da093c055024d02b631f801d01591d363a685670ad2394a3a6cdfd0aca37b23a0c5d71b7912f647c89f7022e265a18ecb35063a2672258c4b113de12f44e744b18962129c4e646f795d22d0c1ab8b868db713b45d946d58f660ea2317c023130a13b443b455b89de13c460245518e9a05da1fec7fd0116129425b88011af2200a0e1c243011e0224046808b01263c1c78083fd02fe218a0cbc1c3032d14a61068d1282fb18bc31c857482f705ec0be8ac28a2316ec6dc44c9846215ea23dcee90a963bc223cc0b9016e17ac15285ee88e306341ff446588ca139427089b088cb26cc2778b3a872f023404786f6842f09341a7826904fe037481541e386a6082413c41c987422b220dec90d123e046c47341a18d021a1c30941198b0625da088c3d31c9d043e5598aab0b0e2ab2086c1dd03c60be2078c64b214616c2027c06f216a0722020c0410f86013c30f86410c4a1f1c0788479021e132450684c7098a043408989cd13e606f439689f713fe27ec2e387bd09e6125a086ca0d060e19043e3863f0ff21f0c417899110562a1c54b8111021a06f454d8aa11176191c29a87a50f561dc42bf872d153a171c40980750ab615bc1c08162821f010407886410c7e1fe4027863d08e2043c489847b0a21043e020804f01e211c408d810f09d62522087c041009e03c4238847908ca046c0de893504461f543e88a0d021e046418386410c7e1fe42a781fd0ac618fc30f85451bf6085c37c84dd072e38f41d78051034234ca232c041009e03c4238811b0faa1f44506810f023219043e3863f0ff21f0c4a686470a6a19b43d287710a52253c409855b05ee07f43ce84e5070a119400a452992823434396893488e3190431f87f90c7a23c447f874111ca11ec23881bd11f214d4323866d0a521e9417b87710aa111e602080f10c8218fc3fc863d08f211c426486d5023623fc3a088e70c960b6c0de852911f11b56264847b0c8218fc3fc863d11ca144628887b68d871a0455480c08a23190431e891b037a156c48c44c98c7a190425f8117022a266a23cc0410c82013c3138689099211e44898a69029a360463c83431542140e1b38a72899323c40a689a50c4e1a246c08c79068627fc1b389b088f30104089815687470ea471e415789e22502078c641122a055c25f89ef02262a4a03bc38907610106195804f008203c403b83a30c7e0ebc1c48147047205d4118816d1c9e397c7158dbf1bf636040438427050e1e321d1c04f0746)) (q (ReplayFast.packedGroup 6 0x3baa125c7d505223bb40428db281ab035477142139b46001410940d581aa1ca2115c5d30b9d086e36e861083c308b47754185918e3f520c1c6e921720784081c3090425031e77980c703063bfc1518eeb05423bb40f087d50206244c10a4103818e060c77f82a31dd6017c07f8ee505423bb419c81e1053a3bbc38e8103017e020c3ea80ef00561be485c9093204a41ec1258189084e166410d418384561be406381851dde0a6c7758299030508ae07f8ee5018e061477782991dda0ce414d8eeb03c2040c05f87d501de00ac8499025049606242cc859b043713348408ef4830b3bcc0c28e8500b603fc77280c70e3a040c05980830faa10bc15b903b04360dc41b983b71dcd086e38e847b1df9061607f8ee5018e0614775829f1dda0ce40b48ee706e61c74122822b1dd106be38e856b16c604ca0c2c63500be1c7408180ff1dca020c3ea82b72076061474281691dce1a842fa8efc830b040c02f80ff1dca020c3ea907b1de622cc34f41839dda0784452410381fe06b47724101879e20cc74240c7830a3bac02f80ff1dca020c08087d501de00a40d680c7080a060c8178103083a10f421d86d11de63bec77a818709a622a41c383390862101a081c183205e031c20280ff1dca06b40c28eeb0106040c08087d50052342c684821b0ac63bcc24a8eed035e10e42cc85a91df63bd421684d30e2512560d687d501de00ac0f083390a4a0a340c484270df2133477a9093210216641254439835e169c2d4863b07fe125210dc027004203040c1902f018e101407f8ee5035a06147758103020203bc0158029087214142688ef50d4a06bc7ee8eed099a086a268c0c70a0a3bcc20280ff1dca020c3ea81ad030a3bac02f81010206009c01080c108721b440c38183205e03bc01483870a3606bc776833909a2062228dc05f1a1634242cc8407099a125431d85a70a35125624a85168a0b031c20280ff1dca020c3ea81ad030a3bac02f802b0202040c0138021018210e43688187030640bc07780291df6141477a84d311520ce477681af0b32240a282cee50a0a1a9602f85990b52146e6458eec8873146c21c8efa8a37342c6848ef308423bdc28d84271de9146e2f684570b4a18ec24a85148307031c20280ff1dca06b40c28eeb00be020c3ea81830272040406380ff1dca06b404187d5030a3bac02f84050306009c010841d018210e477d87190dfa00a477b88c30d8a3b9c7778373057217c477984271dea17b42b1828d1dda16a40d74439885a3bca202c021004e030c06880c1086e3bda063c0ff1dca06147758021004e3bfc06380c301a2030477b843508663bcc77d8ef509a61cd420244318b3206bc7764405947e146c21840c79dfe03fc77281ad030a3bac02f80830faa18d483d9075018e1204779856b12620f0a063c6351de60614775856b00be03fc77280830faa06b483d86b920ea031c0a1814702da238c37a8e84818f0614775856b01fe3b9404187d5035a031a0d7c257165209420c2c3111de634246858103020200a411285711dfe158c07f8ee50faa290c1188e85030a1a940d78efb087210d477a8ef71222239a0c2c42f01de00a40688ef7086610d477a8efb1dfa0e1c26983d9077a10143a28eed204a06144548407066a24e2352cd091a1615c41188e851dfe10bc2b180830d49290e6848d0b0206040401482250ae23bfc01080270182290c74281c501ca3bda521c027004203040618d091a16040c0808029044a15c477f842f0ac603fc77280830faa290c352c8b30d49290e01380210182068c77388c31bb2239a514cef7118603947738e85029e0f647ea47d58faa08b41448eee92233bcc11282270ac6306c7748e8512223bf22b9c1371fc2147a2b8c5710ae5240e20383871de51f561498eea8c6b10bc77945f38ac618d477942219dd60774779803b0e02297c5148903028e088477b8ef901a23bac77981dd00761c042ac81691dce1f542f98efc945310bc2b588e50781283614e90c8941303340ad806e93d717042bc49b38e02409c52f86b5077a001c039445f810a096c7fd42219df2039421a8ef302d23b9c0318efd0fee0f5406082391dde034c11082a305423bac77681a706e615a414686fd2172141c38b81c71b4e14642f8845e84433bf47798eff0aca3bbc03180e50fee030414189b31b5e08ac1108eed04ee3ba412d8a4293673bf47798eff0aca10bc0b48ee71dde034c7758579173624ec0d2816d1dc51d56805861081ab05a406a8ee68d6f0f9c77c40d582a23be2068c0d101aa1ada37ac06f000e0ef2366c3090ad20f6424686cd00261bd2394c8c71d091c7606980cf0d6f3b9c0b48e8488f70a2c23d451b8a361d22303c48d078115761168eee8a033a141b98289019a08a477480371b0e096412d8eed03da0a441288ef30ac616a43b48ef488f717d415c43cb81ce181a117cef107020f2a0e2c22f0eaa3bba0b4c2311df211ec7758efd0fee038403185011de20f7c0b48ef7086e3bcc1c081c51dda0a843b286071df63b8c21683090d9907167758efd1de615a40b48ef70a023bc41ef80e102ea15741468ee30e02297c3ed84810906050c6598efb060e3b9439483710389157618482cb0e02297c24387da82d305a477e447b88f614060ba8ef91dfa024477b816982d23bca23dcefd1dd63bfc77885011df2) (ReplayFast.packedGroup 6 0xc03941078e3a3bbc066837b1dcd0416742871d1dde029c007829d05360a6477f8eeb1dda159c146870114be3bcc1ec8891136612040a38141118d040606180d11dee1fdc38e8eef141a3bfc0608ef3086603bc1c38ef481ef016c14885e71dda3ba4042828f006e40c2077c3d910b5031e0758a0c80773b9c742814f0076029c054806701372e9c775403b8fee00ec14e86c480773b9c7428eef029e029c05484f51dd60dcc06383070076146442581c71df2000c37886b91de6116c504403b860e3b9c1b98e85007602a420e8d0b1a121454289809b0902198c2668467113a3b943fe81ef0db21b7c81281f70312136c19a8eed04ae169c1868aec818f3a1401d814f0a023bf204dc6051dea109c779403b854613d4775400f80563bcc01d8ee5001e10742168427020a3bea007c03b1dca031c77187d501de008401381091df6071400781011dfe05e421e80c101ee3bdc461809b01ca3b9c7778e85029e0c8a07bc00f02123bec0be81c501ee3bac77980c71dc61f540838ee7034a038e48980e2820f003c0808eff02f2042477d817d038a03dc7758ef3018e3b8c02e87d50042009c0b48d8b079e3a14777901f020e1d2c52f900b0d7e084c0968fd4820f3bcc1e781011dfe042477d81c5087a00ec772802b0a3e04160d78ef48203003c0848efb004200ec77281051dde026c77b8ef301ee3bac2b5817d038a031c77187d501c6069477381690201041677980f71dd615ac0848efb001e05f40e280c71dc61f54010802701c6069477381690eca3a142fb8ef6801f071407b8eeb1de6031c77187d5020e04140078efe820f02fc0e280f71dd63bcc0638ee301de028c068871d1dee3bbc1db829d053204dc77f8eed0dbe15ac3aa4105838a03dc77580c71dc61f5407782a11dda06c41848296801f15ac00740f782123bec082829f1dda0a8c77f80850faa0a6c777871d018e3b8c02e81b10da2061c083907b175e02fc07780f71dce326c33d82311d09041e01d8ee51de6133426a85091de903de0638ee31de624240b48e85020a0a6c777871d018e3b8c0d8829f1dda02143ea80f6820b042477d803b1dca041c08280c71dc61f5407780291a1634240be81c503563bfc2b88179044a0c1c0d890ae835706ac0d98e851de608b447341c59de6031c4848ee28367071477941af89aa10220d5c1091df605f477980c71dc600840138ef70eca10d477380c1034a0394742814f1212042477d803b1dca3bcc0638ee30faa03bc43a8759010e0f3477a8ef109aa3f1a0bec021004e030c06880c1086a3bda084c1ab1de603bc0638ee30dce1b8452f81091dd606cc24687d5045a05f477783bb0e3a003485741ab82123bac0638ee303663bcc24687d5060e08b4777871d046208a40be8e851dd200dc03886bf049636cc52f856316ed05f611888ba821304247778ef303563bfc2b5817d1de6031c77180ef05323bb4184821b0dcd05f60638ee302fa3bcc0d58eff0ad6031c77181b3091a1f5407141ab82123bbc0638ee303663bcc24687d501de0a742028b6502f300ec772802b005202140438eed02f23bd2084c0c71dc606cc779848d02123a140b48ee706ee3bf20c1c56b01c5042638e80c71dc606cc779848d00763b943ea802b0052038c2b58eff021202140438eed1dea0a840bcc43b0b52095c0c590808213031c77187d503663bcc24680f781de231c43a40e38ef2284c1e1403b81ee00ec77f81091dd6031c77181ab01063bcc3ea80ef0042009c14e840502f2030407180e701d63a147738ef7029e10841848d9282f300ec77f80c71dc606ac0418ef300ba1f5420e843b087a10dc3688ef51df63bdc52f8387091a0f3c1dd40f7818e3b8c0848eeb06123bbc07b81091dd63bcc0638ee30042009c0bc841d0842175406088c31d0a19cc77341799dde1c7421c40f78e3a00ec77f81091dd6031c0bc8b751dc606ac77987d501de02fc1508eed06120ce40c18439031210b42668efb1b6e145a01dc1091dd6031c771803b1dde1c741848430807700ec77981091dd615ac0638ee305323bb448480f680773bcc0848eeb0ad6031c771803b02fb0c240be403b9de610bc0848eeb0ad6031c77181ab010601743ea82b70da2402c52f843108f63bbc0d7803b1d0a004c00283c3025e40c223dc0c71dc604247758ef3085e06ac3ea808300ba0adc805856b04662c6477444319de610bc0638ee303561f5404181091dd615ac2e7417d9de6031c77180ef0042009c06180d101823bdc21a84331df6180477a41099de6031c77180ef0042009c014817d0212030c068871d1dee3bbc14d9153141a1b1411284331dfe3bec1838ef51dfa1594300410982f205f408480c71dc606ac0418ef30faa10c477f82311dfa3a142b290968863020c0638ee303561f540bc817d02123bcc077802905460894183843082133bcc0638021004e00a420e842f085a3bfc77d82a3044a0304177810908de11ac46b417d82fa3bf221ccef3018e3b8c04181ab01de1f54218c909215d05f60bc8ef3018e3b8c010802702fa0a8c2028431083a10840608ef7118628a407580e51dce1ad47778e850dae13640a783070a0110c6063817902fa0a8c2028563018e3b8c0d580831de61f5411890971d0905f65ba817d0aea18dc084440784623baa1dbc0c71dc6009c07591530612))) (q (q (ReplayFast.packedGroup 6 0xeb439886d70a0e0cd477d867b056a13e41b74007800e3bac009806f1de2003c0428eed03da021c77a8003016236d47748009060e001477181b10186039474288c7014d02ae0728e850153000c06186b700e1029e09890171a7101be009800900020c1c0028ee30362000c06180e51d0a029c77780eb01ce3bdc77383dd029e296403740a78026020c7728009060e001477181b100060394742800f014e230c773814f02621b7c0fb80f6814f0a9c18380051dc6000c06180e51d0a11041ee80ed014e1b5c098814701521af435f903b0ab23bf42fc8449057214641b881d4815303940088e84814f039474286b50021004e18380051dc606c400180c301ca3a1402d860f20f61ad45d780a50026004477840a5800a3b8c00180c301ca3a1402d800f1dee230c0758ee71dde13643ad85511dc9004e0028ee3036203947428003018602c4057800f1a163424186831300263ba401b86b71b65004e0f2838c800f001477181b10006030c0728e85174e0354002c00503c23bcc0039021000600140758ef7015212040728e8507a6108448983c0800f1ad4001800501ce3b9c0758ef7018603947428ef907ce2602002cef31dde029c77582870152120400286b52042409c4728913042a004c1df400581ca3a1400180c3001e001409f814711c63f52002c0e51d0a3bbc0538eeb0152120400180c3016202bc0078d0b1a120c1c33180071df6124c77c83d7014a01c47ea8ee9007200140f4838d1de1001e14380e51d0a000c21680ab03523b9c46183cf018e084c00387390e0102ae00180c301c5029e00781f11de6051c00180c301ca3a1405386b511663f52053c0a9028e3bbc240800301860394742800f204218cc471822901da147c77c8ee91dea34e4053856307821f6c2178ef11dfe371c10185a91dd902a6007814510e23bcc48980a91dde0a1c0728e851de6003c0a281410156000c06188e30d4d02a6779800f028a0504055830701523bac489800301860394742829301ce3b9c0d380eb1dee0f4c11540a9801e0c440a2400380063bca008c03907ba1472002c00f028e0c3c09f4003801e00440548003000a12040a080ab028900460688eeb1226004414380e51d0a1c7445986a6800b000c0328101084e001477a41018022034477582870e3a038a002c1011dee03947429049116600440688eeb050e0394742871d10663bfc77e82a10ad23bb41468701204e297c35a83bf000e368a001c01101a23bac0728e851dc600142b18efd07b2242418482190dfa409c7ef86b5160a000c6d140059dc600440688eeb050e0394742871d00b6041477f856b085e060c3c486c90b9e183c002812f02e1041677181011dee00440688eeb050e0394742871d1dfa15a41ec87890ffe1aac3548ef51df600ec0828eed051a409c35a8184820b2ea42d480251a55040600880d11dd60a1c0728e850e3a0f4c21089130d4d034600882a701ca3a1408082a31dfe034477b88e71de50346080829f1dda0a8c77f80110e3a03947428efd0bea08a477486e501a216642cd87171dea1ae46e3875d1de1040603381011dee412477a8ef302023bdc03381051df610d43fb80c0820b040477b80671dfa00440728e850fee030421b8eff0aca0a2c0da86aa8203019c00880e51d0a3bf43fb83e90182040477983691dfe041c21e843b044a3bec77a8307036a245424685730a3e000c52f86bf018d040677e8ef30ac610740728e8507d200442fc871d06d23bfc21e843b0bc23bec77a910f0e9641d452f903b0eae1afc22486a31faa1464773814703b20dc46ea82bb1dda096426b40d1850a1482008c0111ddd031e1e9851c8023004477e4069932e3b9a008c1e1002215a4779401180d2039474280671dd601940088293014501a60f080c71dfe1fdc0728e85052a01a406081051de610bc0684069852a039474280bf083a01a477980d187b21a9a034c0e51d0a003c008810100d21d2c0a3900b0df604fa063c7f701ca3a14063829d1dee0304068841d087610f47798ef51df6443c04390750ed200dc77482270d1e3baa072c0e5120903de07b818c81cb042477b80e50fee05a477380631de604b409a8eff086e030415182a11dd63bb414690b90e2e1d9c09941359de6042477b8efd0bea08dc774822f01220fb41188220825b039477e87f700c615a42b28eeb1dfe0a8c8644109880e3bf40848ef3050e10841e8856908921d5c83a90b90dfd04260b48ee70a463be2083ceff08763bd421e8efb079e0e1c04381db00c2034420e821103ca07b47748eed050a096c0da845f056e41ec12a85f90e1641d412383bb077a16742458489066e1dca07bc3350ebd029e1148ee90d7a40ec00780f71dc60c4431980a7034e3b9a07bc6b504523ba435e903b0dae06c40538307026a121c77940a7818602cc07b829102723bb446187671dcd029601b80c300e1028e77181b10ba101ce29e836a80d30334773816b0fee1c7477780d11dee01a40828ef307b2030c0328a0d1dfe159436280cd1dce0f2c0078141027e041c6b68663092e3f0431b8575127500467798ee31212231c77187f70e3a3bbc0688ef700d2041477983d9014e028c05280731df61b140338eeb0ad2004448f83bc80e7231c7718069020a3bcc1ec80a700e6040430380670ad23baa039c3d90e92297c7ef86bf090a) (ReplayFast.packedGroup 6 0x24044ff84bf144d039e277828a81b70c7440189ff02262a82069c06106b6030a068c95109de23fa061c351045e154a041cb6d0b222e3a02ec2071a61002e02e831f00150186117834f08c901761a7822f06a60d4412c886100ba020c4d68abd14de290459182db0c960182041c083013f2b04272899e81070d8453d8b67136e0b6c32580831fe5017602e835700ba02661ad8af509ca26aa041c11b0ded017602e8ad1159e2684533864505ba01867f9811b162901761b38d70807f3fa4093400b82fe09fc1178353069e1a1412c812304ae143c0c8800b00ba3c3c78f808300c200fc29981971e2236ac137827504e61db40d18f231e2e3c4c78c8f1d084e0e1c14281df0086034c0bd8254807f01841a781911e1e01941a886890cfe1a2c12c90ab0a4e074c7ed87751e4a030c0738e970002108478c8033035a0a2401f8099013e3c8a02ec34f06a60d44068400b869e08bc12b81910a1e0d4c091817f04fe0d44344867f0d0a1a2c12c800b0a66074c06180e101b6039c02e80d181a20d6c0798113042503ce2728a7e81a3066c101890e80bb3c3c7868f191e4a3a5c00081ad00ba0a24019803f1e46027c04c84211e3d027e20c8b0f1e3900fe20b828e80170d3c117819106a6048c24083510d163f2c0cb80891b5609bc13a82730eda037c12180c10506002c1518349007e3c447878f0d1e523c4c7918f1700ba077c0c0403f807e06547b88f671eee0ce42cd819b124900fe7a98f2d1eb63d647af81491641002e068800b1ea63cb47ab809f1ea9002e041819501e63cbc7b88f611ed63d8c02e8383007e002a068cf111e1e3c4c78b80d11e31090e091806300ce1f1c07b419b82260454539417f851a09fc1178353069e0d440c88243033605fc272896282ff06e40898b9702fe048c787419b8486066c1a7822f03220a3413f83531ea605fc4b1811302463c42121c22f069e090c13f428f883e02620cdc27f045e0d3c345867f0d120d4c14681d301b6066a121c4e516a1066e0c88123048600040cd8f0e851b09fc117835309ca2a9213fc34f045e0d44147828d04fd0a3e1478a0a852b27642c88a1a852703a464f428f89c227fa146c35b08c90a2e2728c52850f2b7c4f8427f937e13844dd42578d1219fc342868b01d2074c297424b93fe13b44f64245848a25a408a8113153d09164a888ff0236246a117c34f045e35e43a9850b0931090e0898802845f2a341a8834f045e13ac27784f116fe0d6c597422f845e26d41ad89c0845f13a44dc84e904570d6c4d7422189de18c210dc9e113210866277894c842b32b425c8c728427046c4944203840626c408b88e88407046c089892083e3008c3f441ef8416343a0f6cc6503d313bc50d41e78c96191457541e586360bc20a2c64d0289040e149810281d7193c66c400981d600220f0ca1915f1076e32f8544838f10ec45b41a98cce06a20e2c5b70e2106ce2ee8d90835f033c3b441ab8cee2bb20d4c6450ca50696099893c831312dc60e4185975e42e44868746830716a4633417d889a16ec2ee841a82f318fc418417191a619b20b5c43d0bd505a60b48cc30b9233220b4c5c50b8e32fa0b1ccc7199e170c66641458a7217242b7413f850209dc1a78d108273312c25f8960826f10341a28135854217b201dc5c7007504ce09984af149504ce09984b3097e2f02099c935094a24da098cdf90c2504b618f8317024503e624d80f91acd0426097830a820f171c63d40738b6e01ca082c58f0b1a2fea080c113022e26ea07bcf191e1a3a5c78884f51e2903b602a8beb075d039625e80e5022a046c48c40e5929a044c54d40e38d3a2bba06ac5c51a8d0346069837306720912063c6ad0a3d02ae1218cfc815303f423440a782260574371879e800b00142c480a70b22162c65840a78b1232e42a485890b0902962dc824d069e09fa051c6750fd9026e2ed85d8810f14ec69740858d621eb2035c4ad00d612fc2628c3e80df023c03382a3199501b64b38aa680d712b463e84ad09723122034c06912d62544250895e80d3379c25b88b880b70d2c0c6403b8b0214d443340318b8221a2009cf8706123d32008c5b91bde09e42e0888e801f16fc1058bac801b0674365400b8612058a004c29d0c060b5a002c6ed10e61c6c5fb40038bca17b421d840c80031f540008ef3000a3b8c00180e5084210bc2168ef711863bfc01d8efa800f0b946704001800a3b8c00180c301ca3a140d880011dde039c773814f01361574000c00301860394742805b000a3b8c0d8800120f642e45d7860f0d6a001c7758309174e084c052806b0151001e00380051dc606c40728e8500b6000c06180010c1e1ad40048ef1001600c401b8ee903ca000c05980b101ca3a1400782250ac62e4c77a8ef30d563bf2005c007000a3b8c0d880e51d0a016c00180c30002183c35a800f2062265c77380ab118500260728e8500720032000c007000a3b8c00180b1001e0214043800100163bb477a80091dd2079c6da8ef1001a1ad4813810304523baa006c00301860394742800f002201b446180688013001400180c301ca3a1400480a31dd50026001800700123b9c46180e51d0a0214776800d0002030c1488efd07d201c435a90210be500260728e8501063b940438ef50012001477181b10006030c007814f06e634e435a86bb031a)) (q (ReplayFast.packedGroup 6 0xbb2103c0171191080e00b86c083f7005c3bd41f1802e1d920f5c0170585070600b8fd88183005c0604183802e3f02017c017005d04964e684f11761047e1d089ca80cf13bc03340f78e7e1002018c0311799034e16e892308fa3fc2058c4f109ca2ed2033c4ed1395019656a87151489018e64680dd05ad00ee1c583fa806313b45de4025979e2efc5f64023847a00c2010c69904c9005e00b832d0045005e0e080630076009401182c50f8203dc00b8021023e02c481987c70002024c3e74063804a008c00b80210076047c03280630f8e019c1bd80d281ef005c010803b023e009401182c5104a1f1403384bf1039019e011806500c60dec0a54025804a00ee1958022804b095c31781c11116018c1f880670476009400b8277076218fc2ab87c7002e008409280230d3a09c4033806500c61a341f2837909e603dc0c1803b04e9076634d83b283830c94011403b897e22bc45a8a39007622aa0d6c12f05b60bea0c1c26f035a1f62069c82b01a60a0a0a9c587051902f6285849e817713cc22c403b80ca229a011c0230076019c2bc8203017a02ec379822f0cc2054c4708361109d054e136822f0176019c2bc80bd0de61984199865f0c5a17ac0c188df0fc222f425981528307197c1368183038209bc3ec41c184da12cc0d6c4a50fa5060e32f86610c5a09b403281530fca2144460812f1e9a1634467820d1011054e03385790b82080c031802508b20d840ec84f310820d6c1f984fd106e210c40f818307f500ee01d889b09da22aa011c03b04da008c03181530382221c46887e507e20fcc13b8da104fe180c6e381ac838300ec01181c104ee22040ecc02304060d846cb883a838300ec13680230162019c0328063112e07640e08bf10f9a07c444084c50af2130c7ba8f2f1d663db42e08459085a1b320e0c897007609b405e806700c600941f98b4704fe15e42058603168206b613680b103b2225c01d8023040607040d684c5097222c20d6c06309863acc7b68f711ed2109c3ff415380460a9414588808077008c0a9803b0516221a01dc03b02a61a4c3b0865d0046080c445827703f5054e01d82070406054c467832106c2211a0a9c03b06420a140f5803b0176158c05e85ed048609b4058806700ca06b410981d910c2054c1398f390ad63d42139c48704e5054e033806500c63b540a988ac8487080c2c088df06c221320f5c03b0176158c05e85ed00ce01940318321050a07ac12188ad02b63aa42b48e9c850b09b4142820283d705440a782968077081c0f588cd00c6008c44283f308820fc41ca803b11ba09dc147403b80762382141c06500c620ac0a6ce9b029a3a42103c1eb040e095a121c06700ca3cd47a085691e99081e103829b0506018c1f980b1017a117442f865d0c562184101826d1bca0ae412182b5050b1f941b087ca848702c405d82d70ac622d41428242856b129c15a42b996aa230215ac06301620fc41368021065235fc032824885370a2c103428f84da02c40ec88970406019c3f188b1038212e415d420783d6008c1018bf10642221c0fdc361107507ae13680230c8e07ac10382830b0e19b43d785cd05361f3443f828f0466082c0fd8816851f161c0338063101208ec147888283f7080c0328063055a376c0fd429b8c8e07ac10382830b0e19b43d586af00c60fcc220829b189e233a14dc1eb0c8e081c14182030b0e19b43d586af00c60fcc2208fb50536018c10186470b0e19b43d586af07e611047da82b5103a13b440c42b58ac602f405d8065138a37942f48bab04de084a14dc58704da019c03187dd0f8a271410587df04760a3e153828c840f191c136829b0f4a19bc147820704ee225c26287d2851f191c14d87a50cde09b414787cc853707ac13680230e420ad414d87cd10fe16ec1c98fcd03f220a417f811713090ad613682b50f9a09dc5a242b584da080c05882b5130a09dc44b81d9098a070415c84c285773d8c15ccf6d0ad23dd215acd9904ee2f8a141c283115d09260e8814a83d707ac3d287710a6a160c2a4854d072a092414dc06307e10a5e033806310de3aea147c4bf130909b618f826c851b191c2e1817084ff019c1da426d84da09fc101836111690a2e03183f308a2222a142c30310390a0e276889e84ff13bc27687f284ef114443e4243817a02ec03285c70bda090a13ac7cf09e21f02139cb5b1181095e12b88b084df12fc25988a284db20fc276883c84af13bc4074249913209b443c42439e7a3e4c2438f96845f02f405d80670cb21bba109c06712f9081e03184b707e6114444b420390da13b443541e7964a16445984181830217ea045c08b0181077e32481e680d716f421f406980d601a20e9c6770c7606c6237846d005d06b67bc8f6f0ad63d920c2c30904920a240c28716833712945ec410383620c243698102832f02344104195977630141cf8c268303104c2cf417f8cd61dfc67e417b89e213b44e64163977213c44e9414989da261a073c0e7198104fe2788c0c81e713c45fe40e789de3242061ccc7199e160465e409f94ba29942c08a5a813305a40b140618d0a1a2c164820b1012182c342868b0416275c1d982070131002e005822f099d002e061800b06ae018204cc76d027d002e061800b069e08bc04c809e81a705447474089811209da005c31f001608bc19080d301ce) (ReplayFast.packedGroup 6 0x242c181cf89de06ce27689e48337156c4fb416b859209a209cc965096e252a02ac055076104960e6879a81d717742ba40e98d361fdc3d085330a1a073c06081eb16f902c6236846f08160634200408397ae12945e34079889e030202cc69901d1002618c805900f20024075831f0106142c3df8b850161020e02c82230cc20aec24b4079801203ac18f88948013088c2bc8009024a01e402c80eb0446076c33087410272020c270816196d216445c041398bba102c3a1412581d605ac111857901d6049402c8fed0f463ef42e0845909ee13cc416808280132f8403c813900b203ac11181db0b8217742ef81611fda11643d7835b09e61734004819b03ce13b44178591164d066e0ed86610e821a6420587430fee0bac6f880c108ae184c5b082e480130a9c164800903ea0dd20b0c1b30e862a5209cc2230af2016411185c10272116415d84f314c504e607581d509ce06ea096c05709bd03ae03c822317c20c342ef80790fee11540604059863203ac02c8317025a29f4540412d80b203ac18f8317052e088c5f080790cc21d042ef835b057604b433c82eb057e37c465981e506821a240f9412d94e2164453b405981d60c6402c8bd3063203ac02c816b04460c7c09c86211fda1e8c7de812d0cc2326404182bb081e32cc3c14139844613cc4f584588257115c060405981d6199c02c8085863e069202cc0eb04460c7c02c8fed0f5a1ac432280850256066c4e78591140904ae49b859112ad021603c86610e8202147f687ad0d62191409540858c8a058427782fb04c501660c48295051e192402c8085033503ae07583170203337466940eb80f20c64075887b0cce04e4497813900f20c64075806b10f607b4322828b170228f449481ff020215f2145c4ef138626f414588ea83db2e1c27789c8827301e418c80eb10f601ac0f686610446114448386690e8204e416c82f7128e310462289ef03fe044c1ad87c916720e5417583f50f363f6c6f842f7897e256c6ac895680d70b2403542d980f20c64075887b094a08fe259815683db04e4322807904460c64075887b1fda1eb435881ed047e055c0cd89ee847f08fc17d819b140908fe4ab88f3023602520f6c079063203ac43d822302723fb43d686b10c8a0f140f6812b82ae066c4fa8fed0f461c8c32282bb0f4a1c84330835b13620bac15f8df108c626240958cb313e207fc20782f909e6186c247415782ae23c20f6cfed0f461c8c3d2823f0c8a01e433082230e82158c2f8846109de05841458615022e201c2ca880505b20b8416f857d08fe1df46f8804309ba04ac1c0849082c313bc2308fed0f4a191447d88f70a6e02543ce82f708ed04e603c831901d621ec0b08139094a12cc4a9416180f20c64075887b078a17c418980590f5a1ac432481ed062a254c4ff81b90226058218acb3501290c4e62584ed18290c362ee857885732a1c2c88a98852f2a242c88ab081d703ac18b8992825b2e242c88b6a824b2e642c88b6e81d704b40928b7b052e04b40928b7f095603aa14bc12d162d03ae7f687a31f7a03aa147cc850b222f7a0eacca70b222f9a0ddcbd10b2231920c4c9750b2224fa096c31f0cce01a418f81891fda1eb43588645024a088c0ea812d1a52280c4aa819b822636340dc815d05b20a5a096cfed0f463ef409280eb13e604b44a4811303723c42075c62101d506260928d5118b905ae5b885911745049618c828f063e0c5c110818903aa04b427388f5012a3c4432281ba80f305ac03c85830b1a31a42c1858d057101e60cd816b0b22163403c8bcd0b22199c0924303943a13bc63442ed89da30a2172c68b06850ae62778a1c8337066c176816b0b1a0c5c15c419b863205ac2c6819b063e2574186858d060625720cdc16b0b1a0c7c0cd816b05da16442c6831f191e0b942778059129e1eb408981b90d6205862be873b02c208040ff82890b2d0bb60b5858d05da281a186c4bf188d0c0e6478c4705f7045c04ac66f0afa3fcc3d2854b0c360252176c16b0b1a0c7c176831713310bb62c688fd09660a2c4fd42e5925a2e0c145c461022e192402c87a5047e0a2c2be42b989de2a72145c54b08fd05ae176816b0cce0b9415c416b82d60ae42c9828a8573161c50a859313a605ae15c80798cc61fdc1118d550f6a2f842a385431b0a2e34017816b00f20a741f8805704750bc6285882c85730ae4176ca1709de318215cc5870572285433382e589e230a20c1c1830a650b7625984a512950ae618c82b905850afe17582bf06290b0e50284ef18810afe6598b28857718dc68b42b98446198418f8317056a2a645c0894b0ff227d463281b909663eec67387ad05b21ac418a812b02b90ad62778262854b32cc18a429b97ca0fea14bc12b1be10a361468c5e851f2a3c3b1428d89de2852145c4ef12f10a162eb87a685071a64297412589de2752033c067024904165f7810517f109de2f085e30181029e0dc80a6816302c413b427f91da13c4499427793a2138c4e54275857a0b1c0604257816a07420d6c6570359065e1678256802f005c0cb408b802e022a0e9c01703a506c600b81b080bb005c02e4131802e04c2139c017082102a600b80a88137005c04d4271802e0e32137c0170d8509b600b878e84cb005c5864257802e0afa121c0170e59075e00b81d6845f005c6c74213802e)))) (q (q (q (ReplayFast.packedGroup 6 0x16340f941398492163415a40dd886e17aa007c00f01b903a602480e900d63252092c1b7080101b60368583027103a602480e9192a1a642288125076616ec010883510f62c4421e82d103a214b2092c1250311058e63684bf12f5049609280e9192a01240ed887b03a21e6a092c325009203a464a81250d321144168860d0b8214ac2798b910f761c8400480f902c6066c2c18ceb1329076e5888d4a800f0bcc00341bb98da12dc6554007869a08341a180fb000d04e643b813881d303a400481b381f206560bc83610313092c09fc4ef027d05e665b84ef09da26e2074c325009203a42dd8d13192a114421f823507e503a600480f902c6334c0248c9508a2002407c817913b6138c4f880e9196e0d844ff4179801203e416d8c950092114427284f117fe29346018c0703fe1ea41ca879b01d20fd43cb807b03a1058e32584ef09da29344f189e71ab2263a0b0c4ef09da277432d898e81f303e4082cad709e2269207cc4ef09da268a026c65f16650126033858b009a01240d989f681bb16f4164806113ae082c06e828081d70e6c0ca4065962608ea026c067009a01942c981f2812b048c000406580ce01342c98248809b013400780eb00ca025400480f917a604145e8836115a5041625780f381e627ba07cc04d1a26284402b8161075503ae0268d13041a01346898065012a07e42dd800901d6077c33787a50e4203e40bc81050d32058c2e0845909e606dc1c58cb707f60d843b7417995421a5c5744105820a1a5c10d410598462b8207cc10518ee140c53440eb8fee01346898a1100ae16ec29d863f0012197c0758a7501f219e40bc826481f318fc64480f8820b1a5c5638abf06b62ba204ac04d0a5201346898a1100ae041425d83ab012a05e668981618452076a082c1050d323252082c105009a344c0fc85bb0012058c2e0816109de26ac34b899c82c316ec22c84f3036e0e2c1fd87be820b058434c810509761502082c04d02c21a6468981f90012041434b822082c3013403283551a2628442dd81630bba05820b1c60b044e15e20b0cc8902f10196033804d0b7618fc5d281630d3601346898a11041a0b441d98dc7031212bc032816113de13945e14189809a284434d80091a26058c16883b31b8e08340fc81610ede1a5c3c341619a2616ec53a8a1100ae1fdc0d8816080cb0134004806482c701342dd863f174a1a6c0268a110b760b441d98dc71fd20e2c23887be82c328447f48470820b13bc4d340f985ea07d2032c53b0cbe03ac6898a1100ae18fc1d58c8905e90136026806500ce1644054c4af0976310204ac4a50db5019615d806504da0b0415f81e480cb0c9415d8065009a00240ef827f0cde1e94390809503760a5c6ce8a1a812b0ae433787a50e4202546ce8160812b0d844e140658576002402681df065609fc3fc8c190571013604a80650016197c00487f7020a02a410482bb17de164c65d85bd009902a603382bb012a00242c980a915fe0c9457b40a9820a0254032800b0cbe00243fb85bd0412013616481e305022c4c11d821d1196001c02680a901f104161938095812a0a3c0dd82970312058c00481051605058e004859115aa041632582db0fd5025603286670fee058c0dd8297012a12d425d81050b7a0b24169409583d200242c88bf515aa14dc325809508ea157a0b1c06505160aec0b180670b2612ec6304163857616f416481630fee12ec2608c5505a71a6430586130bba177c095426d80122b8c004826c80cb0194160c1bb057607a2032c06500120aec192827f02c2002413f82bf86c21dda032c28f03760a5c032866909762fbc5fa8d591489019614b81e90012164403242bb8b22019a147c067051e164415d84c70976252a15dc59105760ae663782b88577002413f82db0c8a1fe47f9428f85160a3c033429589da2932147c0090b2212ec571832b02c30d840b0428b80ce00242c8832b04fe0a2c1b08a8085170d847f687a50e422e046ce89c284ff2b8c136c4ef135108662358218807f30442788a06801300fc2c38009039f073c0cd40098f720022131c117097e15f201fc03f03e600fc124c4ed09de27a20f9cc0909e227ea0bec91d18b213144a7413d841e081401740bf867e13cc6e1405d8b7e017203cc0b3017e117201fc0090b76325401f843f05a6114401087f70d32215409e809b0d3201e441a413d85a605f40604079887a14aa01fc009192a1a642dd87f7007e184c6ef82d3013600242dd8c950d3200fc42a8ddf0f720e2c2f7843b04fd0126033858b0ab500fe0048c950f7216ec18c831700f2115c1078699051e182c024813d1fd200fc3a78667063e08dc0f981a5049104f6333831f046e06941454049889e115c31f87f70cc6098c09e809b04da2dcc1978049061e1cca147c44f0fee09ca03cc009192a1ee434c85bb07262024682804b00f20ecc305823b089e2eda03cc0090b76111464a87b910120e2c34c80791bbe20d42d2827f887a0fec13f407985820b4c64a87f700f10a2e5c5806684ff019c3df858b1801098e331826281bb1db43b580dd1aed098e2dd838b093508663318d8283eb16ec1978703088907ce13f858b043223e20ecc2d103b107b6169809a801300240f341eb85ba37dc62041e7856a07961c789f483ab075462184b31299075625f84a512b100262c180090336) (ReplayFast.packedGroup 6 0x1e14357801102c214dc5648ab9014a047c03581de80230d643d586af069e16640b5826903be0044153810683d307a427884ed03120d6c4d841e9809205e20d4c88d09de1fd20c0c049036505fe00482be82a716d414240498092325207ac07303cd012618c804900e604e419580f482670a5411340f580e604cc0a981e7009a04042a781fd040203e40b0864b05b614dc3368c970336248c3d287ab0f4613343c2879d0d5e1cac3c080f5070a186427d8751080617140c4415380e6079c0f18de9009a03e43258c9710020b1413481e9057104ce02481de82571a7416880070492113c2da87a70bb61fdc095404983361a7416880490fee001c2da81298492182c22b844f0bb60302024c677009216f4035832b159a187c7398133017a142c63c812880930cac02680730312079c32281531002012464b810082a72d3c080410d8a9a0e7416989da816302c420740f38442319a008c9f913f627dc1268010814b17140c0407385d21ee417882e5035219b43d587a30afe3ef403980a5101203cc0b081cf04460622052c07305e2129410b4073846a0bc40d482e505da084433687ab0d5e15fc3d287850e42054c12c804d00e603cc0bc810102c2077c0e7818905ea08241ad817f028a07d4158888906ca043412a407385da054c03980a5031205e41ad82ba846b0bc40d482e505da08440a98259009a08d410b818908c219b43d5857f09de13b40bc810102c2077c0e782f50fe20d6c5ce817f03ea0ac41b282df04a908d6176815300e602940bc818909da13bc115421182a62024007415385da0134172880905f60844091817902c2077c0e785c302a60ab42f288011e55084664a82f105f60bb43338211034a08d416e42118b760bc417d880905da013417482e50c7e05840e7819b0ce20b9c3d287ab0f460d540c487850afe3ef41758145067e1a4410883f709e60a6c200862d05490bc61748c9505e2066a17dc31f05d10bde16882dc85eb05840ef8c5103110bce1ff8d01081d0bb618c82e98366144464a81df101206cc172818902c217141ac87bd0f5613cc3578b9483c7013408040a583c60144052427f896e09fa173c699195d0a6e53c87a31f7a066c0b0829b039d03ee07d8bd1097e24fa172c809000d00862da802085bb16ec21f42b5856a08ea057c0af00fd00960db802484cb099461c41c391aa204443288271142070c46242d994a6302c04989fc85af318c25c8ca485a70e6c1cf89e2815302a425284bb17b50b2621e81368583171c2fe42bf95fe161c57d42b985720aee4d884f116550ae627784ed135d09d613a823a8517128c4fe411f939a047c4e940eb836e0a2c2c580ea856b012c0488a2f00fd02d615a8b49169502ce05980b50bd90a7614e82d6856b31d45788c708517162c2c88c5e836f06dc1458c628043175c0104297941e31ca147c9b7166e024c51d428b87360e7c61541b7873a0e7c60540c3836e030a143c58112fd06de0db85870b1a32d213fc4bf12d9076e2e181da842b08544bf426d986213c450f4265874231ca127cb0b0cd9092e52d858f14c902065c5824f0e0e0202124c5b50c25004e0098bc4847f14ec42e867d07f1000e0018442806b00d401980008103093c040413b8cc604ec05e42358e6e1e6a113cce51311088e29c85c90b5a120c2b6422180560632032c5bd0592088c0328280843b07e42a740a9988e12bc5e640838152020a0abc20d02ad086e2e28402827f04fc4ff421789de13b44ee420d89da13bc47742098b86298420a85fa840f081c27884e5181d081e2158a0083eb14e42e583b90ad907ce1ec8dce82230fa408841e38b72085a0eac1d51635075e3fb81d68243037c0604119886e030207ec537124611cc27f40e981d22f7c2528bd081f712ec263895281d312bc25d8c4a809b0c5c02640878a6601a2026c3250365012651684ef1305001e00480f901d204e402687f700920464106832703c6161c0e78087175a1a2c182812101fa03ec003837d08ca07a61b38188836f32ec2c18cc4832b199c17641198c720b9c17482071a6d02ee6408583190d01be08c8970809b040402681e30b0e073a026c1b70092325405d800903c603e40ca81f300de07a447889db0966138c4f7804d13e107a625f81e880df13bc27884e512822ffc2598bfd009b0fcc692804d0e8601ec03741f38c96058434b866f03f21e8c5d68fbd0d0614ac2798cd7031107a627688ee832b002407c819503cb1a744244087841e021a0f1c0e903bd0746233850b0a61066e3df817783ca13c42728bfe81bb002457f8583160d02ee0db80e903be161c0b08101017603740e7416182c21e2c4fc416189de13c460340bb801203a40ef8587009232542258189036e17140f181e502c20e9c6e383ed02ee13b44f289dd03a2129405d83fa82ef06240ef85c5192a066c4f781d107f60ffc279852710b222fc22c8177047d05862c3800901f207a427689e51a3a05820f4c19b13de34640fc869706c212cc4dd832b11e107963df828683c7002407c80e903be161c0248c95089606240db84ef09e213942ad8bfd17fe078c1d38dc707da07441fd83ff09e6149c42c88bf08b205dc259894083c734640fc869706c212cc0bc832b1281077e12481f281bb349402682a301b9076e2e28cb483a318b431b8cf8836f03a409cc13903ca)) (q (ReplayFast.packedGroup 6 0x6f408789a5022e2632009c1930269003e0078207001e12940bb400f801e2f2c007801b0a6e03a4009814c8037003c64a80070cce03a40d280830c8a002c054801b03661a740f281cd08820354297401b8cce0212007c189001e12cc64a8007004e05840f381570016077c2e280290102006c3de87ab039e120c2bf853900e900a619581b2803714ec31f80070cc21ef42798845007600a400d82ef03a5003e00782c3004f00440b0818903f214dc0a6400f992a001c005800f00ba009c00d802b08de00fc0088161031207e42e2804d1b2a040409980f101f2084c0408d350f7a08fc055405d992a002c06e803b82c206240ef85c5002207e4003803b0a7e0174099804d020203c407c80811aaa34d43de80ab8f4a1eac0da81cf055a1e142bf80aa801f325400583a502c206240ef85c5001e00ec06ec3fd09e2224a007c0110aae11bc179818b000e1ef427980f7001e2d7429687a107e605d412b40bb81d6163405d80dc81d703ac0bf812f18fd03ae2c1858702fe02ee09780ba81a702f402680a5022e0a5c5118838817b06044bb896f0b1a09b205cc617016f002433640af8b3202ba058c3e1030d028e1e280ea814321dc16b408b82a629aa040c00906b1018633687a50f56187435780239f62008c2fe405b8b8e161c63d40599a06014e72783cd1c7900ee09e80728063242c515811714a500be12280150ff100b62c3858b0061007e0838a30802707e4008400f81e61cfa005c0590f36002c2dd838b02560ffc1fd850d1b121d0c31f82e70cee016434c800f10b2004c016802b003e14fc238805b1a0a0fe41a6833d00a609c413983b30c1607ec2ef8665066208dc07e81568027002c2dd838b02560fec2868d890d3209cc1d9860b03f60a8c033801300363fa468282370101004e53a8013025a00ba007c00f0642039a009c39307f214fc09e400f801e284408a800700e6199c31f85bb00160b9c1fc86370c5614fc1c88d8903de013409e818b01fe0d5417b81d90f4e02f401d81fb09e60a8c19581a501a5003e08a800f009a01cc2aa863f0b76002c173801306aa0bdc0304013811601cc2aa8115000e199c31f85bb00160b9c02c834b03660bac0d58237046608a416e8fe9034a0504009408b822a18fc2dd800b05ce01643cd8fe907160bcc0c6834b024901867f4838b0f6611c2005c00b00b20a0a005c00b00b21e6a005c00b0b761a6403080b90a2d002e2dd8a75009a045431f86990a1e003c08980a3011608640c78a8b0632002a045c8610f2216ec34c80b10c160ecc2e08115001e028453a811309e618fc00381b306562e940c887bd01f6022a058c50f0fae09ca045cf0916f20a3a030c8d72272070202cc5bb0d32016429387f7026101665f481290d3214ac2278059016e02c408a85bb06020de409c833314ea018408983552156022c545413986f2049618f81b2816f16ec05b86990ec2149c31f862907ca0cc414940b78b76045434c85a308f204c45f440b18b761a643d8804d024a02c468981150b761a6405b80b10d32377a092cbe9016316ec08a852708a202c401dc139007502c62dd80b108a2063c00d8d048163045403987910a4e113c09280b0816f02dc09841298c7e16ec1738699089e028a05bc0b7017217ba08ac1150d320e5c2dd8128822b052c1cb81ed0f31041e0838b008227094467a88da812b091404a410f822a044c53440a5821e02920dcc0cf048e00dc367419b80d239ca0c9c43707dd061e01c8a088303060458489728303160c143417d82fa08520bdcd611abe1a3205fc0bf0d21033651b8aba8147028c495868c809f033402740c1886a0302052c0a5155d05ae3828276816702cc5154165841601ca0a9c1f900e5053600389de815f001c69a4019803202ba0a5cc95025704ac04785bb0d320ecc304843b04e504ae2dd812b0273319c6e38c4c8257071429e811f0b761b5208fc4511929041e0ff8106821b07fc3844107809a29b207ec14b124e20ac25881b9029903d621b85ec81cb10dc09b40d589e61e4a069c1231e4e3e947c380db0d660392055c14519fa02ac0c982ca815702ac67e824106d902ce529811b1315029655d858115690226059829c80d70234044404985920d12010c27f156d00562a4804d036601ac0808021002a16342c1804918422b6c4f4864b05b6366c19589448093001c0a980491616307c4f282db1b360cac4a1406b8366005409581388093054c56c402180420dc40d9402189e20084024858d0b0627240038a2102a62892024c04900cb0874008404989da2642010c645002207e401080071f8a14dc27689f8804300542c8801103f22a0c09c817b039e008464a4015802207e42a781008023004407a400b80160d52008c04d192a0624083801103020024024807306b21e943c2810102f205840cd8de90a9e04cc266820103fa029419a82eb069e215c0e7801509de222403281df0b8a236469a80d51aca06d42148bdc80cb0d3c035831f00c9005632289230a6e06a41ac87ab0d5e1e943c287710f461fc44ed810d01fa0e6408f82e1002a01ac0c3821b03bd029632280a5135e034c4ed4107802206040048049020205e46f4813302ca041c0c4416585d60592083c22b014b13bc1ad8b2a802301340f484ed09e2060400480730202062464a8de906b204cc3d287ab0ee2) (ReplayFast.packedGroup 6 0x984059809f0b563512035c68700061a24140863d0c82375c70f8d271aa60984059400f808a003401c800f0093188c30f82a30aea0122007c00f0fee04840228cdf000633a466882610d0e1a24140863f088e18f43208127002202cc66a405d8006017468f8d1504b6346a024c63d0c7e000c31186890d0e0a7c10f82790886001c04f80491c5e378c12d8e1280af0a8c07a4039808a00e2007ccef19f6188c30f863d0d0e18942198437086a33cc1a28cff092e0fec0078483182500a631f8067005233ec72483cd075238da014c0670c7e00a467783c9182d00a6033863f07c20662006c00d008a39ec0da8d031bc200dc0018e2b0512033c7398e4f07ae10b4014404399a206e468d403d8006033c0628d1e8073000c11d400d808a000c31186270d1218f43438625001a02340478d8900d60d1c20680110385003602b80031c56340c0228de1019e003471e80391b7e00f435e903b008608ea01ec071016200f2021c0031c560dcc14487670156383c699829f00d900e601c8ced0086337a02bc527192900360228de11c9e00340f8852700f100366818037000638ac144863f0d121a043438dbf034e015c2138e5f0f1a0e246998055001a05ea02bcd03000638ac0678096808b188c30f863d0d0e011402b8077045215ec044826d012610dc09b8098812f025c0144099845218f430f86230af6022413685e50125025e1eb8e7281271d343e84089808a08a430f862300ae15ec03b80030c7e022400385e51c9e397c6818e2b1bf63a041298427019e15ac35383c507510226311868701ca0d12036c0df0181018e2b4826c80b3353c2b48d4080a71904091404587e2019c02c804500ce0f8c1ef8cfa808b019c67680451c6d0126311863d0d0e0a442218098808b0fac1af403d9c6e0f8c7394039807200dc6e8402f808a4232016ce4507b239aa012c0670c7e39ac1e383a2800718fc31e8641004200f411c8003004a048c0178d3b19aa056c6ad40258d121a0434386411b7e00b468140038472190400186890d021a1c02480b71b7e340c0128123033e05ea012c0250a3200dc08e8c931b02068c6598d9e809318f4068822d0c7e188c30f86870012001c13d82d1059e02f40b58576807b00846a140258c7a066a010c32b0249007e0ff82aa8007000c311861f045a15ea001c0530c7e18f432087f7000609b4012803d000a029401082c501a6027c00f82ff0e4a1584054801f00a618fc31e803d000600943fb800500420c641168233160201246e2401f80a6190431f863d007a02940018025058a027c3fb8005004207fc1bd8319045a018c00f80491b51018e02986410c7e18f401e80a500060094162809f03fe1fdc002802101a603441368319045a08e400f865505b61e7c38f872b0092338c0a7830a809318fc31e826d0c4e1a242b4804916ae0d0c63c83091ae9012631e863f06ce030a01ec02500061a24340863d0d0e19041bd8dbf04720cac68180d1005b05540514025992a000c02987f70c7e18f40128005018600b413d8049011200f2024c2c7057a09ba01ec6410c7e18f405280050c461a24343809f007a0a64646882302d208cc6f181ff10c500f63408fd3030500b631e800300a618fc01280c3000a189c344807d063e072c4e38203059a2b12012c4810d121a0434380b7045a37ec0ee8025028e39cc020817b0206059c6c040258472340c119822d0006014c3fb86230c7a1a1c06880251ce6271c0ad849d04ea36fc740806d1fa5009600184810d121a04343802502f6010473940258c7e18f432080ed004a38f2010c07d138e065a001c053005a0c0c0298021005a012404987ab0d5e1e9439786230d0e323400180b900c634cc1168dfb054e2d7c2ff84250192032c05b803d163213bc37c84ed012d03261168dfb047a19046368a9b184a293c1358267049a34cc6f08b3f0196077419d83670e7902e6016863f05190126029863f032a0782016c62300a600843438c8d00061fdc024802d00120a443a680530c461a1c6468681102a245c64a40498c46014c0108687191a000c02481c71d0208b43e1404980a6188c34380210c3e1894024849680c709ac311868700c60c6400a402180a6001c2f28e81016a0a9c05c802109da30b2010c63f0042076c6584021816a001c00a80210f4a1dc40e48c33015e30ba05cc0070c7e02e42e485c31976005401087a50ee2072461d40b989da30d42e38c3680a708e402940b784663782051c12302f5014e3fb805304863252029c0670146340c26580528147019c31f80a3075202da051c63f0c7a028a05bc06719da0f64719406580120192055c0c904c20aca054c58104ca0432049c021049d021621181b5010901d606b842300e9016e51c81b500b6313c14482af08460216042836c804300241ac8021016e19241894021816e191c004867106b2008404981ba804300241ac80a9001219c41ac831f004102a60e88a94812702dc32380090ce20d640b18c6d027616ca042c1f700e902061148f88804707e400480810e1e1e540118083863205e2040c2d505c602e417c4029805236ca03ac029056d01b6646809880bb017412f82611c0101766e4825d1b9900fe05e817d00da02842c0826c805f0914004802e807707ac641402b9522266c0498a2a805306a427684f10ff5009e0a985b08037))) (q (q (ReplayFast.packedGroup 6 0xe18c8003060e06240008005001613b40068011146a2bf400383590f561abc16082ad0bfa02bc2e08c9d16b1004600383590f561abc5198853163a2c7c05780171a0e0aa41578084801b062400383590f4a1c8400680048007062400383590f463ef43d287850e420004002800b03c619e4175801103f2081410782ff02361384001801310ba058405f81ce80270d643d586af03621ee440587ef0fce0b04406400d8116078a000c189000a00340bc80130b6e0004006817906320aec1b380f88027001400987b9000a01cc0fc800706b21e9439081e30b6203e2009c00706b21eac35787a50e420034002800b03c6179405a801300e607e4535808100be16c45738a2d00b62b92009c083001b0014005800d06e206cc00287b9016a077c1b283630026001c1ac87ab0d5e15fc3d2878506e206cc18386450bfa05c42fd881b149e294403a8539028a1c342d0400d800a002c1b08105000a01cc0fc864500120034278813300c227ea002c00503cd005e2cc85c5002500560fc8060800b013400281008027001c3de40018002038a007c657021100366048061148d0016032801480071efc5ff84f113e1000631286870c7a1a04344861f001a0004001800500fa0bf40078005001a000417e807d000618f40ea82310125003e240849b0082011c6b18d4f02f6075c00740058c7e005c1d48001001a18fc311861f0c7a001403384530007000400186870d02182c0098001001a18fc311861f0c7a0064739807d008e356c118857701a50066000800d0c7e188c30f863d0031004e000800d0c7e188c30f863d0026005c00cce73000b00141188576802f000400186508027000400186810d0e182c6be80031c4a000473b800d0c7e187c31e86251ce617d4724849b05fa1594136807d017601ba007c56504d900060068237000200640208013001e00e400680030c7e1a2431e86870c82005c06884a7153e318c03d8de1006e07fc0158030803339cc009c039001a004c00686230c3e132400c8001001e003403e8041090218fc31e801f01a50066000800f001a000c31f86230c3e1a0431e86870c2600642bd807d01a50066118800c800300e40068001002708c46fa8e730c46187c31e8e490af6018a000c641002e048c34380030d12004c1408017001e00e4006863f0c461a0431e817b0002204c5a98231087e09f404f40138c7a00e400b80d1001e0034001863f0c461a2434382310032007401280531a7a35242a58c630142129c21f803b197209f42fc80131aae09e40174025801a1a24340868702f602740238dbf02a2360200cc00d0c3e1a24340863d0d0e1904048801902f6027436380471b6e021a00ec00d1a9a02740238db102a235ca00cc00d046200e4001863f0c46187c340863d0d0e0244309857b007e09b4299809d00b1005e014800f801a1a24340868700ce00740b9800f1ab605ec1ea8d4e801f003401a868700061a24012828104f2036400c80390d0200b40078033002e14ba007c63d0c7e318c6ee8e730a96003a016c01d001a00d40018025046209640b681470032019c0168dbb1c4a35f40c28df4806b08dc0064025801a42fc006801d02e605b400c8067007218f40128001006a369468a8ddd033a0a2c0204035801a00740b9801900721bac0b6802500ce18f432081ff06562a7c542802d007900060018d3d1a920984000402580ce187c31e86410c4a294c0598d5b0946126c52a401d80ce00e400680030c7e1a24340863d0d0e190411b8b130502091401a80951a7a35241308231008605ec15a824a8033019c01c800d000618fc344863d0d0e19040708175046e05bc03f8019162600740258281008600c402e82a104a2026c0b5822f036e00140128e3280871a1c0018689050218fc340863d02f634f46a48d4d0002152c1308a5a807b000c71283731b7500e60068237002100de73d8e731c9e120c0204035801a19040b98122805301f4006c00d0052047c0068003034100ce31e84a909020102016c4a30081007e31e806908a20692006c00d003e0fcc033402b802e09e200fc63f078a007c60b800d003e33dc1ed8cfa803f0034088802c801f132c71b400d80520fc401483c5001a01140078cfb0056007c72c402b800638946ee863f0d121a1c1c4878d1b8e01541408d2d002201b200fc029078a003c67d80031c4a01146ee80371b461ad48108e49007200341c381af01de158c02b8e76801f003c0858028801f02b400f800f008a00340148039009200f401580431ba634540198034808700f434380030d120a0431f8447015a012431e8641006e00d46918261024e00440598d4e806b0f1431f863d035e031c2b181e1044a129c18f8180805701140068039009200a41e280031c36373401b80c70ed2121c2b18d6f0622089200fc00f008a0034014803900920f143fb80030c7e007c06f878d00a239046eb8e1f076200dc6d1837f0d6a408407781191cc5007e31f8447001e011400186890c7a1a1c3208281024e00440358dc7006a373468f8d4905b200ac00f80b2806b166401a804500221a1c0018689050200e401483c50c3e18f4320804f1a2a0254021831f0b560a42027c00d008a004401c8029078a18f432082d9005601b43db8d3d0c6601040ac80b3019a046c6d284a1055a013a036c5990c7e187c31e86410372) (ReplayFast.packedGroup 3 0x11841b08312800311cc64a800700121e7c39386b10e3e1c8c39582db060e051c1b081430002190c006812f035a003c7a6849102ba057c1ae842d037e07ca006cc95000e0c4a005c0db00360d8400140018ec20002004c6950001000e0018178800f2184000400586420002001c32d0003039c0028165192a0014001807303f20624322800103c6098c195820c8007062400281e3000e0d643d28721004e00240c48007000213bc0018645000a002c0398983002a2682005c1e3000213bc002800300e6008c0a44009800a002c0ef40078312000400484ef09da268c1b089b88007001c00281e3000601cc0fc80f101f1)) (q (ReplayFast.packedGroup 1 0xc1b080010012129c64a84ed000e3052004c361027d00060008c95000e00240978361014e27fa004c361189500063cf87270b5e3254003800108fe) (ReplayFast.packedGroup 0 0x840ab804d000a051c005804d0202000400280f88003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29126 : (runProg 6 (evenMask 217) (s29126,get4 s29126 0) p29126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h78 h79 h84 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29126 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R Z5021 u78 78),Z884,Z884⟩,⟨Z1888,(R (R Z5710 u102 102) u106 106),Z1888,Z1888⟩,⟨Z2912,Z6450,Z2912,Z2912⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5346,Z1128,Z1128⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨(R u126 Z3200 126),(R Z6710 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4750 u78 78) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1325 92),Z5497,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2417,Z6020,Z2417,Z2417⟩,⟨Z3506,Z6920,Z3506,Z3506⟩⟩,⟨⟨Z615,(R Z4921 u78 78),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5611 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z6226 u116 116),Z2667,Z2667⟩,⟨Z3800,(R Z7615 u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R (R Z5050 u78 78) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),(R Z5735 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6512,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4548 u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1171 71),(R (R Z5381 u106 106) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z5838,Z2243,Z2243⟩,⟨Z3319,Z6756,Z3319,Z3319⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4816 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5519,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2463,Z6060,Z2463,Z2463⟩,⟨Z3564,(R (R Z7156 u99 99) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z670 46),(R Z4953 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1729,Z5641,Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6288 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3854,(R (R Z7825 u99 99) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,Z5245,Z1027,Z1027⟩,⟨Z2030,(R Z5755 u106 106),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6630 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4618 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1215 84),Z5423,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2259,(R Z5865 u127 127),Z2259,Z2259⟩,⟨Z3372,(R Z6832 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4849 u102 102) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u95 95),(R Z5548 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 Z2542 121),Z6118,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R (R Z7274 u99 99) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z777,(R Z4984 u78 78),Z777,Z777⟩,⟨Z1790,(R Z5663 u106 106),Z1790,Z1790⟩,⟨Z2825,(R Z6344 u116 116),Z2825,Z2825⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4407,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5308,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5776 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6668 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4730 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R Z5466 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5976,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3430,(R Z6881 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z572 u28 28),(R Z4875 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u31 Z1560 31),Z5582,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R Z2612 u116 116),(R Z6164 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3716,(R Z7407 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5005 u78 78) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5682,Z1833,Z1833⟩,⟨Z2863,(R Z6394 u116 116),Z2863,Z2863⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4102 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z5027 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1919 u102 102),(R (R Z5714 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2925 u116 116),Z6476,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4513 u102 102) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5362 u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2200,Z5809,Z2200,Z2200⟩,⟨(R u126 Z3206 126),Z6716,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4777,Z436,Z436⟩,⟨(R u31 Z1358 31),Z5501,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2427,Z6030,Z2427,Z2427⟩,⟨Z3522,(R (R Z7032 u108 108) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z625,(R (R Z4927 u78 78) u106 106),Z625,Z625⟩,⟨(R u65 Z1692 65),Z5619,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,Z6236,Z2672,Z2672⟩,⟨Z3806,(R Z7632 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5198 u106 106),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5740 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4566 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1186,Z5400,Z1186,Z1186⟩,⟨Z2247,Z5843,Z2247,Z2247⟩,⟨Z3326,(R Z6762 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4828 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5524,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2500,Z6080,Z2500,Z2500⟩,⟨Z3570,(R Z7169 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4960 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5646 u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2761,Z6298,Z2761,Z2761⟩,⟨Z3861,(R (R Z7830 u99 99) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4354,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,(R Z5260 u102 102),Z1047,Z1047⟩,⟨Z2055,(R Z5759 u106 106),Z2055,Z2055⟩,⟨(R u57 Z3021 57),(R (R Z6638 u99 99) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4648 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),Z5435,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2264,Z5869,Z2264,Z2264⟩,⟨Z3384,Z6858,Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z4861 u106 106),Z547,Z547⟩,⟨(R Z1499 u95 95),Z5560,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3647,Z7284,Z3647,Z3647⟩⟩,⟨⟨Z784,(R (R Z4990 u78 78) u127 127),Z784,Z784⟩,⟨Z1820,(R Z5667 u106 106),Z1820,Z1820⟩,⟨Z2836,Z6354,Z2836,Z2836⟩,Z3988⟩⟩,⟨⟨⟨Z141,Z4422,Z141,Z141⟩,⟨Z1104,(R Z5317 u106 106),Z1104,Z1104⟩,⟨(R u121 Z2123 121),(R Z5780 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3079,Z6680,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z369 71),(R Z4737 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R (R Z5472 u106 106) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5986,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨Z577,Z4886,Z577,Z577⟩,⟨(R u31 Z1568 31),(R Z5588 u106 106),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2623,Z6178,Z2623,Z2623⟩,⟨Z3756,(R Z7440 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5009 u78 78) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨Z2874,Z6408,Z2874,Z2874⟩,(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4116 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5040 u78 78),Z917,Z917⟩,⟨Z1923,(R Z5722 u102 102),Z1923,Z1923⟩,⟨(R Z2929 u116 116),(R Z6488 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z247,(R Z4518 u102 102),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5371 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,Z5818,Z2213,Z2213⟩,⟨(R (R Z3232 u61 61) u64 64),Z6733,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z451,Z4787,Z451,Z451⟩,⟨(R u92 Z1375 92),Z5509,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6042,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3534,(R Z7078 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4942 u78 78) u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z6252,Z2680,Z2680⟩,⟨Z3824,(R (R Z7716 u99 99) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R Z4276 u106 106),Z35,Z35⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5220,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1997 7),(R Z5745 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4582 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R Z5407 u127 127),Z1202,Z1202⟩,⟨Z2251,Z5854,Z2251,Z2251⟩,⟨Z3337,(R Z6786 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z514,(R Z4837 u127 127),Z514,Z514⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5536 u102 102),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2504 u110 110),Z6092,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3606,Z7199,Z3606,Z3606⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4969 u78 78) u106 106),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5653 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2769,Z6318,Z2769,Z2769⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4366 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R Z5273 u106 106),Z1072,Z1072⟩,⟨Z2073,(R Z5766 u106 106),Z2073,Z2073⟩,⟨(R u57 Z3031 57),(R (R Z6648 u99 99) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4706 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R Z5442 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2304 46),Z5954,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3390,(R (R Z6865 u99 99) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z553,(R Z4866 u106 106),Z553,Z553⟩,⟨(R u126 Z1541 126),(R Z5565 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2584 u58 58),(R Z6144 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3665,(R Z7292 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4994 u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1824,(R (R Z5671 u106 106) u127 127),Z1824,Z1824⟩,⟨Z2848,Z6370,Z2848,Z2848⟩,(R Z4009 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4437,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z5328,Z1114,Z1114⟩,⟨Z2140,(R (R Z5785 u106 106) u127 127),Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6692 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4741 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5484,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6004 u99 99),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩,⟨⟨(R u92 Z584 92),Z4891,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1606,(R Z5597 u127 127),Z1606,Z1606⟩,⟨Z2652,Z6192,Z2652,Z2652⟩,⟨Z3776,(R Z7475 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5013 u78 78) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5699,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2878,Z6428,Z2878,Z2878⟩,(R (R Z4077 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R Z5045 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,(R Z5730 u102 102),Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z6504,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4530 u102 102),Z270,Z270⟩,⟨(R u71 Z1158 71),(R Z5376 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5831 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3304 126),(R Z6746 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z457,Z4794,Z457,Z457⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5514,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2454,Z6052,Z2454,Z2454⟩,⟨Z3548,(R Z7124 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z657,(R Z4949 u78 78),Z657,Z657⟩,⟨Z1720,Z5632,Z1720,Z1720⟩,⟨Z2719,Z6276,Z2719,Z2719⟩,⟨Z3830,(R (R Z7799 u99 99) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5231,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2018 71),(R Z5750 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z6616 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4594,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R Z5414 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2255,Z5860,Z2255,Z2255⟩,⟨Z3353,(R Z6802 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z522,Z4842,Z522,Z522⟩,⟨(R u31 Z1461 31),(R Z5542 u106 106),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u57 Z2518 57),Z6108,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7225 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z770,(R (R Z4980 u78 78) u102 102),Z770,Z770⟩,⟨Z1782,(R Z5657 u102 102),Z1782,Z1782⟩,⟨(R u126 Z2807 126),Z6332,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4392,Z88,Z88⟩,⟨Z1076,Z5299,Z1076,Z1076⟩,⟨(R Z2078 u102 102),(R Z5771 u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),(R Z6658 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4719 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5459 u102 102),Z1235,Z1235⟩,⟨(R Z2344 u110 110),Z5968,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3424,(R Z6876 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z561,Z4871,Z561,Z561⟩,⟨(R u31 Z1556 31),Z5577,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R Z2607 u116 116),Z6152,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3696,(R Z7349 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z5001 u78 78) u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1828,Z5676,Z1828,Z1828⟩,⟨Z2854,Z6380,Z2854,Z2854⟩,Z4014⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4474 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1124,Z5336,Z1124,Z1124⟩,⟨(R u46 Z2149 46),Z5794,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6700 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4746 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5489,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6012,Z2407,Z2407⟩,⟨Z3500,(R Z6897 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4896,Z599,Z599⟩,⟨(R u92 Z1644 92),(R (R Z5607 u102 102) u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6212,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3786,(R Z7488 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z864,(R (R Z5017 u78 78) u106 106),Z864,Z864⟩,⟨Z1873,(R Z5706 u127 127),Z1873,Z1873⟩,⟨Z2897,Z6440,Z2897,Z2897⟩,(R (R Z4082 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4096 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z5022 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R (R Z5711 u102 102) u106 106),Z1893,Z1893⟩,⟨Z2914,Z6452,Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4498,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5348,Z1129,Z1129⟩,⟨Z2194,Z5805,Z2194,Z2194⟩,⟨(R u126 Z3201 126),(R Z6712 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4768,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1326 92),(R Z5498 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2418,(R Z6022 u116 116),Z2418,Z2418⟩,⟨Z3517,(R Z6928 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z620,(R Z4922 u78 78),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5614 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R Z6228 u116 116),Z2668,Z2668⟩,⟨Z3801,(R (R Z7616 u99 99) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4240,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R Z5054 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),(R Z5736 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6516,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4554 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5388,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z5840,Z2244,Z2244⟩,⟨Z3321,(R Z6757 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4818,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u92 Z1430 92),(R Z5520 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2472,(R Z6074 u99 99),Z2472,Z2472⟩,⟨Z3566,(R Z7159 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4955 u78 78) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z5642 u127 127),Z1734,Z1734⟩,⟨(R (R Z2744 u54 54) u61 61),Z6292,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3858,(R (R Z7827 u99 99) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4338,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5253,Z1032,Z1032⟩,⟨Z2048,(R Z5756 u106 106),Z2048,Z2048⟩,⟨Z3018,(R Z6632 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z334,Z4630,Z334,Z334⟩,⟨Z1217,Z5427,Z1217,Z1217⟩,⟨Z2260,Z5866,Z2260,Z2260⟩,⟨Z3373,(R Z6835 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z544 u79 79),(R Z4854 u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1496 u95 95),(R (R Z5550 u106 106) u127 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 Z2544 121),Z6120,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R Z7275 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z780,(R Z4985 u78 78),Z780,Z780⟩,⟨Z1791,(R Z5664 u106 106),Z1791,Z1791⟩,⟨Z2826,Z6348,Z2826,Z2826⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4408,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5309 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5777 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z6670,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4734 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5467 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5978,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3433,Z6884,Z3433,Z3433⟩⟩,⟨⟨Z573,(R Z4882 u127 127),Z573,Z573⟩,⟨(R u31 Z1562 31),(R Z5583 u127 127),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2613,Z6166,Z2613,Z2613⟩,⟨Z3718,(R Z7419 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5006 u78 78) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z5686 u127 127),Z1834,Z1834⟩,⟨Z2864,Z6398,Z2864,Z2864⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4104 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R (R Z5035 u78 78) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1920 u102 102),(R (R Z5715 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2926 u116 116),(R Z6480 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4514 u102 102) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5363 u102 102) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,(R Z5810 u127 127),Z2206,Z2206⟩,⟨(R u126 Z3208 126),(R Z6724 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,Z4782,Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5502 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2428,Z6032,Z2428,Z2428⟩,⟨Z3524,Z7038,Z3524,Z3524⟩⟩,⟨⟨Z644,(R Z4935 u78 78),Z644,Z644⟩,⟨(R u65 Z1694 65),Z5623,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6240,Z2674,Z2674⟩,⟨Z3809,(R (R Z7669 u99 99) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4273 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5206,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),(R Z5741 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6526 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4570 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,Z5403,Z1196,Z1196⟩,⟨Z2248,(R Z5846 u127 127),Z2248,Z2248⟩,⟨Z3327,Z6764,Z3327,Z3327⟩⟩,⟨⟨Z493,Z4829,Z493,Z493⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5532 u102 102) u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6084,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3572,(R Z7172 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4965 u78 78) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5647,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2764,Z6300,Z2764,Z2764⟩,⟨Z3862,(R (R Z7844 u108 108) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4355,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R Z5268 u106 106),Z1049,Z1049⟩,⟨Z2061,(R (R Z5760 u106 106) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R (R Z6640 u99 99) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z5438,Z1223,Z1223⟩,⟨Z2266,(R Z5870 u127 127),Z2266,Z2266⟩,⟨Z3385,(R Z6859 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z4862 u106 106),Z548,Z548⟩,⟨(R u126 Z1530 126),Z5561,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2576,Z6128,Z2576,Z2576⟩,⟨Z3649,(R Z7287 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z802,(R (R Z4991 u78 78) u102 102),Z802,Z802⟩,⟨Z1821,(R Z5668 u106 106),Z1821,Z1821⟩,⟨Z2837,Z6356,Z2837,Z2837⟩,Z3990⟩⟩,⟨⟨⟨Z156,(R Z4426 u102 102),Z156,Z156⟩,⟨Z1105,Z5323,Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z5781 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6682 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4738 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z5480 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5988,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u92 Z578 92),Z4887,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u31 Z1569 31),Z5589,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2632,Z6184,Z2632,Z2632⟩,⟨Z3757,(R Z7464 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5010 u78 78) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z5695,Z1838,Z1838⟩,⟨(R Z2875 u127 127),Z6418,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4197,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5041 u78 78) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,(R Z5723 u102 102),Z1925,Z1925⟩,⟨(R Z2930 u116 116),Z6490,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z267,(R Z4520 u102 102),Z267,Z267⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5373 u106 106),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2228,(R Z5822 u127 127),Z2228,Z2228⟩,⟨(R u126 Z3301 126),Z6740,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z452,(R Z4789 u106 106),Z452,Z452⟩,⟨(R u92 Z1376 92),(R Z5510 u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6044,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3545,(R Z7091 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z651 u79 79),(R Z4945 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1706 u99 99),Z5628,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2683,Z6264,Z2683,Z2683⟩,⟨Z3826,(R Z7717 u99 99),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5222,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2007 71),(R (R Z5746 u102 102) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R Z6602 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4584 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),Z5409,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2252,Z5855,Z2252,Z2252⟩,⟨Z3341,(R Z6789 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z515,(R Z4838 u102 102),Z515,Z515⟩,⟨(R u92 Z1443 92),(R Z5538 u102 102),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6094 u116 116),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3608,(R Z7220 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R Z4971 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5654 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2770,Z6320,Z2770,Z2770⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4369,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1073,(R Z5275 u106 106),Z1073,Z1073⟩,⟨Z2074,(R (R Z5767 u106 106) u127 127),Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z6650 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4707 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5444 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3412,(R Z6866 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z555,(R (R Z4867 u106 106) u127 127),Z555,Z555⟩,⟨(R u126 Z1544 126),Z5566,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6146,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,(R Z7303 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4996 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1825,Z5672,Z1825,Z1825⟩,⟨Z2849,(R Z6374 u99 99),Z2849,Z2849⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4455,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1116,(R Z5330 u106 106),Z1116,Z1116⟩,⟨(R u46 Z2141 46),(R Z5786 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6694 u108 108) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4742 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5485,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z6006,Z2401,Z2401⟩,⟨Z3472,(R Z6894 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u92 Z586 92),Z4892,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u31 Z1614 31),(R (R Z5598 u102 102) u106 106),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2657,Z6202,Z2657,Z2657⟩,⟨Z3778,(R Z7483 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5014 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z5700,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2884,Z6432,Z2884,Z2884⟩,(R (R Z4078 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4213 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5046 u78 78) u127 127),Z943,Z943⟩,⟨(R u46 Z1942 46),(R (R Z5731 u102 102) u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2947 57),(R Z6506 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4534 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5377 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5832,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3305 126),Z6749,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z459,Z4797,Z459,Z459⟩,⟨(R u92 Z1426 92),Z5516,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u46 Z2456 46),Z6054,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3550,(R Z7145 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u46 Z661 46),(R Z4950 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1723,(R Z5637 u127 127),Z1723,Z1723⟩,⟨Z2735,(R Z6280 u108 108),Z2735,Z2735⟩,⟨Z3833,(R (R Z7801 u99 99) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5234 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),(R (R Z5751 u102 102) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z6620,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4602,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u20 20),Z5415,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2256,(R Z5861 u127 127),Z2256,Z2256⟩,⟨Z3355,(R Z6814 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z529,Z4844,Z529,Z529⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5543 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6110,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7244 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z771,(R (R Z4981 u78 78) u106 106),Z771,Z771⟩,⟨Z1787,(R Z5658 u102 102),Z1787,Z1787⟩,⟨(R u126 Z2809 126),(R Z6334 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4402,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R Z2079 u102 102),(R Z5772 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3047 121),(R Z6660 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4720 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5461 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u110 110),Z5970,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3425,(R Z6878 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z564,Z4872,Z564,Z564⟩,⟨(R u31 Z1557 31),Z5578,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R Z2608 u116 116),(R Z6154 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3706,(R Z7384 u108 108),Z3706,Z3706⟩⟩,⟨⟨Z811,(R (R (R Z5002 u78 78) u102 102) u106 106),Z811,Z811⟩,⟨Z1829,Z5677,Z1829,Z1829⟩,⟨Z2855,Z6384,Z2855,Z2855⟩,Z4022⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4476 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1125,(R Z5339 u127 127),Z1125,Z1125⟩,⟨Z2151,(R Z5795 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3195 126),(R Z6702 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4747 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5494,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2409,(R Z6014 u108 108),Z2409,Z2409⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩,⟨⟨Z602,(R Z4897 u127 127),Z602,Z602⟩,⟨(R u92 Z1649 92),(R Z5608 u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6216,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3789,(R (R Z7548 u99 99) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z869,(R (R Z5018 u78 78) u106 106),Z869,Z869⟩,⟨Z1874,(R Z5707 u127 127),Z1874,Z1874⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6442 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4083 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4097 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R Z5023 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1895,(R (R Z5712 u102 102) u106 106),Z1895,Z1895⟩,⟨Z2920,(R Z6468 u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5350,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z5806 u127 127),Z2196,Z2196⟩,⟨(R u126 Z3203 126),Z6713,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4774 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5499,Z1339,Z1339⟩,⟨Z2423,(R Z6024 u116 116),Z2423,Z2423⟩,⟨Z3519,(R Z6942 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4923 u78 78),Z621,Z621⟩,⟨(R u1 Z1668 1),(R Z5615 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2669,Z6232,Z2669,Z2669⟩,⟨Z3803,(R Z7627 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5055 u78 78) u127 127),Z969,Z969⟩,⟨(R u7 Z1987 7),(R (R Z5737 u102 102) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6518 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4556 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1177 u95 95),(R Z5396 u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2245,Z5841,Z2245,Z2245⟩,⟨Z3322,(R Z6760 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z490 u106 106),Z4822,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5521 u102 102),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2488,(R Z6076 u99 99),Z2488,Z2488⟩,⟨Z3568,(R Z7163 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4956 u78 78) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5643,Z1741,Z1741⟩,⟨Z2757,Z6294,Z2757,Z2757⟩,⟨Z3859,(R (R (R Z7828 u99 99) u108 108) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5257 u127 127),Z1044,Z1044⟩,⟨Z2052,(R Z5757 u106 106),Z2052,Z2052⟩,⟨(R u57 Z3019 57),(R Z6634 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5429,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2261,(R Z5867 u127 127),Z2261,Z2261⟩,⟨Z3380,(R Z6837 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z545 u79 79),(R Z4856 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1497 u95 95),Z5551,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 Z2547 121),Z6122,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R (R Z7276 u99 99) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z782,(R Z4987 u78 78),Z782,Z782⟩,⟨Z1818,(R Z5665 u106 106),Z1818,Z1818⟩,⟨Z2827,Z6350,Z2827,Z2827⟩,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4416,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5310,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2105,(R (R Z5778 u106 106) u127 127),Z2105,Z2105⟩,⟨(R Z3069 u127 127),Z6672,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4735 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z5468 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5980,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3437,Z6885,Z3437,Z3437⟩⟩,⟨⟨Z574,Z4883,Z574,Z574⟩,⟨(R u31 Z1563 31),(R Z5585 u127 127),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2619,Z6168,Z2619,Z2619⟩,⟨Z3729,(R Z7421 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5007 u78 78) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z5691,Z1835,Z1835⟩,⟨(R Z2872 u127 127),Z6400,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4112 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5036 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u102 102),(R (R (R Z5716 u102 102) u106 106) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2927 u116 116),Z6484,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4515 u102 102) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5366 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5812,Z2207,Z2207⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6727 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z441,Z4784,Z441,Z441⟩,⟨(R u92 Z1369 92),Z5503,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2429,Z6038,Z2429,Z2429⟩,⟨Z3528,(R Z7049 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4937 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1695 65),Z5625,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2677,Z6244,Z2677,Z2677⟩,⟨Z3818,(R (R Z7683 u108 108) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5212 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1995 7),(R Z5743 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6528 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4571 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,Z5405,Z1197,Z1197⟩,⟨Z2249,Z5850,Z2249,Z2249⟩,⟨Z3328,(R Z6772 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z499,Z4835,Z499,Z499⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5534 u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6086 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3589,(R Z7184 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4966 u78 78),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1761 u102 102),(R Z5649 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2766,Z6304,Z2766,Z2766⟩,⟨Z3863,(R (R Z7849 u108 108) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4358,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,(R Z5270 u106 106),Z1058,Z1058⟩,⟨Z2062,(R Z5761 u106 106),Z2062,Z2062⟩,⟨(R u57 Z3029 57),(R Z6644 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4686,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5439,Z1224,Z1224⟩,⟨Z2295,(R Z5871 u127 127),Z2295,Z2295⟩,⟨Z3386,(R Z6861 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z550,(R Z4863 u106 106),Z550,Z550⟩,⟨(R u126 Z1533 126),Z5562,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6138,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3651,(R (R Z7288 u108 108) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z803,(R (R Z4992 u78 78) u106 106),Z803,Z803⟩,⟨Z1822,(R Z5669 u106 106),Z1822,Z1822⟩,⟨Z2839,Z6358,Z2839,Z2839⟩,Z4002⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4430 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,Z5325,Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6684 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R Z4739 u78 78),Z386,Z386⟩,⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5998,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3469,Z6889,Z3469,Z3469⟩⟩,⟨⟨(R u92 Z580 92),(R Z4888 u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u31 Z1574 31),Z5590,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2634,Z6188,Z2634,Z2634⟩,⟨Z3763,(R (R Z7470 u99 99) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨(R Z2876 u127 127),(R Z6422 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4069 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5042 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z1926 46),(R (R Z5724 u102 102) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),Z6492,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R Z4524 u102 102),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5374 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2234,Z5828,Z2234,Z2234⟩,⟨(R u126 Z3302 126),(R Z6741 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z453,Z4790,Z453,Z453⟩,⟨(R Z1393 u95 95),(R Z5511 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6046,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3546,(R Z7103 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z653,(R Z4946 u78 78),Z653,Z653⟩,⟨Z1712,Z5629,Z1712,Z1712⟩,⟨(R Z2689 u20 20),(R Z6268 u99 99),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3828,(R (R Z7728 u108 108) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4294,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5224 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),(R Z5747 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z6604 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4586 u106 106) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),Z5410,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2253,(R Z5856 u127 127),Z2253,Z2253⟩,⟨Z3351,Z6790,Z3351,Z3351⟩⟩,⟨⟨Z518,(R Z4839 u106 106),Z518,Z518⟩,⟨Z1447,(R Z5539 u102 102),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6096 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z7223 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4972 u78 78),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1770,(R Z5655 u102 102),Z1770,Z1770⟩,⟨(R u126 Z2800 126),(R Z6324 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4372,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,Z5283,Z1074,Z1074⟩,⟨Z2075,(R Z5768 u106 106),Z2075,Z2075⟩,⟨(R u57 Z3033 57),(R Z6652 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4716,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R Z5453 u127 127),Z1228,Z1228⟩,⟨Z2336,Z5958,Z2336,Z2336⟩,⟨Z3413,(R (R Z6867 u99 99) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z557,Z4869,Z557,Z557⟩,⟨(R Z1547 u78 78),Z5573,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2596,Z6148,Z2596,Z2596⟩,⟨Z3689,(R Z7328 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4999 u78 78),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1826,Z5673,Z1826,Z1826⟩,⟨Z2850,(R Z6376 u99 99),Z2850,Z2850⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4456,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1119,Z5332,Z1119,Z1119⟩,⟨(R u46 Z2143 46),(R (R Z5787 u106 106) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6696 u108 108) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4744 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1282,(R Z5487 u127 127),Z1282,Z1282⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩,⟨⟨(R u92 Z589 92),(R Z4893 u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5600 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6206 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3780,(R (R Z7484 u108 108) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5015 u78 78) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5704 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2885,(R Z6434 u108 108),Z2885,Z2885⟩,(R (R Z4079 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4214 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R Z5048 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R Z5732 u102 102),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6508 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4535 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1165 71),(R Z5379 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5834 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3306 126),Z6751,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z462,(R Z4798 u127 127),Z462,Z462⟩,⟨(R u92 Z1427 92),Z5517,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2459,Z6056,Z2459,Z2459⟩,⟨Z3551,(R Z7148 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z663,(R (R Z4951 u78 78) u127 127),Z663,Z663⟩,⟨Z1724,Z5639,Z1724,Z1724⟩,⟨Z2738,Z6284,Z2738,Z2738⟩,⟨Z3835,(R (R Z7813 u108 108) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4326 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5237 u106 106),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5753 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4610,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z5418,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2257,(R Z5862 u127 127),Z2257,Z2257⟩,⟨Z3357,Z6815,Z3357,Z3357⟩⟩,⟨⟨Z535,Z4847,Z535,Z535⟩,⟨Z1479,(R Z5545 u106 106),Z1479,Z1479⟩,⟨(R u121 Z2538 121),Z6114,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,Z7247,Z3619,Z3619⟩⟩,⟨⟨Z774,(R Z4982 u78 78),Z774,Z774⟩,⟨Z1788,(R Z5660 u102 102),Z1788,Z1788⟩,⟨(R u126 Z2813 126),Z6340,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4405,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨(R Z2080 u102 102),(R (R Z5773 u106 106) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3048 121),Z6664,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4722,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5464 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u110 110),Z5972,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,(R (R Z6879 u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z569 u28 28),Z4873,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u31 Z1558 31),(R Z5580 u127 127),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2610 u116 116),Z6160,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3708,(R (R Z7393 u108 108) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5003 u78 78) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z5678,Z1831,Z1831⟩,⟨Z2857,(R Z6386 u108 108),Z2857,Z2857⟩,Z4026⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4486,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1126,Z5340,Z1126,Z1126⟩,⟨(R u46 Z2154 46),Z5800,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3197 126),(R Z6704 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4748 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5495,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,(R Z6016 u108 108),Z2413,Z2413⟩,⟨Z3503,(R Z6899 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z605,(R Z4900 u127 127),Z605,Z605⟩,⟨(R Z1656 u95 95),(R Z5609 u106 106),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6218 u108 108),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3794,(R (R Z7562 u108 108) u116 116),Z3794,Z3794⟩⟩,⟨⟨Z873,(R (R Z5019 u78 78) u106 106),Z873,Z873⟩,⟨Z1879,(R (R Z5708 u102 102) u106 106),Z1879,Z1879⟩,⟨(R (R Z2900 u54 54) u64 64),Z6446,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4084 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4099 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5026 u78 78),Z897,Z897⟩,⟨Z1897,(R (R Z5713 u102 102) u106 106),Z1897,Z1897⟩,⟨Z2924,Z6472,Z2924,Z2924⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5353 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z5808,Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z6715,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4775,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨Z2425,Z6028,Z2425,Z2425⟩,⟨Z3521,Z6976,Z3521,Z3521⟩⟩,⟨⟨Z623,(R (R Z4926 u78 78) u102 102),Z623,Z623⟩,⟨(R u1 Z1672 1),(R (R Z5616 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6234,Z2671,Z2671⟩,⟨Z3805,(R (R Z7628 u108 108) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R (R Z5056 u78 78) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),(R Z5738 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6520 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4562 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5398,Z1182,Z1182⟩,⟨Z2246,(R Z5842 u127 127),Z2246,Z2246⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4826,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5522 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2489,Z6078,Z2489,Z2489⟩,⟨Z3569,(R (R Z7168 u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4959 u78 78),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1754,Z5644,Z1754,Z1754⟩,⟨Z2758,Z6296,Z2758,Z2758⟩,⟨Z3860,(R (R Z7829 u99 99) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4346,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5258 u102 102) u106 106),Z1046,Z1046⟩,⟨Z2053,(R Z5758 u106 106),Z2053,Z2053⟩,⟨(R u57 Z3020 57),(R Z6636 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4646 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R Z5433 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2262,(R Z5868 u127 127),Z2262,Z2262⟩,⟨Z3382,(R Z6856 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4859 u106 106),Z546,Z546⟩,⟨Z1498,Z5559,Z1498,Z1498⟩,⟨(R u121 Z2548 121),Z6124,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7277 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z783,(R Z4989 u78 78),Z783,Z783⟩,⟨Z1819,(R Z5666 u106 106),Z1819,Z1819⟩,⟨Z2830,Z6352,Z2830,Z2830⟩,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5314,Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5779 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z6676 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4736 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5470 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5984,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩,⟨⟨(R u92 Z575 92),Z4884,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u31 Z1566 31),(R Z5586 u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2620,Z6172,Z2620,Z2620⟩,⟨Z3754,(R Z7430 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5008 u78 78) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5692 u127 127),Z1836,Z1836⟩,⟨(R Z2873 u127 127),Z6404,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4114 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5039 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1922 u102 102),(R Z5717 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2928,(R Z6486 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4516 u102 102) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5367 u102 102),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2212,(R Z5815 u127 127),Z2212,Z2212⟩,⟨(R u31 Z3231 31),Z6731,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z446,Z4785,Z446,Z446⟩,⟨(R u92 Z1370 92),(R Z5505 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2432,Z6040,Z2432,Z2432⟩,⟨Z3530,(R Z7064 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4941 u78 78) u102 102),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,Z6248,Z2678,Z2678⟩,⟨Z3823,(R (R Z7714 u99 99) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4275 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),Z5218,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),(R Z5744 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6530,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4578 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1198,Z5406,Z1198,Z1198⟩,⟨Z2250,(R Z5852 u127 127),Z2250,Z2250⟩,⟨Z3335,(R Z6775 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z503,Z4836,Z503,Z503⟩,⟨(R u92 Z1439 92),(R Z5535 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6088 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3591,(R Z7198 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4968 u78 78) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u106 106),(R Z5651 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2767,Z6308,Z2767,Z2767⟩,⟨Z3864,(R (R Z7851 u108 108) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z5272 u106 106),Z1070,Z1070⟩,⟨Z2064,(R Z5763 u106 106),Z2064,Z2064⟩,⟨(R u57 Z3030 57),(R (R Z6646 u99 99) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4690 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z5441,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2299 46),(R Z5872 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3388,(R Z6864 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z551,(R Z4865 u106 106),Z551,Z551⟩,⟨(R u126 Z1535 126),Z5563,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6142 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3663,(R Z7290 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z804,(R Z4993 u78 78),Z804,Z804⟩,⟨Z1823,(R Z5670 u106 106),Z1823,Z1823⟩,⟨Z2842,Z6360,Z2842,Z2842⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨Z163,Z4434,Z163,Z163⟩,⟨Z1110,Z5327,Z1110,Z1110⟩,⟨(R u121 Z2128 121),(R Z5783 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6688,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4740 u78 78) u102 102),Z387,Z387⟩,⟨(R u121 Z1277 121),Z5483,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6002 u99 99),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3470,Z6890,Z3470,Z3470⟩⟩,⟨⟨Z583,Z4889,Z583,Z583⟩,⟨(R u31 Z1577 31),Z5591,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨Z2635,Z6190,Z2635,Z2635⟩,⟨Z3775,(R (R Z7472 u99 99) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5012 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5697 u127 127),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R Z2877 u127 127),(R Z6424 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4206,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R Z5044 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,(R Z5725 u102 102),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6502,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4526 u102 102),Z269,Z269⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5375 u106 106),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5829,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3303 126),(R Z6744 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z456,Z4793,Z456,Z456⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5513,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6048,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3547,(R Z7114 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z654,(R Z4947 u78 78),Z654,Z654⟩,⟨Z1715,(R Z5631 u127 127),Z1715,Z1715⟩,⟨(R Z2691 u20 20),Z6272,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3829,(R Z7729 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5227,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2013 71),(R (R Z5749 u102 102) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z6614 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4590,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,(R Z5411 u127 127),Z1206,Z1206⟩,⟨Z2254,(R Z5859 u127 127),Z2254,Z2254⟩,⟨Z3352,(R Z6791 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z519,Z4840,Z519,Z519⟩,⟨(R u31 Z1458 31),(R (R Z5541 u102 102) u127 127),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u57 Z2512 57),Z6100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7224,Z3611,Z3611⟩⟩,⟨⟨Z758,(R (R Z4978 u78 78) u127 127),Z758,Z758⟩,⟨Z1779,(R Z5656 u102 102),Z1779,Z1779⟩,⟨(R u126 Z2803 126),Z6328,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4390,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5296,Z1075,Z1075⟩,⟨Z2076,(R Z5769 u106 106),Z2076,Z2076⟩,⟨(R u57 Z3034 57),Z6656,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4718 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1232,(R (R Z5454 u102 102) u106 106),Z1232,Z1232⟩,⟨(R Z2342 u110 110),Z5964,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,(R Z6874 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z559,Z4870,Z559,Z559⟩,⟨(R u31 Z1554 31),Z5575,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2605,Z6150,Z2605,Z2605⟩,⟨Z3691,(R Z7339 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5000 u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1827,Z5674,Z1827,Z1827⟩,⟨Z2852,Z6378,Z2852,Z2852⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4470 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1123,Z5334,Z1123,Z1123⟩,⟨(R u46 Z2147 46),(R (R Z5788 u106 106) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6698 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4745 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5488,Z1296,Z1296⟩,⟨Z2404,Z6010,Z2404,Z2404⟩,⟨Z3498,Z6896,Z3498,Z3498⟩⟩,⟨⟨(R Z594 u108 108),Z4895,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1643 92),(R Z5601 u102 102),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2661 u116 116),(R Z6208 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R Z7485 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z859,(R (R Z5016 u78 78) u106 106),Z859,Z859⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨Z2888,(R Z6436 u108 108),Z2888,Z2888⟩,(R (R Z4080 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R Z5049 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),(R Z5733 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6510,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4542 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5380 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2241 u99 99),(R Z5836 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3318,Z6753,Z3318,Z3318⟩⟩,⟨⟨(R Z487 u78 78),(R Z4803 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5518,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2461,Z6058,Z2461,Z2461⟩,⟨Z3563,(R (R Z7154 u99 99) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u46 Z665 46),(R Z4952 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1726,Z5640,Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6286 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3837,(R (R Z7823 u99 99) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4330 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,Z5243,Z1025,Z1025⟩,⟨(R Z2024 u99 99),(R Z5754 u106 106),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6628,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4614,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R Z5421 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2258,Z5864,Z2258,Z2258⟩,⟨Z3359,(R Z6825 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u79 79),(R Z4848 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1481,(R Z5546 u106 106),Z1481,Z1481⟩,⟨(R u121 Z2541 121),Z6116,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7268 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z775,(R Z4983 u78 78),Z775,Z775⟩,⟨Z1789,(R Z5661 u102 102),Z1789,Z1789⟩,⟨(R u126 Z2816 126),(R Z6342 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4406,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5307,Z1082,Z1082⟩,⟨Z2081,(R Z5774 u106 106),Z2081,Z2081⟩,⟨(R u121 Z3058 121),(R Z6666 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4726 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z5465 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5974,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,(R Z6880 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z570 u28 28),Z4874,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u31 Z1559 31),Z5581,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2611,(R Z6162 u116 116),Z2611,Z2611⟩,⟨Z3713,(R Z7394 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5004 u78 78) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,(R Z5679 u127 127),Z1832,Z1832⟩,⟨Z2858,Z6392,Z2858,Z2858⟩,Z4034⟩⟩,⟨⟨⟨Z189,Z4490,Z189,Z189⟩,⟨Z1127,Z5344,Z1127,Z1127⟩,⟨(R Z2160 u58 58),Z5802,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3199 126),Z6708,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5496,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2415,Z6018,Z2415,Z2415⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩,⟨⟨Z609,Z4901,Z609,Z609⟩,⟨Z1659,(R Z5610 u106 106),Z1659,Z1659⟩,⟨(R Z2665 u99 99),Z6224,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3799,(R (R Z7614 u99 99) u108 108),Z3799,Z3799⟩⟩,⟨⟨Z882,(R (R (R Z5020 u78 78) u106 106) u127 127),Z882,Z882⟩,⟨Z1885,(R (R Z5709 u102 102) u106 106),Z1885,Z1885⟩,⟨(R (R Z2904 u54 54) u64 64),Z6448,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4086 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29126 ok29126)
