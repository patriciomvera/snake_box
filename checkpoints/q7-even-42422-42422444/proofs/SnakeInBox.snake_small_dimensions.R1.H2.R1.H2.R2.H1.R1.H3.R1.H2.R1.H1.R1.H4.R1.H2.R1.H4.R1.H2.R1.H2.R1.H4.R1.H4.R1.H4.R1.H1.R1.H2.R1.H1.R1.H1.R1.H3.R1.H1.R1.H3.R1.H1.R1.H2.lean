import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102264782405656) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 116561118134336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159877) (lf 7969930263337716285448) (lf 7047159877) (lf 7047159877)) (lf 9076843046387410583718)) (node (node (lf 647199) (lf 9150395794262824747036) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1130484879725854732) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7305766419586253045782) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 7822230220957885309074) (lf 123158993305676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307581975) (lf 1130500274633703462) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8560226092389193351210) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 10537361557) (lf 7822257255745224917044) (lf 10537361557) (lf 10537361557)) (node (lf 106115691372703) (lf 1130534363923857512) (lf 106115691372703) (lf 106115691372703)) (lf 123710025162959) (lf 3375445))) (node (node (node (lf 1409359877) (lf 6863008534118911098904) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 131955086458956) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13826097355) (lf 7305577262904345001996) (lf 13826097355) (lf 13826097355)) (lf 7449894987)) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1130488178797658132) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 8560262110191096102934) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 958549)) (node (node (lf 118209782145171) (lf 1835104) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 1130525563669954602) (lf 4362526773) (lf 4362526773)) (node (lf 5973401625) (lf 8781650074967428808752) (lf 5973401625) (lf 5973401625)) (lf 3440925)) (node (node (lf 1302683) (lf 116560312827956) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 7969660047360073564168) (lf 5033746499) (lf 5033746499)) (lf 15101321433) (lf 3375457))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 136353804124246) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849485) (lf 7674611223571009454092) (lf 121509793849485) (lf 121509793849485)) (lf 7584211023)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 1130507970141470742) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510599237843) (lf 7969786163542802956324) (lf 121510599237843) (lf 121510599237843)) (lf 2039929)) (node (node (lf 5972893705) (lf 8264961094718503436332) (lf 5972893705) (lf 5972893705)) (node (lf 34638576115739) (lf 1130517868430622782) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 7674737355146901635140) (lf 136904298930389) (lf 136904298930389)) (lf 3178801)) (node (node (lf 12953297049) (lf 7822284278442500816950) (lf 12953297049) (lf 12953297049)) (node (lf 13758931139) (lf 8191093033839028895752) (lf 13758931139) (lf 13758931139)) (lf 15235326117) (lf 3408241))) (node (node (node (lf 9887797121270329483268) (lf 131951865233436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238059478307651596) (lf 1130485978969063432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 7674521155976508391444) (lf 6375989323) (lf 6375989323)) (lf 62129454063665)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1130514567479771162) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 7969885243834116915238) (lf 52232775720983) (lf 52232775720983)) (lf 3227907)) (node (node (lf 3959676955) (lf 112161729380396) (lf 3959676955) (lf 3959676955)) (node (lf 4362575925) (lf 1130531063107223622) (lf 4362575925) (lf 4362575925)) (node (lf 190221015138330) (lf 8560226109981379395658) (lf 190221015138330) (lf 190221015138330)) (lf 3309887)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121538) (lf 7674701293364533772296) (lf 126458200121538) (lf 126458200121538)) (lf 128108608643239) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 123158187999296) (lf 12148056227) (lf 12148056227)) (node (lf 5973352457) (lf 8560262102494514708488) (lf 5973352457) (lf 5973352457)) (lf 66528037642343)) (node (node (lf 1433745) (lf 8855256896282189807644) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 1130494775330652172) (lf 7449600047) (lf 7449600047)) (node (lf 7584096337) (lf 8781505945485701529622) (lf 7584096337) (lf 7584096337)) (lf 2056439)) (node (node (lf 1237015) (lf 1671244) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1130514568285077542) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 7231979457584931782704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 10537312397) (lf 9150422829054728552500) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299262110) (lf 6051162634893771505672) (lf 864796144299262110) (lf 864796144299262110)) (lf 123160269340830) (lf 3490133))) (node (node (node (lf 2483134469) (lf 7822284261949826400280) (lf 2483134469) (lf 2483134469)) (node (lf 100067236438178) (lf 9150548947436481200212) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388921925) (lf 8191020978444014092300) (lf 44535388921925) (lf 44535388921925)) (lf 1630363545496207434)) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 1130500273425743892) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 712787) (lf 7674728324857902694426) (lf 712787) (lf 712787)) (lf 8121147479)) (node (node (lf 963870386017198226) (lf 136355548954736) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120705079) (lf 1130511270421233712) (lf 8120705079) (lf 8120705079)) (node (lf 53332287332377) (lf 7969876249829001691198) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 10671579287) (lf 9150620987438333214772) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 7231799291609604079624) (lf 15235326147) (lf 15235326147)) (lf 15101305041) (lf 3490145))) (node (node (node (lf 1188963496839159812) (lf 117657945423896) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 102266125508770) (lf 136354475212896) (lf 102266125508770) (lf 102266125508770)) (node (lf 121509793800333) (lf 7674638245168773726220) (lf 121509793800333) (lf 121509793800333)) (lf 132507192058031)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1130517865746268182) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 8781650068370359042084) (lf 117112149942421) (lf 117112149942421)) (lf 136905708339416)) (node (node (lf 10268893321) (lf 7527109346167288709164) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 1130534361105285182) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454570708) (lf 7969930296323065118788) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326257)) (node (node (lf 15101075613) (lf 8855355989767643299894) (lf 15101075613) (lf 15101075613)) (node (lf 13758931077) (lf 7969741112153366380552) (lf 13758931077) (lf 13758931077)) (lf 127558517031076) (lf 3359091))) (node (node (node (lf 112711552868493) (lf 6862963500321660567580) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1130496974085505032) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 7969876226739257507860) (lf 7449862223) (lf 7449862223)) (lf 132507192074417)) (node (node (lf 117110136283283) (lf 131953878499386) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1130531060154433562) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 8560226090190170095654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 102814874558611) (lf 8855446056262632734764) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 1130525565817438282) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 8781623070961850581072) (lf 14832804045) (lf 14832804045)) (lf 3506497)) (node (node (lf 6644097059) (lf 8486457139288823463994) (lf 6644097059) (lf 6644097059)) (node (lf 5973270597) (lf 7453367386077380771848) (lf 5973270597) (lf 5973270597)) (lf 135805324288199) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 1245208) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 116561923440716) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (lf 16175145191)) (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1130511268005314572) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 8191237156723686408214) (lf 132506252353743) (lf 132506252353743)) (lf 2056419)) (node (node (lf 10256777031044749778962) (lf 131955623329876) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 135802505322647) (lf 1130534359494672422) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 7969876242132420296752) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 990878240020267148) (lf 9150449850652492824628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592317) (lf 7231754255613330292744) (lf 4362592317) (lf 4362592317)) (lf 1843297) (lf 3424599))) (node (node (node (lf 9463472261) (lf 7896125281440327368728) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 126458065109076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124497688531386436) (lf 7453160222693544607756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 925805)) (node (node (lf 1450129) (lf 116559775957036) (lf 1450129) (lf 1450129)) (node (lf 132504104607919) (lf 1130517865612050452) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134467) (lf 8191291202118238208026) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 13745439023113) (lf 7084360466799689891884) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606745) (lf 1130517867491098672) (lf 8120606745) (lf 8120606745)) (node (lf 8120967257) (lf 8560181067388035842110) (lf 8120967257) (lf 8120967257)) (lf 3260711)) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8191029983444245594120) (lf 14161633475) (lf 14161633475)) (lf 843875) (lf 3391851))) (node (node (node (lf 10201669764) (lf 136349643374616) (lf 10201669764) (lf 10201669764)) (node (lf 33538393350187) (lf 137998105485324) (lf 33538393350187) (lf 33538393350187)) (node (lf 990904631520952460) (lf 7674728317161321299980) (lf 990904631520952460) (lf 990904631520952460)) (lf 131957436039342)) (node (node (lf 7748434236364146507923) (lf 1474612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1130534358420930582) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 7969849215037097885734) (lf 121510330671253) (lf 121510330671253)) (lf 16712007896)) (node (node (lf 14563877013) (lf 102266124582956) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 1130522266879852612) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867454570648) (lf 7969930297422576746566) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227961)) (node (node (lf 15101075601) (lf 9150539923744552026166) (lf 15101075601) (lf 15101075601)) (node (lf 6912925767) (lf 7674611221371986198536) (lf 6912925767) (lf 6912925767)) (lf 61029942616135) (lf 3408249))) (node (node (node (lf 774704907479523460) (lf 9150359765465805717532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119165653132) (lf 1130512367248523272) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040730831) (lf 6272586621870053474326) (lf 16040730831) (lf 16040730831)) (lf 132507124957360)) (node (node (lf 117108257235077) (lf 116561118134336) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148048020) (lf 1130500274499485732) (lf 12148048020) (lf 12148048020)) (node (lf 122610110881991) (lf 7969786166841337839658) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 102265051635858) (lf 131952938975276) (lf 102265051635858) (lf 102265051635858)) (node (lf 96111964126363120197550110) (lf 1130525566220091472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 8781695132953935151192) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (node (lf 7047094343) (lf 8560172030501967134728) (lf 7047094343) (lf 7047094343)) (lf 127008828350631) (lf 6346382606463792283672)))) (node (node (node (node (lf 1597603) (lf 8855211858086892765208) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 9150593979034708475980) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 6272559594774731063308) (lf 614467) (lf 614467)) (lf 136355549880550)) (node (node (lf 3288473613) (lf 9150539909450900865052) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1130522263121756172) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670284) (lf 7674755344256643710998) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1859763)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 1130512369530224682) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288983) (lf 8191291214212866113584) (lf 6510288983) (lf 6510288983)) (lf 3195163)) (node (node (lf 6375596059) (lf 112162266251316) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 8190984947447971807240) (lf 12953575601) (lf 12953575601)) (lf 193520556769360) (lf 3473755))) (node (node (node (lf 10000375941) (lf 112160387203096) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702001000833058) (lf 9150593984532266614870) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 121510062301387) (lf 7969732107153134878732) (lf 121510062301387) (lf 121510062301387)) (lf 7584194605)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 1130493676490096662) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486623812) (lf 7010528450110397169700) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577781975)) (node (node (lf 5972893719) (lf 8855247897879028072492) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058732671000) (lf 1130534360165761072) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 136903762043093) (lf 8560226103384309628990) (lf 136903762043093) (lf 136903762043093)) (lf 3244331)) (node (node (lf 12953313433) (lf 8486340043499488362550) (lf 12953313433) (lf 12953313433)) (node (lf 5704818755) (lf 7674539163777948139528) (lf 5704818755) (lf 5704818755)) (lf 15504007363) (lf 3260783))) (node (node (node (lf 42333143965709) (lf 102265050841116) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964965) (lf 138002266234954) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 8560262104693537964044) (lf 5436465223) (lf 5436465223)) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1130500273828397082) (lf 12282388643) (lf 12282388643)) (node (lf 990909030104334484) (lf 7305793449980110340134) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056413)) (node (node (lf 1269787) (lf 7896125292435443646508) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 1130514570432561222) (lf 4362575931) (lf 4362575931)) (node (lf 6375956507) (lf 8560262136579375169606) (lf 6375956507) (lf 6375956507)) (lf 3506491)) (node (node (lf 1008911880251736208) (lf 123157516910646) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 127008023044291) (lf 7674638242969750470664) (lf 127008023044291) (lf 127008023044291)) (lf 65428391780391) (lf 3506553))) (node (node (node (lf 918828892453707908) (lf 7527082315773431414812) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719399) (lf 1130525561388253192) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7010510428015306260502) (lf 14966972615) (lf 14966972615)) (lf 974965)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 1130514568150859812) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 7674728333653995716650) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 33537051025429) (lf 7822239241346715402292) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691405495) (lf 1130531064315183192) (lf 106115691405495) (lf 106115691405495)) (lf 53332690001999) (lf 3440973)) (node (node (lf 12013887651) (lf 112163071557696) (lf 12013887651) (lf 12013887651)) (node (lf 7047012361) (lf 8560181037701221892104) (lf 7047012361) (lf 7047012361)) (lf 135805189808295) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 105563317338136) (lf 286725) (lf 286725)) (node (lf 1315075282931302404) (lf 9150548936441364922432) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5973254153) (lf 8191291192222633558024) (lf 5973254153) (lf 5973254153)) (lf 9076870068535266164902)) (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1130485979237498892) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 7453340372176197894166) (lf 6510223437) (lf 6510223437)) (lf 811091)) (node (node (lf 7822230218758660702340) (lf 126457528238156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170161703) (lf 1130507971215212582) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571270) (lf 8191327239711350259754) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 10537361549) (lf 8264979113515059462196) (lf 10537361549) (lf 10537361549)) (node (lf 7084410014100092207262) (lf 5460866824533992112136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123710025162911) (lf 3391829))) (node (node (node (lf 2483101701) (lf 9150404799263056248856) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 136353133035596) (lf 100617059360931) (lf 100617059360931)) (node (lf 13691871426) (lf 7453151215494289850380) (lf 13691871426) (lf 13691871426)) (lf 7449894955)) (node (node (lf 9731940489) (lf 131951865233436) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 1130493676355878932) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8781650060673777647638) (lf 1728595) (lf 1728595)) (lf 958517)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421721) (lf 1130531061228175402) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882073) (lf 8781695110963702595632) (lf 66526426882073) (lf 66526426882073)) (lf 3490077)) (node (node (lf 1302679) (lf 117659824472116) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 6124994647185017716744) (lf 13356277955) (lf 13356277955)) (lf 15101321425) (lf 3408225))) (node (node (node (lf 13221798021) (lf 8265105198911463276568) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654370) (lf 126458870415456) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 121510062301381) (lf 7969759128750899150860) (lf 121510062301381) (lf 121510062301381)) (lf 7449927759)) (node (node (lf 12013707411) (lf 112162266251316) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880016) (lf 1130511268676403222) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307530437) (lf 8560081973902582349860) (lf 119311307530437) (lf 119311307530437)) (lf 8121032793)) (node (node (lf 10268893333) (lf 8855256905078282829868) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 1130522266477199422) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 7969885260326791331908) (lf 123709622493337) (lf 123709622493337)) (lf 3211569)) (node (node (lf 15100780697) (lf 105565330604086) (lf 15100780697) (lf 15100780697)) (node (lf 14295802051) (lf 7231871349203642138632) (lf 14295802051) (lf 14295802051)) (lf 15637979301) (lf 3457393))) (node (node (node (lf 9887797121271134814221) (lf 136349911810076) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 97318390292645) (lf 1130488177992351752) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7969669061156398088212) (lf 7449731147) (lf 7449731147)) (lf 13577312605488510992464)) (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074901) (lf 1130517866014703642) (lf 4094074901) (lf 4094074901)) (node (lf 48934106488855) (lf 8560181054193896308774) (lf 48934106488855) (lf 48934106488855)) (lf 3252619)) (node (node (lf 3959644179) (lf 8265096202707324796972) (lf 3959644179) (lf 3959644179)) (node (lf 4362575917) (lf 1130534361642156102) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 8560262138778398425162) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 2885984291) (lf 9150503897146556252218) (lf 2885984291) (lf 2885984291)) (node (lf 126458200178887) (lf 7969849198544423469064) (lf 126458200178887) (lf 126458200178887)) (lf 135805726957799) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 126454038577176) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 126456722931776) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094281) (lf 8781623031379431981064) (lf 7047094281) (lf 7047094281)) (lf 7584161895)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1130496974353940492) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 7305793441184017317910) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023651)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 1130517866820010022) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 7969849220534656024624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178773)) (node (node (lf 14832345237) (lf 102266661453876) (lf 14832345237) (lf 14832345237)) (node (lf 864796144030826654) (lf 6124949611188743929864) (lf 864796144030826654) (lf 864796144030826654)) (lf 123160269275294) (lf 3539285))) (node (node (node (lf 4630618117) (lf 7896071238244798824472) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504802) (lf 8855446078252865290324) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921869) (lf 8559955859918876213260) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545496207402)) (node (node (lf 1187977) (lf 102266124582956) (lf 1187977) (lf 1187977)) (node (lf 11216124835161333678096) (lf 1130507970007253012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430150867) (lf 8191237158922709663770) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 963870386419859607) (lf 1966192) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120623129) (lf 1130512369932877872) (lf 8120623129) (lf 8120623129)) (node (lf 8120901717) (lf 8781532989073698357310) (lf 8120901717) (lf 8120901717)) (lf 3162407)) (node (node (lf 12819095707) (lf 126455917625396) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 7305586267904576503816) (lf 13624729795) (lf 13624729795)) (lf 15101272273) (lf 3514795))) (node (node (node (lf 83572548509828) (lf 8855446045267516456984) (lf 83572548509828) (lf 83572548509828)) (node (lf 102266259726498) (lf 131956831289446) (lf 102266259726498) (lf 102266259726498)) (node (lf 990906280989769924) (lf 7969786150348663422988) (lf 990906280989769924) (lf 990906280989769924)) (lf 131957436235982)) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1130522263792844822) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 7010528451209908797478) (lf 121510599237829) (lf 121510599237829)) (lf 16712122600)) (node (node (lf 14563877015) (lf 8264979109117012951084) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 1130512371275055172) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627905638552) (lf 8560226106682844512324) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3424565)) (node (node (lf 12953264273) (lf 9150503894947532996662) (lf 12953264273) (lf 12953264273)) (node (lf 14295801989) (lf 8191102041038283653128) (lf 14295801989) (lf 14295801989)) (lf 15168209060) (lf 3391859))) (node (node (node (lf 95118293049477) (lf 7084324429206577840156) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 1130500272620437512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 7674755343157132083220) (lf 14027448523) (lf 14027448523)) (lf 132507191877809)) (node (node (lf 99516339658901) (lf 136351925076026) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148162724) (lf 1130534358689366042) (lf 12148162724) (lf 12148162724)) (node (lf 103367511405016791359471638) (lf 8191327237512327004198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3482023)) (node (node (lf 837756402579759250) (lf 9150593961442522431532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094009373) (lf 1130531063375659082) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 8560289163674697580624) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (node (lf 7047012421) (lf 7674728314962298044424) (lf 7047012421) (lf 7047012421)) (lf 128108608413863) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 6641602569237720039448) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 9150548943038434689100) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5167996995) (lf 5682263784414951669772) (lf 5167996995) (lf 5167996995)) (lf 16712016103)) (node (node (lf 113261375897744) (lf 9150449837458353291292) (lf 113261375897744) (lf 113261375897744)) (node (lf 11745452199) (lf 1130512367516958732) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 7674737329858134196246) (lf 132506252353741) (lf 132506252353741)) (lf 2056403)) (node (node (lf 10256777044238889312274) (lf 136353669906516) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 135801968320663) (lf 1130500274902138922) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 7674737344151785357360) (lf 5973401685) (lf 5973401685)) (lf 3277079)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 7305541231908302716936) (lf 35738356260913) (lf 35738356260913)) (lf 53332690018385) (lf 3359067))) (node (node (node (lf 10000343173) (lf 8265060162915189489688) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 7674521151578461880332) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 893005)) (node (node (lf 1712273) (lf 117659287601196) (lf 1712273) (lf 1712273)) (node (lf 106114751766673) (lf 1130525562193559572) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 8191327230915257237530) (lf 14430134419) (lf 14430134419)) (lf 16712130791)) (node (node (lf 1677910037) (lf 7527082324569524437036) (lf 1677910037) (lf 1677910037)) (node (lf 8120705049) (lf 1130522265537675312) (lf 8120705049) (lf 8120705049)) (node (lf 6510288921) (lf 8781541996272953114686) (lf 6510288921) (lf 6510288921)) (lf 3309863)) (node (node (lf 10671595673) (lf 7084387493895012302902) (lf 10671595673) (lf 10671595673)) (node (lf 15235375299) (lf 8559964864919107715080) (lf 15235375299) (lf 15235375299)) (lf 1892579) (lf 3441003))) (node (node (node (lf 10201727113) (lf 94568469331996) (lf 10201727113) (lf 10201727113)) (node (lf 26941055131661) (lf 137998776573974) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 7969876222341210996748) (lf 990906280989720716) (lf 990906280989720716)) (lf 1080995317645164718)) (node (node (lf 1220629) (lf 102266795671606) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1130493676758532122) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573217476) (lf 8191210143922015158310) (lf 990910679573217476) (lf 990910679573217476)) (lf 2056379)) (node (node (lf 119307280490633) (lf 9150449846254446313516) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998013082) (lf 1130525565414785092) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117015867454554264) (lf 8191291226307494019142) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3277113)) (node (node (lf 864778000343957648) (lf 116560447045686) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12027736550504854511682) (lf 7969759126551875895304) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 61029942616103) (lf 3424633))) (node (node (node (lf 918820095555379332) (lf 94568469331996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768634421388) (lf 1130514566271811592) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198023) (lf 7010456384819777716246) (lf 13893198023) (lf 13893198023)) (lf 132507124760752)) (node (node (lf 117110136316053) (lf 117660629778496) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 1130507971080994852) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 8560081977201117233194) (lf 135804653084887) (lf 135804653084887)) (lf 3211529)) (node (node (lf 102265185853586) (lf 136350985551916) (lf 102265185853586) (lf 102265185853586)) (node (lf 11732417495893935505438) (lf 1130531063778312272) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 6510338135) (lf 3293511)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 5436399625) (lf 7674737322161552801800) (lf 5436399625) (lf 5436399625)) (lf 135805726941383) (lf 6641530511643681980440)))) (node (node (node (node (lf 106663500726404) (lf 7527082313574408159256) (lf 106663500726404) (lf 106663500726404)) (node (lf 1324087980348203042) (lf 123158993305676) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 113813212455107) (lf 6493920523659648335884) (lf 113813212455107) (lf 113813212455107)) (lf 7449976907)) (node (node (lf 5435957261) (lf 116558702215196) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 1130525561656688652) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 8191291199919214952470) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1728691)) (node (node (lf 118207768879251) (lf 1753174) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107986125593821334) (lf 1130514568553513002) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 8560226095687728234544) (lf 66526963769431) (lf 66526963769431)) (lf 3244315)) (node (node (lf 4228112407) (lf 8265096207105371308084) (lf 4228112407) (lf 4228112407)) (node (lf 12953567408) (lf 5534689829625983565832) (lf 12953567408) (lf 12953567408)) (lf 123710025212121) (lf 3490139))) (node (node (node (lf 11074117765) (lf 7896161310237346398232) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664867) (lf 123159664394326) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082829) (lf 8560027917512914272268) (lf 114912724082829) (lf 114912724082829)) (lf 7315497005)) (node (node (lf 1812111379) (lf 1409068) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 1130494776001740822) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623764) (lf 7969759141945038684196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781943)) (node (node (lf 1677893641) (lf 9150395803058917769260) (lf 1677893641) (lf 1677893641)) (node (lf 1405189058732654616) (lf 1130511271360757822) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 119311441764505) (lf 8560262132181328658494) (lf 119311441764505) (lf 119311441764505)) (lf 3260715)) (node (node (lf 15100797081) (lf 8855274924974350483510) (lf 15100797081) (lf 15100797081)) (node (lf 5704884293) (lf 8191047997842755108872) (lf 5704884293) (lf 5704884293)) (lf 15504007331) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 138003608412254) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8781695091172493295628) (lf 6376005711) (lf 6376005711)) (lf 62129856913489)) (node (node (lf 46732801187861) (lf 117659958689846) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1130507970409906202) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573102740) (lf 7674728331454972461094) (lf 990910679573102740) (lf 990910679573102740)) (lf 2048220)) (node (node (lf 2080612379) (lf 8265060173910305767468) (lf 2080612379) (lf 2080612379)) (node (lf 4094124085) (lf 1130517868967493702) (lf 4094124085) (lf 4094124085)) (node (lf 5570650139) (lf 8560289158177139441734) (lf 5570650139) (lf 5570650139)) (lf 3211583)) (node (node (lf 1008911880251703440) (lf 126456051843126) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 127008023109831) (lf 8191147077034557440008) (lf 127008023109831) (lf 127008023109831)) (lf 61029808136231) (lf 3187075))) (node (node (node (lf 253969) (lf 7822230220953321111580) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 1130531058946473992) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 7453232285785140805654) (lf 16040714439) (lf 16040714439)) (lf 958563)) (node (node (lf 117110136283269) (lf 136352327729216) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986405415) (lf 1130525563267301412) (lf 7986405415) (lf 7986405415)) (node (lf 135804250415255) (lf 7674737340853250474026) (lf 135804250415255) (lf 135804250415255)) (lf 3178765)) (node (node (lf 33537051025421) (lf 8855256909476329340980) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115691405487) (lf 1130534362850115672) (lf 106115691405487) (lf 106115691405487)) (lf 53332690001951) (lf 3457357)) (node (node (lf 15235113123) (lf 7896161332227578953792) (lf 15235113123) (lf 15235113123)) (node (lf 5973352517) (lf 8781541966586139164680) (lf 5973352517) (lf 5973352517)) (lf 9076870068535266394310) (lf 94568200896536))))) (node (node (node (node (node (lf 548869) (lf 116558433779736) (lf 548869) (lf 548869)) (node (lf 1315079680977813508) (lf 117660629778496) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7046995977) (lf 8560226073697495678984) (lf 7046995977) (lf 7046995977)) (lf 9076870067985174806694)) (node (node (lf 1216014783430770704) (lf 6863008536317934354460) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4228243495) (lf 1130488178260787212) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 7969849206241004863510) (lf 7583965261) (lf 7583965261)) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 131955086458956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65425170161687) (lf 1130511269750145062) (lf 65425170161687) (lf 65425170161687)) (node (lf 8191327264458147414166) (lf 8560262121186212380714) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 86322065875085) (lf 8486340042399976734772) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 5534653800828964536328) (lf 864796144299327662) (lf 864796144299327662)) (lf 123160269340878) (lf 3424597))) (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8265105231896812109908) (lf 127005875298467) (lf 127005875298467)) (node (lf 13826089154) (lf 7674512144379207122956) (lf 13826089154) (lf 13826089154)) (lf 7449698347)) (node (node (lf 1187981) (lf 136349911810076) (lf 1187981) (lf 1187981)) (node (lf 11215908654132681342992) (lf 1130494775867523092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 7969849208440028119066) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 819742003801809042) (lf 136354877866086) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120623157) (lf 1130534359763107882) (lf 8120623157) (lf 8120623157)) (node (lf 6510288981) (lf 7305793463174249873470) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 1564831) (lf 9150593965840568942644) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 6272568599774962565128) (lf 13624713411) (lf 13624713411)) (lf 123709890961617) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 8855401009271242670104) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95669055742114) (lf 9150666047623862812768) (lf 95669055742114) (lf 95669055742114)) (node (lf 114912724033677) (lf 8560054939110678544396) (lf 114912724033677) (lf 114912724033677)) (lf 13503521126143398363182)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863632) (lf 1130512368188047382) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307530389) (lf 7969849213937586257956) (lf 119311307530389) (lf 119311307530389)) (lf 13872496543863466164312)) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455804051498) (lf 1130525565012131902) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762026649) (lf 8560181070686570725444) (lf 136903762026649) (lf 136903762026649)) (lf 3244337)) (node (node (lf 12953297041) (lf 7896125297933001785398) (lf 12953297041) (lf 12953297041)) (node (lf 14295867589) (lf 7305658325498614562824) (lf 14295867589) (lf 14295867589)) (lf 15571108036) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 1277980) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 1130493675550572552) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7453367392674450538516) (lf 6375989319) (lf 6375989319)) (lf 13577312604388730732592)) (node (node (lf 99516339626131) (lf 1490998) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 1130522264061280282) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 7969930279830390702118) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 9150539918246993887276) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362575901) (lf 1130517869235929162) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 8191327260602071187536) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 2886000675) (lf 112162668904506) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442498) (lf 8781505937789120135176) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 131407277777095) (lf 3441021)))) (node (node (node (node (lf 1161964990027153412) (lf 131951596797976) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12148121765) (lf 131954281152576) (lf 12148121765) (lf 12148121765)) (node (lf 7047159817) (lf 8560289124092278980616) (lf 7047159817) (lf 7047159817)) (lf 8121032807)) (node (node (lf 1433759) (lf 7084387479601361141788) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1130500272888872972) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 7453367393773962166294) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 1130522264866586662) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 7305793455477668479024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157)) (node (node (lf 14832345229) (lf 7527136372163099492404) (lf 14832345229) (lf 14832345229)) (node (lf 860289795624386718) (lf 6272523563778688778248) (lf 860289795624386718) (lf 860289795624386718)) (lf 1008928926440472734) (lf 3359063))) (node (node (node (lf 2483200005) (lf 9150449835259330035736) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375714) (lf 9150593983432754987092) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 8781316788803793485836) (lf 42336231399437) (lf 42336231399437)) (lf 1630363545496010794)) (node (node (lf 11879456905) (lf 105564659515436) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 1130512368053829652) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 7674737332057157451802) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 963870386419851410) (lf 2031736) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362510361) (lf 1130514568956166192) (lf 4362510361) (lf 4362510361)) (node (lf 5973385241) (lf 7674737351848366751806) (lf 5973385241) (lf 5973385241)) (lf 3211559)) (node (node (lf 12819095703) (lf 9150666023434607001652) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 7674521149379438624776) (lf 14161600707) (lf 14161600707)) (lf 1013431976714764496) (lf 3359079))) (node (node (node (lf 83572548509828) (lf 9150593950447406153752) (lf 83572548509828) (lf 83572548509828)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 8560081960708442816524) (lf 936861435992506508) (lf 936861435992506508)) (lf 131957436235950)) (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1130525562327777302) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 7305766428382346068006) (lf 121510599237781) (lf 121510599237781)) (lf 16712122584)) (node (node (lf 119307280507017) (lf 8486340038001930223660) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911211163) (lf 1130514570298343492) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843240088) (lf 8191327254005001420868) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3522869)) (node (node (lf 15100747921) (lf 112162400469046) (lf 15100747921) (lf 15100747921)) (node (lf 954875284410613892) (lf 8560036922513145774088) (lf 954875284410613892) (lf 954875284410613892)) (lf 15570862244) (lf 3252619))) (node (node (node (lf 112711552835717) (lf 8486276978811053899804) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 1130507969201946632) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448519) (lf 7969930269934786052116) (lf 14027448519) (lf 14027448519)) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 1523770) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148162708) (lf 1130494776941264932) (lf 12148162708) (lf 12148162708)) (node (lf 119311441748167) (lf 8560262118987189125158) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 86871888846994) (lf 126455380754476) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564735) (lf 1130534361910591562) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8781695128555888640080) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 7969876220142187741192) (lf 4765294601) (lf 4765294601)) (lf 131407143526599) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 7822194189957278826520) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 630859) (lf 6051198665889813790732) (lf 630859) (lf 630859)) (lf 136905372803303)) (node (node (lf 1187857) (lf 9150503880653881835548) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1130514566540247052) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 8191246163922941165590) (lf 132505178579089) (lf 132505178579089)) (lf 2056371)) (node (node (lf 10256777044239291973655) (lf 1736788) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 855784546461073558) (lf 1130507971483648042) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 7969885249331675054128) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 2080595991) (lf 8855355988668131672116) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 7453115184498247565320) (lf 4362592305) (lf 4362592305)) (lf 1585320401457315920) (lf 3391835))) (node (node (node (lf 11074084997) (lf 8855355973274968883224) (lf 11074084997) (lf 11074084997)) (node (lf 3959791659) (lf 136353669906516) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 6272631652368769122316) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 892973)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 1130534358286712852) (lf 132504104607917) (lf 132504104607917)) (node (lf 963886882651390098) (lf 8560262112390119358490) (lf 963886882651390098) (lf 963886882651390098)) (lf 16712130775)) (node (node (lf 1677910025) (lf 8264952087519248678956) (lf 1677910025) (lf 1677910025)) (node (lf 1405158271735988248) (lf 1130525564072607792) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 8120901657) (lf 7969903271426765963326) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 12953313437) (lf 7527109351664846848054) (lf 12953313437) (lf 12953313437)) (node (lf 8338874188302428700867) (lf 6125012661583527231496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859779) (lf 3457387))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 137999045009434) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 7674737324360576057356) (lf 1695823) (lf 1695823)) (lf 131407076245678)) (node (node (lf 29139004497941) (lf 105565330604086) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 1130494776270176282) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573217428) (lf 8560145025396877279270) (lf 990910679573217428) (lf 990910679573217428)) (lf 892989)) (node (node (lf 14563877001) (lf 105564659515436) (lf 14563877001) (lf 14563877001)) (node (lf 1126002723126591642) (lf 1130531062973005892) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376022091) (lf 8560226107782356140102) (lf 6376022091) (lf 6376022091)) (lf 3309881)) (node (node (lf 1008893188419813520) (lf 9150548930943806783542) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 118211393151171) (lf 7010555456314998652936) (lf 118211393151171) (lf 118211393151171)) (lf 57731273252903) (lf 3449251))) (node (node (node (lf 918828891648401540) (lf 6862999529118679597084) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 1130517864806744072) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 8191048005539336503318) (lf 14966972619) (lf 14966972619)) (lf 1085498367650955440)) (node (node (lf 99516339626117) (lf 123158187999296) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309031) (lf 1130511269615927332) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 7969849217236121141290) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 1286173) (lf 6863008549512073887796) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 1130534362313244752) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 6510338127) (lf 3342663)) (node (node (lf 12013854883) (lf 8855355995265201438784) (lf 12013854883) (lf 12013854883)) (node (lf 7047159879) (lf 7969885227341442498568) (lf 7047159879) (lf 7047159879)) (lf 135805726941351) (lf 7895909108658213191704)))) (node (node (node (node (lf 1089541) (lf 9150395792063801491480) (lf 1089541) (lf 1089541)) (node (lf 1324114368627269666) (lf 126457528238156) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 113263389532354) (lf 7010429357724455305228) (lf 113263389532354) (lf 113263389532354)) (lf 7449976875)) (node (node (lf 3288473609) (lf 8855446047466539712540) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1130534357749841932) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360118928) (lf 8560226081394077073430) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1126035161941164210)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 1130517867088445482) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348761) (lf 8560262124484747264048) (lf 53332287348761) (lf 53332287348761)) (lf 3293467)) (node (node (lf 6375596055) (lf 8855392017465150701620) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7010429355525432049672) (lf 1597507) (lf 1597507)) (lf 15101321437) (lf 3277151))) (node (node (node (lf 13221601413) (lf 8265096191712208519192) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 7010528436916257636364) (lf 121509793849541) (lf 121509793849541)) (lf 1957999)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880044) (lf 1130496975025029142) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308434414017740820) (lf 8560054952304818077732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577650871)) (node (node (lf 48929945329673) (lf 98967589650476) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 1130512370872401982) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 8781623061066245931070) (lf 136904298930391) (lf 136904298930391)) (lf 3309867)) (node (node (lf 15101075615) (lf 102266795671606) (lf 15101075615) (lf 15101075615)) (node (lf 5704818693) (lf 6272631650169745866760) (lf 5704818693) (lf 5704818693)) (lf 15638225093) (lf 3309935))) (node (node (node (lf 9887652997286160605188) (lf 117658213859356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926672416805) (lf 1130480481410842632) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 7010438369321756573716) (lf 7449747535) (lf 7449747535)) (lf 62129856913457)) (node (node (lf 83417800140907063963435012) (lf 123157516910646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 1130511268944838682) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 7969876236634862157862) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 1946378259) (lf 8855355984270085161004) (lf 1946378259) (lf 1946378259)) (node (lf 4094124077) (lf 1130522267014070342) (lf 4094124077) (lf 4094124077)) (node (lf 190221820510282) (lf 7969930299621600002122) (lf 190221820510282) (lf 190221820510282)) (lf 3244351)) (node (node (lf 1008911880117485712) (lf 131953610063926) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 117661570228418) (lf 7231979435594699227144) (lf 117661570228418) (lf 117661570228418)) (lf 108203214782563847118798918) (lf 3219847))) (node (node (node (lf 647185) (lf 8486313007608072929308) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1130534357481406472) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 7969741119849947774998) (lf 16040845519) (lf 16040845519)) (lf 958547)) (node (node (lf 6641530511650192507012) (lf 1572928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307680295) (lf 1130534359360454692) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 7969930282029413957674) (lf 122609976631495) (lf 122609976631495)) (lf 3195149)) (node (node (lf 1279055281468424212) (lf 100067638165556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 106115691405471) (lf 1130531064717836382) (lf 106115691405471) (lf 106115691405471)) (lf 6376054863) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 8265096213702441074752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094341) (lf 7674755336560062316552) (lf 7047094341) (lf 7047094341)) (lf 9076870068535266394278) (lf 98966247473176))))) (node (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 9150593972437638709312) (lf 11611185315) (lf 11611185315)) (node (lf 7047159889) (lf 8191327221019652587528) (lf 7047159889) (lf 7047159889)) (lf 1908841)) (node (node (lf 1302673) (lf 7084369465202851627036) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1130493675819008012) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 8191210135125922136086) (lf 62128917192781) (lf 62128917192781)) (lf 13651122103079349665842)) (node (node (lf 7822230220957885309060) (lf 136353133035596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841255) (lf 1130512369261789222) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 8781650071668893925418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 121506572230805) (lf 8855274923874838855732) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144299327646) (lf 5682227753418909384712) (lf 864796144299327646) (lf 864796144299327646)) (lf 1008928926440472734) (lf 3473749))) (node (node (node (lf 1409392645) (lf 7527136356769936703512) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8855401042256591503444) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 7969660049559096819724) (lf 1679437) (lf 1679437)) (lf 6644391979)) (node (node (lf 11879456909) (lf 98967589650476) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 1130496974890811412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 696403) (lf 8191210137324945391642) (lf 696403) (lf 696403)) (lf 8121147495)) (node (node (lf 963857191877664914) (lf 1884262) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362526745) (lf 1130507971886301232) (lf 4362526745) (lf 4362526745)) (node (lf 66526963769429) (lf 7674728344649111994430) (lf 66526963769429) (lf 66526963769429)) (lf 3178789)) (node (node (lf 1826975) (lf 123157382692916) (lf 1826975) (lf 1826975)) (node (lf 14161584323) (lf 7010438362724686807048) (lf 14161584323) (lf 14161584323)) (lf 15101305049) (lf 3473761))) (node (node (node (lf 1122313) (lf 9150548914451132366872) (lf 1122313) (lf 1122313)) (node (lf 102266259734699) (lf 131956428636256) (lf 102266259734699) (lf 102266259734699)) (node (lf 121510062301325) (lf 7010555458514021908492) (lf 121510062301325) (lf 121510062301325)) (lf 132507192058063)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1130514567211335702) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 7969930278730879074340) (lf 121510330785989) (lf 121510330785989)) (lf 136905775456473)) (node (node (lf 119307280507029) (lf 7084387488397454164012) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584825526706189451290) (lf 1130531062570352702) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930329) (lf 7969903274725300846660) (lf 136904298930329) (lf 136904298930329)) (lf 3309873)) (node (node (lf 15100780689) (lf 8265060179407863906358) (lf 15100780689) (lf 15100780689)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (lf 15571108004) (lf 3506545))) (node (node (node (lf 112710479126669) (lf 6641602571436743295004) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 1130494775062216712) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7674728321559367811092) (lf 7449731143) (lf 7449731143)) (lf 132507192074449)) (node (node (lf 117108525670547) (lf 105565599039546) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 1130525562596212762) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 8191291208715307974694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293443)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 1130522267282505802) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 8560262142076933308496) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 3422871587) (lf 8265096210403906191418) (lf 3422871587) (lf 3422871587)) (node (lf 5436399685) (lf 7305793433487435923464) (lf 5436399685) (lf 5436399685)) (lf 131407277777063) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 136352327729216) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098593296452) (lf 8781650052977196253192) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 8121098345)) (node (node (lf 1695903) (lf 8855274910680699322396) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1130507969470382092) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 7674728322658879438870) (lf 132505178595533) (lf 132505178595533)) (lf 2023603)) (node (node (lf 10256632915856673923090) (lf 126458065109076) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 135802505322663) (lf 1130525563401519142) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7674728336952530599984) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 121506572181645) (lf 7822284277342989189172) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 6493884492663606050824) (lf 1581121) (lf 1581121)) (lf 122609909481630) (lf 3408215))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433063) (lf 123159530176596) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388872717) (lf 7231799293808627335180) (lf 44535388872717) (lf 44535388872717)) (lf 1630362445313294378)) (node (node (lf 14026940553) (lf 112161729380396) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1130514567077117972) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 8191246166121964421146) (lf 14295916691) (lf 14295916691)) (lf 7986798647)) (node (node (lf 1253401) (lf 6862999537914772619308) (lf 1253401) (lf 1253401)) (node (lf 8120705077) (lf 936845487368699952) (lf 8120705077) (lf 8120705077)) (node (lf 66526426865689) (lf 7969885257028256448574) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 7969669054559328321544) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 3359083))) (node (node (node (lf 9664798852) (lf 123155503644696) (lf 9664798852) (lf 9664798852)) (node (lf 26941055131685) (lf 136355548954736) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769868) (lf 7969849200743446724620) (lf 990906280989769868) (lf 990906280989769868)) (lf 1080995317645164718)) (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1130531059885998102) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 7453340380972290916390) (lf 119311307415701) (lf 119311307415701)) (lf 136905708339416)) (node (node (lf 10268876937) (lf 8855274919476792344620) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078634) (lf 1130517868833275972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117012018962530456) (lf 8560262135479863541828) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3178809)) (node (node (lf 15101075609) (lf 8265096208204882935862) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3375481))) (node (node (node (lf 112711552966797) (lf 8855211860285916020764) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 1130511267736879112) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 8191327227616722354196) (lf 14966989007) (lf 14966989007)) (lf 132507124957392)) (node (node (lf 99516071190661) (lf 112163071557696) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517749035156) (lf 1130496975964553252) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748119) (lf 7010555475006696325162) (lf 119311441748119) (lf 119311441748119)) (lf 3383707)) (node (node (lf 102265185861787) (lf 9150666019036560490540) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738356244535) (lf 1130522267685158992) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008927826794610844) (lf 8560289168072744091736) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227975)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 8191237149027105013768) (lf 5973352519) (lf 5973352519)) (lf 131407143526567) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 7895981166252251250712) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 8855446073854818779212) (lf 56628540137507) (lf 56628540137507)) (node (lf 647243) (lf 6124985642184786214924) (lf 647243) (lf 647243)) (lf 16712081641)) (node (node (lf 1140957193) (lf 8486457122796149047324) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1130517865075179532) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 8560181045397803286550) (lf 132506252353681) (lf 132506252353681)) (lf 1859795)) (node (node (lf 10256777044239291965458) (lf 131955757547606) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107989974220161190) (lf 1130511270018580522) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 7969930285327948841008) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 4228112411) (lf 9150503893848021368884) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047702576) (lf 7674476113383164837896) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 193520556818520) (lf 3440987))) (node (node (node (lf 13221568645) (lf 9150503878454858579992) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488291) (lf 8855446079352376918102) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082885) (lf 7010501415318493364236) (lf 114912724082885) (lf 114912724082885)) (lf 7584194637)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1130488178931875862) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 8781650062872800903194) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743)) (node (node (lf 48929945346057) (lf 8486313016404165951532) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511308769138041061400) (lf 1130531061630828592) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 123709622509781) (lf 7969930293024530235454) (lf 123709622509781) (lf 123709622509781)) (lf 3195179)) (node (node (lf 15100797085) (lf 7896044233139708969014) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 6272586614173472079880) (lf 1613893) (lf 1613893)) (lf 1859747) (lf 3506539))) (node (node (node (lf 24740152582149) (lf 100066027552796) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 138000521404464) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8560226075896518934540) (lf 5436465227) (lf 5436465227)) (lf 1974385)) (node (node (lf 46731190542357) (lf 112162400469046) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 1130496975293464602) (lf 12550856883) (lf 12550856883)) (node (lf 972894631594852500) (lf 8781505954281794551846) (lf 972894631594852500) (lf 972894631594852500)) (lf 208914994790460)) (node (node (lf 972861642219094152) (lf 7822338316140471222316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 1130534361507938372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376022043) (lf 8191327255104513048646) (lf 6376022043) (lf 6376022043)) (lf 3359035)) (node (node (lf 1008911880251736216) (lf 117659958689846) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 127007486173379) (lf 7305703361494888349704) (lf 127007486173379) (lf 127007486173379)) (lf 61029808365607) (lf 3473785))) (node (node (node (lf 918828892453732493) (lf 7084360458003596869660) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719403) (lf 1130522262853320712) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 6272640665065582018582) (lf 16040714443) (lf 16040714443)) (lf 132506722107568)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 1130512369127571492) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 8781505956480817807402) (lf 135804250415303) (lf 135804250415303)) (lf 3260681)) (node (node (lf 15944730714125) (lf 7527091336166825705524) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 1130525566756962392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6510338079) (lf 3490121)) (node (node (lf 15235080355) (lf 9150503900445091135552) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 8191246156226359771144) (lf 5973270537) (lf 5973270537)) (lf 131407143297191) (lf 9150287705672744402968)))) (node (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 1324114369164197927) (lf 9150666036628746534988) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 113263389532354) (lf 7231790286609372577804) (lf 113263389532354) (lf 113263389532354)) (lf 7315480619)) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 1130485979774369812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 8191327228716233981974) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 991349)) (node (node (lf 118209782161559) (lf 136354475212896) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1130522265135022122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 8781623053369664536624) (lf 8120901719) (lf 8120901719)) (lf 3391773)) (node (node (lf 6375858207) (lf 9150539922645040398388) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 7674512142180183867400) (lf 4765294659) (lf 4765294659)) (lf 123710025179345) (lf 3318163))) (node (node (node (lf 11074183301) (lf 9150539907251877609496) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 131955757547606) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 7231889365801174908940) (lf 112713566560397) (lf 112713566560397)) (lf 7584211047)) (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1130500273559961622) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308436063486509076) (lf 7010555471708161441828) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1117028512710705334)) (node (node (lf 5972893717) (lf 7527091331768779194412) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 1130514569895690302) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 8781695118660283990078) (lf 136903762043033) (lf 136903762043033)) (lf 3457325)) (node (node (lf 10537345169) (lf 7527136373262611120182) (lf 10537345169) (lf 10537345169)) (node (lf 117111747289283) (lf 6493992579054663139336) (lf 117111747289283) (lf 117111747289283)) (lf 15638225061) (lf 3375473))) (node (node (node (lf 9887797112474236461060) (lf 126454307012636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 90673421238059478307651620) (lf 1130484879457419272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 7305586274501646270484) (lf 5302214727) (lf 5302214727)) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 1130512368456482842) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 7674737338654227218470) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 3959660571) (lf 9150503889449974857772) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1130525565549002822) (lf 4094124061) (lf 4094124061)) (node (lf 190221820444698) (lf 8191291228506517274698) (lf 190221820444698) (lf 190221820444698)) (lf 3277119)) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (node (lf 126457663250626) (lf 7305766411889671651336) (lf 126457663250626) (lf 126457663250626)) (lf 128108608643271) (lf 3375485))) (node (node (node (lf 385055) (lf 8855247889082935050268) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 666609718516678668) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 8781397859094644441110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947)) (node (node (lf 7822122132367603810436) (lf 117661435084876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307680279) (lf 1130496976098770982) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 8191291210914331230250) (lf 118211661586583) (lf 118211661586583)) (lf 3244301)) (node (node (lf 1279055281468375052) (lf 7527109350565335220276) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 106115691372719) (lf 1130534363252768862) (lf 106115691372719) (lf 106115691372719)) (lf 12913153249393488019486) (lf 3342673)) (node (node (lf 1351717) (lf 9150539929242110165056) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 7969903241739952013320) (lf 5436383241) (lf 5436383241)) (lf 8781695141208057757862) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p35552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c34a86930d120a8413c826d052a092c00880151d162bac7438e7b014202745ba8a7d034a367c6df838d01260c6c2368e3d0a06049a743c2951d3a115472a809303622dfa73dc2790da6021472f8705071e1b8c1c2872f05e6086a737c1a51cdd399673d872a9cb3396472f8b751caa399271ec12f02922b4471e82f9032a3a1a737ceb1025e3a940c18aeb1d660bcc74882691672099c59282771cde1b74387872b1cc62c441868ad11c7a3aae0ca810e9cdf3ac47598ea51d2209a459c8eab14fa02741338b2504ee093436986950d121bc43a08ead054a0e3c7374eb19d660bcc7528e9104d22ce47558a7d04ce2c9413b8e9d049a1b4c75a838905322c44731872b0dba3ac275acea503062bac75982f31d2209a459c8eab14fa02741338b2504ee3a74126838f06fe3ac404986dd08aa1cac72f8e63032a2c441868ad08307060c7464eb1813a1bc43a082a5071e074c0c48eb09d673a94748826916723aac53e809d04ce2c9413b824d0da60e141c6838f05322c440f282a50e821d1436e86e30e561bd410d82f915a23ab409280bf1d632ad4757c02102760122756c12f028601240108ab49d573a9401d8e9d009d3aa61528df104353a9e3ed872a9d4b3a44751ce951d3d3a863ee87189d3f1b4c1378273052a3a4a74ece910da6021c0448389056602941378e9984e63a4e0f6824a9d2339e459288bb1d2a2ce41298a9d014a39e45928e95167222ec1298a9d049e2bf401d807103122ad40c18aeb1d2200ec097813b009a29f2748c8bb1cf22c9474a8b3904a62a741278afd007601c40c48ab500ea09dc05d8e931d322b440ca8e91021e1c443718705010a3a5c72a8b6d1d372dfc739c4571ce53a6645d8e79164a3a5459c8253153a093c57e803b00e201d474b8b6d0ab22dfc6cf8b751d3213d45bd83ef0a022d8a74cc1a50da6163c2c2809103920e223b6c7db0ed93a5e6fc843f08762d8c5ab83e716e93a4e74a88bb1cf23a4c5924e95834a1b4c147839907113a4e59c824f04a6027457e8a9d14fa00ec0274e91834a1b4c17982f9071a0a645884e8f8062013a746c6d302dd3a2e0d58e389d1302fc0924e87821e3a1610d8e838e261eec3984e81813a39fe08780491cfb1c3c73dc7db0de139e63698e669cef05240264e758876108271ec0b7017a38f2739cd9f16e939c637487329cdf0e24736c29906351ec63f187b09cd71ccc04286e90e1139a63698e609ccf0a541234e659b3e2dfa731c1e50435398606381729cbf0a9472ec0850e82396e3ed87009cb3028415287410dba1c04042845708b2394a72bc03900e1395623284611ca72d8c6fc8b6c9c87390c0274e518da6393e0438e4d81120e32725c2991c9307ac1144e47899e040a722c2990f8707ac11546eb8dd61f0a721c691006a00dc2e54e41802600641094e3f806e368271ece3915d538ee051804e9c731b4c0b94e3788f2163a1c3c6930d120f7c1f084790a0d0e161c3808d070938d6369829d0caa023c1c44e338ad2134a718c5390d9938be0fa81f70d391bb637687d89c5b047c18d4e2b8d4e18343624e2982be05f2713c0eb1c45389635683d109cd388e16782ec9bb71adc36647659bb6006a377c6ef0ec9388635a853f0d99387e0758e1d85a20bb270dc0f305d91c8639087858faa1e1270cc46f1c2f02cc04946158c2a385635986ca9c271e043c9c7ed0f251b2630a86c89c2302c415d4e0f89ce38363c0878d8fda1e323a5c7d50e95382e15c82b10125382614982449c0f15a41e2844a89431f4c3ea87a48933126404584a09c0b003c00b83cc9c070d441aa8e0183da37fe14a82449bfb140427e80d09bf7158c0eb81d5034a0e6a20ec3ab083937e623983ab084937de0a180bf01f937d66fa8c0107e22fd26facded180a0fd45f94df3854e37c639587db0e810d5636983549bdf022c04781d49bdb101c1f78bf89bd70f7c35c83dc9bd302ac0a7804c9bcf1dc46f2c7bb0e25378e2398de187be177e2ef85e90d39377e16882ea9bbb069c2c54ddb83de07c434e45058d72141423983de9bb311cc1ee4dd794f2375623a84249b7f02cc6df4dd38156068c0a481d29ba311f40494dcf818a12d26e6c565089d372e34586970a0d372635986ce9b8f115c2454dc5802e0e9c1d4810505d21a726e1c0ab034605240ea4dc1815636fe0aa804c9b7b367c6d44dbb82a2154a6dcc1431b6f02fc07f41dd8aca114a0ebc1dd010e075a6dac5a308de127a6d9c2c31b6302340ec4daf815a013a6d6c2910ca51076239841c8a17142c34685049b5716a436d4da994e6156453c4da7834e07542ce86da9b4b141c28286b91b45366e1d28d9a9b4711b42c4c3a307bd16162c4808f0b093686057804e9b3f069c2d1846f0b153676057804c9b3710dc6ccc46b0839365e23683dc9b2b12c4259869b05d6364e1088209003536462b686da9b1f1b5c3c98d8d8fda1f7a6c5c297048d36260f9824284bf097c36b873f0f8a1f9a6c3c5650db5361634d868d035206ac18c4d83882a158251bc5f71af528ae067816c944f289c5158515146d289e28d8527144d360625684af003535fe31a88b7041a23326bec63905461992166c2cd06de0d641a24d7b83e60a4c1184d798ae612a42ae4d7791ba146c46d4d75865223826b9ca030a32281a362c69f0d89286624284891431) (ReplayFast.packedGroup 6 0x1f827b6c50d0296140a76ac0871da93dae33586508ddb1bb43c44f69851a39227b3c1a51d2a1a5479f8e8b03060bb400a800f1d3e084a7b2c5eb045d1e563f187948fa71f543e94f638e1202127b0cadb1cd22b027afcab71e7e2a7a3c1c7e30f053d7607582ec8eaf092c58a46ef8dde1d5a7adcb3f08c62d227abc6d31ead3d660d5838c9eaf09241238015011a38e27aac1df049139a60d48e689ea31b4c7a84f538da6007c0108a8f15563d46060818502e13aee0528eba8fbf1f7c36b4f4f853a11c433386508e1b1c343ee86f29d8f3b1c56b4f4d815639da6d4cda914c53d2e6cf847d0cee19427a4c1491e8f00d40264f4588e2024a7a1c47d0b153d061d0800c9e3f11942308f1e9e7f03047454f23810e395a786cf231e1a2a2a79ec03500a13cee2cf85089c7700c471d4f39963637e458c4f3783ca3ab473d4f35852a1b4c123824b049a077c73d4f33884210ec213801f00bd3cc60f285db04413cbe731821f0bb62c62796c0851d02398a795c7cd0e5d3ca655e8aa714d23c9e098810e9e4b027404c8a5c9e47096c1298aee8deb1f3437a4f2194e637e45384f1f961237e45834f1d810a3ae408b4f1b89ba13942c78b0e9e3302840424f178fda1d5a78ac0b31e2716ac0ed4f11813a026475e8e7514b93c3e047838c887737e42108a9308762d6a786c24f150d3c2e01080489e131b4c34a8689034a0c6c1c64f079612176c5ac47438e860182782c7dd0df93c0e36989f1046a058472ece5d054d3c061798e629dff2b5457085db1bf22b7a6c6c6870dae36343e44efd96b63adc5b84efb95263adc54d47e58fca1b5a77cc03b00e13a06740872e9d6f11e475b4df3961229cc771809d1be53bde38087db0df53bd601880709de71b4c4f74ef19cee3bbe36c80310066064273ac46b1ce93bb6231846716b11b8e3718eeb8e0a0212774c7cd0edd3b9e2c585029dcb1ccc3cf87729dc7079410e4ee187420f4a76fc135021d3b6e1d084e507a53b5e00a824a9d7f0a541254eb78a02163a6f4cb2d1bf22caa594c0331bd120666fc8b5e8ff72ca474f8e79053238f4369869510322c4c545827d013206941c4838d05e60c3455e8ed71db63adc75f8e391d1a06043fd800f002a0bb412d821315dd3ade36e808514d21c1405586e31d6e3b76388810e9db711742348b1d1b3e2c8276bc0b7017a3a2c56b4eb7825e04cc0258033154d2a8e56f8df915c1206675b8e3d05062ca474f82990da606941c4838d05e60c345518a831032093c5438ed70ce62a5c32f8ed9846a23a276bcd9f153611a40ce86dd14ba3b4e01a8da08dbb027409a80850e021c1436e86e30de21c44764c0490002043a40cc38f050620647648a970166024c312846b15293b3e01a804e9d93028422e8ec885530aa40424819832a06745428a9b1d1a06046cf81c1150219cc54b81330cbe2062551c25311751fee1c786951c723a340c0800f002a05d40e082ed04263b3c55181330ff53b3e04c802900ba0a943a1c6fd0fba1d0a75bce3d05062ca474f82990da61a5454681a507120e34179830d157e3b4c59a88bb08d2095c7678af115b207ac71c8e8d0302003c75b4ed3957e0a0c6cf8b31013611747698ad91d8202f404287050dc61c4408b810f09ba04e42c285a116653b4e746818103822aa409988109d9f067405e8ecf1da53b56019804a9da70674087812f026604d45548a6b1da300cc0284ecf8e221b8c38280850ab2025404d8b2d16623b362358092965306945944e6f9cde0212765c7cd0e213ae63888e818f9a1c12737c7071bca043a594c299014a3a0401d8e6f1c7a1b4c1c4838d01260e3c18681831d7209345944ec9810a197c154c70905521ba6374874696532ca475f8ec508ea3b1c0ca8625158d3b1e3128ae09d8b3b0c573819d156d3b0e0ca819915992ca67618b13165237e43128b2c96532cac0f586910d1208ac2fd804f14d6170c1f68b289d871154761809d009e298c75e846b1b793b0e13e8e5e9d7b028404e8a749d7307ac01d86951d763ade17682129d230f042e24e81853239bc71e86d30d2a09b474881a507120e341c782f3061a0bac052809303063aec7408eb7114e0b9434a869301a22aa454f8aa104fa065422a80bd1cbe028404e8eb90d261a4452f8ab1006211ac2368075003611141da4eb79d7a3ada740ce811d7a3afc1278ec195b2065455f4ebf95ae065455e4ebd957206545694e8184da3aec34a82eb071e3af47408eb69d7b2b645788abf155202f475c4ebb8312395a75cc2e502660cd40878eb59d661d3a740c24f15ae2af405e8eb500e2007401c8031154e3a045344eb784da1a543498af115722b4c57780bd1d6e01d4038818901a2006c20d862515f13ade00e803900622a8c5328e8182663a02759c7db0e1d396e02480851cb61bc2748c011053239bc13686d30d2a3a4418682eb11763ab45778abd014a01c4759808f07123ad60c481c1154e0b9409987fc9d670a64758c1a501252bd657a8a6507da2bda756c6d3046a23b2748c2990da606941c64e6f8da63ab271ec6d31d2239bc71e82991d2a09b4756c1f304953a962e783d29d3b0edc2e54e3d9cde2bf458881e11d2209343698e3d00f601fc0c98e95167209b414a838d07123a1e179838f1d5138f671e8e95167138f67378afd1622078474e8e91049a)) (q (ReplayFast.packedGroup 6 0x93457a500f811e021c36c807100ee004c01e84250895402e3498689079e1434369900b1f762a0a801cf7b1f7e3da417983769e471a4c34483cf0a1a1b4c02a817720163eec54f4a91832604247bd83051ffe3edc7df8085202e068c0d3901b07da2b0c38187dd0e6e0db404786d920324074801900f15ea09347918a911f66113a57ac23903c62bf43128af4a03b0234084830506da3dec0d19019010e0154138901d037a0aea80ec3cf0346069c1f686930d12143456183f707e62dbc5a78151099e152a80dc6930d120f3c28686d3157a3eec59050198d2a1a2418c8f68a02f3edc0d0808f200e405621283ed074a2b72809c427084140460988110a01f023c043842100e62a54806c5591535400e020803907da2a427d9c3a508492b0e0848f7b1f6e2b0c8038fb320062c6a7d9cfb71586401c0848f7b1ffe064c7df80850e061f7439b83431f6608e4126900c9f673edc5619007068604247bd8fff03263efc04287070f761d7c1e78305010e02340ef8f7b1f7e1a44344822b045217ec179866d1f660dc2806cfb71586401c1a181091ef63ffc0c98fbf010a1c1c3dd875f079e0c14043808d0d221a2415f900d0cda17ea806c22f05760bcc1c78370a0172b345598a9b017a05dc0b250098d2615c434483cf0a1a1b4c4f5855909ca2b1a803c1091ef60684802cec715d5400e0d390018ab22c827dfc2811f7d2b0e0848f7b011e1044210843715863ff61f68b16958706847fe83ed15ba0d0c0d18571079e1a2436986930a1a3eec5614ffd834e3ff27ffcfb708ce11940d38b7e9ff30e942e24fb7860a023c04686510cd63a960848fb1159f0fe41f98b72860b0c1456781a5164d2b3e0848f7b060a2c4c047808d159e2cac6fc8b2d1f8239563128b38959f06841828ad902123dec5898343079e1a2436986930346069c55f850d1f762cd2182c1090326023c04683050caa19447d885cf0bee195c33b84811caa09ec0d181a71d4a021438287cd0ede3edc1fc8b7d159e3b6c2728b6b07a60e742124fb7834204247bd827b0326023c56f8b5f163239742ac825308762d62752c6771d4a2d7c5b0846116b2366c2028b4a9d4b11941fc8b7c9cab0c14084808f011a19542fb8fb1034a2d1c1fc8b3c860b06840848f7b0ff63fc47528ff902123dec3fd8ff11caa3edc23183049f6f06840848f7b0ff63fc40c980850e0e1eec3af81a31ff20dcc7db8abd06862ada7dbc1091ef61fec7f88193010a1c1c3dd875f1ff20bdc1ba4e55834204247bd81931f3e068c0d38ad116fe395404287070f761d7c7db83709ff3068408487fb1ef63fc41ca8ff89ffb023c5b48df91fcf10945af83a51fcd0c162348ffc85ff0c1417f8d8c9ffb119c0d388189ff737e45b44ff99ef63a960d38adb16922c545a281a3158202f431281931fd6021438287cd0ede2cfc7528df905e62cf42728f1c9dbb1f3476e4eed9dda2d8c22f8b6c9fef093c58a4ff58e0202127f9ce75167d3fc67e2827b162904260d181089fdf2b5c7f6c1e51cd52a8e230846515452cde59b85e516553fae2308465167e37e459e4fe99fd20a1c1448b029fd32c441428b48903320645b44fe787da2d4a7f2c55916593f8e12581df04393f862ed8ee29fb70c0c17e8d8c9cd739ac10e41098212069c56681a1156e3f6c7efc559158d3f6e0478df9084a2b141d283ed15853f5e3cf873304393f4e09a8e7e9f9b0d0c4694fad9f5a02123abc21f1be20aaa084c109034202347e981a70eae3c2456d4757811a04247e98fd51f9a1a543448fd7063e0be43ab47cb8fc61f2c34347578eae02f40c98fdb04361ccc3cf8715022e139459e8fdd9bf2156459f4fdb811e023436c86d304f209fc1438b27162a2d241258f9b0ca20064547866b084a2d042278b3f1fb310ac46b4fd7821202347844fd59e122d127e9cfcd02121a54344836d06020c7c4724fd1826a3e2a7e7c66d05853f3608481a1011e023434486d30d262b5478481a716062c3c2ac8b091bf21094583850d003213941258aff068627aa7e5c34306e11bd637a87448eaf023436981df03ca1d5a7e4c02300913f1e2e786549f8b0a0413b8b269f87023c046845f08c62d7c5bf8fc18bee19527a8c01f00422a247a88aa49f7f0a245924fbd85ee2cfa57ac08f008e2be46fc8425074a2bd2752c08f011a2cfc6fc8425167a00641ce84e51d4a08c27ddc4e513d53ee617b8b149f6f0bdc5a44fb58326021c046864506ea195c7d9c38f05853ec6047808d0bce195273fcec90f3e1ccc10d8007000639fa764c6f90e2a3b227d7c4691ca93a06740821e9f5b1c1c7d5c7bb0ebd3ea633682be9f4f2c9c1808abe9eb31b4c1478f589f4b3b2c38d473d8e1208e43cf873c9f4719a43264f9f9f3e2baa7c7c1ed1f1d3e860d784f5024d3e7e1a18b248e3b065c38e4f9d8ec61dd27cdc6d304ca091a38ec37102ca1d843cf871c9f333bdc0424f9783da084a7cac70301093e4e148866e8e1b1c3406e4f91814e0aea7c7c6d304c609227c6c08705753e2e05e810e9f130d0c11c4f87851e0e227c1c6470d221a247c14f85827a04dc54f4f838bf611b43374f818da63dfe13982711efb0a2c1254f7b8da63dd27bcc6130d953be605382691df13dde74a8ad89eeb07cc149824a9ee71a5417646e78f3e1b9a7b8c28d04513dbe36b87d10fc6) (q (ReplayFast.packedGroup 6 0x15640cc8b3f20423a5433b85e71e1140263708e7b0ab2066408486d308aa11ec23b8b59167e40845b2838d1fbe027c17980bd09ca3c7413b901c9cf715640cc8e7b0ca2402480b8b1d07e63ce2804c1090da62cfc5b28b1b0712027c22d8f7b048e2c2415a8f35165939ee22a84771cf53fae0848feaa0070fe45914fd5874a3f5404946e182121b847f5c4711c2d3ec636982470496024c0f690188dc3042436c86e1050240947d84fd5a036114a7d8c55903322d9404f845b010a1c143e6872f1f6219542e783f316b23f047718b089f6315645b2847b07e62d62370c55903321b8480b8f2d9f623ce2370c6d316363dec1258a9103be402211bc16102c608dc7968fd5053a1b845a24fd5959a042436986e1168a0e341c482f3071e3f5474a8f7b166a2c8404e813504ee3b2436e879f08aa1d1c328865705553cb60af816120063cb4240902704ea0a4414e82971f862c547f58b27012e007c1298f9900b9409e7968471021219448139023a0461082813cf2d08e2194433390030ab208dc59f8b6b1e123f041fc8b589e5b400c36c8f2d08ee108421283a508a60154813829d1f860fcc7db5027a0523cb280dc0a70c2219da7a7c24f11753cb68018559046e058408486d31fbe2cfc5b2829d071a116c1798f091d2a3dec5968b1b04ee1b7211bc16302c2042436982370dc22d1414e838d07120bcc186838f161e3cb423886510caa195c33585cf204e2cd2796c109053a1b4c1c682f30db22dc404f8f2d204a2da2796cb7108ae3d3c7968b209e9f2dc422b8f351e833a5459a46e182121b4c1a18b211ef60a5c123901704962c3c5b481df03da0a1457d80230dc22dc4238901a8dc3027c22b8e6b010a173c38186550fba11ec36f8f4116bd08de08486d30ab2400c11b8fb7053a0e341c482f3061a0e3c37084711e9e194432a8df90cae19ac2e78b09165a409e04e82790ead1b8680182371f6e0a74084855902c21b643709021204b11dc210842501260e940528452a0432d9422d90268dc308dc801855902c24084791845b202e2d9211bd0030ab2058c0af816102120f3c2329025205612042388f4f1f862cfc04b801f08421094213839d00be1bfc37e87cd0fba1b84381800d046e02127a7c4710d221a24369829d1e9e0e3432a830d0c0140ae0b0855920060f3c23290250db2409c23b8421084a0e94229805520560a741f98fc2a05705842ac8465204e40a623b84210db210941d284530212407a813c1090da62cfc5b2829d013e0e34179830d16123cb613f8f2ca04b0424810847105fe2c6c58a8421053a1944811c4950125408608486d91cf611dc2109017084a2c541d2829d08a6407e05280929cf71b4c58d8b3f16ca0a547bd8247013e092c584824d03be39ec80ece951659400e2ac816102121b4c1a190031e463dec14b82470496077c0f6901716b24024236901b8ca2024c3359019815209ca80bc6d3201f0a5c1258019201711dc212500996b22d94584847b013e116c1428655200f173c7355003868615640af816102120f3c2328fb1090202cc23882ff16363a942108097003e024c213805f04ea3e627d8c55902121b645488477084210941d28453014a0fcc049829716392a461f98b6485ff11c434886891ef60a5c32886550cce1802084c08d011e068417f809d012e027c0848ad9150a2b8c73a8f6b200d0c163288fc1165619ac5ad410985fe025c04f808f152210ec0d381a5034604247bd86890da61a4c7db8f231f620d0c1828b692006141c5b384e113d5400e548808f05fe027404b809f08760c1454a8b65165a021c2d5849b093e11143368b4d080a2daa182ca91034e0234047810905fe027404b809f060a402c7bd86251e453f965a9840516f90c163288fc1060a2d6a7ddcb7f09ca2b42548c693034e1a240d183cf0a1a069417f809f012e04247bd8ea51f623f0c1a18fbb15223f927ddcfbb153639d45b84fbb8da63eea7f9ca9d1cea2dd27f2d00916d12a460848f7b05fe025c04f81a71d4a2a442ac862516fd3f0e5a28b41151e15647f94fb19fbe2a0c73a8ac89d4b2c845458b1d0ab239d458d4a9185fe0274047808d0ca2069c04b8ea5060b19ac5468b351cea3f9217fc1090342023c0468a9105fe2b7c6fc8fc1200d0bfe548830502123dec0c9808f011a068c0d281a71f6e3ffc7918fc30686021438187070fba1eec38c875f1f62400c6fc900b1fbe0bfc05e816485ff0d0c3128b6914b2155c1b983770c3a188c1b282fe9fbf3f7c566500b96fe156472950039ef63c8c1a18ac505ee0dda7d8c109011a023c54883050ca23ec47e0866b16c2102c5ad4fff9ffe0a041418b3d1f822d227ffcf7b162a2c647e08fbe9ff73efc7ff4fdd9f723e2a7e1c08f011a3f747d78b5f1f863fea7eec6511f8219ac5af845b16b53ede59e8fdd16893c8e8008f3895232a447db81091ef606947914fff962a0a0c5a44f23962a2d247918625167d3c8e548808f084a2b0e1f683a516752a467ff8fb7060a04247bd819306da3efc04287030fba1c6439b8ac3202e068c0d38a911e46059480d8007017602f411c8a9f049a406475d8ab904ae2a0a791c1091ef60d0c57ac3f316392a460ba81091ef63ffc0c98fb71f7e021480b81a703462b0c38387bb0ebe1c0c3ee87370e320c140af901b15223c8c801900b201e) (ReplayFast.packedGroup 6 0x5c21085571f5e066408486d30d26021438387bb0ebe2d5c52c84811cea018c1bb89ef05e618fc4f8849313da15cc4f5850d0a0629460a5812480c7021438087db0df61084213815f06820cfc0318f331512294454685db03d1296636c86d308a619cc0378a5902be27bc31f89f096af2d8c1f68b5684ab056c7918b2507e6095404b8ea4842f058c57e82171ef63c8c5be8d9b1ff92df67bd8af495fb042404a809d012e027c752809308d62cc47cd8a96842f056c1b68fe90d12058c6fc86910c0a3ebc0cc86d3010a1c043ed86fb042e0954123824b049a0064212842308d6109c57e815f13de18fc4f886731f361d1c5a6c01f00c12bf6213824d010a1c043ed86fb0d121a4430280630e8e3e6c037867314b3228c31f88a08e8f2a5c1f98a9284ab056c7d7819906da3fa404287010fb61bec34481631bf21a4430286d31e462bfc2ed89ef02be0fcc58e8ea508d6007c809805e842f1b4c59282470496093400c81ed08462bf42138e970046018454e41638ab2056c7d7819904aa058c58d8217167e0a6414787471d85085e2ac81631636095413a815b1f5e06641a18217051a2cb404e8623810a1c1c3dd875f072a0dca10bc55902c62c6c1a18b0905ea0db434a86890da60c5c4de416384aa09d40ad85591f5e066414a8f7b05162cfc5848b2d013a021438387bb0ebe058c17a837682c7056c7d7819904aa09d42ac828b165a027404287030fba1b7c7bd8b0916da0a5459f80910c4629642ab816306820cfc0f485cf1e0e368c5a6802507c60f7c26e839d080600345b3821709f23c747ef41e9810a1c243cf87bd0e0a1f343978e6b043e19140f483030cb2363212ac6230212095470b4747813a407212ac15b0ab22db412a8b1b05063ebc0cc86d30e8e021404e8b2d1d2a2cfc1a188ec8e8f056c2ac8b6d04aa2c6c141862302121b4c38287cd0e5e1d1c59f838d05e6398c7ea8b088e8f1c243cf87bd0e0e1eec3af8b6d05063ebc0cc834306e60e3c3a3839516591d1e2368b5901162db416186570cda19142e88b6a84ab156412a809d012e2cb47cd8a948c47056c2ac85571f5e06645b2809f0c4609d404287070f761d7c5be8b1b0e8e2cfc14c828f1d872c2479b8b2c8e8f15645b28b6d0da60d0c3a3828d1ec91d1e2ac874716d92df67d7819916ca027c13a80850e121e7c3de8b6d14b21b4c14a8f7b05162cfc5848673165a197c4f886451cba0d0419f85d90bae18d46c646238ab22d9404f815b16da155c7d7819902122df47618b1b0506021438187050e0e1f743e687bb0e6e1cbc3af86231fa22cfc7eace950ff53f465b28b6d0da60d0c04980b11ecb19cc596865f13e1188e14181090da62c243118b3f1e033c041c64623961207941418a5903320d0c11c837306ee18d41b186231fb53b0e3698f7b04962c2400c81df050e39ac2e783df1e0d2df62ac8b65013e056c5b68faf03320424369808b08fe0f3c12a8b1b0506021438287070f9a1eec388872f0ebe2df47db838d05e6398c584830d1fa23f7a5bec55916da0a0c5b2819906860dcc1bb838f05e61d1c5be8f650cdd2df636989f10cbe0b0c59647478686066414183770ab21b8617a8b0884ab056c2ac8b6d1f5e066408486d31ef6092c584801503be07b41438af9010a008c38087050fb61f34378872f0092086c09782f3024a0e347ef8301167d056e370815b1bf211dc7f34237a04619420adc6e116d2056c11b827505220a6c14e8297166a2c3c5a28b21013a07940cb825516be105c2388e6b0b9e192c6d186671fc90956238845f1cd6173c2ea864b0cce2df211bcfeb02b71b845b4855b14b62dc404f845702b6024413a829105360a7414b8b35161e2d1459081e5032e39ac04285cf0e0a192c3e686570e5e3974731825504a2189c7ed415b8dc22da45b88457013e042436987470ca2195c0ad8b21046e01fc0cb8ec3168a0e341c48e9505e60c341c78b35161e2d561558df11cc508de32a85cf0dc22da422b809f07e62d7c7e08b0f04fe3fb20adc6510cae1b845b8809f046e04243698f7b048e092c587824d03da024c15b8b3504e609e472e806502b621623a3c6e116e211ec1f98b5e8dc306642ac86e1012209d4148829b053a0a5c3a38b55162a3edc59f8b27084210dc04e83f920362d1c2e786670c952d563a386e1052e0a6c1488275012215640cc8237201237e42108e75086e40648108fd50cce2d545a5840516c12d561fc83ed16a93f5632585cf20362c1c7ea8b2aa0371194371901aa043027404b8a8ca0371cbc1f68ee3160940662ac8ffd1e71402614b829b052209d40488b1b165a2c247ea86490cce2dac1fc8b591b4610145a64fd583ca1b4c32585cf043a1cbc3e689f10e721d7411c82a306e51d1e370829d0e8e3edc73dc3f316811d1e370829b052209d404885570ab206643a38e7b1bf210941d28fd507e60ffc5a54fd596b63cb61f68b4e9cf729645b28b2d1612027c22d81e5010a39ac38087050b9e1f6c3e6864b0e821cbc32b82a7043618d412885b11fb51d1e37082970ab23cb2370c5590332042436986e11cf611c432886550cae19ac2e78fb120462cfc58d8b2d0712027413b838f05561d143a387cd0f3e1cbc3848ee3010a2c242328fc116b139ee08486d92012194432a8e7b08423f542124e7ba012195432886e11cf6)))) (q (q (ReplayFast.packedGroup 6 0x2f426e84f1022204dc58641e78512021438287cd0e5e1c4438087db0e820db408486d3082602442c784dd15ee3adc2788afb070e092412682a5054e0e4c31f8e6b043e079c1808a5303d10e1e38287cd0e5e00640ef821d0b9e0e1a57dcfa716662afc09b811495ef1c143e6872f0e021f6c3a086f1051204243698b2b15da0934124801503be07b410d8af705e60c047e48ac515f304bc0924aed85120a9c32f87279b3e2d6a209c1090da6091c125824d03be07b4139841308f2407a209c7010fb61c9c57b8023040508061448197010a1c143e6872f0ede1c043ed86f102120f3c1008b091e0e087410f800b00060bcc18083d300922b1c0adc4dd02b5080604281090742104c10080910b160fdc1f98a93961a167c58542018e061f7436f87010fb61c9c37886d3048e092c1268011002a077c0f68aed004600340248201017604bc17083f707da2a945868e471609104e1d080850e0a1f343b781090da6176c1e984dd0b1e024412581df1cd5058e042806302121b4c1458f8f067e091c125824d03be058c543841316b12a1e23c855688271c0c3ee86df0e021f6c37d8af71526008c2094163810a1c0c3ee86df0e021f6c37d8a87004609745848a890742058a543c7030fba1b7c38087db0df62be454383a1003e058e0b1805c8bb30a240cb80850e0a1f343b7810916362bfc2ec8b191d6e11e454d8abc8bb304241d085db07a60fcc26e8b1d08de163a2ebc0630bae2db47398b251ef62c441b68fe9032e04242ec8b631d6e11e45688a9b8b1e02f418084dd1e39176608483f707e62dec5ba846f0b3e162a2ebc47d0bae3dec14d8fc10caa2c642f390028baf042423e858f032e175c39585d905fe3adc278875f15fe2c7c55e8a5b826e27b61808e7e85ff27b45ac8b1908ae0bfc5ad49ed879e117c22c8b1b05fe2d92395c27b050a2c022ecc1090bae11f40cb80850e0a1f343b7872f0bb227ac58c872b052e3f1a4f5c47d0b1e13740cb8eb70ebe2bfc1a08abc8ebf0a5c32886550bca3ec433b472b8da62c1c58c82971fc51766084847d0b1e13742c585d907420f4c2e783f707e6195414b8659963a167c58f45d9879e2c6c17f8a908baf11f414885578162024a1a0c0bd06070c0478e425d8bb639aa0adc12f0255018e031815b1bf22d7c1f683f316a6366c5b8415b82b6018c5bf8b6904ba027404b8b3515360c0c19fc28b1f3509760ad806316fe2da412e8b45060604243698f7b052a39e4587824b071a0e24126828703be0bcc1c7821b0e561f6c3a082a51e8109760ad806316fe09747bd830284bb056c0318b7f04ba0c0e3128b2084bb018c587815b16fe118c0cb8289010a1c1c3dd875f0ab6296c2ab8b3504ba196419f837706e60c0c17e83930c42363219fc659032e0a241a0833f03d217642eb8d8c84bb0a2404287050f9a1cbc38087db0e82296c36982ab1cba0e4c126824903be07b4735821b15f617642eb82fd04ba36322abc7030fba1b7c38087db0df6018c369828b1f36091c1258a9b049a077c00f8413969a0174209816382ba0032031c15b00c6155c4f68163012e027c7ea8fc282c7018c0ad81630aae27b412a82831f5e066404287010fb61bec59d87fb164e3edc1f98b4113d63f0a59dc06302c6155c4f68109051a085c59d8afd9d2a2d024f5c25308d6404c5a646e381160b0a2abc06302c61b8c4f689eb013a025c04f8fc3051e155a4f5c15b02c6018c37189ed04aa024421283a504ea37e47d7819913d60a3c57e901b1587176c1f68b0493d727ac7db49ed86861b4c47646e382c61b8c4f6809d012e027c7e18e950aad27b6031815b0dc6095414181631bf23ebc0cc8109010a1c143e6872f15862bf45a489ed16fb11ac70b4b499f5e066412a8283010a1c143e6872f1fc21204339825505062c0432f8f0295fb2cf45838f3716552b0e0ad8faf0332018c37182550506021438287cd0e5e058c6fc8109042e2b0c57e4b3b9bf22b0a57ec9ed16b52b0e1f9874693db0a0c08486d316162d040f285db071a0bcc11047479d2a2cf2371c15b0d12058c6fc86910c0a018c0cc81090da60d0c140874713de18fc4f88a5913da027c37149ed8da61a246fc86910c0a27bc31f89f1021229643398faf010a1c1c3dd875f13da0dda52cc46b204527b636986891bf21a4430289ef0c7e27c408486d913da1084212809320460e94053845293db1b4c3448df90d2218144f7846b13da176c1f98b0a93db0bd458347478e8e025c04f8ff28e8f2c440f282811bf23ebc04287030fba1cdc11c874716722d5c12983a5153a10fc21147479bf22d8c08483f316ea085e23580b50125018e0ad8063042e3dec7ea8b14842f018c0b182170e8e024414a842515863eda4f5c3ed16751d1e10b815b00c609540b18afd0e8e3fa413e82871d2a2c023a3c6d3049600642118427084a11ac123824d0d1237e434886051f5e066404287010fb61bec5a68747087e3e6c52c46e39616176c5ad42559c7a2d2210bc06302c637e40ad8faf03322c9457f8b15050e095457e86e3042d09560b18091084a0e9480c42178e5e0a1c08486d3071a0bcc797406382c6085c0488425074a018c7bd8ffd1e45018e0b182170122109400c82750da60954145824900c6027404f8557a04239d45984063849a056c34481631bf21a443028425074a) (ReplayFast.packedGroup 6 0x11747ff8a9a83d3120414d8ac30ca2195459e85e71d2a19da0f3c4810876018c08483050b1e13740ae86d30eea095422e8af71d2a19cc0f38aed1d6e13c4784829515fa197c0f48b0582c223a20f4c45d010a1c143e6871103d2102479b8b1e95fb05645808ec1157e02f417c8f1c95db12045764af79fd22a6e21d806302120c142c784dd02ba2cf475b84f115822d0c05e8195026e2a4e0428eb902211dd6240843b060a05743ba8a9304ea194432a86770c0e179459b8279160d2a4e0ae83050eea120421d8a930eaf0424369829d07120e343288655071e0bcc32b86770b9e181c2f28b370eae2c1a549c43b00c60424182858f02ba2cf4278840916851dd614886510cd23a542058b468877018c182815d15260fcc21d87750ff62bd23bac0630e930a6c32cca9b0ca910ee1f98a93060a0574031865904aa119c21d81e70ede1f34382808502c2367c34483cf0d22181458585db1de519661f98a93079e018c08483050b1605743ba874908be0fdc1f6865915ee109414e83a50ca2408c5a747758d221a2413a86510caa18043338b0b04f22cc23a4c3f315260f3c0318109060a163c26e858b02ba1a4434486d307ee2bdc14e83890ca219541c786570b9e18043338afd16620f4c3ba82ab0ec61d2257ec39d074210945b24af79682167c5a14af59b3e2d02549c15d00c60fcc3a1cd9f15f910ee084858b08760e741d084250cb110ee23381090b1e13742c583d307ee176c549430582ba018c237847908fa095421d83050e862bb659586730e8f197c495474382ba018c23c874708770574031847d04aa11e423786910d120fcc5a0843b0ff62c2c2adc6050bb6249a21dc15d00c611bc1f98afc83cf09f41438b0082bb018c084815d012a027404b809f15221d0c0f3830515f610ec6cf830516ca156c576430588de11e45ad41e780c6057404b809f15ee02745488743012a04240f3858b15f62bd4210843f06092bee146809283cf018c23a81e695ef367c54b4af5879e0e1c6cf8b6515db18945ba4a919b3e2cc23a1cd9f0baf2a5c19f8b1c870f1a4434485d683cf057404f8097013a018c237820116ca2cc454b833f0c4a2c720aec1e702ba0e1a393c48108ba394c2ecc29b0bb10e1e0318475084a0e946fc8b4b07fe1c9a0aec15d00c6079c22c83868bb31764328438788ea10941d28d9f1e59058e1fb83ed16a10576031810903ce11d42c58425074a10842138df902c60a040cb80850e021c143ed87cd0df61c441828b4b004a05740f4838716560ffc21d825300c10e1e21283a508420a3410b8093014e07720aec1e700c611d421283a51bf204242c5839d0b1e13740b18281032e021438087db060a2d2c01287030fba1b7c37d81e506820034562815d09ea3ccc2048b5c860b0fcc1fb83ed16a2167c5a741e782c6065c0318109060a11542c783870e862d6475b84f1158e2d9c09b8a9115862db422e81e695870a6c7e04a91958e0a044f68b088e87105c182455b8d221a2414886510caa2a1c2ad438788be11640f3430582c60a040cb80630212021438287cd0e220e1c182862516b23adc23c8ac70b1e02f426e84f1022204dc5b34305870e058c1408197010a1c143e6871100c60424209858f09ba1d0c18281e915220d045ac8eb7158d0c1614d8655060a2a6e2f38f4a8e870424209858f09ba2d8c3a184f1017a044409b8b7a860b0a3415083051f821944334840b16c12a4603181090826162c2c8858f09ba058c1408197010a1c143e687110e021f6c3be857103d2079420a83410e86401c32586571b8e367c529cefd15911d0e5b18eb715a10d060cb8340882711e423e8b62870f058c0318109070e1894209858b0cb30fdc1f98b670b3e2d92209c163070e1894031846f15210e4e7838fec870f018c2098393070e2db423e829b0ca23fac2ecc6550bce19da1c3c06302121764048829b0b160fdc1f983868727104c0b18281032e021438287cd0e5e0e4c58482f51cc50e4e0b18281032e021438287cd0ede08cc1b68063021210641f982010726163c2c5829f09ba0f4c1fc83f70b9e192c32c859f0cce2de232cc5a116dd104e209828d0bb22db47f58a908bb3058c1408197010a1c143e6876f00c610641f9839288270f3c03186910d12104c5b6847d0baf0a4432886550ab719a4300441382c60a040cb80850e0a1f343b78063021210641f982010726162c1488b750b3e0fdc5bd4393821208042c7858b09ba0f4c1fb85cf0caa0e1e5ba859f16f50806237847d16e9058e0cb80630da6058c2088df908ea1084212842700320e941008387202e092c124828b049a0e4c7298b2b16961174012843b0e862bb21c9cdf908ce2d5a1c3c4111e7211646cf8b1c8403042423a858f09ba10941d2839d003237e41b686d304023dec80b824b1fd20a2c04287050f9a1dbc5ab838715ee2c1a1c3cac307a5080623a841104023ce20b1c0630bae058c22e846303cf367c5b241638bae0a240cb80630212021438287cd0e22058c7bd81e716323adc23c8abd0b1e02f426e84f1022204dc58f41e79ef6079c100c1090b160fdc1f9865883cf11bc57a41638bae0a240cb80850e0a1f343888063021217640b1820103d2079c5ac8eb708f22a6c56341e780c6065c14480850e0a1f3438881e90ab6079a0f4c109160e3adc23c8abb0b1e)) (q (ReplayFast.packedGroup 6 0x2b8c1f98ade842f018c08486d30876085c56d825502e6005c3848625167e37e42128b3d08d639ea384c21716ae0a2c58a42178212085c5b0821700c60424369870913ba37e42128adf002e05ca4eec70908763fa410b81090d2a1a243698b0d1cd205cc2ab831f002e02dc060828b13ba163c26e8b631d0218945848b59158e2abc0f283010262391c0894e819cd22c6c55e819b16d52d8e5688b2516222d8c0cd830103ca3bdc723c7130f761cc41108b818b9e0f7a4eec28b0da604240b980c1016e39a40318b530e862dac79c8b09158e2abc0f28301026226f408782350e2625143dd82af0e62277431f822096d71b4c0848173018202dc73484630c4a2bfc5538abd02620c0408787130f761c1c042809703062a2a3a1c06316a61b4c0848173018202dc7348b7f1dee3ebc38987bb0e0e1d0c0424b0d80c6042456f8aeb15aa2b8412e84631f1e0cfc14581e7150e2b4c5428b5303c2025c73587738c7e24aa384c21700c60424586821702121c242c784dd0b160f3c21d8fe90d121a4c3b98e6916cf16842844773879e3bb40318aeb15aa2b8412e85db07423e3c1e98ad30ee607847eb4709842e018c0848709161b109400b83a51c720fb456e47098d1210ec34883cf0c0a3fa410b81090d2a1a4c77683f30e1239a42ab831f0a1a0a2c5918afd0c4a3c1c5b48b67158d2bf6369810902e602dc734806316a62b447dd8b1106023c743a1c0971d011c26031810915c61d0c12ec0632009085e384825d012210ec7bd82171cd21b4c0848173002a1a543448ec0842f018c0848ae315d6085c763425d80c61c241008b53012210ec08486d31fd2097457e8b6b1cd205cc00a80b70182092c5868625170237e410b8b5a97033ae432c846d16b12dae571846d15bd0806048806302121b4c237820108ea2b8c5b281730c4a00541258b1c84bb1a2421d8691079e1814384809100c60424349825d042e2dd45718b0b16e2176c7348ac90a1a2d9e2728a3c84bb018c5a9843b1fd2024408486950d121b4c12e8e6902e60c7c00a80b70182092c75c809716463a04312818315292c8e3448691079e18147398e4684bb115404880630da62bac56a8ec7067e092c54281df012e0972384c455012210ec03181090da6027c1f98b6716a63bf47bd8fbf1dae39a40b98015016e03045b787091bf22b145568131010a3dc438282f31db91c262e78f7b1f7e018c5a9809f0902115423f85eb16460214384879f0f7a2e043128b6b0cb619125c0c40b17013bf603183f316ce2d4c21d8fe91df92d9e048810908262a1c23a8b670c4a2d6277ec09f08aa024408486d31dae39a40b98015016e03041258eb91bf22c1c5628aad060204c47374eb988aa3ae404287050f9a1c4477b862516122b1c74b8aae9def2b4455a8e9716213ae622a804715fe2af418080851d723ca276bc09f08aa024403186d315be2bac6fc8ec715c23e3c19f824715a62a141268085004610ac77b80609d8705cc00a8ec186323dc2754c19b15a22b1c752c62515793a5e1808f269d03060c54e4e73964a176c57f4e4795fe2af418089da96f313948084b6f8d2a1a2418c82308baf0a1457f443b8eea0a4408485d71682155c23d843a8baf1dd432c85d7052204242ab465980c6042404b809f152e060c57145d780c611f45a9847b08aa175c140877502121b4c04287050f9a1c4432c8b6f07e62b8c57b8e6902e62b2405b80c116e713948088ab096df018c08486d315be39a40b98ac5002a02dc0608aad0262043c1798f708cb3175c140806308fa2d4c22a80850e061f7436f847b08ee1dd45b783f3161619645b24b6f80c604243698adf160e2d640b981e5083202dc060800d00422ab22ebc775052204242eb8f7b163a2d745b0c0b115f52d7623d83f316cd1dd6238877496af018c08486d315b62d5c58a45d7852204242eb83870caa19442f281e716462c722ebc5d70522018c23b847d08f62d845b38b5d16a60a1432c45d7812e027c2eb465988aa0a4403180850e0a1f343b783f315c62bdc32c8e691db62b225b3c06302121b4c56f8b5716312d8603181090da62b545ab8afe96bb018c08486d315c22c6c5abced702e52d4e0cd819f159a39a45734b51853a3d125a7c455202e1d7c17f4b4d963a0a5408486d3071a0bcc1c4838f163a3dec73c824b161609340ef82791d512d2e124824d1cb92cde0cb8af515d92cae1268f548eaf0424595847b0ebe2b0c3ab8b3716252c8e2058b2296932cd42728abe96770244369824b048e077c1268ea8966f09fc5804afd95fa2dd42368b62961b2c742368b1895fb11c423d8b5a95ef11f42388b7095db065c0cc8b4495373a040424a9184fe398a3bac2911ed51d0e05a83048cb3173c2ea864d0cd22dca21dc3f316790c16145809283d30bd411041e78da6091c15b809282bb02c40ea406380c605740f3809d013e2bd474a8a9083cf018c18281e70e8607a414c86590ff5079e0f3843b00c615c43ba8a9b0e86367c0848b0b16622d6c5298df9032a2d942318f371e6a2c723a1c1e700c605743a14a9b8eea18f421d815d167a2bdc6fc8f5a8eeb079c21d8063060a057412a874303d2367c5858b3104f21d5a0f4c06302ba2bd40f3c43b060a05740f381e904aa11743ba87fb164e09f454d477583ce0a3474a815d060a10ec0f381e904aa) (q (ReplayFast.packedGroup 6 0x58c56f4555842e1cac09e8df90822018c08486d30df637a456f8b07013a39a40b980c10aa91bee09e8df902121a5434486d30d260e4c7348173063e005c21283f308d611d45648b0b16e21434180865989ca275a1c9c06304a34054031846b0e1108066fc8063021211dc2128017074a38e456e83ed15bd04f6128813d1ef609747348ea904a204f47bd825d0da604240b980c1016e005c00a82171d8239a47df820107262d645638aaf0262196404284550e4e3ebc5b28d9f16d1196638287cd0e22044408784dd05e619621c9c251027a3dec12e86d3021205cc06080b7002e005410b8ec11cd23efc10083930e8602121c9cf7b0ebe011c38287cd0e220e4c3128b19154e3ca409882f30222137432cc22901220f721c9c7010fb61bc44ee8ab4827b0804128821700c6042436c86d31fd204f47348e8d02e603041c9819b16a62afc5688ac5158e11e42c7858b1b3e060c27881c30ce62b242278a831596197c2158f8510690e4e10b825104023fa409e86d3021205cc0608ec11cd23c0c1288fe9042e080409e8e691d821b4c0848173002a02dc060865907261bec3a1c46108c63a6a37dcf570da604240b980c1016e3b0473480850e021c143ed87cd0de21c4477b87430df63d4455d8aa50262012237dc0850e0a1f3439787010fb61d0437d824d054e18fc735821f082a000c0f0830100c22ae41338a828e872afc5548e9716010e4e369810902e6030405b80171cd22dac5b1413d80c60424575825d15b22b8456f8ad508c604f40cd8b531d6e2ada09ec09d00c61b4c04287010e0a1c1c3ed87cd0f761bc43a0872f0f3a04f455b83011536086c31f81df169504f604e806302121b4c1c98015017e09241258aa1049a022478582a7054a04bc09e865f071e2b947898ae28727018c1c98fc900922b4c00e802503da006c1d18adc8727018c0848eb715ce04bc09384dd09f215fc2998ae48403094410b83931ef609747348ec11d5209747df8743021239a41e786890d260804763474384ba1b4c0848173018202dc73483cf1dda1d0c04287050f9a1c443af8a530c4a3eec8088ab494a72a9c5bc8b208ebf3a945684743958e2abc5b4813109ca2a4a30fcb2d1caa2c4a1c9c3cf04a2085c0318fe90c3e39a41c98b5304023b5a1c9c21704a23fa430f86d3021205cc06080b7002a1a247348ec1079e1a4c32c8ec704a23fa410b861f1cd23b04369810902e6005405b80c10cb20f3c77680850e0a1f343888e8104a2085c7f4861f1cd21b4c0848173016e1a54344831f1d820f3c77683930e863d5c12683cf0d121a443028afd1cbe176c779836f15351d0e7d38abf16923c721c9c61f1cd23b04369810902e6005405b80c10cb20f3c7768a9f16460e4c3a146598da602441258eb88c3f0f3c34486910c0a3bb40318aeb15b22b542ed861f16a6367c3398ae30cbe292a30fc5db00c62b6404e82fd85ea2a6a100c3f30401094610b81090cb2385c5678659042e018c08482511cd20bf40cd819f16a63b5c2c784f11b3e2b2c2048a5285fb085c32c8acf04a239a40848ec10da605cc06080b70e561d7c2c784dd05fa2aec5528b090262044438787130fb61eec378870714aa021217ec6590212085c56782511cd23b0436981730182005c39582fd07be155217ec65902121d7c2c784dd042e2b3c1288e691d821b4c0b980c10c3e0a5c05b872b0b9e0bf477181e50e66401c3cf86f90e2a29545638301022d295622b8d9f15611d7e10b8659159e094473481091d821b4c0b980c10e561d7c7a88abb154a2c3c0988f1f1cb51d7e10b8659159e094473481091d821b4c0b980c10c3e0a5c00b872b05fa15541ef8efd03ca173c8038ee308c21ccc5668ab30f3e0c040988ec88c3f1cac08486550ca2024c05986770bca2c1c76b8555958a3b7455642fd954e3b7455e42518e56018c0848ad915c22b7c56a809d04a2163c28084f1156e2b940cd8a5a84a3018c0848adf0ebe2b5c0f2861f0c4e2b6404e8a5516a62b9c5518e6b010a401c382864b0f9a195c3978e5d1cc6094435782fd0aaa3632567c659042e04245678e178bb20a6c70b4acf8cb20f3c5678e691dae085c76086d3021205cc060872b1c8e0a5c54f8f0396123bf65638aaf1dbb0c040988e7e9daf018c08486890d262d4c763c58f16ce162a760c1090306408254fc3a108be1cac369810902e6030405b8e69010a1c0438187050fb61f743e686f10dbe1c443978e7b153e3a0655d8aa51e36404254fc6d3021205cc06080b71cd207940068021153e0c047314e7b8da604240b980c11cd22a9c4ee8abc9c8f0f3c34886890caa19443088600959f19640318ae1159e0a6c32a85e707f22ba2567c21700c62b640848acf0b160fdc2d08ae496df367c5714acf80c62b545b7829715ae079422f827b013a2d4c1fc8e6b15d2173c567864a96df0f3c03186910d1219543288601159f199c384c3f315c5196610b806302121b4c048845508e211f423d865916a61c247348173002a03041258b57159e2b145568131010a1c043ed86f11e152c361798228959f1b4c04881090e1205cc00a8e6908e22c345b785e7159d2d5e7e28ff116252c363698109042e1c240b980c11cd2018c23e8b5308e2196422a872b010a1c043ed86f107e62ac632c8ac9156227760988f0a8e13018c21dc47108f6) (ReplayFast.packedGroup 6 0xbd439344138ab23f7c1808b0e80af0d0c20b85590ebe189420c80bd16222dfc20981e50b1e13741a081170e261c443dd87cd0dca1cec38d800d0472059400e8057049a05d40388a9c8baf190c11b85d70e1b2cfc32cc62504a9175e34482370d22181432190050d2a058c18f86d30686175c5848ac716da3c1c18089b88baf190c11b90050d2a1a240b1831f0bae1c3423786588e1b1a243498ec68cb30d0c12886590e1a1c9e17b8aba8e1b0c043af465981161b643698415136a3a3c2274251808e09422ebc5d70c81190e11b90050d2a1a240b1831f027a2c5458d8aff157a2c9418084630c860f3c79184790b1e13741a08d9f008e29a40568b1d01363a3c54546438d221a2458c86051ce6276a11bc6950d12058c18f8047052208dc56d8a63015a176456a8ab706021a24349820115be143432c8ae6846f0a440b182370c8611ec54382910c821c2605680928c871a54344831f0402190432186fb967e1bce2ac8b448c871a4c34482010a1a1dd436983431fbe190c5848b5916d20c0427289b68c871a4c344850d0db21b4c7ef8559161e2d7c18089b7082a138c4da8b77089e00c46e04641808e36a211bc291008e29a458d80ad046e176623d8092846f0804800416382c608dc12e85d7815a390a2aaceef1e9910ee17a8b1084bb011c53982518c4a29f211bc2910162024c02386950d1208dc1288a62846f11f40588163027a011c34a86890da609742ac8b45161e29e41a18149046e0e3c18b812505ea02dc05f88210e3a2acc17680d512e9097602386950d1229cc128c149062e04940078f4c846f3bc46e94163808e29a40a480ad00a504f609e828104fe2c0a09ec5d71629042611c81e51612018e2ac8b0e808f04f474a804700c604f40848236808f04f403181091ef609440b181831d3e011c45d8f671e19011e031813d02c61fec084825105323a343698389071a0714049847d061a011c55f819d1669094609e806302121b4c14c838d061a3dec0238ec504ba3a542aa421788fa1762031c13d02121b4c10b80631cd205cc00b842501223c22031c21702c6011c03d807f027a018c08486d315aa2b641288ad7052a0e241c6824b071e0bcc00c8b3b084909460b1806315b22b5410b8df915be104409e86910d12094471e86051dfe3ab445a8e9f1cea1c22128c04700f601fc09e81090da60a7423b8389071a19441c782f30cae2d5210bc13d02121b4c10b8173002a3afc3698217021205cc007801502c604f43938e3d0c3e060c74f88bb1e1a084c17082510c4a094c54a42518da604240b980b71d1a05d409e8f3f1cd2011c03d8aa71cf62af401081310e19085e0b1804700f601fc09e806302121b4c56a8ad9042e39e414a824b049a0e241c681df1d0d085e031804700f601fc09e81090da6097456b829d07120e341c782f316aa195c21d8650840311f41c34047827a042402382170402058c11bc2370ff5085e10b813c8403011c08486d3040205cc00b842501220942100c04702c637e409e806315aa2b7c56c8279040238f423385db1e6a3fba023c13d008e085e10b8e951d81011e09e804702121b4c14c83891ef619043218e8d02c61fec0e2809316a21bcc13b8b5d16991bce09e86fb0ead190e09e806315ae09dc7bb4641827a011c08486d305320e243208e8d02e602dc0e2809308aa021409e81090da60a641c682f30e021c143ed87cd0de21c4476f813d02121b4c14c838d061a018c7578f5e8c8304f402381090da60a641c6830d05e63dec0318ae104ba2adc0b18ad90dba115422f8ac315bd011e09e86950d12011c10b8e691d820c6c7ac4217813a04f40318f76808f04f408486950d121b4c0238275071a085c734831a842f04f40318ad504f23dda023c13d02121b4c10b8173002a3afc3798163027a011c36987431c7a187c23384630c86190479c88ed046a37ca3a1c2170e4f04f4734829d1e111bce0b1813d042e094414a829d0c3e38f404287010fb61bc473d86251e6e2c22128ce691e1204f210bc16300c62b645708ad5042e118422b8b6f15cd085e031813d02121b4c0428f350e0a097456b87cd053a1cbc78041639d2a04f603181090da6085c09e8adb1ec239a40b98ec1002a005c05b80c102c62cfc6fc8425167a024422a847708d611d41258ffb168a0674393416380c604f47b08adb0da604240b980c1155604c405b8015042e3b040b18b031ef62c545ab862504aa0a6c1c98251033a2d142aac47d0e91094612880848727115422f8ac31679094638287cd0e222c34087416380c604f47b08adb0da604240b980c1155604c47468175042e3b047a98f0b0de61f7437e8163033a2d1457a8183151e10ac02f4163842e04f459380631ec22b6c369810902e6030455581311d823c2c37887db0e1e1c0413c80b7010a044422a846109ba163c5a2413d842e018c084813d1bf215547bd8b57046e058c6fc841100c6042434486d30d2609447298de915be02747348173002e1094211845508d611d4213808516b619cc40c850d0e02197c3ed8a3f0efa15cc245425182121b4c128839302e63b0400b80b70182109422a846b08ea1c9e04287050f9a1c441f98ac916e62dc237dc3f3166109460318e6904a108de23b829b046e17622aac13d1bf2018c084855502c72d4c23a858f084a3b5c1d28e6909ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1340318197005a0974019c0b10d2a1a246d780111ee20c640a48052805b02c40268f7b008e1a5434486d314d208dc577803300623d340258abd025e053c05e8fb91f160bac18c8aa70e1e00b417287db12ea1c2c0af80dc806701347bd8a8b008e29a458d86d90d2a08dc57782eb1b5e00cc7778037154e2c5c228817705ca10b443c4063809a018c1c380311b5d0e4617b8fde870f0584058828d1ef61a54344823704e20afc6d780111ee208ac18c8f83067f068c04942378d2a1a2401a8f691e9a0c620b0c28d0bce3e8a031c047016236a40d3847d15f5015e08c80d080ab11ec561404d809a2b5402b8adb15b21a54344839b0e35013602b804700aa29b459f8b03164e09e403186f3034e2bd40b087430e0a0e6c3e68711009a04bc0a48ac105f23e2a0b0c25516061a44344819515823adc3028b3d0bb60584779406396062c9c13c804714da1bcc0d3847d15ea162c2d08b43067e2bcc01a839b00c606547a68ac080c711f40d3858b0b222bd40508457008e29b405587430e021c143ed87cd0efa1dbc031804d1cba122c0e1824d085608da19fc47d067e06545608eb707de2cf219fc1e10142115c13c87431cd61c042e787db0c9619543a08657052e3fdc1534261806e367211cc2970ca908de77a8a8e80c7115c23e86570cc219443258b47011a173c2f2858f167a1374770405580ae011c0cb872b00c608dc0d38d9f00aa29cc5968b6d16ca117405080850e0a1f34388839b009a04bc0a48ac70dc23e2a026c0ab03a63bbc026405580c6015c11b8d9f0ce61a54344839b04720e1c02a8317072a283432f86fb16150156119839b1b3e1b6434a86891602295c18b82f513860e4430d84150dae1f9c3e2873f139a113c02a82610da626f419f8944870f015c03182371b3e0e6c11c86950d12187c18b86250e1a2bfa11cc72b032e1b4c59c8b1116ea115c05080850e061c143ee87cd0e321cdc397823908760e5472c8b2b043508e60238a7d0156065c5928f9f03ca08e41268253153a3bd475d8175070e2ad2209c0470c4a29a211bc0570d2a1a242098237165a0c5c3708395138508de20980570d2a1a2411b8559161e1c6e18b870d872a1bee17a89c28827015c1cd434184b6026472f433f82be222c03789cc827b1b4c74c824680c7015c39581970da6018c1198297048e092c12681ed04e602941a08b4f01260cfc2388b2d027a2d921a0c05700c60a5c3698247049607b413980a51d1e069c320433f80ae018c14b86d3048e092c0f68273014a0934119872b032e2d3c049847d046e156457b813d81421c6a031c6950d12018c19f8b091636068c18f813d158d0cfe0318087034e0cfc7478640867f015c80087270e1a0cfa031c0570d2a1a243698063165a2c6c1a1831707361b84084c3951365018e02b80631b3e0d0438687270e7600c438683430166367c39581970ab204243ee875b072a02cc6cf81971f9639dc20941098e321cdc37d81088e77367c32047278686015c3958197201a094c04c8559082e2c3c04281e50e791c366cf82368683367c80041638e0e0212031c0570e56065c0b1834116162bfc580845701420d0c031847d0b161c3439d824d0e370e5472f470d96022bfc58586d90da609bc2278a890856094c4a4434180ae058c386847d0b1616841a0871b0e4e1cea3a1c4571e311cee01880ab1dea070c026472783ca0d0c395824d04721ce43e682f50e5e398a38dc72b16262c7458f80a10e350d0623e858f09ba162c2d085710e561b64369826f089e1c9c1a1834116622a5c129841512910d0622b873b151a2a64050834115060fbc77d473b88ae0d0c05586d3013610ac1a0894904a6095c55f8f4915e11c9e3958b1315162c7458f80990e37115c4f583ef16311c363958197067e40041a181e50ab22dc422b80ab166a028404287030fba1c6439b82390df7093477a8ebb02ea2acc1c3c0bb02c90cfe36c826f089e40041a1900d067e15645b8433f8da610ac4a48253046f156459a41638e56065c0238a6714ea29a453580a108ae0d0c0f280850e061f7438c873704720934129824f14ba299401d8ebb014a297c03880bb02ea059209ec3010da63f3202bc057034e015c0438e430c81015e02386d300ae0a2c1258011027a36bc531413d8da6015c145824b0022011c09e8daf14d904f609e86d300ae0a2c1258247049a0cfc7c78197046e1b941c3804702c629ca372c0b50c8711b40494163808e29f42318162846f1b4c02b828b04963e3c19f8247049a04f40cb8237070f02b42eb42379dda011c53981630c82080605a81e788de024a09ec6d300ae0a2c125833f008e1b6434a86890d261dd422781e708fa11ec09e8ae715be2b6c5708a6315aa2b8c542820108560c7c55b850d060213944e2413d80ae079c23d847d027a1bea0f3c28b03ce194209ec13d0eea015c14586d3048e093419f8f8f04660bfc11b838701161b4c145824b0baf00440274237808e058c5394201802a1a543448693062e0494096814d0a05058e0238a6714ea299452e8285005210ac04d80619f32018202bc057027a40140cb8b3f0cb22c5209ec16315b6066c5a9813d156d058e0cb819515da2b0409eceb70401015e0b18237200a190c2eb870d0d2a1a2418f86d30686015c5848ac7060226f202bc13d079e094405680570833) (ReplayFast.packedGroup 6 0x29ce16782ea94e302d47e74a6f835a024a536c1af024929ae0ed81d314d3159c36d4a6785220aea532c2910cd20afa531c2f51521298604b801f0091297e15d8a5d8122126a52dc18f0db5295e2b486da84071ca41014a558686065c0b24a5387160b5c1aa49eb86fa024a4eec28f036208024a2c1b11289275607f810701860baa4e2c0bf025926e602183cc936f049c00b83dc8fdb003c02543458fda0d124dac3a307b925d618883090d39251614e8dd091170be438d8e83043d1f6e3ed8a9090f30be438d405f885e017a410c50107b92066236849a888f02a40c7844700e51fb678b87de8fd70e8c27883dc8fd30e8c1e647e789ca045a329c29d0ca51f8e26e85cf07c91f8623d85888fbb0e4c03847db8e621ccc19a47d5853a17623e6c2f915223a0c38d47c99d661c6a3e2c0a9088a01d23dec0b303a91eee2b281d887530ea41d3869c8f6b012473e871a8f5f111c36d47ad8e5e1d842ca47ab8166126a3d4c4a7077612e23cfcdab093d0c7609386bd062d0c5618a868f063909860cf82608f3b11a47da479b80823712282c5050a0d1e461d58de28f13118476d477f8c0e37d23bec56b1bf51dee3698e028eef02c46d9476f881237b2173c6a305cd12fe35084be897b1a8425e44bb8d4212ea25cc6a109711dae3ea87908e571f8c395471f8fc61c7a3a8c7cd0ea11d8e3ed8ff48e9b1dac3a647258ed61c923b0c7ab0f511d7e3d5879a8eb71eac3c447578f561dda391c7ab0e451d563e287b48ea71f143bd46878fda1a1a3a4c7ed0f5d1d0e3f687ac8e7f1d8c3bf473d8f3e1ef239dc79f0ea91cde3dd879c8e671eec3a9400d8fba0032394c7dd0e511b5e3f586d68e5f1fa436b472b8fc21b5a36fc7e70dad1a1e3e48686801b1b7c00647278686065c14083708e3702f475547198d6a38c2389c0b31b690d46369835086af1b4c1ab43538da60d4a1a7c6d3069d1c4620880548e1f065c5a9470d808e3c82364c6b30d911c2e1d58dd88e0f00dc6e04705808e29f2381c04714f11c060238a768dff011c53a46fd808e29ca37dc04714e11bce0238a6e8dcf011c53546e1808e29a232cc04714cd187e0238a648c37011c5304591808e297a2bec04714b915560238a6289c3011c536448b808e29ea21dc5b5076910660d181431d110e4e0c686da8723068c0a48124870f065c1808f8a85ff005c1ef426184c2045c38a821706ed09862be8fad06ed09762d5849e84ab16840eb42378166127210bc79f0ec1060e04e8fd280c70a140cb8fcb00c6398a084c135032a037617c8e7e810b0a140cb83431cc60ddc031c72f0f9a1d7202ec2f505ee31ea02ace95005b011c34a86890da600b473480dd07360c6402a8a73167e2cb45638fbd072a26cc02e8f7b163608d44a28e3b04dd017634a8689005a39a418c80dd073601545638b2d167e0e5411b8b0880ab00b40ac86950d1239a418c80dd008e1b4c0d081831d1a05cc0ba8181002a02147b08a6d164e2a3c55580ab0132009c0318f7b162a1894129825500ba0a6c02a83930dfe024c1188b3d0f9a11f42e7876f1db62d12031c0851606021401681591ec20be40238a6d0da606840b9800f03061a543448e690632085c0314085805a39a406e839b0342060c34a86890632021412e81090da605cc007821705ee018a12ecf7b04de2afc5418abd072a094c4aa4085805a056434a86891cd20c6406e839b082e042436981a102e602dc0078e8d03061b6434984190e56018c22784511b3e36fc1308b530d9a141c09781c305fe043c38987bb0e0e02141c3809904ba2a621c3cb35166613846bb89d485ff1a243668abf159609761ca8d771ae508de17c88d4842f1b646d0844e82c30034373873282130684746818102ea060c734804714d629847928a5d14be09ec0cd80270212017437e87dd0e061d0c0428a7508c2367c53c4109808e09341298f5714d1037606e802d1cd21a5434486d303423b0a06ec02d0da606840b9801501ba1b4c7be40dd805a06840c181591cd21a54344831f0db203747b08b3f16062a3c58a862504aa1dd417c8b41089e3f6206ec6d3034205cc00780b1030639a402780470db2299c5398a6114d20c0420a8625139a29f43ba844e80c710544e6404d806a36ba016c02d009a2b640238a6315b61a54344839b05fe0e5455b831905ee2352026c02d009a3dec802804714c61a5434480ad02c22ba411b838715a600c40258155029e2b9436682eb15421b0c019c2e5119d00b6016804d00663dec58a8b3f008e29b434a868907360bfc18c8659164e3dec58a829b045207ac579826d1e9d00ce023803314d900b60318343005a01347bd86950d121b4c06e821705fe0c6412e861f072218940848ac687231b4c568839505ee26ca17fc5551ba5097614d86950d120c6411785e71e960972084cfbd02110976369839111a5085e016839a81bb00b40268f7b01ba011c6d48dbd042d03760238a73082629f2031c047009a3dec534802d16261a54344839b072a018c0188f4d157a0c647dc88d480c701347bd802d16260e541cd8b1b0db22a2c04c8063164a15645908d9f0ce62c74227865f085627d2031c02d009a3dec1cd804714d22d5c0cb86950d120a6c02a82ff010a1c143e6871100c6004477782291ba60c62031c0471ef629a40558f4d00962af40978fdc805b)) (q (ReplayFast.packedGroup 6 0xfc082493b86d20dac49d4f0d8ac61352785c6ad0d5229325cdc13f17353aae1f98d449c6f1aec2d985fa8eff38dc3bf4e9786aa098c3bd476f9c6e30143b78c089c6f3aac74b44fd89fa38da783ce8302292aa60f082850435028e0518aa89e07026c22e80609e0316ec00d4eff8746365a77ec35507193bee2f28a749c1307cc70442fd850a0bf277bc0ab00a53bd623a858a94d702c4535464d86260c2c717869d0766006a325c64b01221932778c68b0d221a5c7178729851a08aa102c1e104360814394872c98c700f40384ba1974204d4631451d8a2e14742918a2c9ddf00dc0254e3d8bb638f2776c56909b13b8e25384b895fb1f442538afc9dbf078472a4edd8e5a08725a3cb470b31161e2cf85868b4b169436d4edb8426172a76bc4b50d393b1e0ce84e5022135166a283ff080a35526a2cd4108163512006c1e500193b162b58ae29d871714760c69709b13ae61f38bac9d1f0fc474747578b661712207c757081d1bb637684b89d6f027413c876315261bc4000804887eb0fd42008be69ab335646a1840d1a89356620184051ab13ab61f683f907ee353a755c3f707e60fe46b34ea984fe3b8a752cbf907d22fc274dcf4f0dc13a6638886fc97fb2ff42168b969d2f3a5c204840b1ab13a5e6a8840d1aa93a3e1f58bea9d1b16cc2e34e878d2e1a2c28447578eae1f62742c6190b66172a301c28513d917fe301868b0bfd3a0625585690e9139fe03784529cfb18d47b74b69832a2da2606c3f307e2303273dc6b50d9539de25284b89ce71adc3654e69841a398e58182ea9cbf16cc3004e598f1a1e8272ac2791cd5037609a80dc9ca71a5c34d81fc9c8f092c16b83509c87078471ec287043938c608180fd1c3315ac2694e17806e0142701c0130032360426b4dfb8bd61f0a6fac08f0116052c0ed4df38116022432a4ded9c5e08a26f4c3950555379e0cf828906ed378e0ca80bd022d37660ce8f629ba7030c00882d301f937460a181269b8b09fc1104dbf8336045a3ccc7550f3136f635386c49b6b12ac6d9c6bd0d3936be0d28b449b5338f414e864c886b0dac21a4b0b8b8e17140218b0a886b18ec02d86df0ea610d26c6c6bd0a0535de16a80e905dd35ce31f85b10c513456037826e9a2300f403c4d0d841a09c2644c5450d9931fe64482f518fd31ee06b8c7a98671abc2d88d8c985f34346198429185d3436215842d191d333e5a38596997f14f457f4ca78ada113a643c69905d5320e2b1853715c531f6322873d1ec5311e12b824f188d30de61b8253197d157620a855c98f7129428b84ba98eb1d343c5434586ba0d1237cc73b0df131ce37684ba95a72b4c3f24c49960212e25bfc29303e608aa5bcc0b116ea07ac7b886bb051a0aec15f82130c2216cc2e28399059e1b6c34e82ed0632131c0c58db896eb0a343e14b73807a01d21a2c635046a0d125b8c1f903f61a725b7c2771ec52db62d0858c96d7118c1d085db07a52da605e8a9296cb11843b14593850a067c775457f8b2615fa5b1c0b11d612d7e0588b5d834e024a5adc47b07c52d66145824496af19b4236849c96ab0a2c1318b5383da090a5a8c017167a360407f4b4f885610a460f4137984e04dc6084b4d816602946124b4b807e040a5a4c5f704612d1e3b0872e968b0a540494b41817202f46094b3f8086006a59ec5b916771aec34e4b39811602243284b35856601a413745d78122022c2eb822a966706a4063812c962b13c423c83e2858b11cc58a42bd858a022415e4b3186f20b5c1a74b2d8d1229a2595c5470da12c9e34486da964b0bdc63e4b23894a144425d4b218d1e0bb258fc5630db52c762b184d2959b1adc5664107818205aa080c107001e040258dc20d05d52c6634b85c4962f0a541c54b1587560f7a589c68d0d992c4636f86eb0cc92c3e054807496170e941e64b098d9e1a2c2e34b078c2e1b42581c6990b952c063ad872e95ff1ad43664afd8f0612e257bc20d05dd2bd616882ee8e930f1426c462d8fbe1d243164af3823e2bc635e850c95df0b3c56f4aed8d7a0c62575c4ab09ad2ba62e386910db52b9e36f87550c5d2b9634b85c70b8a010c1d383cc95c712ac26a4ae1878a172a56fc6bd023e0c6256ec6d30db52b6e2da85c495b31e8c2ca4ad78d7a047c29d850695ab16dc00d4ad38f0a12ea568c29507112a762db8a9c959f149c25c83b708a612042cc41b7838e06dc0494acd8c2e1b2a565cf6f0d892b263a98798958f0b441a74ac5856a19ca1a3c2cb068d2a9e0f6824480bb2a9c02e82f9199d2b0e36284b90c0e0edc2e24ac1894e158255fcee91dd52af623187629577003c1094ab9807a01ca55bc34306ed2ad62108425074a0772559cab5032a2aca55acab518e606746534ab58336065c0cf8c74956706640cb8c869563027c04b809d18912abe0d38e18955b13943c48de7022d2aae5558d1508063432555c3ed07ee3442554c03100e52a9e02e8c82954b06a4063816a821f0bdc0874aa3819a0b440b54aa1815a2a7e01b804e953b16d400d4a99818206840c0816a952f0afc048849c952b005c06180c507ca17b62f685f30d392a3e2b586da951b0ebc1d6869c9517062c36d4a898aca112a1c3c3011d0a0e1a543c3a907992a1623683de950712ac2694a7d873229ee0d2838894f30a3c15d4a778d161b2a53ac47b07bd) (q (ReplayFast.packedGroup 6 0x15a456e4891884a11ac229488b811e0e2a250c59709421b12343c017084919ee06080fc83f7023c0924027804e19ec0fd89151bf201bc2b6885112f205cc0c8898102860544285814f03860704097900f1eea234434386db0aaa3a8c38087050cb2186c7f48a270c7e222a343c06f0ada21444bc81730322034c8078df90466104425386870c6222443a5c6a10fca2b9c3a587850b5e3a72343c6a1141a293c5238a3f06c23e7c3438b2293032d2c081827300223df24bcc015002e092c048842490a30234047823c8f6f1e5456c41fb8cf6009c42881fb118a1edc43dc32f14011ede3db8a3483f7009c33d885103f621ec451c32f11f922461b0835b13c121ee3db892c83f701bc43d8891094e269c29381fb149618443038dbd135522463db89b090f715b47c28091011e070c1258011002a05cc081819090a301bc2b682b51ece09cc2128017038206d43ddcb4b02e606423acc32f064a270233fca0f065a214233ec4b1003519ee0bc80268c5b263c1948978868f06cc04941fb8ada1f443ec87830ec22b3a0bcc56d15b9009e0bc802703f60d6c1b4889083f7220c1af898a804f05e48078f751bf208cc20881fb0d46009c5258607068e2184318872b0c5a2b9c44d87d10c7e19fc4508f9f0cfa22921a3c6a3068e18c433d862d15ce057c31f85af13de18147cf86bb13e60c944de434793e2057c1a387590ebe2b0451947998d72140a33ec52b0d8907ee0bc82330822009c0fd898110f626740af86310cf71eec33d867d0c5e1e642b047bb8fbe2b9c3c98f3283f705e40138f751bf208cc20886a1114626c47e287bb03f615942d985cb03da092c14b8b270c0907ee25386a1076e07ec43f89ad110107ee25386a103f626244d6c6310fca1e1429584b89313129c4c3815f0a56384a0fdc6a1131226b40af86311b1e2b02013c427049a07ec044808d012209d414a828b052e05bc212801700260ecc1d28105009e172c1338ead090210e436d85550b221c0c373857d1e223ebc59b802700c107ee7ba8427049a092c0088015003207ec0f68105084a172c045808f091e11dc21e843f009e19cc15a86db0712164437f87051fd213842be870f004e3c0a525c6850496024421283b31ff1228e7ba8df908221edc3dd86b30c26397a3ddc6a11e9226ba3dbc6170d0a092c1458f3e8d0b07ec0f685c6847b092c00c842482f308cc20887bb149608f40bc89a106d2226a0bcc68502f20da443241798da61edc6c386d51106269c253852702f218bc33f860f1f611ede4d8836911491a164d78369114508f611e87bb149608fc11984111f8e1a8c3428a33146a18c43ef8ae70f261a0c2b08159065e0c945008e4713a51a167e386a30f76292c11984110d0a24ac318872b0fca2b9c3e887850b5e19fc341852b15851a1635182330822293c31887e515ce22943a587850b5e1a0c34280db0f6d3f1e4d0841104661eec5258f4f13621b4c6c38fc5935e18c47a4872b0fca2b9c4d385b30fa21e1433f86830a4e2b0a7e1c3191f8306a4063816c9d3b1a143dbc2e7097a07fc74e47b38166127a0bcc4a70f661edc3c2875f02f13ef63b085989f770da41b08892932322041b289909c8f0de47234fb988ee19427d8c6c50fa21e0c3ca817885c71e1417184ba82f32b040bc84ba9f3f184c2d98f9e9e97184c3ab4d7389122d1a525c6d30db610f42b287bb046610447d488d10d46292c7a58d731f693d2e3518a43148e227c2d886311e9535ce303892b0c62129c7dc88a10c7e3ec46b94fb98c621a8c1b480db1f4f1cbc3ad8fa69f6f16c45734fb594ee17127d8c7b10f8212243314fa98c2638527d3c52509753e8e05a82c29f3f1acc2fd4f9b864223927c5c28501b9292e519889b06d2292a3fcc0db01b21fe23ddc5e31f16022c04787bb15b93e6600d82df0eff12cc34e476f8efe1dba709cac11c2612e27c7c0bf06353e2e21283b3074a3e2436986db08723ab27c4c2630b951e863c987a09f0b124c55a45e38da60ad47b3842507620ecc56e84390ce619dc79c83490d3a178c11c4f7788821b6a7b5c1a102d93d9e2478f6588ee19ca7b0c30507353d7e1ad83469eb70acc1394c33859230ca7acc4a10b31292e318862d0f0318fc51845dd87a21772343c7810eb61cbc31889f114960b2c2d886ad0d0d3d5e0f685ca9eab036c5914f5387923d4610785ca9e9f1a7c350899e9e9b06840494f4b86d22b9a7a4c6310dbe1d546b989aa9e830cc43ff417d82fa1c8425f4f3f852e19c279cc2b507353ab63398677052e184432a4de9852e19424bec32912f9311e13d8de8986f311c61b457f88b615fa556c19d15592ade1408ab6870f0a141c34a9588f62a520c1c27903053aae2408eaa9c530d7c7144e8f87f23a3a6accead1ab1017e04d805e96af02d45ab4b63851e2d8a5b6c1a716d93cde05a8fa8821f066c0874f3585023e22798c2831e6139fe0aa8ef69baf15b473f4dd1834637426b9c6311ae52d2614d8b48808f011c6eb4ef18da605c400b816f011e10940d5802c9b13178477844478072111a67dc2931b1133e667d8cf907da2f42799c6830ac11fae23c87ea9e5f0b5c18b4f2d851a08ba794c1eb04593c7e17c8f1e9ccb087c73280489e4f1a6c18d4f2385a20d42790c0a900ed3c7e0f0821a9e3711f478cc1b10b1537160f28dc49e27) (ReplayFast.packedGroup 6 0x3fea0b3cf4f1eb21e1477181670776400a7accf7705ae1cbc3af8f77158226ac0ac83b713fa3d62560cac1082a2662797c9311341391e0bc8f2f02ce24c451a8fe50d460b5c723902b205209065048011003209041e68872a05b06440528074a0531cbc3af9028a0573f94351872f0ebe0b5c1aa902982b22b0420a8a229e5f228c0b3cb311c123d940b4816706f23cbc18a86bd0382049a813c4a71b054096008801907992cee2d98b3a92b718cc31a895a921f183448750238782172a810c52d201140766fc8502945f14c4517501b85ba0d3a4e7c3250a4e273a6d2c4191b4927f634c85b71411269629889fc9337266c4d28525133d266e298852b1335273e29589cea033238c19088faa02b0cbc19288d4a0132134292883ea00f40242928531200d404e307880ca02307f412080928a3b40242928531107e14745145009a02214ac8045011944a147c516500d87ba17fa804c5131471401e28c8a2893b71aac35389daa00b049c18a500392660d8c4c6462b8b6218fc315455f8b2a1e842af50018d5626027ffc2d101f20bb27f0c4151fc13ff62b989a29ff723041b188a69ff3183c4664ff78a6a147c4214ff585ba0b7c00d4ff38b6e07f2401c803064623520fdcdf9084207ec2864d7d891235f23dbc4150f6d224644884509fe315143684fef8c6618d44b04feb8c6a18c44b847b78ae61edc6bc4fe7866220e21b0c36106ce25524aec6330c6a18c44ae496f8c6a18c44b74fe58c6618d44af4dc98c2637227f1c6130d9d3f862418d5e9fbf0de47974fcf88e2127a7e3c6010bfa3e9e23d83dc9cfb0b5c73e4f89876617127acc77b0b953d5e7ac86c49d5b0e942114acb89ce1dac3cb49c18d4e26021a9c6d31381009e0138353126315ac56e43539262108423b846b06a62b2a74bc36710e139f67e3834e9c8f0d841b3895298671aec2dd869c95b300e40538070959724c476d8422935b1a5c34689ac94130d546ff835093a7120c2ca49c185ae36d24d6c2250c09260634f8aca9263260401346838b6618442e245e38d4e287221ec6b90d39009e013868312622b747ee85e3087a3b6c2128091134221cc598893d927a28d2439c873048924f619289d28bc7178c4e049318d0628043418931065e28d2498c683134122962b3816d06a921de498886706c621da450c36106d20d9c435481f939a30cc50e4027804e207a439c5b71ead16be2d785c48d071a0c439881f9db61094211848f103d21ce341802795ba009c210846b103f11dc7d840278ada009a341c683103e3b6c4d68422903f1de456e85670aca2b64210477988d624f2376c9930666207a341c6831bf21bb476d84250846123c23b8faf15ba19bc2b686070d4221cc44188a511420d9c73e46ed8dda0ad46c78e4708411bb63768e470ef2288c5078a490c660eec29283611357129c62447799c8e1de45048a1b06c218cc253852b13551de63bc8e4782f2009a3bcc4a70a4e1044723863313560eec24182e385c61de421849ab87763122376c6831bf2220c4d889a7094e149c0bc8421133211ac23b8faf13560eec3768e2a92830c944a0493d89261082341c93d06d2036c0ba8ead004e3a5c4d686831db62b74212843908ee3ec435089731492129c31a8fa68d0737e42088edb15ba109421c84771f5e19bc30383690d4222ec31a87e50d061f4c119832516623f844ed4e9782ea3a5c7564f7d814a01c2756c4231db605d4210846b15b311dc1a9cac50846005c047809106a60e941d98f891b1d27be06b881e93533e4c4f7493d927a26a40ba80271db62b74212843908ee3ec44d849a98842108c23584771efa05d4350842108ee11ac4d48fb1132126a62118edb1332108c00b8019084211dc235808f012210441a9823315b23ec475689a893e315947e7493d82ea27c47ee80271fbe0dac49e4fdf93e23f740ba80271fbe1a846fc87e50fa63b6c56e8425087211dc3378faf0c0e26ac7f0c52b1b793f7e31a893c9fbb1084211846b08ee3df65628eda86a705b41a949f182ea27c474bc0271db63df421249f182ea10840478423002e05b421183a5076610842e589f112fb25f446049f185ae3a5c6c7435393e20d4a7edc6b7062d2b562e685c707922b527c9cf930ced3f6635d831a9faf14fc35a86ce9fab185c73d4fd381620aec7e8c08d03a531263508c489f9f124c2d64fcb892619ba7e3ce091e5d3f1601d80789143228444f85271b793ede34786ca9f63185c3374faf8c22384c2ff86751c6e3da27c2c325127d3b6e00c80131db53df6048808b0576363a7bbc6350c6624ca7b3c0b5057524c61b5836512613d9616b837906a13d26392817e9db70ecc1d28eda941b0f342e54759807601ca316c62d133e28344ff462d8eb218b279fc32f123d3cce19089ca95cf2bc46c6811f0aa51d2e34585c48d071a841b480db15ce1a0c3a54ead8b6618442e385c5041e3a761d2801a9c8f0cbc4fc4e138b6618442e34d8f88d63d92591c37907352c061b6839a95b318cc7db4acf960212fa561c483168d294e35c85fa94971b4c16b8b3c93df11dc32a4027804e27bc01389c115ba1594220826f056e0762506c32113a127c60b68a5293df06840d2835293831b4c15a8f7704dd26f614e8672935b159456e499d88d6127a11ec089011608f24c5c08b0849262634986da9303)))) (q (q (ReplayFast.packedGroup 6 0x17ec841c647093619da7c8c6771f263e42840c3c516e72dcc0538676a0ff1f1433b5057874641c2804d057201141f611a89e0a0f72394476836f11f93fde2988ff6868f0d1c479487b90f62312662cd0b198a093c67a5079863641de065869ca0eb022404383889ab70394176498b9ab630346b5418f9c76063c01e898b014e01d421f8e991b2141ce35e877e990f321c2e3506d8b8e1a642da85b705de039400d498b831e41b41d2843f13162dca838c2d305aa006a810c3c3204141b60c7906d0ada41bc3e28672a0c70b64831506f9c6a1b6a836c18f0f8a2dcc4b5cdf30ce51f1601e87c492cb25ac2928964a0d7023c1ef44fb89f641a6277869c840b008c1024815902a28b20c7c18f20cf0834820506588e2126a831c2db0035416e237849aa0ab0a6c1154e359c6a00b265acd051a760d0c65a418f80de3ab40c74347865e231a0c7c03d068e063c1e1867f204303e482f45238e021b6a0c7c347007a01bc2918e3b079a00640c7903d04da40841258a69052a00b281ece990db5408601e806f079a0064032903ca013410453989c2831f063c178867e945b40848048533145940f6136867314ba092a1a3c34704da38ec74c8392868f00f403783470122023c82a824a868f416c076856b007a01941a384d516fe019481e9061829636bc18a43479b0208ec1a3505f9aee0bbc169801aa0bb105450d505b84ca00f4037852300ca0f3400c824b052a00b45349059893619ca597cb2f1191415e4c990408f0f18cc3c34523a0ae09b433485c70d2216d42915057852e08e4125808f08ee415600c8ad1005a148e54783cc8a2f148c28b50538d7a12cc16d869ca0a315ac6c0801b01ce1352827c60d11ed41364d2899b065e266c4898525165d28be7158a018a5628ba4fcc9f907762802825c06f194d281e08f8314932703ac178482f9b1a1af4376c69b062d19fe41786ed0cfd20be4178a0f0662264a376c32f0dd927fe2a98af30a9126964d289ff0a4a281a4d2c52b134938ae51a852514912bf65078a0b14022bf4715504990220cb446849418a4a2502823c5731091411602083cd02060b3c1d4504391f6238c193880e938724b44e1832b1021270e4e183331049410649688a39146234281fc12315e140f6178882a9183200c45e88c1064e1ff281dc6b72075030e06180c50d3940ee16d8316a073013c0df8050a06f06fc1a35033832240cc5a55035865e183c47c503382a20642289c9130a262462818c56d08a13e6e4688f9b11f93ff6047808b03b53cfe05882c29c8f3ff44644c8f8db606341374b2f9e7e23d2414c48310512c465978b109453160c091850c940718dc4c049fb8d4e28f24f5c291058520ae4be8e4690530eec2928d488a5f0dec4f545178a2e27fa291c5230a2a148c297882a8a4727ec2918828905b28a42968c8e8a2f280c28b882c902b14ac29a8814907714ac29a883a902f147c29a8816a05f1ae42fe4a299452148441f4c8f8a26211a645caa7158d2ea66478ba907e6322a815c323101d29b62848a6d0a0540a63548a3e93630224043838a8cff19fc4d850278d1e1b3280cc3a307c1405623b8092a0070a3c1c54ffb8d7617f22eec63f0bb93f96045858e9f6f151c3664f85894e12a45144f778ad6135238ec0bb0e3907ee12081fa9eb31ae434e8f018b723c027a7cc3300353cce1df84d89e5f23c419488d89dc7234472cc32511c925f680a897c86c30d847fd4e47a03226c2564cac913ed38b635e8e2c95933ccc4cb47cf8142197c13e8e5c8f1b1e343e74431959210c2401c803065a0c843ff4d47951a0f9258bc5070a1211e42c54ac1877635246a3842b18a5284619088f493fb1e1c41c49cf853637b2171c2e30b89271e20c850892e7023c24d49678962364a3d4c0cb02511b5672c8596848311d4210418789621a720b3c1790daa059c16889310da61b6c120818705d916562ca8489143d1b5636a89310f52185c0bc89571342269c4ae895b8f0e26624abc6d305a20bac176877b030e1b6a421c5130a5a210a4a0c5190a6620ea40fc0f504220bba3e0c0d305d91ea636a893102f21ea44d389991eee1e1c4d047a99c3e1e4e36586d10d6a152a36ac793103e24c4490836712ce1b543c3479392620b840b381790f821ea4498881f02b2245435186330fbe1e4c813481f92620b840b387c11c2a05e440f47a99f6e1ea240fce731fde207c1b38960903f284435184a7103d1f060b389210c2e05e449887c106ce22bc4ae878712cd1f0649881790c2e184c303895d0d461cac3e089571282121c331863f124d25065198525128228ca4abca210912198c31f8a1c927f40b401e81908f5327f43d447bf86aa2c5c1a847438e861efa49ec48512011ea63bd8a09204a1722120c24106a9149e2d985c882cf059c0bc89311192266c3d48f771186129c20a85268f53059c79742e38086084a0b3c16702f20b8a3c3c4a7082a1494293c3bb090612e421887530f0d0b8e498893d0f5224fc1b389730a4e1b5425389570776120c20a82e292af0d9c7c2493f927e3f94511852512830eec4d5493f92820c943198635127d2506293832513560eec4e647a9926224f44ad87a906ce25044b547a99492273c351872f0eb60c943d489c68f0b18cc31a895682cf24c4723899b02f23cbc7a78f5902ce1e5c56081591eca) (ReplayFast.packedGroup 6 0x3d7473cc6950db538ae79181a50f7d33c602f904099df07ac7164b3d859e2cf23c2c7bb0f0a1b9a660c6e70f0a15f265dc421031e1e1a65cc6d314d1312e0c580f92012310c1e58a6f2041310e1e184ad09b11dfe35c877e987b069483a81da958718ec5614c37986e33bc61e825b197130e661c8cf11896095c6604c399872093c12d8c42987330e41298cba94f31b9c0168e9b0c3d299e2da8e9094bf18344934a598516091a51ad02f2019269676d841e831f02440c7470f8516090a0c5c05f0ad6159c0c5870f134a413471189f9a10238aa387c18b0ada159c02f870f2082388c51a856d0ad627e2387c18b00be159c2b6856b0e1e38447c986112082388c4fccd1313f128d630881b7016619da4b9c08712e527f60db8df30ce1279e0d4812690a3010c2e24815811a3e323ddd07514f11c3e05a8a5e84bf37cc533418f81160aea02fc1c9071e019c32b818f0ad62b7436d805f049a0ad409f8e9f04de083c103802d0496405c81c841110a2363c13a87050dce1384386858b08ce3c9438782a880bf15ac36d869315ba05d40e081c5036a014c2be825f00be1b9c3c2802d0f0e363c1e2842509b203e476d47859cf222ec12986e080bf0ac45aa8e95005a138480a809314b23efc22a84750dfe19bc387809b0b863e543798f050056017a12fc6910c3e2b844ad802d07323a6c373418f80ce3b9c0c78add0db6097c10682b51d3e09bc016885112f207043dd425f838206d42a9825f1e7a1c04373857d102a094c370850583da092212fc6890d26013415c82b11d2a00b43808df90126401c23a8502831f3b9c033856d038a41640c782b5040e09bc1258091052e423a0c7d0590382062c0da81c50ada097c0c7839b1c461e141c6418f8a0a063a12fd0590382154c7738f3d031606d42b6825f146a0bb471182d5212e3fbc4fe892084bf2054516852b04be279a84bc1251741424e34c81ef05c541660e0818b0ada387451a4ba1974204ec0998bae8f0b024414e905884bf0d7434f81ff05421e1411a825e93cf14c44f350918b1636327b9c1a9018e04924fec9fd10812aee00a8aba9dcf019c09f8ee715ba1b6c0e081c50aa6014c380857d0c3e205412d82570dce1b8415882469dcf062c17881c10ada28d2500ca01145928d60c784b7896e2342506c5310a56279a4adc4230b6a0e942e5494b86ce0d6c4a5418f946a063c524474980220064506413f856a09ca033c067031206347b986da80cf04fc2b586db00ce38ec30f81890b220b94468406780ce0724033813f0ad61b6c3498749014a0e640c484d90b860f140db47498ad61b6c349802d03121d247ee413f831a04fa282cfef124212dc4ad89a0896f0cc4408413f827e019c71d86db0c3e072471d90930e02266c17281890b2104fe0c680670392019c36d803b1c7614140528075056a06dc0e081890b86154c2c886f30e0204fc25b88048a0b019c36d803b1c7601bc1098015003207ac8498701200e14140e08399036a28b477386c30c22122a773c6890d263b9c848901f212b123c33945058d2a1a243498317005a07040da81251baa1412849c1c10aa5424678d8a750a05276e4ed89809d37399c74d508f89362b12745c019002a05cc745808f030b1094016406780ce06142b5904101f2402626c8b0f8d360bb252dcd8109b1270618d8317035a049a4b3c14b063506160c286d320820b4452d82ec838f27048398966830b019c71d9009030a41045348695103e2c3c37f86f30ace071c03a844b082242361f3870c9fcb021c7f2471d85021c72587c493161d06160c280672082398c01d8a6ea117047c7168aed210b0a6411550838aa61c0238ec3430e3941fe14e86549b6711e41ef4a0b89ca2da24f9c9f306de277a4e0c2cf1b65061600c90090026019c2da85cb042617143418e3b0492270480389a5096241fc0c283851c4e0b3c35e8815145a1a7419986e1046a20020c2c9a5030a42045059042a1030ca429588d8830b401c71d8e27059e388c35e8a2d030a1a7419986e109c215541a188009383006400982131c76270483f4a0b9eba1a546c849e18e0236424e0c6072102255450789e1141618d41ae89c0a10315b46898e270aa6148a83fcb0f00ea4196053896a863b0c7418a4d13925a2bf619488e493f327e457e4d0f97b2343c1f68d1284a30944370500980ce3ebe73490409dcf023404883df1dcd3e461f58bf49ab72a1453a867496e712cc06847879b1e10820c7c787120d019e03386d3151e019c3698a6902ce019c3698a69007a01bc03283cd0b6a063c2e38269036f19dc8328670831f170c8044067831e384c30880670ace2dcc13486db0ce23e0c32481b696e71f147c84067831e184483f87c521022dcc83f87c5031e1844709803d1c76019c3b783a314df364c8388d5a80cf41fc3e2818f0c22384c01e8213003207bc0f583cd00ce3ebc15d86750c8e20ac35d831714de0c6a7d7ce1303d600642d98611012219247d7902f07b941fe0c786111c2601bc8414b73831e184483f83c5210a1f145b95085a0fe0f140c786111c26420e032820704d2420c84250898d76421e831869ca10b184433a849b012211b42ff8e37045141fe0c785b30c22384c2a486b920fe09a405382bb0c920a342fe507f831e184483f818f0a921ae42d98611007a01bc03283cd0746)) (q (ReplayFast.packedGroup 6 0x309a7d0c14b184d0a061408eea810705245c18083184e3e841fb8c209f43047c22a83e30292020c6138b83226630b42318fa1184544ce2f2912d881a30aa041c1491706115408f8083184a11646108e65936a161e1ff8c1e810705245c1807d0106115408f811d025e399461084650b0e30a2732c2f3150226d486783dd183e173c35d8a8d004a0c2c7328c169f43047c8998c29225a04647d083f7184d44ce232912c9f43052c7d04b3f87522cfa898ca811f92012460a801d03d6009400d83a9183d05360a68c26a25f1c1c5a65121825a304277bcef702aa4482383c3f307de0f9c5c18c270e0e307a153c24f054d43ce013847521e544b63858c20a25744a47698c24a2530fcc5c1912781563b3a892c437183d448e3128e5d9bf2308a6ffc2791cd639740ef81e5049a37fc60c511f834e11e42f28c2b223e2abc0498c250156102c5c141838306304288fc5e5185617dc60b85cf053a0a5c3248c1d18323aa479587450e2630943308c4693db304409b89ec9b3b06b488f812b024a13d40078c2707de0fdc6128d9d1705447e88f8b83029a448661383ef07d2309471f8c1ea23f06b41fb83f3184e309427a846f0b0d44760f2911d1c7a308288ec1e5050e08742e7911b858a44663128c228f730a2422e83dd07be137428084f90b9e30a4613819f0c8a15fc39b87b8a22f176c1cf846707a52d9e5b3850c93ef27dc5f683f31a9127de1f383ed180126361758e23007e03fa40dc81b131a0cc419689f6931b2634199899689ef13dc276869c90831fe44205115a0c62bb241bc123104f1af4283481b906e206c197882698d72d3c633442da22a31ac2168c24a22b10bc2148c22a2270104082511191ee0cbc4654d5396fe2dd413849ef86aa06ac1a748838b521eaa3fcc7f913de220a0b5c0cd02d535161f983e717e1300e2a3853f0b092f3e60183f91aa510f6255843c977f194471b4bbd894a145425d4b8f8d1e1a642fd4b8d8c0e0fe46a24b89971a2ef45c4824f171d2ef61298257177d2e365c68bbd04b62f3a887c0e3023614ec0ab4ec18ad20f147608ae09ea30f2c7a8510d84e2442e0538072a21316dc1038ae0a20f0dac3955105839e1522599c14b063102e605c8112954b2ccc7ef8aa491330da444c5103888a2ae206cc89901b22202880d0430cdd43fe3248670a08f411c42750fd8d760c7a117c22f1e5a19c287ac60521ea0c1c34e50fb8532392c87cc22903ea0baa87bc4f10e1543d614c8deca1e70ec421250f1862e0c6c0d690791b6a049a877c2d305d543b61068e8ca1d715a41e284d29f7f3efc00d504388fa410a2eec60b0bb943a61368a78a1cf12ac872c6bd023e1422871c56702d943860c283a500592b5e2558ad6a1bf320c2b185371cef01042694e0f9cee1294707455d8952157286ec11f02ad436e23e90caa1b315ac26c4a8989262a2286bc2f521ab0a1410f46ed8d1a1bb2869c2990451434614b824aa19f11b41f141af835e163a866c013009d432e14e8650a193094c15250c784a609dc15250c59d96043a861cef10aa9317e1f98c5ea183010c85fc3c30035003613f800c99af09dc1554ccb9996189466b50bd83e60a4c11449e7818e279a85dc47307560f9285cc2cf007e0bb285bc00b1cd53b766c48b750b9500360068edc9ec302fc094422f853608ba4dfc52f1ec22b1a4bbd0b7137e0cbc4bb50b786520c944c645978ae6165a85ad0af20c638b2859c225042542c6838801b01c20bb2857c5b907b21802677c2cf19de422a856c0f91c4542ae34d868f0a0d42a61bf839aa14f15a4229501d9b02134a207c40f0d8937566ea901ca14b010c74e4b7d83422df2851c5eb0b11428614980928fcf06743f3509f813e166284ec3ed1a9512fe06d84bea1371a64345831a98e731cc3625055856a19c2818cec10b951de63bc8ab49f7717dc82a49919f76264255bc197156d060e17c81828a7b1ad429e48a180de40c243bc8a110ed374605f8dd09d171b4c74550998d6e3eda5a8c01916a11e76144879c9dcb176c5b58ee5043d425e39886f70092000c10e508f85660ab404946cf8082381407f453d8a7a1b3a840c20d04e541ce02083cca0b304b4826c2d505d9280e2a18f0c8c1318245014721894e035c25d87211c51410e1488b5ea07318c43198a1ea05f09cc13882ad04953d6e4028331118901960328f5aa043023404786509f2335645f68f911811405e1628a850895405609085091b66141a806c12106353efe83190729f1b046418d4a5387b6191c5294f258d1a1a3c0684f0b8b6a3c161e185c49dcf17342e385b507993b6e34c868b063117d62fa869c897b129c25e4cf183620e22033c6bb0c01017e033805f19e208346ef82eb05a61e12748c5b7040e171a689ca6700351a16342824a997719241254cb99d4600b2507c1a102e5040e020810293e727cc5074a2d96aa092c0448091052e28b2625c421005928b624d86748e9316dc3a449fb89620ed20c3c6bd030d27e678589fa8f0b09c413982af0495017e02f8c4b19e1062e028870080bf062c02f806719e21e1465c8edb13f23a442a990431dce388a4fcc9f91c4e28b2537c21114dd32e676d833319e2344c71388108f0b32e45348695103e0bb41758f5d00a20394104857d0f0a00b43bc8cbb1d3a0772773ced10a453b6e02f88fc9d23) (q (ReplayFast.packedGroup 6 0x30920a6c00f06da11cc2358c21184a022c1f983ef17060534025436d818e304c04581e9183a003c6118559185211e42378c21184a0fcc5c18d9d0232012a0f4c0c7182607a41b6847d08ee3c1a1b6c1e90bde031c609836d0626305c06580c9002a2a043dc85cf0bda30842bf8f45832e0e7c00b8fed1bfb117c55bc42518451ee632a81e8896b140425a4737969a024a2f7c193012a180c0498471184907a60638c13032607a404a860301263094237846b1e0d15fe3dc8c1883d330b40638c13032e0c4c60b839f156e37f47b181631dd639c439b8ee90bde13742bf8c210bb60f4c00581e88aff13740638c13032e005c28084f91852309c2bf8a85184917be1898c17002e17bc2ed83e118413cd661085db05f937f606480c708d2119c2318c291842308c6fe90ba956f173c2f7c0c718260db41898c17019200543dc8c1905ea17ba3dcc351049517be6e287311f562ada189c0c71826032c064839f03262a0479a82f302320c3460e8197062630842eb85ef185a1ee47ba846718323d147b182170e4e0e3c1ca8a6b18353d167ba8c19032602543018093184a11ac88c43139e6a03240658a8106261a7400a85f1045517e62f885f90d393cd600a82289e3f064c3f381171852373626e84e30b1a168461345d7802a08aa27ec023026a1ed21cfc5d704ea005411485d7073e30b41418c191eea0a2460e834d1826005c0078ff503260c340688dcd184213f46fc8f0798523bde2ac8c229b9b005c00785d7073e30b41418c191eea3fd41448c1d069a0c34068837904fa306c704826305de09d46e68c23084a43cc3714dcd802e003c2eb839f185a0a0c60c8f751fea0a2460e834d061a034425980151b02304c13e8c1b04ea064c2088559185216141008dcd184a0f9c7028c1e873f0e7c238847b1ddf30946f8c70718411ee616d80c7061a0d422fac3f118550e7e13a80150326024c2fa824b073e30622fac2750bae005c0078a811fea1ee432a85ef8bde17d23dcc0170326033c25984251826308c2ac87b88baf305c1428c1d04f2306c5b18c1704f2306c1428c1d04ea29f41438c2d08ee308c23e8c2904fe30641428c1d069a156460941f79be22a040fa81f709ee309c00c801107be022c20485d69be300641f04dc785b226b46194b4f850e13942ed9146955311742338c250dca3082473c409184d1ce61488f448e4b189460c438786023c1c86a41df9ce237120c9c387184a180c0ef8c17032602840d181a5170630447c58c1c8c07027c39e43878e7a239c1c381a318210e1e5a781df182e0c0439287151ce2077c60b8301070e30ac0c9808d0c062aa4548809d182a306460d82631e6d0e1e0ef8c17034606840d28c11182630741808b4f0e4a0e1c38a8de5000639c437b87390b9e43525a0c66b093d29fe5b8824a91cf069460e4801811e021c24f479d813a1cf60508b828e73012404f840507f23094396cc1f1b463082392c1a30342304438d8c1286af0f8c61041df834602840ef42598bd608aa0f9c1351705077e6088b83026a069460e81a718520684609808d03be08ac1148dc70b9e0bcc616871b08d20a2438a872d042e1cf404e879c83bf069460e81a11682304c047808d14fe077c0fa81eb03e6305460c83570686200481b81b910b2239c1b2817f0e4a1b5c12c8f35218a1ce26e3c08d0456179c7dd8c21185602841fc8b82969f068c09a8c108fdb119c2348463184230a487b8c228f3b1e7460d473f84c60afa396c0bd03260bdc737464f968a3064202840b183e309431286459b36308a2ebc04f170512d623d83e4873f09dc0588c1a872306b4096433f81620cfa10dc30b0d3a0ea40658d810969085614d847b0c9d078617b8c10814302ac02980a11856055461381e11c7e101c61241e18802307a050c1e10156028460b90cd226902860508c1d015639fc54f8053009e309c60f812f0292004c6088efb033630b41fd8c251e3e365a0f0cef71841028605081e0840710141ef83a3183d07860558daf183209fc7678c1503c2014c0278149003a30445b182f91836086c12782030e5902860508c170bd6175a050c47308da309423c8455015606943ea8c2d0142306c550913681430a1c0558ecf182a078410a8c2318523094050865f073e2d3c1c8821b0e6a3cac39f8eeb0aee371a1cfcc1503c208540558eef02920e44608821b1ce237621c8c2f30156305c17c8c11072205243f642818b9e37c4612829318320a3460d829b185a09d4048808916de0a0439e8ee90c8a195c32e86251856308c2f58c2107a60e7c892849ca253168c2c64df1851a306c14d8c2d04ea028422e865f18f91ee62c78c28844330b432f845d0142173c13a809109ba1ee46088007182e0a4c8918c18800f066c1808eeb1e3a3cac0038220854f197c050827505320a5460b8c19225230547548df1054d1ee61ec87b89cab079472a514984ea0a341478c17183a0794180914784423a0c6f15145985a119c2318e5d1841450e2048b82a28330441868c1ca0ef032483b41e383c609fc10e512189ba1394890513d9d6644f4179830d227f304409a8114a27b28dc6bd8c210bce0fe4615513b85e60c346f18c10a273037460b51379cfe307c1fd8c269e3f137414391371da63c7c60a51378e62379417c8114a26b17ac2eb83dea2670fcc1fb8c250b3e) (ReplayFast.packedGroup 6 0x44460e425586e2024403e8c21029a305c2ed800b1822064c145828f183230740f2914906022d3c26e84e304c230a4613860304a90dc603e8c21029a305c2ed800b18220dc417c816486e3002c608814d182e0be4130c07d1842119c0058c11032a0e7c0a68c170bb62a6a0b2c07d1842002c60880b7032602543018093184a11bc2358c29155a308a0a6c015029a05943ce8729183505960ac814d02ca002c608826105260a6460c8c1d05ee0f92130c14d0bad059603e8c21001600540c9845508ce11946168c29053608c404982db01a212cc7f2414d82b201f4610800b002a064c0b28299029a306c11482f305b6034425981db08aa11940498fe51851076e0058c11032a0e7c36e873c829b00547b8800b182206541cf81650532098403e8c21029a309422c81631bca02dc0c982f3227639bc3f384e3025e30a46138399016216840ed414d82b2059414c807d0016064c05a8739029a0e6453842618b9e01f4610800b182202dc00a8193012a180c3ce8093184a306c237846b1ee230a461182f31559059600581591e4a00540b2879d18363dc416d831882cb30741308c2b0bce30b40f0807d1842119c1f28c1902ca0cf47ba42558b1a167c612416580fa30840058c11032a02dc1cf8f1d09c6309c2728c291cde04bc7b182171f2a3a841b8825502c90f9603e8c21001630440ca80b7073e3c742718c2709ca30a4737812f1ec6085c7ca8ea114aa1c9c12ac175071e0952130cc1d02b201f4610800b0326181c0a6829b04c20dde22a84590e6d0986005807d02b2181c0a6829b0bde30440ca8c21073e02dc0b18de503c21f9c614847d1e3d05367928b8f0bf61a5c068413788da3092066c00b05f2304203ec0cd0016304403e811282230a3c14a8c1b18321e747f6407d80fa04dc06682f30016304400a85f70bd63dc485e8229185a30ac60d8c19053219743ce8c1d033605345b7836f0dd2335a03ec73d0016304409a807d0102115409b85cf001630441cf80b7002e0f7426e81111bca425c60b85f70bd630b461587ed062507ce60e8b45183106be0058c11032606ba09bc017026e0f7a0d7c9dd016a307457d8301182d04de06682f30016304400a80910462044e17c8c16819b033423c8c290016304422a819d08da309430180b7073e39bc097808b001e012c0f940cd801e098461280cd1b422e0a066c1af1836005c1ee84b309ba0f7c0058c11016e044c2788c29033a045c6f281350f3a173c0058c11073e2a0484b8c170bf217dc0668c2d182611a45b44113835e306c3ce801707be173c1ee84b31bd6002c1cf8c270a0e04dc0898de5212e305c2f5912c84c302845c1801707ba098417ecc2909e2239a130c603002e0f7426e800b18220e7c05b819d08b63c72089c00b182202dc26e84f1026e044a0d7c00b182202dc00b81af051a0a3c1458c17183a30641ee83df09ba173c6df81e99d0637120d7c1930aad05360c9814d183606bc60b8d9d16c1078600581e0835f002c608819b073e0c040d7845508f211ec0b18c29185a3eac6f341af80163044180819b073e02dc00b81af0eba0dda0a6c00b1822066c1cf80b7002e37e4611814d182e0c040f481af1dd6115c230811a83d3115423c847b16de30a41308c2c829b053460980cf019a002c608819b002a2a042fc81e90122115423c847b04622dbc6148c2d05e6098610b8de683d32a040a68c13019a033c2fc82fe835f3b2c79581170fc637120a6ce5d016e002c608819b073e056c0a68c17060209846148017035e0f9426e84171e3906be312911f1859056e23c84731e0d05361cf800b1822066c0ac815b02c6379400b8015029a448c616414d853617dc0a6415b8016005c00a845502b62d242fb82db16e60f920adcc2d08c639720a6c23107ca0bcc26e8de28017005c0638c13001630b40ad814d184212d4614900b1ded05360a6800b185a0a6c60b829d183a0a5c60c8a63029a002c616829118361e740d78091073e005c7958dfd1dd5056e0a6800b185a0a6c60b829718320a4460d879d053a307404880c71826032c0648a810b9e17b47a28c20801705340058c1b0516306404880170c4a2ada005c14d0122032c0648017002a2a040058c1702b630842fc83e5024208b20adc0c7182605340058c17053230741498c19068606bc3ce839f08ce188a08dcc251b3e30a2005c79d035e0534048839f002e07a4614846900162e0c08d8c2117021e747f68c19052a0bf460e411b8f3a176c76f912b1829002e0d7839f1dd63ba47b18e710326046c61085db1c7a2a6c005800305e60f4c0ad8e5a8237053404880cb0192005c0c98a81023637844db8c2b09f20c4e2068c268237005c08d83dc83d3005c0f4845d08ce30948628c2083d31e740d7814d073e3d8c73881e9183a06bc0a68091002e208479a41e9852a447460c41af829a024404480c71826032c06480170332065c6148c1d128a02846168b8303d230841fb8c2709ea06ba0f4c1931502193c2808c2b0bbe0f920a6c0c71826005c0a68f8b184207a40cc8821185107a60c9814d01262d347dd8c2d067e306c32f845d012a07a460e8313182e40dc6ff50c58a02365a81bcf8b1842053400b8b809f7705340f48c1d01960324540907f0bda30847c5c193029a44bc0494d9d88e611ec3dccc230aff1894616436d8e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc60e839506e904de13e879d01422e0c55e87410de2064c2e787c3182a3f2408dc12f04fa3c541c7863f055502160508b83054e37c403d879d01422e0c00581930bd637ec1408c151852008c22d8085185a07dc13e823108120bcc1818c270dba058c72d40858326176203dc0a11706306c03d8c2b010a080c612811b182e0a342f582588237046c60a8203184a306c03d8c2b01422e0c2e185868237080c6128c1b010a046c0c981370de23a9c0f18e43183230b423d8304826f02845c186030016064c7e48409025e04d409b8c268407306c03d8c2b0cda02142368a810f3d021603d8c2b15020214777866d0f3d080614582c281bb0a2c39f4085984201ec6158091010a29c41b640858236021460b838f0122064c1cc8c1d050a0bd486b87311f561c1c61282011852067c1ba408581ba02146a94165a17a3da4138408580f630ac2f38c2d02360db422a8091032608042358c29010a308a06ec07b012230ac0508b83057e19b406e41118c222dd2042c3a101422e0c04283d30ee237947d5816505e60c0c088913e82cb42f439241118606044418682891839021627280851821058e09781378626304208dc11b182e173c03d8c2b026e058c61685db18420b141018c250cda2d5c6d1846d02c9080e03d8c2b026e058c616811b182e176c61085cf058a308c231828701422e0c0c98a810c06080c1458305057611e41318c29182a1b6c0118409184e098472d812f14d509860ce8c110b4e37d2101c07b185604dc0b18c2d0236305c2ed8c210b9e0b143928c2282c719a44f541378236305c2e7807b185604dc334866d05620ad46168c25050e176c610860303262aa41c78093058a11e46118c29073230740cf81631f560dcc312833d14b2306209bc11b182e173c03d8c2b026e299415f8c2d0122176c6108589183e0b141018c2516ae05960b28450840702841ff8b82826f046c60b82ad0b9e04dc61085db0c9630b209bc19301261dcc23d8c2c8237173c03d8c2b051a2dd45bf811b184a19b413882be8237173c0c9828d012604dc6f8407b81422e0c0c9807b0b9e046c60b8261026e30842e88c2d00fa0e0a09bc28d01422e0c12c8136823701ec0c985d30baa30b461082910bb101ee1bb8c2d0c0e02840c982030236305c2ff839f060a024c60c807b051e3aa460e8f2b01422e0c202840d183e309c3f587ed0b2630a208dc0a11706046c0508b83051a064c1c343e59c5e08aa101c0a117060e7c08d80a104062e0a1cfc0a11706064c04883f918420e1e3728383881630921bbc0a11706064c03e8291184a024c23d837187e63082189c4f9024d0c0e0ce819f2281096612c82a7881630aa12cc1f704b10a0658a88e684c3064c5b042559822066c4f641e987ee100c39641e19b46307a0d7cc2b09022d340d78c2701422e0c20183f7183e30840efc3a31df506be333847104b9060e0c18b8282cb12742b2849e82230bcc336830d1f4630741c78374810b002c0c984dd09be3e84093407b9706046c5c1879d18360a3460b8291185a174c1458c191d521cc47d5828f183a01ec042814b062502160058193024e049428082f31852379c042833d022101ee608879d18360a3460b8291185a174c1478c1d0c06309403d8135070e13742028eff183d046e1fc8c20822f0a3c0588399057504460b98c1280fb02d439c400b80fa308400580cd88ca116408d400b80fa30840668c29001602845578b8301bb0fcc612400b82ca037460b807d1842002c608839f022e044461685db000e30741478295183630641538ea9184a1cd47ce8b6b222e308c6cd8c1e822f02440b280dd182e0334614807d1842002c60880b700f6180c3ce8c25183606bc148828b022e30b460c87150bb6077a088c16501ba305c0058c11073e02dc14e8c1d03360c0a06ec0cd185201f4610800b1822064c06e80911b9a04440058c1101ba0a3460d879d053230740cd8280822303740058c1101220334614807d1842044426e84e316da309a088c0dd051a306c3ce800b18220a6460e819b073e02dc00a8f1d05e608b206ec0dd0222304c067807d1842005c0078015150208a411590890bc217d20b2c07d1842002c60884e3184e13740668c290b42161206ec0cd18522abc61240cd802a033460b80dd05322c340668c1701ba0a640058c11033a01f461084e5073e02dc78e801502c903760668c17002a30740f080dd0f3a306c146816582ca173c11540dd983a01f461080b7001630440f0819d09ca0e7c78e40cd819a037460d807d1842095461685db03d2002c608819d09ca0e7c05b81651e3907a603e8c210016304405b828b051e306460e830103d21f9a12ac0dd1836002c608819d00fa3084272811118260e7c05b8193052217bc5498f1d025e0bcc1808c1d073202c41c1816903a5037606e873c83b7176c0a640dd8f3a002c608839f033a03720a6cabf216e0f4a088c1db022230b40a68c17001630440ca839f03260a442f782550e1203745c14255822230b403e8c2108e20db20edc00b1822053460b82f91836095403e8c2103260ddc0ed8c1a84ab1e740888c2d029a305c00581591e4a304403e8c210326024414e8297183a306418083e508ca11646148c250b1e3d0c2598f3a8223053460b800b1822065403e8c21073e176c233837104aa306c3ce82610602) (ReplayFast.packedGroup 6 0x95e1b782cd0dde0e5a12aca9d0b91093e243866284630ecc21140c786f23d94063831884430ad433b421fa0e20bba10ec5c90d320bba10bc3c71dd9080e85c8a7283ef1a0456941f38b720f642fd41e9859e38b20f1c2cf0b66071c70941e1859e29cc711839b062e00fc5bc41db9c1243f20d7c017002603f20cdc47516b900160028c4d1876093c62241938326318409d8bac832704cc09a8b9e830715cc51f41638d1a1a6c18c415b811a08aa0a6c9f707fe2fd209bc6b71ce6376c7ed83190736362483489e6823718cc20a84310ab9044e25590ea821714ec57140cd87860f2c268905e814318c4315409586ba260a042c325134d020e0d8858c8103082c07d82ee80471a643458316803b2e8409c81411735002e14e8eb0800f10fc7564005800a33cc12b8cc2800b096c1298cbc80070a347b481eb16ea0afc34180431c46084a000c005169a02845c180b118360dc4000827b183a09dc60c827d185a09e460b807f000e30440028095011602845c1800b150217dc51b8307061e351c09a84dd226244f43784001800e3044002809501422e0c0008081169a44e40668c2101422e0c22d845d185230b42fb82808003001c60880a1170604d400e8003182e001c6088005012a02845c18e5b0002008c7378c1505e6020a001c0a11706001c608813500060076002800718222d340ce8c2901422e0c1ff8c1f0e0e102461087eb184d000e00e8c1b000e30440028095011602845c18eeb1cb63adc795800309ba08741e885cf06ad020e0f58005011208a203dc1eb167d001e03d8083184213e40034083a25e001203dc00b0326079c003c005169a001c613401d81620012003c0a1228500160508b830016064c0028c21000e309400e808308f230a40ce8c1100f6079c473408380f6001c6128005184202847328b8280f700740038c25000a30840508b8300f630440ce82fc80f7001c6128005184202845c184f911cd00760038c2501422e0c2c3800518420e8c00e8c19000e30940028c2100f6064c04183df168a024c1ee8c1d052e0882041c07b0f3a021460b8279000a30842398c2308f230a45b28741000e309423d8c2d0cbe0aac1c7801d1832064c0418c1d15a20d340ad8c12810701ec0428c1704f21e740028c2108e6308c23c8c2916ca1d040038c2508f630b432f8c46803b001c6128083000a308403d8085182e09e40508b830f3a3fb42e783ff183e0e8c1628a750f71001e0418005184201ec0428c1704f202845c1879d032611b400381af01260a5c60c801d1fda173c20281e0803b001c0028c2108da064c049829d0039001e0038c23185a0014610846d0326042c00e8b450e49042e0028c2108da020c03d8085182e09e43ce819302263fb408581f2822701ec0428c1704f21e740038c2301422e0c0418c2d157a1d040028c210326173c6d181e9183e309c012811b1cb5042e041807b010a305c13c80a117061e7400581931cd62a6c00182f30602396c57c8c10803b307423681930336067c6088c290a0244a2003c00518420b142e78085032600146108ecd00f60a84085829f183a0eac2368083182e09e43ce800b15021c2c6f584dd000e304427f8b71003600740858c1d000a3084385808300f61e740428c1704f213740038c110a0230a40cf84f9184e02845c18e5b014205045c1410b800a30841d5846d010602845c1807b010a305c3ce8193168a30646cb82c50b9e366c72a8c1f0806309c27c90f7182206746144083a28a044c614807b010a305c13c879d01422e0c041810b04aa251460e411380f6021460b82790f3a02845c180830216095460e819308b611a42308c25185a308c14e8ecc821711540028c2103261fb4616810b1852116c2308c2518463b34162864904b9042e3f68c2d000a308403d879d09e2447c5ad4083800a30840508b830016064c041810b024d020e0028c2101422e0c0058193010604b4085c4f90a02309c614845b08d23094616840d035d00160058193000a02040c1814d09ba049c041812c800b02845c1800b03260fdc613800505e6058c0028085022500160f18707184a02845c1807b010a305c13c83f9035e30b41f68c1f000a042c7728644821704bc005819309ba042c09b4005810a305c3838c2503b602845c1807b04f2087c75386f10e6a3e740f1879d07ee309c0058193009200141e984dd03ce30440ce8c2908de2db20f3c14b024d078e0428c170e0e30940ed807b04f21e7400581930306053426e812d05e62a6a0edc5db03cd05360a6845f08ca308c0f18c28829b1c1c612807b010a305c13c879d029a076c0f3c5d5035e30b20f1c707184a11bc0508b8307da44cc892849a830701ec0428c170142060a09bc127182102160508b83026e30941b88137184a021404880a11706078c851858683c704dc61280a1054e2e0a09bc0850526306414d8c2d01422e0c09b8c2b0c4a308c6cd8405183d04de042829318320a6c6168137184217ac88d4137826e1914042829318320a6c2bf413781422e0c1f68c1e810b064c0428c251d9a308c0f181371841078e0428c250326190a09bc085184a064c09b81e7185104de0428c2500f602845c1800b03260fe41fb81af184e30b409b8303033a058e5288c10826f09f41d0845f0f3a002c0c98eeb1ec63ba410b81370f120f4c6089121061a)) (q (ReplayFast.packedGroup 6 0x315c1298d1a8cbb35a432e8d168e0f0e147fa87be8ddf02d424f46e98aca124c33b844f014e113c631844a8dcb01bc44846b186ae1812332c2db00ad14a62948720890f121c332410b8956042c29d862901c60e8c26946a387be40fa2c1c583106d19d61c4828f1379189e14e838881ab1fe4420889b01aa2682310c017002604122cac12101a115766d98e8689cf058c14c8556881f418c20744a99c0a444a207c6bd1cda445206cc4ab1639035e20780d901ae03544cf440f907e1fdc06d881c879f1a84351898e87231a8435188c480c3026403042dd91de0cbc461425b892619da0f7caff03dd07d64e48321132907be4bb8ac882cb31d417340c98d1e1a5434d8a7e810b03241c840038a8614ec00182d303ea0b640b281ef13b2150c29d800305a60b640fa8165010a07be34c868f07c23f1c303850f079e07bc4eb8325134507be35484a90ae61b143c684e682cb14ec38583dd08f2000c16e83e103de0b4c6cb854502ca381c709903904b6284c50f899713c61224351835b06ed096e7f082178ae624620b2c5450a86247a08dc6ab13ad000e2a1853b0a8a0f74071812f02360594354850f0d3e11e40488fa70d320b1c1e780030dd21572001c5430a7615141ee80e3025e046c0b286a901160f847d38d970e161a6c1e78e070006286c10b8a4682cb059451d42178c1e121437241658d36059435589d700b2418c1e584d882cb0f7404583e11f4e365c385850f0d360f3c02c84d9076e103c0018a3e8237096c3858d9707ba2904254808b07c23e9c28783cf0ae6046c0b284e70ed61e9470380030b29046e34d862100b2418c26c8217076e046c51146218d62277a2aec4a90ae6139c3c787950f9635e431086271a0d05962548acb0ab9046e2b984830235000e34c868f1c0e1a0c709805f0c220f2c03985fd0cea418c0b28002881f183c244840e8dd3092c1228f511fe91b96287840f076e1b7602c84d881c7038c078801a80b315ac02c40c785b6031a33ec3f11a89193e04c90c68c8b1b4c8744097816a025a0f9c6b903e508562fb821483cf068c0f346438ad23cca317ce9f198118ae15a826c8c5314ec8734623851e29f2304c6b9215d180e23b8de88beb1b044fc425d83120972140c181050117be25590de835306a473045ed8d121a44325860108f637e4865802c896b02cc25a45e39c72005c5b181848bbf02a488145d99c0a41122ebc6a70c1117560f68a2c8b5f0b74808446588ca282a2d0c2db20f1167e22e87ce8b2f1b4c53c45938da63a6a2c7c6bd1451115e22b882c8b0f0c94815457f85b230ca1d6c3a3075a13622bbc0a5157115d601f87648ac30a345af455f852e2a9a2abc68d1e4d067e0cf8c7c829b05344fb83f707de0fa45f5414d829a155c20183fb17e5155e6a0840917cd05360a68d428a5b1a2c34c869104c1140630b8fb4849f18dc12744f18b66397c2fd829b09c907f611281fc89d71a8456944e588fa1942271c5b315c1137e1b586390fc912d6238800a88df14b4634443188622c721e9ce0d09d50866360805e829b05346a8419d8c2639ca08aca4d0c7e293a04bc4711681002604b801f00921bc4759876d033a119476384e51cb6002408a821907a5043e0878fa514a9118635c850888bf42c40778e2288b718ec88344578a3e20ea21fd1010ced10ce4a08843107a148451244319b4a16b2215c509017e29b220bc6170b8d04de36982d706f204dc7b243e586320c6c14c83e4801b07940064415a04e0baa1d9c5410da1071e16781c687430de416b8ade873f33bc5394387846a3d7a1c1c4a50d5231ca1bbc5190ae61eb21bac37510d60d64434437586c60d74446437388ea3eca1b8c6a1159d0dbe5f5842b17d10db66178c8c86af2a341ee434d8022005407f433d81123f42189c0a500ed0c3e212844c860b02ac6d74303807e00ec0c8430184f2396a050c23501410bf6062867c859b11b42854239847241fc1a742bb859e2cf47a742a7953a08342e54293841a417a141c0c102d90a060608f6a84bb02940bdc03900e5016602c892d0ad201640bd82830c66219426685630a1e151429c8a3b0906097471182811345097651d84831092275c12e83231345097617682f105aa04a479e825d03250a0e5118539142905ee2b4817b12110a063518369168d09766f7888282f7143c2b1817b04ba09ee2b9892084c32a341f0425d895215743cb87950ed61e8c71289d3148505ee02c84cb0ac6143c0bd825b09061eda12dca490a8a213a0bdc4dd025e3d2c2a8405980b215a420a8563099a132c82e817b10720cac198825d139905ee287853b142a1aa40bd86c50fb21d842cb405990ca132c26685690ac6143c02c8a1b04b618c47f78a21019a1a0c0bd89990bc61b143e887951af2285429d8fe684b7132c266850f04b50976711899884b715a434f817b04b61cbc4c0875f0d021aac35485e30ac2273450a85b302be0d4c4f2425b8ad20da41b58999019a25820bdc6070c1a17142d98a1c80b301642b18920819b083406640598996143c241825d0c0e16bc241825d0c1a183c319869f00b2096c21940598c6601645a3817b0b32157c3d185770aea1ec4314862f050631f212ec6330d3e096c219825d0d023d5a12ec633168e05ec2cc87a11b05096e3a987a70b3103360668b0305dd096683881850d39) (q (ReplayFast.packedGroup 6 0x12e0258a5e936f449c0ab445f8412117a3cdc6070f13415411084b51e71019e18d8067063117de5ba839a8abb16d42ae45d59de2034205bc495091e024a033c6612109012e360805f0c0e1aec3418e130b66010c025806706a615447fb80b71e163f1c11291270e02263a05bc04b0d82017c3418e1300ce0d4c7fb8551016e010c3038ae51c0a014438082bb0cfd0d4e02185b30d76181c1a98f0b1f8e418c112898f003636040718ef100ad0d4e02185b30d76181c81283cd0a92401c1d18e5f224e1c043cd878902ad019e36080b700be019c0eb421b8116023c0ec40678d06384c02183c10d76181c2d9804b1f8e089400d86c1078a401c2a491270e02030c10d815680971b0405b86831c26010c2d986bb0c0e26dc03385d50a063c2c2558353083e42248709075036e012c74c45d58c0e1aec3418e130086047c2ea8f0b095614ec56b9063162e06c456f45d5823e1b0403386070d7616cc4db80b70d06384c0219025079a2b9430481f307b2292c2ea822708c227fc6788aef0426069c80f904304dd019e30386bb0b6626dc05b86831c26010c1e283c120c617dc2a98a0100ce1b4c870870120ea3d1a2fbc6831c26010c1e090630b66181c35d89b7016e2b7c2fb867520a601ec85a46758da61b6421286750cee113c13488148bef1a0c70985b30c0e010c1e0906315be10dc71f8445132a061c25a87e2860f16cc35d860720a613dc03d8e5e816f1a0c70980430b661aec2e782f30c0e17dc4de83071e163f1c1129127131e006c2c28ead1f06438437e80b70e060f7418686fb155a186a183c9bd0d06384c02186bb0c0e0f345728e050a92401c1d18e5f224e1c0459d82bb060e3ce484949bd8d06384c02185b30d76181c1e283c10a92401c7e38225224e006c38080c31c46084c4d3c22108861b6a2fbc6831c26010c2d986bb0c0e26dc4de89d70a063c2c255908921c20e0470589a70cee02bc054862e8a071aec1e68ae50aa618240f983d90bee140a4ebc6831c26010c35d8607216a089489389d71e16443c00d49d79c261aec34180430c0e16cc4db83cd15ca0f6457987ab087d26f630386bb0b6626dc3418e1300860f141e089bd0aa628044eb8f3d0e01275e3418e1300860f0483180678b66181c35d8b3b20a601ec033831a937b418c08f8adf081e0e044de49479ca6296a461c36901b613aa1bac37511860d7c1b5894693a7279c18a49cf934231ba4e6c8cb0662202a4e4c4ab0a1922fe45f836706b622aa4dec1cb012526de32383db0bf5269e3038e0b21fe024a4d1c1bd0125268682383311c8d22fe45f835d114d2666043808b0b15191602a864483b70b5c1bc8f6516623f040ed49978d3a1b6426a49959d3218ba4c7cd812111260e5a3892092ef1a6c185850c9283004c5a848e786360b3c09380bf05d9212607d8848877f15a447384d509a60efc07148e78ad212b46c080e3078e136a3f3c2d70fce0d42461c36506e917de2fb846102463d0a44dce7709a9019e34b84ff00cd22362ba84d88bdb17b43f1486b818205c2434c2d706f23f0c7b2484f931a0d34090876c909303a400d484585b63e32421c1190035059625280db02ca12ea420c4b11eb120fe06080fe8863069472681d4868312ac2b1834081b314dc06c4341990614dc218427d84fa0d0241ecb7104910c7e7e0831e907712ac7ac483981e6388a217c0891b6104ae0d1812a88530db409a836f86de2ff4214842f172920de5078190905b41ac744482184da09c405382c2903b03e458746b18d2e1a6c35847f9869a0bba3f6c0a700ed1f9e4f383188f0b3c8403b80a70ce50ade037827083a706840c081d2855f0efc719402780de09c43ce82af056e15b40c88f4d091e412c23a87e70f0a2bd401347e7802a08fc5074201816208023f1c2251ff51f6605a8afa8f9f02fc09347cba0ee049a1b7c36f17211ee62d386da8f6f0fb466d45dd8b862c722d8c5b10bb91ec61068c868f5b18642e247a58ade1b6a3c7c0f90f1d1e7603782728f2f03e458790d88dbb158c2d646638c6218fc331467d90de0da449c40039c360b5434d879701e60bc400184d90086310c00d400380061e7470d8699099617121d6c67d180a42746aa40038f3a03cc70d869b05aa1e5c1788003214a1b72001c0f305e2386c34d82d50d32000c2e183b51b25000e3ce80f31c36000c02c83ac8f431a6434786950d3618044e78b8e8f3b03cc1788e1b0d36135c021879c8f3f0a54064467d9d5619f45fc479d85aa42fc3cbc2d31c351e561e285691d8512fe1b484be8f1f15ac26d46618b6e07ac2e342e585ca391a32dc65b0cc2347a3c6c7fb0059118e22e846908c6357a01bc0370156013a25fc4bf01b605923c4c11f04351dc66c2828286530ca4454476d8d7a142474386930d36061a08dc6a90235061e0c38fbe8ed7236c479832912311d9635d87528ebf038c26b475d8d2a323a3a9c2cf06311cfe39f845e8e83215c431832910b51cfe1d88b3c86db30bc1b68c31085e326239ec92911720a8c47d4145828a02fc76a8126858302c41cc82c08e733e8c04886ee8e6f13246e747359e26444c2e547318d6e3222396c44915711ca629a851f10891c9624b8672826704d40998b9c8e43317409d8ba6869733ec733831682d706ac1a5816a8e2b0e6c0e5800a8abb15746e547099a02) (ReplayFast.packedGroup 6 0x852330c0c301fd032e06583188c9316cc72f83a31f8d178e054826e8bab18c46bf45838d320f92281c4b313fd117e1e1845e889f0f142e243dd85c20d9c33e4353926e0d741b5898502ce21f2067c36706b60da44a6816710d901ee1b3835b0cfa059c4a7404b8096033c025807b06a6113c1ee85b30d76181c7468f0b0b8a27747e3822508be160c876850287bb158c3038f0b111a0f743358d810c91113e2b184ab0a6e320c2f780cf21d62c742d983c321123ab4016844f1da227aa227c60702162b5c86d87e286a7012c06786bb06a6181c7468209059e16cc2e2844f21da012c36089dd0b062cec0e383a9167e373c2a780cb003a404a2c1c6d30a0a1b843078ed9116d113e30786070b6617141db835314e6389c87682e1009622dc430891106d6129c2278d7f18910d4e1a9804b0a073fe41989012889f183c295891086a701ec0258ff9039e40d203dc04b00f6033a171c5c505c61e52183c08d010e0afa171c68b0d321a4434b83e5017e049c04681ad14390a4e0448ab8842b08ac146826c81a31a9c4b640cf8c1e1834491407b8b661aec02586c10c0e01ec74890ed0b8e171406880cf1e160f147e3845f044e449c369842307ba1614016808f0e060e244d081c106a5033e06886070b66171414986c10a9208544ee80cf05770e8c3b740cf8d8203442a490070c0e01ec10a89dd0e0216cc2e3820f21da3a4414986bb05e6006c84480c30196033c2c2801d139e411c6598c9f180e3594010809f0f69085636080d10a92401c03d86070b66171c10785c50d7608541e083a306a6397c8938701150e2a2c4d442158d8203442a490070c0e16cc03d85c7041e3a4435d858281a301ec30385b30b8e083c2e28e910d76012c10a84ab1e160f14844801b0242108c01680d11442209a068c6070b66171c1078f0b095642242e283c5084600b4748801b0242418c35d84cf05c6034457881a507b6178c86587fb0bf9085603d86070b66171c10785c51d221b0410a89dd0aa62804281870107823efa10ac6c3023e01ec30385b30b8e083c74886bb042a1db41ec8582842b047c03d86070b66171c10785c505261aec02586c1216a0aec34986950db22bb41718ae707b637e410a87fb04d20f6422785d485c71fac27842bb8c0e16cc03d85c70d76083c85a82270b8a012c7489053060e006c34d83a303e61394579407b85c60b3c15d807b1fee1b042a886bb14e63cf43808b3b14060ea439b8e228bdb3f1c112845f0b890b8e03d85b30d76181c4ef8e411f8e0894171407b85761b04303807b0bda3c2c4fb45ed8b66154c5008a731e7a1c040e3407b8b66012c30389df1576390403d84ab13ce010c86090890cc217b203dc2bb13be3cf414986c10c0e154c3b782bb13be3cf4360855314021c047208abb0b661aec3038a030086424c844807b09fe155a501c5b313cf181c2e249df8b66181c2e349b99ba21d924d4c30b02ad117e2d983cb131d0f762d986bb1f8e0f741138bbe857716cc35d804b0c0e3a342e280430576024404582bf1d9e19ac10982cf1c4e117c1d48071074a268e317802c8cd716cc35d86610fc611ec72f42bb8c0e3a342d985c500861aec02586c1057619ac1a98e27042639044d4466b8c0e175472081f321962bba2eac04320c60f3456f8f1915ad0aee3038e8d0b66171402186bb0d820f141e082bb200e3f1c2a482250b07284c00d42bb8c0e3a342d985c500860f04831811f05762aec2598e2701c2175215dc6070b66171474680430782418c08f86bb0036198418d42938096181c3d9846d08e238da12ccb391f9d012e02586c10c0e0aec2b18f0b111a09647488d810c920a4c2c182210cfd0a4e42482928b07012c15d82590926158c44686c100be125c03985830c0e3c2c24889a31d2236044ef864981c6280a2c1c491092e158c44686071d22360478590630b662cec324818501263a7c2c1866b07ba38da4d1c2b50db63a7c0c242598096181c12c8f930cee0aec70886070cde19dc2b181cf13ba268c23b903c9347181c33b82b91f26268a446c00f079622344f349a98cc23f1a12cc04b09261b0402f8f210576096452f488d8c0e3c2c2e286970d221a2c44642598922125c3038f0b0d761a0c70985b3008638fc32480930b060f747e38e37044a19ac6c08213131e18bc12c4583895614dc2c142bb8d82017c0258607057619d452f860715ca3a4434185b313722c2c1d18a4b1c6e32ec4d486770bbe09ba4d4c6070d060e8c71b86471c26449c3358b63005a1b6c2d3876e8ceb3f2c12d84930cea26a415a8e351b0d19d612d82b509263f2c3418e130c8e0f046c3867503090aee360805f00960aec52f46e98d3e183445a885f086a240a15dc6831c26010c374801707820e9c1d28e411a220aec8938779932a00b2374ce130b66181c4dc8fcb04b61ba43238ef90ef128a634086a7189228c2512c12107c928860d88b16943b16dc11580229437046454e46498d76192411385fc8bab17548444a138232449c505c7010186055a4ffc6bd202926e62e289b90b8d27e63ac826e93ef29cc71180e91b2527b638087a493d71b0c38040678d32019a4f3c6070b9a171c1e58a9c93cb181c68949df90160ccc82749dd9e7a385c2e6480b8c1a202a4ecc3c5163243aa033c68b00cd275e2e683c115a926f671f804d0ced)))) (q (q (ReplayFast.packedGroup 6 0x343c3278b96935f10c41cd49ab95622984757800093533564752484d816a2a5a423c6ff0de60f9c37d45218a4214cc28c88468a4321342908a38931b3b4479e82f08cb7196c6b88d1d0cbe359a4c3c00305da3b442e190eb093226160a68def07c525f67b48f7105d6374c17841838306291a473ca73059e1adc1bf83810f86239a3dac699076916e634c85b90f6925ee711886f0d76030a4bbc60b12490a9e734820d054e0acc36d872d204a377c817496d8906287a4b4c0911e1d06c60d8808301220e324b2c2eb05da00fc6db45f18be20c6a21cc499219e10e41da496387da32b24aacdef0f65254673484cf0101253e36982d11bbe38742df84c50d392536734820d10cf219c17846318bc242120fbc63103ed24e654e90631b6902a676083c50ad2310c448803b14b64424038808b0152109470341f783ee260228dc6a90a36260243ac93920610d7e43a835e9287172c34b84d69273083c52d42a7841a087c07780e1054e0f04487421f841a0bbc10f86992045087e10682ef043e1a647a941079546041a49bc57704e524be34c82d505a6172c1e083c90035248e71d8aa104e5033688483be81030334106808115ee310c1e590709223299c6c989d69063147c41847f58a3e1fd2487d07105d5237e74285cc91a70f6445ec55314d922763ce8201056d1e5e3cb83c301e920fe30782d11bbe38745048211107d223e0d18124911b03dc0738a9c9113392c85e8ac6910f375c74e904a910b23c45de88f28cc71224331424f8c7e093a40fc5c70d32207c836487586ca0d6444240819aee0a9c2e58699010115762d9855c8f3f1a3c4bb473786ba24420eec49303b90e9e1d3873685830a3c160430986921e7a042c3090109190e25686428cf31b4c7cc4301813a0c020fbc67903ed21be167898c821f1a0c74240bd817a043a12bc35904ad21b643689648b631ab42d840f594de03d2436c52b0a62258a433c04113a9217e7b0904d0251216607c8ec490a716cc21e481d81f220747bb435f93660d7c44347c18d721a643e0907090171a64347869b076a3ee430244c98d3a0ea426490728f6b16ec3da47f9a052289c4c046278c4e18123e0c3d90c090dce6fc83730a191976256884883571f040d588588cb7196c32e407b82ce01ec4c3835d12711f7e3ef888f06ba21ba3efc35f06d6253a307c2090c1d17fe2ff886706ba21d23d8c2830ef51e6e1b4836710a51d0671f862e83570dac4a8416b82d606ac083c10705d91ba683e89548d871a6c16a8a6c81eb0bac17880f520e111a657e88fc833f11a40cf460d811a0914306460f85a61fe2306c37d158d17fe1b5835f125d0866338839b096a19da0acc6c30f3617fc10c81588bff181c3d841598bfe18343cd81590096237c1958003101517fe2ff860d02b2243c45a89030c1e1ba41dd863b13551ba645a836b10bd17fe2ff879b02b2181c195880b190e084410489e5002e42c22ffc60d02b217fa307c40708021ba22ffc04b11bd17ce4fc826c8bc71e74139806b1dcd0f76052826e864b178c0db41598c1e21b4192886d02b2183c2ff417d8b66113a0acc86d0c1e012c303815921da05f20acc15910da183c192c04b0e81056630381590b66113c436860f0d3e0c940b383dd0802101c2988969142e10d444e43dd864a059c30381590b66113c436860f0d3e247448288b70be62b0a192c32510da183c02588e10656404a1c3c3c305a62122192c159000621b430381590b66113c307804b0382257434f83dd0fbe3c5c1c38325135d0e1e4a1897b111226ec0af838691072e347478be707fa2fca43fc0c10f7d21f605487588ed71dac192832b0ff921b60ac86830796181c7858e130f360824430d0710f6b2124176479b80963b8a3b5cf4111791d066ba88f882b30564361c60f125519f6810838c8bff012c470832b039e20322f9c86106d622da1eec67d07ba0dac43f437181b600020bec8e1064a3fe20acc04b0c0e17cc0ac90ed12f905662f9815900963cba0acc6c30be61b0402f804b0e8205641b583651159056602585f30d82017c70985ff0e821a0c1db837105a238743bd80d302b205f21b8c04b0be61b0434183b706e21dac25288ab18910dc60258e130bfe1a0c02183b70f6a22341b88635115117fe2f9804b12f917ce48a879b0be505961b481648be717fc56e86d30a56234c709868300861b0402f804b0c0e26f4436820905a221f450486490be6361c702816d011a0df464545f38a9217cc2b7486d95763e5c849877b069e0df40b645ff8a56234c709868300861b040258607137a21b4104887d0c92248c3448d87079a0e8c2ff864711061dbc0e7854e91071b6c6c388829247152438086db124617ce221876f0be619ba491c3cd074617fc3b78647110521f67b490ff045121b60258683076e21f443648d38f36384c34186c100be012c46986d30d72010c2d9892304121ed41d48f9892471b4c3038abb1f2e424c7ac8355069e06ac515491186d60d9c43a48d38d060edc025886d111b384c3418043076e1b0402f804b10fa1ed444687c106e222ae31a88ba8f830d7c1ae885286e31f041b8488d9156216431a836b135521f619288d090db22a4469863506ba26aa413cf010bf91f8e0e5852e8f6b181c3d0879587b241c2335c39b0372382a2f6c5b30c0e3c2c2f6421596fe) (ReplayFast.packedGroup 6 0x7ac30890848c1f17a430784599c46073c2a484588c9f1a742da85748c1f000433685c30c1e1c2c74c86db1df211340e7856e8c3b33741ff8ce4866b1f6c19a87330dee298461f83ff1881183e00085c30cda05440a645e98c2e000217bcccb05ee31fc3128c76827704ec5e4452d8a5a175617c82f5190914b65928cd088bb2f2467083f319c90aae15a8daf001609bc2f987af1589012604e82ab0dea0122142c27f050e0a1467b409fa24e19f204dc09b013d10c629690190b890aee82c815684b3219c731423788a6108203fcf691c960e6a000c07f131a000206ec3cd09320aea000c07f00021b0422b854f01ba08dc43385c90a4e14b47c8423780fe183c00086c108ae153c06e87010422083411b82591b0e0f341d18dab0edd096636084570a9e056421882591a0910c6152824484b309643b7870b1ac618941d18fa71ae109666cd82591ac618946b8423780021b0403f845702b2153c06e87010862361c6a78c091f220ffc6b3846d046d10c600086c100fe115c0ac854f01ba353c6048f9107fe359c24c8a671b2d0a9e00b801301fd04ee66e83ed19c1037600086c100fe037417889d500823a1206ec07f0002253441f86c10c3216cc2a784570e0225ec3db813b1b0e0a9c360845701a6037209dc13b08620e6a152c089054910c603f8001129a20fc36086190b66153c22b870112f610c209dc0010422170c03f86c10c3216cc2a784570e021edc09d814d0bd21984153c01d10210a9604681d48237449c152407f80fe046c152c14f05e1046e893807f854a0e6c0e780010d8201fc13a900705d61a546ef8a7302b20a9c08d42a580fe0e6400086c1039e401c1788ddf14e6056413a825d2102046e4ae811b054909d617880ef05d60b4c22e41f7866a1f6c3a78ba50f922eda083c3350fb61ccc61a86f714c103760ac81ab0d5623840fb88d880ff04bc00081590d820e3c170820d0412084439d8275091606e40e581cf00e2401c604807f0baa34ec06e8747020e1bdc676873305ea0cd206ec2e116f203746768d0505ea1f6a2eacc59071e0e647008d1d1a0a193c37a874680ff00040ac8211041a072c03886c1039e401c62c812f1c4603846e8843900fe1d8c18a864b16ea2dfc6b8865b1662341430e87df0ff101fe1cc8e011a3a3414129807e8873244424c42758e760844104820d00021b042e186190396073c2ea843904ea000436090070e02084410680710b861b6c0a6870b0ea109d60e781b904e910e62ea873b00021b040e790070e0206e430c85c30422082409d90b1002e04b40ab82e90871175639d80010d82073c8038701042208340e580710c32170c10487630e7e0de436d85d50ea311342b745d5839e083417084810d3e17540d589828e77000436091048d571aac4ae8159054b06ac4c041079c9642f44448229020e024414d8cb50f66196c474407f813a0e3c17082f31c460cd46e887510e7632843a28ec900fe0a923dbc85f059e2592350c9291226218c45c891f0d420dac6b947639372388a3a3cc0914c2316237ccebb187119f659482f08b1b02c40ea808d057d11960a882f088bb237c1e090b088b30bb40ab82d5037204b221cc14d067717a419bca8d003509d63d9809108da42c41148aa710160e6c00b816d1df90006000892c836317a4546413b841a3cdc42680910dde073c6c3854f08ae1c02000c13b0002385436886cb0d121a3c17582ed007e06c43c980ff002e0f842d58d87079a0eb20d8c13b00021b2c34782ed02a21b420bbc209214904ee4c691271375000600082f1027627540208e6282770bc40a88414813f027c5e340bd853a19f2000c6130001027e5e183e71789026619d86f9135500062e1820d0422000404c8ef9073202c415f808d012207541f1809f0d9a1a246d5814c813f16ac2d386db156a00b204cc83f0736239c04c86cd0d1210c44b48dab08c902662a581d10b4e01c4042c62f0db500060428b751df2073c097820d0b860e3c17080b1073206e406e8a65057e2b1c0488275020e1ecc1f1858d0e8e052c0a880990002027a04dc09b07fe0fcc66c409b8f6e337a000c021003e000204ccab3013204ec05e817701360cdc3a7873b0ec6116422e8bfa82ef279417a82f907ce320205eccf9175a2ee45f08b9f02ee02f209dcb91172e0f9c5c9409997162f1c04d81b0810b08241cd908513d6083410881cb00e218bc36d8e010372073c2df85c30132220c4f5839b039e0e3c1708e1d05da1a6c8388085087225a41f1813a93d7376c16786b712cd02661cd820d0422072c038862f0db6380410490850372073c2df85c30132220e17481510e8e02441418efc90f32f4c605862517fd1d1e3d9846587c6053204cc39b039e3874176816b0d3641c404284390c9602620d8cba3176a2f142328bca81330e6c0dc838d04ea04bc1c782e106761d3c3a8873b1d661d1443c8099013606e40e7838d036225a413a83e308b22fec3a38bd681332f645e8809921910eb644183ac93cf04d44ef8ba893cb2ea417b8bdc813f0cec39986f70092298404f8c5507da31424efc3ff07da324a4dec62f073504ee4de86f70e660cec0c9813b026a317a4e7c04100860bc24decab113563abc09a8c5f032526ee20a815305e100960128c5288b30f9c22c8ba91bb22fba43ccb85171621e45c349b399f2)) (q (ReplayFast.packedGroup 6 0x1af45438683073d041e299839b034a15d41c68969053a1eac3394049820e01222bac1cb0736069400082d10fc638746ef80e102a210642ba860d07aa364a306c50b08fa2b143d845759032416c2854533800214cc2a985751c46080c2fbc2cf1b6a03a454e4575854a0e6c0d28575071917a612c81ab0bd210a43199001101d17a648188af120e1abc31a89808aeb14cc2a981b11c3914ce1cd81a51bde0a94000853314e6388c10182cf0d7a17a46dc8121061a12ac8788575075e42422f4c6bd063607ac3b682fd1bf62a342fc8d5a8a670e6c0d282a50a660e322dcc419209a0492299c39b034a37bc3d582a5203e00041688e1d1bbe3a246ca867721f6170c2dc80850a6624222dcc7911bba142a299c25906da0be4024452190b2280438044cd9bf229b400b8dd483f707ec00b8422881b133c367428d851a37b2200c3a30fc20f7c33782bf8122022c15f43fd8b92149c1fe43fb8ede1fa400fc3fb003e1034200840717d50fd67c88d5907ea26a203cc4cd00f20fb41ff8d2c899b349c5ee83f31a49121610485b308db1dfc420801a885b10b46358c6487f7007c236840307f63012236cbf10812352a166c713059a1272232c52b100911761ff8962853f0a7c04943fd8d2e1a6434585b50aba0bbc416842a87cf1b6c221867703be19ca1c1c383090612244824383927a247212ac68f0f820f6478d89c8810b02144078531101103762ae85ca810b14d4299891e80030374042800105e2070479e40dd810a00040758ed0810b00040e48001038202143cb854a810b000404286cd0d121a3c54582ec810b000404280dd078203d206ec085000220741c182550392273c06e4383800202142e182f1038207240b5870115150216000878f0382115c0428e230e022a2c000408580021e3c0e490070e0236440008e6901ea0e0c3c781c9200e004c42f8255029a1c2c0e481c500ea0214214892d0656235a1c1c001039200043c790070e0209546c8849886f711b43d9401f803e0dec1fe83ff18110dee60084051acd095600081c104aa185c3cb86cb165a1e4a17bc671096a0e6a12ac05f000108d630b805e843b0b44504860d050508162db85ca83ef087407d825480f32f7c1f38be080030004001898d00f1057e4e783a510c102162c28085208e3592042c1f710961214419405d889a057c042805d05f20bda042c44d139610a4411407980f2021400082eb0d2a2c7a0afc36d112a278c4af823502be31c2042c00106f601e40008563010a262458e408580f20814000856320123aec2b18383010a0e6a22cc2f902772ea44ef813a870716ac2b186db0de61bfc388908c84b309643ff433593ce0cd219dc15912ee24a2142ce450bed096621488d680f3000403c82eb05e20e1c03c8e628363133436d413b9d722eaa03cc00106f601e400080030362154409d40798002000c0d8855102d61c042e1807914ae184412c8001000615444c241b180f206c4583425992e6046a0d8c00103621b2c347868b05da133c2e241b18c2e01e60d8800104b201e430c813b2032276424c876e827704ec07d820915b6218212cc1b100f20004366868f0d1a261c36841b18002082410882bb00f2000400185511bde0f8c3d983ad042208240018def0d8e16fc4a781b10736069415288e7071906c677c88611b020ed4853842080f300041bd85b30b8a096410282850412000409d80fb070601e417480e90362053438589a306750e0e6c08e32850b0004142837b8086082415dc3c310c10a1600085b90b8a096400082051df204ec07d8285109a082417480e9029a1c2c74c833a850b15a471984ad1121096600080031f521542102c001041a0bac34a8b1f0002083417582d30d1e1a5434d8ddf000640bc102826d054a29fa102c2eb05e203ec34c8ae1221507de2418489106906c6000800312a905ae7fb852082772c3c26b4107820e2f1c2018cda820f10241fd8bc2803f353c6a4840b17d9000600f8259003e3cf40b5810702760004337876f1f4e2d6c1d1868282d7007c083813b0da2115c38080010db6046c6d5897308861a0c8678f908277007c2a7854b02231b2c2d38b26820f000400f81070c2e115c38081110736069408d8673053a04ec7118e1d071904ee22b8701007e03fc2e18a950299046e6d587bc820f007c08380008223007c000839902221edc18a81070c2e115c380852d104a007401f86110b7e1afc33041078c2e153a00fc11b003e041c176868f0d961162083c01f01c2073c0a886d1200e1c0436d89110add007e08d801e809318745e4401f8c0e00042f4801f05d60bc406980ef0092073c1cd90070a92072c184862b00e230e445c88b3070622c2024c01f1bbe000453982f101de0bac16982d50bd204bc1c782e1056a0ae4334866d1ee2296403884190092073c1cc8171200e041c82b8e62820f14b422e828503ee0814083404988ca007e2f481cf0a9206e400f8e230575007e2f4860f039e152480380010736072c0dc812f071e196c1068ebb1c02170c024816b137e0dec0d886570cce2df4236813b003e21e2024c0010bd2183c0e78549200e0e6c32d820d0b86380475d8dd105d2072c0dc839b025e0e3c02481b1829a1f5433940498e02195c1708049219e06c46cb40498276007c5d7802585f207da00fcaab04f2012400f80248cb7) (q (ReplayFast.packedGroup 6 0xad4004802515b2041c09d81778cda299c542413b858a11342e18400820f00941758699013315d42e54097810a0ac4012808100021ae41ed8e0b0346025c17681070d3619ac2a98b5f0a0d025e04282b5004a000435c808100122b640f8800107b20f6c35c82eb0d361a642ba828d061e19b404b8a34810b0094004808506f6026417686990aea1eb204cc099007e0b1409d83a307be08248588dee827711341068eba8133186417586990aea1712042c02500020f6430680250102000404286b903e10216175857511bd009604080090002026401280850735009600480810132000415882b902ee3be401282ed0d361a3c16a88bd00fe123c2f4819b087e170c226407f856206c4705402581020264004807f02ee04ec07080250cda2442012c2b502ee00fc77c8f2d05620e3c170820921620f04439821d10d6009209dc2e900020ae46d3813a83e30ba46ca864f0d3a038405f85530ab905de00082f105d61a6c347865a810b06940bb8e1d05da1a6c34782d5117a02142f441778a663c6c84a8ddc813301fc30c800902ee02641764177810201fc30c8009122203842a989550edd03a615f86ee81330b54488408592d2162a03fc0010d72020404c80e905da0bac01f807f010a00541a681f1066a180433486470e2903a600086b90d361a6416a88bd0cb606e42f482f100fe3d0c302409980020204004809901d20bb401f8209010903a600480810132000435c869b0d320b543d088bd0b86364c4fd841b000206e42c585e88133000435c82eb0d360b5413a88bc810b1ae417482fd1eb203842a9842a8103295c004c001001229cc7118203059e1af40408e210e3239cc33089650636178414240818002002435e82cf0406388c5398081151a17dc0428cef1b66154c33089651b9502160008085093200247118203010217dc16786bd013207a42fc84ed0bd60fea04cc2cf0cc225942f84081810a12640048a73000202646778e230c32020204cc0090002080c711809900061e9204cc623059e214a004c00900021c643d24025825e05340a3802481030eb4206876e8013026404280e900120bc470e82ed16aa0b54040820d057e36b416281f681032d5410682bf010205dc6d681f78c3212641c1833b1a0235843128d6c8103186424c83ac8013026407480850c32020424c800103ee00fc174800904aa038454e84f707f5095607f894d002e0afc1ef40099df20ba401f8f2d04aa038454e8d950d3a04bc30c84990ede13ec279861909320e0c19d800884ab12642a986cf029907de30c849905d61a642e489cf0d9e415c0a8876e81d3020404c808500021ae407482f105da3da434c81f70bfa1e8423d82910ca107de17882ed0d36000435c82d505a61aac7b48211041a1f040e58a6481d300042d980e9007e0ba4104846c81d3020400082eb01d2149c31a907281d3000435c809905d6020404280e901de1e5400080810d720bac34d865a81d30b4c6ef84990aa628044ea894d0d86004c15f870f1df6107c1c18d6919fa18946ae4081810a020430c80e905e20bb416a861c81d30214040861901f603a454e825505d20e1c0fb42558c320bac7828d9281030264001897d04aa0bc417682d50c3a0bb41788001010208443e080b114c9095604c8001010a0954174885284ab0bac169800104aa0f64424425585d61a6407480010d72000c4be84ab14da18144a88291057e194204cc255010a12641c782e107fa0bc470e82ed05a6157c30c820d04223f140d586af025e0e0c1fd850f049225743508159180a1c2404c88b5115e175c45b46af8c3212642a983fa8abf0ff4178807f00020ff417682f1010a095416a82d30d361a3c3558211041a41c41ec86350b863f1409785cf071e1f042af84990706026c67c8ea91e563a9c3a286f1135626ca355c0010aa629b41ec821100350ff6042825507fa1aac042861901de12640a883fa801333a46028c57193a35540048d6a8d57186424c85530d9e007a1fec25500020ff407080ef0d560ba46ca8f588d5703bc17582d321620bac34d80010d720f6432dcdbb138d0ff600086b904aa02142a986cf0b66198401f8e8507f909560018def010a196c12a463587b21e8212ac2ed05aa0bc431a82ed05aa0bc400080030422364c1cd807f111e095232dc65b05d20b4c34780e90006021400088490d56186435783a303ed1abe30c80e9095629b426781f68d571a6434784ab07b229b4267842113f5196e17580e901f60004042883b0c6b186430ecf0b1b25021604281e39faa0002042c001010a29cc7118203059e1af430e81e30c67154c4b2855d0cc1078e0f1839e8c470b3c2a9884e8c3b1af4167860f895603a4327460d85e20bb416a8d928bd314cc176869b0d1e3db2299c4191b76142a19ac6b91e02181209dc55312ca142a083ce1d0c45021604287a4804b026c09d82f9066a0092042c0031bde041c0018001095614cc15c82b50fda0ac404981a3010a3874176868f0d3206c420e857515d6143c2e286830c0e17a22bac9cf20ad06c60d18b5f0a19021608382b505620ae404981a30006000429987ed01f603a42ba81a116be3c8c210860d036212ac8558dcb0a0e3d646f583a30b8a181c04285e88c1b06c428545758732041a299c107057225cc36d81d5000615ba083c0010a66000c0838203059e) (ReplayFast.packedGroup 6 0x123e1b78459091e125617f84b6891f1d242b78e7921150d3e71f834e890b17d44c044658f3617fa22dcf751d7e0c5a22cc2ff039e12da226c05f0c3110f628f8a3a8873131c36d442b9b7a2732206c1c1140110062878a01200e12a486e43fd96623d945bf83e99f820c521aec5350fe90d6e29a883086a70bfc0e7824f8a563d6a0d0c63b0c6e25c2067cadd1eca06848714095812a0d6c1b3894b019e093c4a44095812a0d74127835287cf15ac2e5888d20610eb62db8a9d070f01ac817435d92660d744bf4095812a24d21bdc51f12150dbe72c82ff11a103c645988ff08b62172056c563015a014c54f804f0a8603c426d436b8a6a0dac1b483670fe10dae409836b0fe50a1e1438f0286830d040ab422396fe088c410417b828205ec044824a852740bc149824a86cb0a3c16143638c323b4424584c886a308940fe8fd90dda0474568434f954225ac54f407780ee37cc3c242ff94e60bfa1a0c1a302590c0e4028bbd100d01d61818837007601d219dc3f50cce053219ac863120e016c45c432981c203bc00d4303860640b217fc00108d10bf6403851510090ba619488ac85c302d424d42d38ada1b92166c5411bb507760ee85ca85770f0c42441dd87523b5a053c1dd00e2029c0d842838d3e1cbc4c087230eb61a0435382828557274c1a8429182960c52141c4bb112e38a44f441b19be61c9209dc13b0362254a122ca09048a0a0a0d8c13b03610916046824513dd06b67b987bf035a0d42146c34f13de0e2a098c42d06de04c41b6427599222ec41f68c9484b32d6c867866e84ab1954339421d8a1e2a0c0b540fb81f6407204cc255043a026212acd2517ba0fdc69442378a822c4c58e421d88060fa45ef4133933a114203ac075106d021e099872080eb01d404381728433024444542179a7e34cc1fc8be483f7174c2e88ccc83ef1a6c3da41f18a1a152a0f1c7811465017602e8a4283c32f3c2058c0d17ed06c61b288708327116404d41778a8e10520a0d10d04d904ee1b58363112504e669a8cf50c4a34f2083c107190a04d45f14107827205045d340e99a6e2f8c1f98d2e81332f8c04bc3ed1a5d021625384ea80bb15cc51e404988360ed2001c2171491000604f80030392012453980010006389c856808500ba39cc71180970d7a0b3c309828507320c5a04bc1891379021600180491516388a024c0030392000c00080490d2a3d7417682eb01f2017473d8617041a000400180490d2a3d7417686d90d121a4c0da85b903121de44de837303f603a4229405d8aa61482024c003000201247ea805e8093000c00080491c42364424c81b50b72017403fc8110706064a02eca8b0005012600180f50026005c0008d950f2e070402485530c3210e448883fa8093005c35c88d280131f843b7400380121a54175820d00121a5417582ed007e000c0008ebb137a082404c80491bf23a62024c6890d2636e45b34009800601241cd81cf0002002435e82cf0406388c539805d063607ac84285b3087a198202ec001039e29cc167896501b217046da40498002002435e8a73073208340f04009800600040048049039e0e6c0e881bd0b721b6c2d485a70b3a19cc3ea850a8093000c0048d87000232fc15a87ed039e0e640de897d1c1616e42c084910682021436d82090b4e42ac28582ed083a11ec367828116b220fc024825900ba175403f8464810b000c0008009037a382c2c081cf0b720bac3dc90aa80ff10a419589068013002410680090006000465f8085039e0e6c0e881bd0b7201fc70e82ed0d361a3c5b3857512d237e46c38fc5093a025a03fc003010a073c0de85b903a20e6c004800105d200fc6c38209090a0264367821d00fe16ac166407f807e25a403f409985760362042c003039e0214176868f0d36002400180011df232fc0de85b916ce15d46fc8d87109a025e12c8811065624b2042c2bf001200fc17480030002073c6c38485109a01fc58f86ce80ff32fc30c80d9075a0bfc07f400985d61a64347869b05e2000c000841901322d9a001c00300121a54175800100fe083434a82ed1d7626f474a869505d61a245768317005a04840f58b75214a1a0a03fc00300121a5417582ed0002083475d808500fe2bba042cebb1bde1ecc012807f9d2a18ba012c6d9005a438411b400380020094710800300121a5417582ed041a1a243498ebb0ef237e432d402580121a5417682eb007e1b4c00089af1d32009438c8def0d0e03fa012c0090d2a0bac36989af1df20bb400080250db21a24349877903f613346fc8553099e114c247807f13790096004869505d6083400486d30049002600080091c421ad438c86cb010a388c10182cf069a19844b28edb0c620c6a042c00903c6000400486b50d961c6471080850b86219a042c0090002388438c894d1b2a1ad43658e630b7e1a741688024810324544768921102214a443240258b1a26ba004c0010012080c7118a73004a1af41678cef0c1e18ca012c009059e080c5398485000100260048025010a025c1f3839b034a041c162813b0faa19cc24782ab0012021404b802507ce041c162813b0736069410c87d50ce6123c2978607010228bc45581ab13b624b209dc495014a1132083c009010a025c01283e70d05025e04280250012025c162810705e20bb477c857502ee1132083c097010a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c04a840103fa042c6a9861906f2031a04ac07700b60acc36082b511be2ae41b78095163e1b4c085409586de01dc02d82b50d82237c1598ab9204a3814067902e80b701dc002850f06de1b04051805b012a3fdc22f8a5903621af42558307057e2c5c2c581211b1a06dc2d9807b07b2172c1e5801a836f18641ef83c30b9906c61b7805b000a02547fb86bd014612ac2878e130362023c091855d0a1216242e541b1812a016c03b82b903a903761e583c3127102b680c8ead08fd0256002805b014601dc1b78095060e12ec06e4095800a016c1b780a301ba2b5c31484bb08f20e04335405b814601dc2b180050a1e0dbc17f805b109a0afc36e856107320c543768f0d113637da02dc0ad05fe0dbc0e785630fda00142878e13012a0d7440b835b00b615f436d40a3800a0bfc12780050d82073c5174077800a143c05180770ad606c413981c103923fdc0c48ae2836315ac002850f06de1b040e081c91fee087457183cb0786039c49c895b1c2e165a03bc36f0d8201dc13982931d1a15dc087407781460014287836f0d8201dc0d88ff708be081412a81b6840b16cc1f285ca836f12ac30c85cd0b8e3c2c1e589ff153906c603b800505fe0dbc051850f036e081440b835d06b6016c31d856306d61a7c0d883e509b6034c7a486d6836301dc00282ff06de028c28781b7040a205c1ae835b00b60c4c0ac86c10d3e06c4394864b0c3217346268c5b076e197c21a41b180ee028c2b181b100a60922102c0d907ca05220dbc5631eca06f45158f0d113619ea06ec531087901de1b780050a1e028c0e786c116460bfc06e81b711be00dc03b41b78d820dbc30c85cd079618642e38a1b093503760dc842b09760e6c0e581b701ba2a7c2cb84c10db5037670982050b96421434b909b1ba2135a051c0050d820b2c123827304da00141b782ff0d82028c5008b2301ba15dc46f40dd92b61d248688ebf158a00b46d540a384e6028c28781cf200e100408f80dc848f001436082470597072420642478d820dbc002824705fe1a7c188899b10da28341658b0106890c461a98004848f0b5c1bc8b311eca38241238a0115be401a123c1cf08ae1af418f41db875a006c2e3807b0c31042e46f82b3153e0ab413881fd0c321a1202bc56b001e03dc41b400580ae0012063c0230b8d0016002836f018e16cc08582b30b962ae454f81db03fb09c42d985cb0d763d441e18247205e256c74c843916e1076e08580c70b66172c00282b3157209c4156836f204a38141258f81019e1e92085c36f018e16cc00281db14b201ec17f84651c26257415081590d3e07f422c86df13021bac188810b096d0c463549029142a121c51d410b8b6618a4255810b07b2172c36c83cb211107f61b781fd018f00141b786c106220fa415a82b3055a237c30c8ab90796171c74882710d16092c0638a9c88bf1b4c16b83791cfa117c3458db488bf0b5c1bc8b311c120aaa1f4c49505fe0dbc18881cf02b20fa423281b9097612121f4c37916623d9470483e8862300141b786c106220ad4156848f0c3209c46a985c70d0a1a2c7ef431185fe12dc22f831105fe0dbc0ac87490b961a6484585f508ca3fbc4c0431188be0bfc0ac849d062211641b78005204a127415c82b104560e640ea84a783460c5224ec3b705fe117c2328159094e257424e44a788be409417f800508ca0dbc0ac82b104560e6450384859fde121222fc00506de2cc43a48b5887cb385c03bc5b31d5a165c22f807700f50016002805785fe070425b4005800a16cc02b82730aee172a123c6d3047e263a02bc0051c261b0446f8005048e12541e583c306de16cc0ed86bb0372418c1a5816f00f6038c00d8d8100ad092636d895b0b2d091e1b7800503fb0bfc0ed84651c2625740ac86c103f20edc46f41f98d3e1cbc4c0875b0d0212e448a407b85b207f203bc6bb1cce382412482471b1620f40fc80911b8e43f427f86b0800b0dbc360800500ee017c03d826d126218647ba85c71d223afc011407b8d8201ec03bc36f0d8201dc149c26d16460a4c1368f39126e081475f434f85b208aa188c95d094d01de17f84b706220dbc0dc8005039e12ec4ae836f05fe0564591807686230bfc215836f000a073c1cd81cb036e0c441f284c9069e053c4a144c98b2e1b6c26085cb040a1a5c2da875e8983131c2de84d112ea055a1f2c14b02aa165c36d84c109962c0c1f243118d121a2c18886db0b96134454f84cb02ad12ee255853b0d7a047c58b409589562b8c44d809484ab0a946f787ab04a9128e15282468857363c4d24149990617bc2558537012b06bc4ff80fc800b1b040028095089a178a04ac6c1000a01ee02f895d08b20bfc0ac869f038210ac3e887d70dd61cac0b3809500f500161b786c1000a09b41398149091f186446f803d1dcd05263a48f3901a30de475f40778bea034439b8980800b1b041b78b23000a12541b7874908b2123c03b81490946072c0db41498b961a5c34886990d1616d41f2811902923744022801a89471b041b78b230e92092422c848f0a92344461c85bd05fe12a41db81590bea0d3c36281570fa21e0c1cd870112ea128c25c88b08527186446f8e910525129e34f80d108561cdc7b7449d94522602068c1ab01a1001630c895d05fe05641cd8e670626119400280d181a2260224dc0670b8d) (ReplayFast.packedGroup 6 0x16142b9870283b7011435b8c891bb606741528def03b60e045b1901f0261069e2738254832b1af40d3415782ae069406f81d8826b0f141f340cb81961a72022c045032a12dc09a8045808a10d484c904083c3384c08f88df1d1a0f242428e2d044a17ac3b641a9919e218c4618912832b073c022416185b60d1209ac92d008a072402290991bb60b3473f80830f72376a089c5370225042e1c0810a808b011449040a191920cc4404407f91f20cbc466404580fe14c40258045026a028482084b7074222fc16188ab130207e435383b70d06249a050c0a1125504d60229041008a058402f813500fe14c402583fd0d3e17d436287d108ca22ac3954161814201fc2988183009640a425041358d761a0c3088e130c92010c85940d580763df205cc0d702020652056c1e1131502864908045208202b403f80a1017222fc1d084b6817314c434f8d72814302b403f804b11a222ec48d83670a3501fe022892c80ef182c1b74045808a2b344954045924201dc710807f008a067405180a1015b18e445d40a38a4a146448540a1814222ec051860b124d028e2448d7d1f7a1f1a050c3cf09120d841bb8a0480ff1cc403bc045086901d60078017024212cc1889114808b067456680451bb61adc1bd81c119120352022ce73008a170c2df8abb1c82376c79e8137071e1b04179828500ee152c5a584dd00fe283c050837f16a6028c24c807508461b640c6827501722422051c56d1b22405c6d486f30dc219642aa86fb0b22078c79883bd0772079405d8160814304dc050407f9ce601146ed80770a96137455d8b4b050a170c2df8e411e7a04dc287838f0d6e1b04179848708ca0a946f780830f6610ac1ef8275061e155c20f895d0a1a15c41c880b9199e240203bc2851576376c29c83e503ce0dfc78480590db5011656680450382011409b8077036a071403f82bf05822bec050cfdb0d2a36441c8895d117e028203fc045038a01dc0da839b06fe024c6ed8e7f073602b46c884990c96152c35b807f014613d427c8275046211fa03fcddb1ce6126473f80ad0a961adc2de85d904ea01fa056c2490c3d01de0228ddb0a7209f40da839b06fe071404981371bb6192c29c81b50d6e161409a807715c2126405685ca826b1f3c76081a8808b011435b8c891bb60dec06ac4651fd60e44050c6df0eaa0282022c3070089020e080808181aa1642022c1370102376c73f84871bde0dfc1c0901f0c5e1ecc3298137071e1b041798a570a7211e41f18083094605bc210804506da0f1c2318134808b376c73f837f0702407c31784790a720c343e780590089121e183839a85230a446ed40a191760284495448587820f2483144799bb639cc2de845f8d6e0f2c26183c3210d1166325845886c71aec1b14459822a348a1fec37907fa1aec434443d92763a5a155c15d07350a4e16b829316620de435d8b7f05550b763668147059e0b743a9432d918e201c19688f2886b412447e42b78b0a1c0a02dc1b500de1b6c3ce82b7055a3a8c02d4127938239143e18319011a049a216c80911920cb447a434f869a056e0ad90851f1e27020adc319062e056c3e741338266126219fc6b7002a08ac2d0427d836a071408b827c860f1adc1528def02ba045c19f830706320c5430a834e88573df480f801104561032214c9fb003510361c081230629100640287ef097e1ff20edc6b703b608ac1f2c4a707c9076e00a82d903b509f61cd83e5057e2bea13ac4ef12e9069e16d900c82c7048c0d3816315e106560018c6e826b192c1e3827508020654206813517822f6c13e8b98881b0ce475a871a880332bc65583ed17750db682389e708522e244b041ed835e190a098c26f04e607b406840b986da10b409880b91d6a0ce21f4c585000612641b5816b0aa235920d4c56b0352049c3e784af127e43621f2d03b20090f1e6078cc9194632dc690809d09f9076e0f38318829307240a440f783b641441e380f709b50eb644c899e86f70b5c1bc8b3286df198c3a185b086d728644b68a4486c73f6405f89c086bb0b641adc2251c590d4e295837a868b12cc2ca431f8d76418c18b8319044a210a188c40f06210c4e01b815686230e24678808f0d450b0e56b81a70975015e0358056818b1aec167886f12ca03147ec8319044e179c2f585e121ea1b4c3fd907505850b8e049908f21510b76722831a85971aa448d42b9836a042a157c80d06622332149c3790fcd0a26046808f0ca909561c481628143249c05088ec849f1a1c0b942498b261b9a03ed02100fa3ee482542479a62176c66a422389121662064c0c91efd08761c09114840b005c281410f8c26043a03dc5bb00f507f6106881e83b712b415741b7878a0b8a033c5b300cd067e144819e83630b74483404589b201144a3417b9e7237bc0528dae82171af409084b3162d033e1118214819300e40bd40c7895614ec3af40a380ee172a04ac68b143601da002c2ff000a228a03bc6970d22160a011c5cb042a008a02dcf750192092c00a831c800b0014287836f0d8201dc02d805f0392025446f840d12620f2c1e1810b04ca414400a81da812b0014287807700b61b0402f81c906de05640b38a59012a15ac0e08ff7043a1af457183cb0786039c8319051153a01ec1b140958d82103202dc077000a0dbc17f86c100b60ad415988df1572)) (q (ReplayFast.packedGroup 6 0x170c2df8049032a10a2024c549067500f60ea90d11669003602280cd009202e40658049001a03340228161033a00f446f811f0b6606740c384b107b20ed457390e508ea06e40e5908f0be642848304187841e042c88a403d830e083c01e8f810f49061e1d0819d0d7a0f3425883d915ce061c2e184f0830f15dc8174161819a040406585b3033a012400686bd008a28042a9803311be083c79e80c30e02005c25883d91b1a14241da84750246193484786050c06079a019c55314021af40228e171c0a00cc380820f0b862a1c00d8ae507b218241858508821f12dc08a40cb8092033402280b90092003402280cb021e042c503410f801a011402480cb081a0aac085c0d10241030e831801b030e3bc40b040bb8d2e1a442da81e48047083c03683790045012600680cd008a02ec0ce80c306ba047c1d0812f017616cc7a980490782043c00d810b2229012605d85b3033a237c08c84b107b2012457381b90b1504662d985c5023e3d4c83191151c5a11b42f386d90ff609a4448410f8b663d4c2e786bd09ba0bcc1e0848500364454236845b09660e041b98dc10dfa2cd4861861b05c61c6c22a83db0e2e1bec7ce8ee0818701142d98f530d7a28042a980510e02030c16c82250afe3f6418b84ff135a37bc86540c38b66414c236801b0d3612141ec804908c21e64091858a817702ec1d08e2100da18647488a6720c6422a05dc0bb0c32154c5338205049102ee35e8ddb026e01b402880670b6e081c16c8255017609cc6a98fdb0636020c13a40bb8892020c36d406780da05c4206819500362a741e0806713f613e41ea831505c6034459a406788360b8c11e8b34801b0334022800d00ce02e6812825480cf0034033819d0b661aec06690070a9200bc05c86210176237c4db8dc300ce03340ce8549001a401c4f640bb8d760e8c1d283130066170c72f830d061600b41d44033893200ca05cc0b920e61cd406188df224e1c0205cc499008a02e41078033800a0dac6368033198d02e600d83cd023226dc46f402f896e24b2006c0670b661aec0ce80cd008a401c2a480b903f2003410382d904aa248c38081dc801b011403385b3019a06748038549017207e439a8f530d76173c00d839d14ce0f0408789b7042a2a94006826301a20e6a006c5850a92401c10e8c6f196635346818ceb005e02ec0064215819a019c05c819d0a9201142d9900703f23d4c00d83c114ce043c2f591270b0a085410ec27b123508566038d4d07da355a0fcc5b30d76046450591271246237a05cc19d017106a648389290c6e06a2090c39903cd032e5bf822b01120ab42f9402384aa008a033c0cd00ce004c2da80cb0a92186453385c7224e126430c83fa819703340338019024201147398ddb019612640b8829103f2170c73f82910026085485d83e3011615bc03989950db508562b788470db507e6009801901a205020b8c2850429032e35b804500ce16d41e085cb050a04846ed8e730c0e0a440a5831b002e0dec0b8850f003204bc0b7841b03ee433c068892b1242032c2c285990f4e1bac0fc866300b907e66588ce719fe1f3464d40cb89122482033c121019a0114065861900ce053c1e6874b03f1053e30c8e91041e237c2e38215007a1a2c7ef8f7e80cf1864748854907c2092408c8067093608742e2827d210a2114344814f0db6110c3b7427d850a0c52124ce910036083c4eb421d936e126a065c3e1024204bc06680450d821adc6ed837b019607e4008820f042a0a4410e821509320e3c179902f01a238ec1c183390e9e3a9c67c8a9101350876008820f042a0a4401e839904e507e683183cd03f1032e35b8ddb06f601140368151019501b6008820f00da40ba065c6b7008a418c06581f984aa058e00d8119108a421418c40cb8b0a39cc2e18923019605762c8870305ca187a065ce730b7a170c35b81dd01960dfc19f4121819a152c219815d1bb6004c30c80510862048205cc51d0a9a161425b80b882bb152c21983e11bb618644ee81218e02376c30c876f1002046a066c045019a1c640fc80e3024218a425d811f07b20872090c71903f2038c2d984ab0d7a05748449063024237544cb802d021603f20aec1f90b6612ac0f683c3035e0f644fd8c430db21af4124839902c60572124c39b03ce180c87a412183f21c6407180510b6612ac84490631de2092426780fd0b8a04840ca8aed0bce0e643fd42499d02058424c801b0dfe081c002836a83f31c640ed41e58d7a418c512801a83b718647488f0b01c6006c0908195081e08aa071c20f0796237a066c04501c607940ed80cd093216cc7a881cb009e01cc0fc825504621d7c0b783d7029907e62d98f5107863ab40fc8cb9211107e6349843880930f5c02441db808a038c2d98f5103ca072c0a880a900e6076c124831e83b707940a880591885038e0ed804503ca038c0fc42558b6e081c2e54249873204c2118c6971ea236020fcc0cd0b0a186424c8f0b0862192c211847f02df06e40e582e281c7076c02281e50c323a4478580e307fa06e40a5816f0936083c6c08665003507960ed80450b0a000c0f286bb0aa205ac5bb85ed1ade07e4271800507d107e62d98f510b86081c4c781af1c0507960ed800303ca161430c816b13b235bc02583e88143028448f41e787ba17ca0f2c1db0aa1000e4d0800283c7) (q (ReplayFast.packedGroup 6 0x3f400a80c88067000c0198e730cfe072400180331ce6008c35d80450b6617143248e8d041e19fc14989dd007a115c2a780370e0206f4031403d844e16cc2e28b1f02fa1a14756803c8067008c00186130cfe072401186130cfe011400182930c2216cc35d803308ae153c01b805b1d0a083c79e870100ba015c0e8839900e604c202ec6111d0a3cf438085eb0cfe06f408d814c80b7170c0028f85035100de2b2806d03161b6a019c67f0526184435d8563163e038c3498033006e05042e184d9035e108c01ec121005900de34a8f7b08b600544e040338d2a1aec27183c5015207b407e8363112202fc2f382690ff60c62011c003008a008c65f867f00663a444ee878902e2053c0ca80bb0036171425883a3074a07240a486bd006e020c36d89750a1a166c2844037873600b415986db1b4e169c4174033997e186402f8f39056a07440de805305c611542c084911b1e04c401b82b50cae0e3c12685c30e5a18ac36d8b7f21861964373870303323af413c82a88047011400180231d2227742188e730cfe1e240a78171006600f42a783f50392277473984570a9e1c047738ae50cfe38142e0805b0d1e01741c0806382360fea02ec1bd0639016e1db810103fe39cc22b854f0e0219fc54382c700ae25d400e840080af0c540de87ca807b2c7c087864b0e0900ce739867f0f1215940db86db08ae153c087864b16f5008e0228003004619fc30c805f1e720ad40e881bd05c612446c78ac5026211f40198037806e2a243ac40338b7a170c55c89f115c2153a011c0030046072421a4023886a000c16686b70d9a011409b803304aa05c41f28023007a3cf4006403d84aa172c7bf80370d32442c00789c080471adc36682cd0aca1b6c0118dc1010500ce16686b70d9a385c006c0830f71000e0068003007a07048204003808a016c748803d0cfe1e2400186bd001a277402b85b30b8a017424c83830dfe414c06e85d9006501760be8a670aa60ae4124405780b601144ee8e91007a19fc3c48003029e076c2a982050036299c02b405b808a00f433f8003001a017c30c85b300b60954742820f1e7a017424c838300c61bfc2a9905300360f640a64063808a0034001803d0cfe017c02d8e85041e017479e82550c3216cc2b5887501ce006c1ec89fb00c611b435e80650c0a11dc2104065844e1e7c4cc819a80c71264423405d80de15b46eb81c50265016e01e800d00be18642d980030b86385c02d800509320dac37f905301ba040c812803280b715b427185531402148a01ec0030d7a1b2c0018e21086a011401e8613001a000c09b805b0b7e000c022825502e20654006813700b6083c00d84b10e322d2c79e81b502e62b346ed806709321af40ba83830dfe01741bf897500c60f540e2809280c712c44fd8ef50a1901761c782f3062a0e6c27c8263013601e467c805d00c6042a02ecc670e3a32a202dc2550b963dfc03580ba807b10d400185c3001a1c64022813700ca06d41718091007a40941c381370b8600f470290251c2e3a7402d818d205d016e36d824b0c8900f609b856d00b5000e001803d2081012612a856b01da21d201ec19d00ba000c022800d00f63a4404a80a10092058401e843107a2017c59781b1090601fc24c860b1aa901262b68b27009102562e685c5041e0252050ce7300f7003422686b70d9a0114006805d014201ec0018255210a2b3435b81bf12ce1a541c980b906ca09ba05cc2d703662b42050c045001a017456686b70006170c06789670d2a0e4c138820104e501ee006844d00ba0114006807b0d6e1b3435b814b062a0c645bf8edd0eb901ee566805d000601142e180cf052101760018434806f0954068826c800700340e0800d006e000c022805d00be12dc1f4405d8526401c2a4806d00a22782001c00d0382003401b804500be02840b585510006161402e849907d2359424482ae80bb15ac88480f680af12641fd4037808a00340ce8acd0382376c149854b151e015c028864b006e1c140c1863f00b900de15b8a8e801b003401b8acd208100f61a38918806f00dc16c80451d22003401e807b0cfe0d6c30c407b8d7a0b6474882070c26033c7f9831b062e08fc11d8123071100f6022803705b2081c00a800d007a1aec112807b13820c6c18b823f047604741c4403d806e011474886190d6e1b3402280371d22186412a85b70022003401e90250e62117c216805103c60cb201ec045006e3a4412a82d9040e16dc00a80112212041430c86b70a96248c601815d03b900de05c86bb007a00340228163023e061c7f18b2f006e126416181b102f612a418940378d763f8c08f85b303c20efc7a989b70c421cd433c8119222a00dc83a8156830f00340b1803d0a7e41020bdc82902df21ec4894163801a02e435d81631fc641020b1c163017206742a44163807a0034398904082c3444449240b9801a02e4820407f80fe24a2085c45d177102e635b86cd001a00f435b80b88197032c44f40cd8eee24da065c57310b902e6217814b04560c6c18a82d714f501261e084850792058a01ec435001b01140068acd0f12184401e820705b20954315813f12462dfc0bd8577089238b488486db200e1524380403d808a003479c810b0f12184479c908506f20e041bf82b5159a02dc0368ac5007a072c0b7804f0faa363c0688e070c56) (ReplayFast.packedGroup 6 0x2b04040800b0736000c0f74081839a074440d404b960e012a029c6c900a61f842e1876e80a7007c029833a8097233c36e80a113e2012c1dd8a228097012c2d685670dba02544c883ad01020da40e782210fee040406b85c308dd025636e804b0b5a159c04a80a101b6218a04ac0950f1612f4050c0030c5a27440e78586812b07fc3a682e700060b24471405395fe019a025c04b13e21b742d68567012a19a40298577095209cc467891310c60cd41b84053812a172c2da8efb029a02ac029809b839e410204ace130cee173455080088117231c1918806810b10241fb8d2c8107056408a4081887a24ec440407f80260064369807f0102020c042802d0dfa39444b48ebf00160942042c6590cae004c00b8019082237e474e870d0de6211c1f58e75091619b433386e70c5e1c1478884e10bb6067c6cf87028107195c11690d31ee208a42e784e1005a1b9c6c7808d05361e1c78887050ce6124c2c5819f0e050206009807f0da60064040822d21a63dc4270839b08d23ea44f94081802601fc32c80810e0a1b4c00c8083005a1bf475f841281071c1432c86910d1210446fc855b0e1902063698017003202f4868902109c21b8471c82f51f9a155203fc6d31c76013c04580af1c9e009203dc0030709006e1078207003501e66cc8d9b1f1101d6052875880db000c4e1406b800611a2033c5e516b501960e98e2a80c72f7c1f78be080bb22cc47982a3122d016e85e828d05322b1a028c0910dc5012e30b8b08808b22a419388ac807b3ff43d540379ffa1eca019c08914b9003646a810d11e5000e00182cf001a1af401980370d261b4c34886d905da29cc022803d1ef20824000805b00ba012c341861114a6017c36790e10f76096a025c003001a00dc36c86930d7a0b3c34882ed00661b4c0228a730412016c02e803f00023de401e8051057a1b9c39e804b0916031407a83d90b1e018c313831680c7000c167800d0d7a00dc53986930d220bb401f80330da6011402886d90412016c02e80011ef200f415e86e70e7a012c24580c501ca03d41ec858f1c7215542e189fb1e221bec1a586e104ee0bcc11385e707121c142708467072a065c7d6872680bb0aec29b80fa80b7000c0068033006e1a4c35e82cf05da29cc01f86d3008a3de4028805b1402420a02dc003001a00cc01b8693059e0bb43698045000242b40eb404580022bbc0f48227044a33c419483d915e500de019800d000616cc0e38a7280670034001839f000600f40068e2300660b3c35e86d306960004539803f00a200dc56682090db201d402f886f057603ec29b81d6806f0af437086e7006e0e542708ebb0c5d00de36986e88067000c0068a730406082405d81c680472b447c3826e801b000c019800d004600f43418611006e1b4c7c190e10f7619dc3e28740806f00cc00182cf00461a0c59d83a705d9008e011800d000600f415e80330d76011471380371ef229cc02e91270dce1cf4025805b0915017636986bb059e3f6418b814520ea395c317405b94e603cc15e85e7224e1fec37387650e7a051c1a98700806f00cc35d8003059e0114011800d1676016c0778e270ee2038401e8337006e38dc53990210ef637440d3405b8b660b3c1048ddf06a100de303800d000600cc35d8023008a03cc7bc8e2701a600f401b869f05960d4c36287d31256219426f88ba806f04ec289896f006d011601980030046003401e82bd1da20674022805b09161b9c025873c80b700cc2d98003059e008c0228b3b074e1712022c045000600cc167802306c608940ce8ed1001a00f415e85e700b61a4c36c87010f1a115c0af84d280b7000c167803300460d8c1128227007a003435d8b3b0cba03144ab8a7b059e374418c4045801a000c01982cf00460d8c112819d1da200f415e850f0a9e42b442482bb098a250452587570dce181c39e82cb008900ce02d80030066389c53982cf1c46039409386b7215a003402e851706660bf202eca731c4e0b3c71180e5024e012c35280d3215a1b143e8878306060ccc442405b800600cc7138a73059e388c07281270d6e017c00180331c4e29cc1678e2301ca049c35b800d007a017202bc143062900de04289128067000c01e80370046034c01980570d3e012c2fa8353122a1b143e88783177a03c2019c0030066008c10482cf01e6056c3448b1f00b5017630c82bd0e7a24a44bb845880b7000407981d6808b1b143e9869f03563fac3f240378046000c0198211041200dc01e804500b60384194891107821864053800300660824011803d006e011402b80010096034c1679007048a0dd4455828280b70004167834f0d12361c0eb4057806e24b2022c2cf01e615a4593815a807b083453940378006008c35b8037059e0d3c16e8a72806f1adc16788391c46056c1048a72806729cc00140239c46000a006c0010007000c00690992082000c0e7800d800600cc65f867f0392000c0198cbf008a008c01b8e8d041e19fc3c489dd1d2216cc1fe803d0202030c25883d90c1207cc113800d09ca363201ece8d041e320c01e819501f900de0198003197e19fc0e48023000600cc65f86110cfe01142d983fd006e040402b805b04aa3a141078f3d018612c41ec89fb001a09046c6405b8b8600144964057820219fc2b2806d0db6014404040378226036464185ef0b86)))) (q (q (ReplayFast.packedGroup 6 0x184489385c30db6211c1628778803f007c2d58677016219bc7c985a7001a06ec0e780930c8e11dc837401f803e168c21f401f93e200ec03c8dab003e12d402a86708077002433740378c2e00dc2d586d0806f185c7d88037087e002201bc6170221005600a84170c2e29da00ac01505fe24b201aca851b460ebc2e540158136005200fc493092216a400f40318002000c83d40258c2e4102011c6cb2081006600188e2802b01b4000802e801b2044006853d005e003429e800100d9003600c8015000600343b588e2801b00040064019802a0034191832b0002233a00ac01d002a0ecc00680010d961a94368850f1c2a0c8c42a88cb01160064462400d802a000c03686d107661b2c359850f0d4a0074193885b11e623dc478800d18f60f4425283d2803b000c4724019894a31ec08683d107a5005600a81c900d9005659686ca8023185c012400f8022003c83d8b43165210640838a8b001e004483d801516522f8a00ac00f0056004483d8cd1003200546854019802241ec069800f00560a8420c8a990a5a321465288d506be215c38d83971bca1d9c37b871f14c205fa00ac09d04f2106454c8c8502123292008c00f1e460a0470e400f870a003c16880111eba387400a828d13de0384369842f114a1b6a00ac9b1043236ba008c9b1070a003c70e82d100c9003e00789b104320c140d2838b051e013c01880350031003e8208385006e0a54147801111820074011800f0029008e01b83850da6010c02380230075011e01b828f00860e1414a826f0da626c41c9807280870e1401b8295051e004446089b10426011c61c80710386059a00ec01d0086084c37c804680871b4c137818904ba00ee6c3842e803b00fc01c801984d6012a00acaff0681004601b808d0022005401d812f024a007400c80fc8077010c4018015002200ac01b808d20820e144d882190075010e00a8011005600dc0469041070a26c410c87fd00772bfc1a086cd0da21a3434585af003210bc2ee81048033006400881810e0d00ae0158299006f06941c5402b805600dc20a80370056010c85e803b198a09b4023403ba0f6012401d404b9872011a024d0bd2035011e45388a9064222b201dc02b1b9208b201bc037005742f4415806d00562b1c83d80471c9207ac893829b17c600ec10590b1002e04e485283ab012e34a201dd0bd105600ac563907b008e3da46858e49011233d45a1804904a6313c01d87dc808f20ac85e802b158e41ec0238cc504da012617488b8808f43bc7b840439b923cb201bcdc91e5100ae1c28e4b1bbd00a600389a6804f040407f803f1bbd009659386ca800f1a447a980231de200942e28027000e111471d86ff09160fc420386fb0e021fac3204027804e013c5508089027a09ba013c48b0ef2104421b870d07e21bfa012c6d90da6008c213824d004a3dd4013820704c6170c1338ebf21a211442298fe908221204769870d0de6430c373857d0e0a119c0158b3700c1009e36980251eea008c3488427049a172c1e089232186187c32c802704e615f474c8029086e403c02386ff0e0a066414340278da609340038069088a099401686fd0dfe1b9c0138705128a00da013c63d0cbe167c3398b04804b1a4401282710b9609b40038054804b1b6434886890046170c012802704de114422987751bf211ac05a8ed30e0a1bec04987d921861b8414786590c0a13842ed83431de5009e01180271cea3b4c6cf90c30dfa00de2ac8702804f1b642e1844b1bf238ec4234025811e009400b81a50309009600d81a503461a2434a831900fd008e025806f0ada00940d980370046375c65383c100860644013801b02d2093c4bc809108ee345479f8fb100bd009e013889c8087009401b80231bae0f0406f8249046a009401b80231bae0f0406f8062806f03ac10f4023809600dc02180230092185c44e4023806e092401280370366012c037856d01be06440b4802305a6366c0168d90808700940e1856d00be012c03787b30e7202440218d148093170c1694037804a012c037856d002e0f042da80490b961b6c0d986891c7240cc3669040804b01bc2b68053004a014401b8019002e004c1e08887114236ac2d583b10da638c441b4037804a01bc01b848d1b563a8c0c240518096083444e403780de329c0128ab50122014c02580511a2a04f4534402580a6012c7fe806f02f2364461e80370049018e025801b1139014e025806f0ada017c36d86171d46299c01684250cea3ff2025c04b00a6170c4508dd708d6072411a87b280a715b4037813503821b6c34886951f023a2c17585cb002a040c0c8404b8ada2ba40e0856d036a3cf40258d15056a0ab436d908f00fa1a24348848b0e0a015436584730bf6020a025c06f14ce15b4131804301220a540c286da808704f436d401f98961b6a005c00311a20c8c4724009803e002c0218e130cfa012c00485cc8097185c02581df05d6000416882cf070a27cc074808500c5012e2e5833b0b6a3bea021c01f224e014c496401f801616b436c86dd13e20014893821107f616fc00085c30676019c0e38468801727c40258005224e1b7400580430b860fea005c04b0d82002c0e681d10cfd002e4f885ad0ace012c00291270dba007c19d8067083a01d423d86690d82002c1cd816e80eb007c19d847b0cd2001403a86c10a56) (ReplayFast.packedGroup 6 0x7c01381530da1009e013801b0002000c02d802b005a00bc0148c9707e63272017cce907e6338a016c01b0002000c02d8bcd00522eca015c0010006016c015802d07e22f1c0148bac805b009c000800300b62f140148baa8057009c000800300b60fe42058cdf192600a617c801c802300440304007801a006c0034023801a006c36980230b4a1b42008ce1f00063ffc0084027801a006c73d800d05a20bac70e803f00360004001805b004e1acc1f18091051a2c6c55340278da62a3413083571f4e023c43f8826804b051c0d6401f8832387200dce1d00360b4400180011c3e03847b58e2a80370b4417585c3001a000400180111ffe08dc0eb401980323d843d484d480330034368800d0032158c035856b03ad00660068005001a0064035856b0ac615a400d801f0b86033200dc697095e12b4263801b0b95006600686070ac600640358585004e23d4006806b003223cc2b185690ae61464002800d00d612640128d64804f003400c85630b0a01e42b5806b10ee1cc42b480290056126415e8027090600b46b28d190a320172016c2bd0ae606840218b11147d00ae002800c805300342b1807900d60122013c00d00d621dc0fa800d00d60af40328489008e345c28c8958804b120c24489f4803f2c74719801f004700340028498803f2c7426b8e19001a1b34359801916520034035814d04360f8a009c6d30026000c83d84e080331c6400640178a8e01aa004c07700110056001802a80271b4c03d400d801a24b2008c00105a238740138e2a801b00d402940098002002a003cb2b0019001600286170012161400986d0800b005430b80191fe2001400086cb0d16171401b8007079a004415881b9016e185c00a80190d961a243458037000a00040038ff10b8a0f346c883b7082e07fc7eb8acd0c2a0f84008804d00d6143c004808b0106005c05682c9097e032a005c00b102100664088071002b000c00880050c2e00547eb861504be0964026822f102a400c00c8093042d00660048617002a3f5c5838011000a185412f801f05162054801907b158e006449040158c2e3ed430b8057002a0044002818f0c2e00242e08793089e0b8200ac011000a185412f8fb0802714fc01140118c2e1b4430b86770ce211c400480110026110c0198fa90ca9004e00980110006009400286170cee19c400485cd0d06171455d80150d2e1a2c14489fd024a15a40f840258c2e19dc00480250a02152c00083c50079009630b8009004714e43c940138026185c338861500121b2c3478f5d00020a246f981d88027185c33b82f70c2e008a003c0131c823c2c5338ee6800b001453b80050b8e083400380238012195c001804900461b4402a86b5002e23cc190808a8033002432b808b002e0c8402a88f2802f002432b80851191001630b800720ce001404080070049001600280170c2e001c820801911f642046868ddf054208cc12b88ea802f005c30b80072082018c2bb40178c2e3ebc003c0030f12000430b803b002e001c01640179e72005c14a82350db600a4562803b0b7e00bc12a86110c2e002400082b51d260c241be80b71fba15bc118869d0d7e02cc40c807f018e1df201dc029158a00bc11a8009027e172c34b86910db61ebc223856f00b2135a017c2350b86177c09f4029802e184414b866716fe08d40048f39034a0e3456e8349047237cc23d8def009e00a419d814b00bd00a68938e3b027d005e01d823500de00a415a826f000e2cd43d786730512005c3ea8f38802f0ad401d826f000e1ebc33980290db611041448235002e05b43158f39005e0a7477e4017856a00ec13780070f5e19cc01482890c56170c11a804b1c76005c0368f39053a0e3416f83551f82017e0c988e480770ad41378009044200ec00387ae805300243088683005200ea016c207056a00243698fdd00be00b474f8ebf00e902064978b1a809b01340404093924e07ec123408b8012195c46d805511b9021602a88c6803f007c33840838012243432b80551215020655085cc80ff12b421d40439256010c45d407d9c9243e203ccc8901e62c8203bc54500d501d63ac887d0076184483240739c422042038c0010015016e168805a80df0ad40f3406d9df62a14562406b800223443688617125601ac6ed88e480d701b40358aff00ee246a035c32300d62482036cdc9124d01ae0e7881080d31b54274402781822a640c0802680cb22bc15188ee80c708d40fe40618002075a02ac92b0c2a015202bca77082d015649580550c2e143c49389150d5a0f44365868b0b8a0edc2b98e0e80ab01542a281d70f2e151421a40558c2e2b34000850f11ca234416480550a8a1b2c3c489150d121a2c2e285c7006e07fc7208165079a3644432405580022344191881080a7000c771405180063e6a027c5c30e5a04fa025cf291af618aa024c00311ba284446440478c722c42021c2a311f900ee15a8325044100de42885c6806b0004035402f8b8607dc00d401f9ece19ba00ac0351c822a12004c02f003e184400a85c3007616a42d3859d001219cc76e8567006e010c10681171fa624b423480571c45010e0178037208100ee01d802f8002073c01b802e8077007c00a8611006e00ec24884970cda199c001806d10563ca40dd820d15ba14141c2829e8077005401b9067002a007c01b805f01aa)) (q (ReplayFast.packedGroup 4 0x26d47cf40239a1234ac32f8d2680432f945ea865f17c1007e20283ed07fe34e42f58d2c80370064408800f0002001c287807d011202340ec80eb136e264a007c00d003e00440008019102201e400d8c79001e387462e881111fa2394476891b122a0bec28884a5190a05545d3802100d20d642bd857906020e5c12b876904fe1d8484f8e5a801f003400f8019102201e400081510146003a00fc0071241006e472800700220be42c2821d19a50066097898d0022001c000812f020e021c0eb80f90a95004e000801a800f004400680010006006465f80130a8e3edc595868f0d66001c04f8385000a170c04c806705da007c0078be5080634aa00fc773124d004e00180130037001c1c240138006003400c8cbf1022007c7b0801b013e004c3dc401f82563cf4043401b9652041a00cc00d0036000c6ef8001070a027c65f801f0a82006401881071021007e00180011bbe41ec006801b0002027c00980031bbe0e1465f802314d2007a011c2ef05aa04a40438810803f006c00080031bbe0d34153890f00720104734833d10220e147e98243186e011200dc1770019004601880078036001c70e80111da2038448840118022003470e801b05a2000400186d1004a009a008c00d00363ed4003844315b9001e00680230036000c70e80070022) (q (ReplayFast.packedGroup 2 0x143c0088005125500463c187a30445003e0068017124100260e080010015001e00088d0800700240064001800600340038073000223f4193801c800f004c00381a3000e04b44e2904c800f00340008011000e0064408800f0036005404f815105e239247948f690112024414d8615093e24ac010801f0046) (ReplayFast.packedGroup 1 0x6000402840038002002c0068e211236000c48a800f0012001c0028f5510c90016006800f00d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35552 : (runProg 6 (evenMask 217) (s35552,get4 s35552 0) p35552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u45 := (R (R (R (R (R Z5171 u20 20) u63 63) u84 84) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s35552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4754 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z5616 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1832 36),Z6874,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2663⟩,⟨⟨(R u7 Z315 7),Z4950,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z6032,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7258,Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨Z489,(R (R Z5141 u20 20) u84 84),Z489,Z489⟩,⟨Z1358,Z6408,Z1358,Z1358⟩,⟨Z2233,Z7680,Z2233,Z2233⟩,Z3382⟩,⟨⟨(R u80 Z679 80),Z5330,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1585,Z6712,Z1585,Z1585⟩,Z2432,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u3 3),(R (R Z5751 u63 63) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6894,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u7 Z344 7),(R (R Z5050 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z6108,Z1182,Z1182⟩,⟨(R Z2082 u100 100),Z7288,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z535,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z535,Z535⟩,⟨(R u28 Z1395 28),Z6484,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2251 36),Z7731,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5381 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1672 1),Z6744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u80 Z2487 80),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4867 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,(R (R Z5816 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1959,Z6977,Z1959,Z1959⟩,(R u53 Z2828 53)⟩,⟨⟨(R u65 Z418 65),(R (R Z5075 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,Z6200,Z1232,Z1232⟩,⟨Z2163,Z7518,Z2163,Z2163⟩,Z3071⟩,⟨⟨(R u28 Z566 28),Z5215,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1459,Z6584,Z1459,Z1459⟩,⟨Z2280,Z7798,Z2280,Z2280⟩,Z3545⟩,⟨⟨(R u80 Z796 80),Z5433,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u114 Z1744 114),Z6803,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u114 Z2596 114),Z3827⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4918 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1100,Z5964,Z1100,Z1100⟩,⟨(R u7 Z1992 7),Z7048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2897⟩,⟨⟨Z469,(R (R Z5099 u20 20) u84 84),Z469,Z469⟩,⟨Z1288,Z6272,Z1288,Z1288⟩,⟨Z2196,Z7614,Z2196,Z2196⟩,Z3321⟩,⟨⟨(R u45 Z615 45),(R (R Z5267 u63 63) u127 127),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u62 Z1513 62),Z6648,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7835,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R u1 Z814 1),(R (R Z5520 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6851,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2643,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4761 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z899 114),(R (R Z5637 u63 63) u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1836 36),Z6879,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2671⟩,⟨⟨(R u71 Z321 71),Z4963,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z6052,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2047 36),Z7264,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z2954 121)⟩,⟨⟨Z493,(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),Z493,Z493⟩,⟨Z1379,Z6428,Z1379,Z1379⟩,⟨Z2239,Z7697,Z2239,Z2239⟩,Z3388⟩,⟨⟨(R u80 Z689 80),Z5338,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1603 u127 127),Z6717,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2450 u109 109) u127 127),Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5759,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1925,Z6898,Z1925,Z1925⟩,(R (R u53 Z2740 53) u61 61)⟩,⟨⟨(R u71 Z364 71),(R (R Z5058 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,Z6128,Z1206,Z1206⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7372,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z543 u67 67),(R (R Z5190 u20 20) u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1401 28),Z6504,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2255,Z7772,Z2255,Z2255⟩,Z3489⟩,⟨⟨(R u71 Z742 71),Z5410,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z6756,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u80 Z2495 80),Z3762⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4875 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5852 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1968,Z6987,Z1968,Z1968⟩,Z2858⟩,⟨⟨(R u65 Z427 65),(R (R Z5081 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z6216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z7565,Z2171,Z2171⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u80 Z577 80),Z5224,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1484,Z6600,Z1484,Z1484⟩,⟨(R Z2289 u100 100),Z7808,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3551⟩,⟨⟨(R u80 Z800 80),Z5461,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u114 Z1757 114),Z6814,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R (R u114 Z2610 114) u122 122),Z3833⟩⟩,⟨⟨⟨Z289,Z4923,Z289,Z289⟩,⟨Z1114,Z5984,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z7148,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2911⟩,⟨⟨Z476,(R (R Z5112 u20 20) u84 84),Z476,Z476⟩,⟨Z1322,Z6288,Z1322,Z1322⟩,⟨Z2212,Z7625,Z2212,Z2212⟩,Z3326⟩,⟨⟨Z631,Z5295,Z631,Z631⟩,⟨(R u62 Z1519 62),Z6664,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2391 126),Z7845,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3618⟩,⟨⟨(R u1 Z827 1),Z5546,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1820 36),Z6857,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2647,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z910 114),(R (R Z5716 u63 63) u127 127),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,(R u114 Z2693 114)⟩,⟨⟨(R u71 Z332 71),(R (R Z4978 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z6072,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z7269,Z2064,Z2064⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z515 u3 3),(R (R Z5154 u20 20) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1386,Z6448,Z1386,Z1386⟩,⟨Z2243,Z7708,Z2243,Z2243⟩,Z3425⟩,⟨⟨(R Z703 u94 94),Z5350,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1607 28),Z6723,(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2454,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4850,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u67 67),(R (R Z5782 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1945 u46 46),Z6911,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 (R u53 Z2774 53) 62)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5063 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1217,Z6152,Z1217,Z1217⟩,⟨(R u121 Z2123 121),Z7389,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z548,Z5195,Z548,Z548⟩,⟨(R u28 Z1410 28),Z6516,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u36 Z2259 36),Z7780,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),(R (R Z5417 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3803⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z4903 u63 63) u127 127),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1078,Z5878,Z1078,Z1078⟩,⟨(R Z1975 u118 118),Z7011,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z436,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),Z436,Z436⟩,⟨(R u121 Z1268 121),Z6232,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z7601,Z2180,Z2180⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u80 Z585 80),(R (R Z5234 u63 63) u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1496 u94 94),Z6616,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2293 u100 100),Z7823,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3583⟩,⟨⟨(R u80 Z804 80),Z5471,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1773 36),Z6824,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2619,Z3859⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4935,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6004,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z7176,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z481,(R (R Z5117 u20 20) u84 84),Z481,Z481⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6360,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2220,Z7639,Z2220,Z2220⟩,Z3351⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5311 u63 63) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1574,Z6680,Z1574,Z1574⟩,⟨Z2401,Z7851,Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u65 Z847 65),(R (R Z5585 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1824 36),Z6861,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2655,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5736,Z935,Z935⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6889,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R (R Z2717 u84 84) u100 100)⟩,⟨⟨(R u7 Z337 7),Z5019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z6088,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u100 100),Z7278,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2962 121)⟩,⟨⟨Z522,(R (R Z5163 u20 20) u84 84),Z522,Z522⟩,⟨(R Z1390 u92 92),Z6468,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2247 36),Z7724,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R (R Z5372 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),Z6728,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4858 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u5 5),Z5800,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1952,Z6955,Z1952,Z1952⟩,(R u62 Z2787 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z5071 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,Z6180,Z1228,Z1228⟩,⟨(R Z2157 u46 46),Z7503,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u28 Z556 28),Z5205,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z6532,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2271,Z7789,Z2271,Z2271⟩,Z3521⟩,⟨⟨(R u80 Z790 80),Z5426,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u36 Z1714 36),Z6774,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u121 Z2547 121),Z3822⟩⟩,⟨⟨⟨Z262,(R (R Z4907 u20 20) u84 84),Z262,Z262⟩,⟨Z1083,Z5930,Z1083,Z1083⟩,⟨(R u7 Z1984 7),Z7032,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2882⟩,⟨⟨Z456,(R (R Z5092 u20 20) u84 84),Z456,Z456⟩,⟨(R u121 Z1276 121),Z6252,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u122 122),Z7605,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3198 126)⟩,⟨⟨Z599,Z5259,Z599,Z599⟩,⟨(R u62 Z1504 62),Z6632,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u45 Z2310 45),Z7828,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3595⟩,⟨⟨(R u80 Z808 80),(R (R Z5493 u63 63) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1805,Z6834,Z1805,Z1805⟩,Z2631,Z3863⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4941,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1135 7),Z6020,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z7218,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2933 57)⟩,⟨⟨Z485,(R (R Z5124 u20 20) u84 84),Z485,Z485⟩,⟨(R u28 Z1349 28),Z6380,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,Z7662,Z2224,Z2224⟩,Z3357⟩,⟨⟨Z658,Z5317,Z658,Z658⟩,⟨Z1580,Z6696,Z1580,Z1580⟩,Z2406,Z3674⟩,⟨⟨(R u65 Z854 65),(R (R Z5607 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1828 36),Z6867,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2659,(R (R Z4750 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4755 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5623,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1833 36),Z6875,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2664⟩,⟨⟨(R u7 Z316 7),(R (R Z4951 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z6036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2041 36),Z7259,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z2945 57)⟩,⟨⟨Z490,(R (R Z5143 u20 20) u84 84),Z490,Z490⟩,⟨Z1359,Z6416,Z1359,Z1359⟩,⟨Z2236,Z7682,Z2236,Z2236⟩,Z3384⟩,⟨⟨(R u80 Z680 80),Z5333,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1600,Z6713,Z1600,Z1600⟩,Z2434,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z5752 u63 63) u127 127),Z954,Z954⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6895,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u71 Z361 71),(R (R Z5055 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z6116,Z1197,Z1197⟩,⟨Z2083,Z7291,Z2083,Z2083⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z538,(R (R Z5184 u20 20) u84 84),Z538,Z538⟩,⟨(R u28 Z1397 28),Z6488,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2252,Z7732,Z2252,Z2252⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5389 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1689 65),Z6751,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u80 Z2489 80),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4869,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u69 69),(R (R Z5846 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1961,Z6978,Z1961,Z1961⟩,(R u53 Z2837 53)⟩,⟨⟨(R u65 Z421 65),(R (R Z5077 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u84 84),Z6204,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2164,Z7520,Z2164,Z2164⟩,(R u28 Z3091 28)⟩,⟨⟨(R u80 Z573 80),Z5219,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1461,Z6588,Z1461,Z1461⟩,⟨Z2281,Z7799,Z2281,Z2281⟩,Z3546⟩,⟨⟨(R u80 Z797 80),(R (R Z5442 u63 63) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u114 Z1746 114),Z6810,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u114 Z2602 114),Z3829⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4919 u20 20) u84 84),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1103,Z5968,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z7049,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2899 u64 64)⟩,⟨⟨Z470,(R (R Z5100 u20 20) u84 84),Z470,Z470⟩,⟨(R u28 Z1300 28),Z6276,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2198,Z7616,Z2198,Z2198⟩,Z3322⟩,⟨⟨(R u45 Z618 45),Z5270,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u62 Z1515 62),Z6652,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),Z7838,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨(R u1 Z817 1),Z5540,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6852,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2644,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4763 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R (R Z5646 u63 63) u127 127),Z907,Z907⟩,⟨(R u36 Z1837 36),Z6880,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u36 Z2672 36)⟩,⟨⟨(R u71 Z322 71),(R (R Z4965 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z6056,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z7265,Z2054,Z2054⟩,(R u121 Z2955 121)⟩,⟨⟨Z500,(R (R Z5148 u20 20) u84 84),Z500,Z500⟩,⟨Z1381,Z6432,Z1381,Z1381⟩,⟨Z2240,Z7701,Z2240,Z2240⟩,Z3412⟩,⟨⟨(R u80 Z691 80),(R (R Z5339 u63 63) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1604 u127 127),Z6718,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2451 u109 109) u127 127),Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5771,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1928,Z6899,Z1928,Z1928⟩,(R (R u53 Z2741 53) u61 61)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5059 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1207 u20 20),Z6136,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2112 121),Z7374,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z544 u67 67),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1404 28),Z6508,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u36 Z2256 36),Z7775,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R (R Z5411 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z6757,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u80 Z2498 80),Z3763⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4886,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5867 u63 63) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1971 u118 118),Z6988,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z5083 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z6220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,Z7569,Z2173,Z2173⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u80 Z579 80),Z5228,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1485,Z6604,Z1485,Z1485⟩,⟨(R Z2290 u100 100),Z7810,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3566⟩,⟨⟨(R u80 Z801 80),Z5462,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u114 Z1758 114),Z6815,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3835⟩⟩,⟨⟨⟨Z290,Z4924,Z290,Z290⟩,⟨(R Z1123 u94 94),Z5988,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z7158,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2914⟩,⟨⟨Z478,(R (R Z5113 u20 20) u84 84),Z478,Z478⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6292,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2213,Z7627,Z2213,Z2213⟩,Z3335⟩,⟨⟨(R Z646 u69 69),Z5296,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1520 62),Z6668,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),Z7846,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R (R Z5558 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1821 36),Z6858,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2649,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4768,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),Z5723,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u45 Z1876 45),Z6885,(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4989,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1167 71),Z6076,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z7273,Z2070,Z2070⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z517 u3 3),(R (R Z5155 u20 20) u84 84),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1387,Z6452,Z1387,Z1387⟩,⟨(R u36 Z2244 36),Z7713,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3427⟩,⟨⟨Z705,(R (R Z5351 u63 63) u127 127),Z705,Z705⟩,⟨Z1608,Z6724,Z1608,Z1608⟩,Z2459,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5787 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1948 u46 46),Z6912,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 (R u53 Z2780 53) 62)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5064 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1222,Z6160,Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z7392,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z549 28),Z5197,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1413 28),Z6520,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u36 Z2260 36),Z7781,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3505⟩,⟨⟨(R u80 Z785 80),Z5418,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1704 65),Z6762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 (R u114 Z2535 114) 121),Z3805⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R (R Z4904 u20 20) u84 84),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1079,Z5886,Z1079,Z1079⟩,⟨(R Z1976 u118 118),Z7012,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2876 u127 127)⟩,⟨⟨Z440,(R (R Z5088 u20 20) u84 84),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6240,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u122 122),Z7602,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z587,Z5245,Z587,Z587⟩,⟨(R Z1497 u94 94),Z6620,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2294 u100 100),Z7824,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3585⟩,⟨⟨(R u80 Z805 80),(R (R Z5472 u63 63) u127 127),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1791 u3 3),Z6825,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2620,Z3860⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4936 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6008,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z7179,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z482,(R (R Z5118 u20 20) u84 84),Z482,Z482⟩,⟨Z1341,Z6368,Z1341,Z1341⟩,⟨Z2221,Z7641,Z2221,Z2221⟩,Z3352⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5312 u63 63) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1577 u63 63),Z6684,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u45 Z2402 45),Z3649⟩,⟨⟨(R u65 Z849 65),(R (R Z5586 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1825 36),Z6864,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2656,Z4735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4788,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z5737 u63 63) u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1898,Z6890,Z1898,Z1898⟩,(R u53 Z2722 53)⟩,⟨⟨(R u7 Z338 7),(R (R Z5020 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z6092,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),Z7284,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z523,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z523,Z523⟩,⟨(R Z1391 u92 92),Z6472,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z7725,Z2248,Z2248⟩,Z3445⟩,⟨⟨(R u7 Z722 7),Z5375,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6731,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2481,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1050,(R (R Z5801 u63 63) u127 127),Z1050,Z1050⟩,⟨Z1954,Z6957,Z1954,Z1954⟩,(R u62 Z2792 62)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z6184,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2159 u46 46),Z7508,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z560 28),Z5206,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z6572,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2272,Z7792,Z2272,Z2272⟩,Z3522⟩,⟨⟨(R u80 Z791 80),Z5428,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u36 Z1723 36),Z6776,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2548 121),Z3823⟩⟩,⟨⟨⟨Z267,(R (R Z4908 u20 20) u84 84),Z267,Z267⟩,⟨Z1088,Z5942,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z7036,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2884⟩,⟨⟨Z459,(R (R Z5093 u20 20) u84 84),Z459,Z459⟩,⟨(R u121 Z1277 121),Z6260,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u122 122),Z7607,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,⟨⟨(R u45 Z603 45),Z5261,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u62 Z1507 62),Z6636,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u45 Z2313 45),Z7830,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3608⟩,⟨⟨(R u80 Z809 80),(R (R Z5502 u63 63) u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1808,Z6836,Z1808,Z1808⟩,Z2632,Z3866⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4942,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z6024,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z7221,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2935 57)⟩,⟨⟨Z486,(R (R Z5125 u20 20) u84 84),Z486,Z486⟩,⟨(R u28 Z1350 28),Z6392,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2225,Z7668,Z2225,Z2225⟩,Z3372⟩,⟨⟨Z660,Z5324,Z660,Z660⟩,⟨Z1581,Z6700,Z1581,Z1581⟩,Z2408,Z3675⟩,⟨⟨(R u65 Z856 65),Z5608,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1829 36),Z6868,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2660,(R (R Z4751 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4758 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5624 u63 63) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u36 Z1834 36),Z6876,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2665⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4952,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1146 7),Z6040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2042 36),Z7261,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z2946 57)⟩,⟨⟨Z491,(R (R Z5145 u20 20) u84 84),Z491,Z491⟩,⟨Z1360,Z6420,Z1360,Z1360⟩,⟨Z2237,Z7683,Z2237,Z2237⟩,Z3385⟩,⟨⟨Z683,Z5335,Z683,Z683⟩,⟨(R Z1601 u127 127),Z6714,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R Z2448 u109 109) u127 127),Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4812 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5754,Z958,Z958⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6896,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5056 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1203 u20 20),Z6120,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),Z7366,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3018⟩,⟨⟨(R Z540 u67 67),(R (R Z5185 u20 20) u84 84),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u28 Z1398 28),Z6492,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2253 36),Z7769,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3458⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5401,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1692 65),Z6752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2491,Z3760⟩⟩,⟨⟨⟨Z87,Z4873,Z87,Z87⟩,⟨(R (R Z1072 u69 69) u117 117),Z5850,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1963,Z6980,Z1963,Z1963⟩,(R Z2850 u63 63)⟩,⟨⟨(R u65 Z422 65),(R (R Z5078 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u84 84),Z6208,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2166,Z7535,Z2166,Z2166⟩,(R Z3092 u64 64)⟩,⟨⟨Z574,(R (R Z5221 u63 63) u127 127),Z574,Z574⟩,⟨(R Z1469 u61 61),Z6592,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2284,Z7801,Z2284,Z2284⟩,Z3547⟩,⟨⟨(R u80 Z798 80),Z5455,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u114 Z1755 114),Z6811,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),Z3830⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),Z287,Z287⟩,⟨Z1105,Z5976,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z7146,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2904 u64 64)⟩,⟨⟨Z472,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z472,Z472⟩,⟨(R u28 Z1302 28),Z6280,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,Z7623,Z2207,Z2207⟩,Z3323⟩,⟨⟨(R Z620 u5 5),Z5275,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u62 Z1516 62),Z6656,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2388 126),Z7843,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3614⟩,⟨⟨(R u1 Z823 1),(R (R Z5541 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u67 67),Z6855,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2645,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4765 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u114 Z908 114),(R (R Z5651 u63 63) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1838 36),Z6881,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u36 Z2674 36)⟩,⟨⟨(R u71 Z330 71),Z4966,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z6060,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z7266,Z2058,Z2058⟩,(R u121 Z2956 121)⟩,⟨⟨Z503,(R (R Z5150 u20 20) u84 84),Z503,Z503⟩,⟨Z1384,Z6436,Z1384,Z1384⟩,⟨Z2241,Z7705,Z2241,Z2241⟩,Z3413⟩,⟨⟨(R u80 Z693 80),Z5341,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1605 u127 127),Z6719,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2452 u127 127),Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4836,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5772,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,Z6900,Z1931,Z1931⟩,(R (R u53 Z2743 53) u61 61)⟩,⟨⟨(R u71 Z366 71),(R (R Z5060 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z6144,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z7378,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z545 u67 67),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u28 Z1406 28),Z6512,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u36 Z2257 36),Z7777,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3500⟩,⟨⟨(R u71 Z748 71),Z5415,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6759,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2501 u128 128),Z3784⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4887,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1076,(R (R Z5868 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1973 u118 118),Z6990,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z5085 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6224,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,Z7598,Z2175,Z2175⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z581,Z5230,Z581,Z581⟩,⟨Z1487,Z6608,Z1487,Z1487⟩,⟨Z2291,Z7812,Z2291,Z2291⟩,Z3570⟩,⟨⟨(R u80 Z802 80),(R (R Z5463 u63 63) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1760 u100 100),Z6816,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3854⟩⟩,⟨⟨⟨Z292,Z4932,Z292,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),Z5996,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z7163,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2923⟩,⟨⟨Z479,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),Z479,Z479⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6352,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2217,Z7628,Z2217,Z2217⟩,Z3337⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5306 u63 63) u127 127),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1553,Z6672,Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z7848,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R (R Z5571 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),Z6859,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2651,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5724 u63 63) u127 127),Z917,Z917⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6887,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2697⟩,⟨⟨Z334,Z5010,Z334,Z334⟩,⟨(R u71 Z1169 71),Z6080,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,Z7275,Z2072,Z2072⟩,(R u121 Z2960 121)⟩,⟨⟨(R Z518 u3 3),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1388 u92 92),Z6460,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,Z7714,Z2245,Z2245⟩,Z3428⟩,⟨⟨(R u7 Z716 7),Z5370,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1611 28),Z6725,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2475 u46 46) u64 64),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4856,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u53 Z1032 53),(R (R Z5788 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),Z6947,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 (R u53 Z2781 53) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z5068 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z6168,Z1223,Z1223⟩,⟨(R Z2131 u109 109),Z7393,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u28 Z554 28),Z5201,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z6524,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u36 Z2262 36),Z7783,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3506⟩,⟨⟨(R u80 Z787 80),Z5420,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1706,Z6766,Z1706,Z1706⟩,(R u121 (R u114 Z2541 114) 121),Z3806⟩⟩,⟨⟨⟨Z247,(R (R Z4905 u20 20) u84 84),Z247,Z247⟩,⟨Z1080,Z5890,Z1080,Z1080⟩,⟨Z1977,Z7017,Z1977,Z1977⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z452,(R (R Z5089 u20 20) u84 84),Z452,Z452⟩,⟨(R u121 Z1271 121),Z6244,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u122 122),Z7603,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u80 Z590 80),(R (R Z5246 u63 63) u127 127),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1498 u94 94),Z6624,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u45 Z2306 45),Z7825,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3586⟩,⟨⟨(R u80 Z806 80),Z5479,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1802,Z6830,Z1802,Z1802⟩,Z2623,Z3861⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4938,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1129,Z6012,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z7185,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2929 u128 128)⟩,⟨⟨Z483,(R (R Z5120 u20 20) u84 84),Z483,Z483⟩,⟨(R u28 Z1346 28),Z6372,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,Z7656,Z2222,Z2222⟩,Z3353⟩,⟨⟨Z652,Z5313,Z652,Z652⟩,⟨(R Z1578 u63 63),Z6688,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u45 Z2403 45),Z3651⟩,⟨⟨(R u65 Z851 65),Z5605,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1826 36),Z6865,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2657,Z4742⟩⟩⟩,⟨⟨⟨⟨Z35,Z4797,Z35,Z35⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5746 u63 63) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6892,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u53 Z2723 53)⟩,⟨⟨(R u7 Z340 7),Z5039,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6100,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u100 100),Z7285,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z525,(R (R Z5175 u20 20) u84 84),Z525,Z525⟩,⟨(R Z1392 u92 92),Z6476,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2249,Z7728,Z2249,Z2249⟩,Z3447⟩,⟨⟨(R u7 Z723 7),Z5379,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6739,Z1659,Z1659⟩,(R u80 Z2484 80),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R (R Z5810 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1955,Z6973,Z1955,Z1955⟩,Z2825⟩,⟨⟨(R u1 Z398 1),(R (R Z5073 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u84 84),Z6188,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2161 u46 46),Z7510,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3060 121)⟩,⟨⟨Z561,(R (R Z5207 u63 63) u127 127),Z561,Z561⟩,⟨Z1447,Z6576,Z1447,Z1447⟩,⟨Z2274,Z7793,Z2274,Z2274⟩,Z3524⟩,⟨⟨(R u80 Z794 80),(R (R Z5430 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1727 36),Z6794,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u114 Z2589 114),Z3824⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4912 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1089,Z5956,Z1089,Z1089⟩,⟨(R u7 Z1987 7),Z7044,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2885⟩,⟨⟨Z461,(R (R Z5095 u20 20) u84 84),Z461,Z461⟩,⟨(R u121 Z1279 121),Z6264,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z7608,Z2189,Z2189⟩,Z3318⟩,⟨⟨(R u45 Z606 45),Z5265,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u62 Z1509 62),Z6640,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z7833,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R u80 Z810 80),(R (R Z5507 u63 63) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6848,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2634,Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4947,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z6028,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z7223,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2936 57)⟩,⟨⟨Z487,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),Z487,Z487⟩,⟨Z1352,Z6400,Z1352,Z1352⟩,⟨Z2226,Z7678,Z2226,Z2226⟩,Z3373⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5326 u63 63) u127 127),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1582,Z6704,Z1582,Z1582⟩,(R u45 Z2412 45),Z3689⟩,⟨⟨Z859,Z5610,Z859,Z859⟩,⟨(R u36 Z1830 36),Z6869,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2661,(R (R Z4752 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4759 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z897 114),Z5636,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1835 36),Z6878,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2666⟩,⟨⟨(R u71 Z320 71),Z4953,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z6048,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z7262,Z2044,Z2044⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z492,(R (R Z5146 u20 20) u84 84),Z492,Z492⟩,⟨Z1378,Z6424,Z1378,Z1378⟩,⟨Z2238,Z7686,Z2238,Z2238⟩,Z3386⟩,⟨⟨Z685,Z5337,Z685,Z685⟩,⟨(R Z1602 u127 127),Z6715,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2449 u109 109),Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5758,Z961,Z961⟩,⟨Z1924,Z6897,Z1924,Z1924⟩,(R u53 Z2738 53)⟩,⟨⟨(R u71 Z363 71),(R (R Z5057 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z6124,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z7367,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u28 Z1400 28),Z6500,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2254,Z7771,Z2254,Z2254⟩,Z3488⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5402 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1694 65),Z6755,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u80 Z2493 80),Z3761⟩⟩,⟨⟨⟨Z141,Z4874,Z141,Z141⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5851 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1965,Z6983,Z1965,Z1965⟩,Z2857⟩,⟨⟨(R u65 Z424 65),(R (R Z5079 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6212,Z1235,Z1235⟩,⟨Z2167,Z7557,Z2167,Z2167⟩,Z3105⟩,⟨⟨Z576,Z5222,Z576,Z576⟩,⟨(R Z1472 u61 61),Z6596,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2287,Z7804,Z2287,Z2287⟩,Z3550⟩,⟨⟨(R u80 Z799 80),Z5457,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1756,Z6813,Z1756,Z1756⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3831⟩⟩,⟨⟨⟨Z288,Z4921,Z288,Z288⟩,⟨Z1108,Z5980,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z7147,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2910⟩,⟨⟨Z473,(R (R Z5102 u20 20) u84 84),Z473,Z473⟩,⟨Z1313,Z6284,Z1313,Z1313⟩,⟨Z2210,Z7624,Z2210,Z2210⟩,Z3325⟩,⟨⟨Z628,(R (R Z5276 u63 63) u127 127),Z628,Z628⟩,⟨(R u62 Z1518 62),Z6660,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2390 126),Z7844,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615⟩,⟨⟨(R u1 Z825 1),Z5544,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1819 36),Z6856,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2646,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4766 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z909 114),(R (R Z5652 u63 63) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1839 36),Z6882,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u36 Z2683 36)⟩,⟨⟨(R u71 Z331 71),Z4976,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z6068,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z7267,Z2059,Z2059⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z514 u3 3),(R (R Z5152 u20 20) u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1385,Z6440,Z1385,Z1385⟩,⟨Z2242,Z7707,Z2242,Z2242⟩,Z3422⟩,⟨⟨Z696,Z5342,Z696,Z696⟩,⟨Z1606,Z6720,Z1606,Z1606⟩,(R (R Z2453 u109 109) u127 127),Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4837 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5773 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1937,Z6909,Z1937,Z1937⟩,(R (R u53 Z2744 53) u61 61)⟩,⟨⟨(R u71 Z367 71),(R (R Z5062 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,Z6148,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z7380,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z546,Z5194,Z546,Z546⟩,⟨(R u28 Z1407 28),Z6513,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2258,Z7778,Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R (R Z5416 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6760,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z3801⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z4888 u63 63) u127 127),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1077,(R (R Z5872 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1974 u118 118),Z7005,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z5086 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6228,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z7599,Z2177,Z2177⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u80 Z583 80),Z5232,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1495 u94 94),Z6612,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2292 u100 100),Z7813,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3581⟩,⟨⟨(R u80 Z803 80),Z5466,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,Z2613,Z3858⟩⟩,⟨⟨⟨Z293,Z4934,Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z6000,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z7167,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨Z480,(R (R Z5116 u20 20) u84 84),Z480,Z480⟩,⟨(R (R Z1339 u94 94) u122 122),Z6356,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2219,Z7634,Z2219,Z2219⟩,Z3341⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5310,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1554,Z6676,Z1554,Z1554⟩,⟨(R Z2396 u109 109),Z7849,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3645⟩,⟨⟨(R u65 Z845 65),(R (R Z5580 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),Z6860,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2652,(R (R Z4733 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5735,Z932,Z932⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6888,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u114 Z2703 114)⟩,⟨⟨(R u7 Z335 7),Z5016,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6084,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z7276,Z2076,Z2076⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z519 u3 3),(R (R Z5162 u20 20) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1389 u92 92),Z6464,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,Z7723,Z2246,Z2246⟩,Z3430⟩,⟨⟨(R u7 Z719 7),Z5371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6726,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4857,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,Z5799,Z1034,Z1034⟩,⟨Z1951,Z6950,Z1951,Z1951⟩,(R u62 Z2786 62)⟩,⟨⟨Z387,(R (R Z5070 u20 20) u84 84),Z387,Z387⟩,⟨Z1224,Z6172,Z1224,Z1224⟩,⟨Z2151,Z7396,Z2151,Z2151⟩,(R u121 Z3048 121)⟩,⟨⟨Z555,Z5203,Z555,Z555⟩,⟨(R u28 Z1417 28),Z6528,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2269,Z7787,Z2269,Z2269⟩,Z3519⟩,⟨⟨(R u80 Z788 80),Z5422,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,Z6767,Z1712,Z1712⟩,(R u121 (R u114 Z2542 114) 121),Z3808⟩⟩,⟨⟨⟨Z259,(R (R Z4906 u20 20) u84 84),Z259,Z259⟩,⟨Z1082,Z5910,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z7029,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2878⟩,⟨⟨Z453,(R (R Z5091 u20 20) u84 84),Z453,Z453⟩,⟨(R u121 Z1274 121),Z6248,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2186 u122 122),Z7604,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z596 u92 92),Z5258,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1499,Z6628,Z1499,Z1499⟩,⟨(R u45 Z2308 45),Z7827,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3589⟩,⟨⟨(R u80 Z807 80),(R (R Z5480 u63 63) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1803,Z6832,Z1803,Z1803⟩,Z2626,Z3862⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4939,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1132 7),Z6016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z7215,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z484,(R (R Z5122 u20 20) u84 84),Z484,Z484⟩,⟨(R u28 Z1347 28),Z6376,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,Z7659,Z2223,Z2223⟩,Z3355⟩,⟨⟨Z657,Z5316,Z657,Z657⟩,⟨(R Z1579 u63 63),Z6692,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u45 Z2405 45),Z3658⟩,⟨⟨(R u65 Z853 65),Z5606,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),Z6866,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2658,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4798 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5750,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6893,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u7 Z341 7),(R (R Z5041 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,Z6104,Z1177,Z1177⟩,⟨(R Z2081 u100 100),Z7287,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z529,(R (R Z5176 u20 20) u84 84),Z529,Z529⟩,⟨Z1393,Z6480,Z1393,Z1393⟩,⟨(R u36 Z2250 36),Z7729,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3452⟩,⟨⟨(R u7 Z725 7),Z5380,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z6743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2485,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,(R (R Z5815 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1957,Z6974,Z1957,Z1957⟩,(R u53 Z2826 53)⟩,⟨⟨(R u65 Z415 65),(R (R Z5074 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),Z6192,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2162 u46 46),Z7513,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u28 Z562 28),Z5211,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1450,Z6580,Z1450,Z1450⟩,⟨Z2278,Z7796,Z2278,Z2278⟩,Z3531⟩,⟨⟨(R u80 Z795 80),Z5432,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1743,Z6795,Z1743,Z1743⟩,(R u114 Z2590 114),Z3826⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4916 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1098,Z5960,Z1098,Z1098⟩,⟨(R u7 Z1990 7),Z7046,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2888⟩,⟨⟨Z467,(R (R Z5097 u20 20) u84 84),Z467,Z467⟩,⟨(R u121 Z1280 121),Z6268,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z7613,Z2194,Z2194⟩,Z3319⟩,⟨⟨(R u45 Z609 45),Z5266,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u62 Z1510 62),Z6644,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z7834,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z811,(R (R Z5508 u63 63) u127 127),Z811,Z811⟩,⟨(R (R Z1814 u67 67) u100 100),Z6849,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2642,Z3873⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4949,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,Z7226,Z2024,Z2024⟩,(R u57 Z2939 57)⟩,⟨⟨Z488,(R (R Z5139 u20 20) u84 84),Z488,Z488⟩,⟨Z1353,Z6404,Z1353,Z1353⟩,⟨Z2230,Z7679,Z2230,Z2230⟩,Z3375⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5329,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1584,Z6708,Z1584,Z1584⟩,(R Z2426 u63 63),Z3696⟩,⟨⟨Z864,Z5615,Z864,Z864⟩,⟨(R u36 Z1831 36),Z6870,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2662,(R (R Z4753 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35552 ok35552)
