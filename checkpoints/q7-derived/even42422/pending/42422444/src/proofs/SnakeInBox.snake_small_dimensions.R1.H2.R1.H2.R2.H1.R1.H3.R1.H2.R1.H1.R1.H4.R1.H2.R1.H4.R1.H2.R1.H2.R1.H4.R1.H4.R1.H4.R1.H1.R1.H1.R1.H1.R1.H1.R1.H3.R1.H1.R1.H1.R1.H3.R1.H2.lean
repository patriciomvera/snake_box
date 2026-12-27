import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37561 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 6125012668180596998164) (lf 155653)) (node (lf 125355869642914) (lf 1144024265575612488) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 1117015860944044072) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 747674512212148236) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3490145) (lf 828753600967917590) (lf 1155085)) (node (lf 1433647) (lf 16643981336) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 12482871354) (lf 7449747535) (lf 7449747535)) (node (lf 15973761194) (lf 909804099670196236) (lf 15973761194) (lf 15973761194))) (node (node (lf 14161240211) (lf 123154362794008) (lf 909815092638990368) (lf 14161240211)) (node (lf 105015642742935) (lf 1026915279751708700) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376071191) (lf 8412616117599299239990) (lf 6376071191) (lf 6376071191)) (node (lf 991351) (lf 891802895300214820) (lf 991351) (lf 991351))) (node (node (lf 6375612447) (lf 622599) (lf 999900284157935664) (lf 6375612447)) (node (lf 140200551833759) (lf 11543085096) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869901) (lf 9371927884122838220872) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 122054918340702) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3547567) (lf 720657311219318804) (lf 1597575)) (node (lf 1035927981061849222) (lf 1144040758250029158) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 126455380754476) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304034852) (lf 134700510019610) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647199) (lf 3342697) (lf 7969885235038023893014) (lf 647199)) (node (lf 12819226795) (lf 981894675969933336) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 139650862661696) (lf 16040845519) (lf 16040845519)) (node (lf 1958095) (lf 936830095480979476) (lf 1958095) (lf 1958095))) (node (node (lf 3691192343) (lf 109960223064092) (lf 7969786163542802956324) (lf 3691192343)) (node (lf 1531963) (lf 864791188308672540) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 900822185156345914) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 101166479376426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966841503) (lf 15435874315) (lf 972885284000301124) (lf 14966841503)) (node (lf 106115691389105) (lf 14630469672) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 1144030862041055308) (lf 6510338079) (lf 6510338079)) (node (lf 3490073) (lf 8191020978444014092300) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 7969786154746709934100) (lf 10000343173)) (node (lf 11745468587) (lf 136347495137304) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 8043681230626878980140) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526567) (lf 1071947979034574886) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 3473785) (lf 7010510430214329516058) (lf 1695919)) (node (lf 11879686289) (lf 1035944469373550616) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 119860995244116) (lf 14027399313) (lf 14027399313)) (node (lf 974965) (lf 972859992011636758) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 102263909990440) (lf 882795693897973796) (lf 1269787)) (node (lf 855787295844155546) (lf 1035933474257109020) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904298930389) (lf 900825483691229248) (lf 136904298930389) (lf 136904298930389)) (node (lf 1711434936395595868) (lf 111063023550538) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 87046201075363972919787536) (lf 1035927978913873974) (lf 972881980096708670) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1144016568389681192) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 9371972926716181774420) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7231844329804901122060) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3473749) (lf 7969930269934786052116) (lf 1630343)) (node (lf 11068532857727317475340) (lf 900814488306286616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698537163) (lf 9371972904725949218860) (lf 14698537163) (lf 14698537163)) (node (lf 66527500754985) (lf 134704133898320) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 3506559) (lf 7969732118148251156512) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 105557411561500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 136354743648356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 747685508200841248) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 11543085067) (lf 972878685722574886) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 981901273039798300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610379350219) (lf 9371972915721065496640) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204243140798) (lf 999906878543347780) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6644129827) (lf 1026926277217255488) (lf 6644129827) (lf 6644129827)) (node (lf 97926681079912863791333380) (lf 116553870311464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 134700107628564) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326251) (lf 7674728317161321299980) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548875) (lf 3211583) (lf 7231817312605183361044) (lf 548875)) (node (lf 125355869642884) (lf 1035944471588290644) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 1117019159478976552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 999876090942701580) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 7674593214670058078230) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 900819985864507416) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 125356808634426) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 76974941601804) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190542357) (lf 126452897726488) (lf 8191327234213792120864) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 12482723868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5570617367) (lf 1116992771199696950) (lf 5570617367) (lf 5570617367)) (node (lf 8523800631) (lf 90169081135140) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112407) (lf 14227767307) (lf 882802290967740464) (lf 4228112407)) (node (lf 9371810785588751483038) (lf 954857684640038952) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510321693) (lf 9371954905720602493000) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 5903624713299868942348) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3260741) (lf 828752501322055700) (lf 1335443)) (node (lf 57727112241189) (lf 2684583960) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 8412535047308448284716) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099004218327990436) (lf 936836691275677728) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187975) (lf 3285391) (lf 8781623039076013375510) (lf 1187975)) (node (lf 16040583343) (lf 1117002666804314136) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718415) (lf 693636815114158102) (lf 17114718415) (lf 17114718415))) (node (node (lf 86871553228934) (lf 125351036682251) (lf 891813892295540772) (lf 86871553228934)) (node (lf 11585104751532957843482) (lf 1026920777309929500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973286937) (lf 8412616119798322495546) (lf 5973286937) (lf 5973286937)) (node (lf 136905775325369) (lf 909820592344612906) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 35736342749213) (lf 16644137080) (lf 108864000032838) (lf 35736342749213)) (node (lf 106115557171361) (lf 16643981352) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862875) (lf 1035953265466703948) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 7969669056758351577100) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 936849887495585812) (lf 11074117765)) (node (lf 12550791339) (lf 100059182333976) (lf 12550791339) (lf 12550791339)) (node (lf 119311039013001) (lf 981879282807177260) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407143297191) (lf 134704134553680) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3219847) (lf 936849887898239002) (lf 3288473613)) (node (lf 3959873587) (lf 1117012562409111576) (lf 3959873587) (lf 3959873587)) (node (lf 696403) (lf 136353669906516) (lf 696403) (lf 696403)) (node (lf 974899) (lf 720660611901685786) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 109960491499560) (lf 936838889426518052) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 981894675969933340) (lf 12685107373) (lf 12685107373)) (node (lf 123159866671304) (lf 8412616123096857378880) (lf 123159866671304) (lf 123159866671304)) (node (lf 16376365244) (lf 12349145192) (lf 16376365244) (lf 16376365244))) (node (node (lf 105563922088080) (lf 1144014369366392843) (lf 972885278631592004) (lf 105563922088080)) (node (lf 15235326147) (lf 1026926274868150312) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 9150593986731289870426) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 6493992581253686394892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 109960357789828) (lf 3424599) (lf 7010456384819777716246) (lf 109960357789828)) (node (lf 97318390292621) (lf 1116987273641295896) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 105565330604086) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731139051561) (lf 666609719791747084) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1204243) (lf 9060024344) (lf 891813892027105312) (lf 1204243)) (node (lf 105015777091763) (lf 119852807553052) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510599237843) (lf 139654620758136) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 882793497022201888) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1116987274916986924) (lf 7305766428382346068006) (lf 18143888187405)) (node (lf 140200686117051) (lf 1144030862041055260) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245066955) (lf 1117002666804346952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 972886380290703430) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 1116998269764829248) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 136347495530536) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976714764496) (lf 104462732402750) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 8191246158425383026700) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326271) (lf 6051252713483388846100) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1035951068658057312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927851487757353094) (lf 102266124582956) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930430971973) (lf 1103500665894404116) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 79174300680324) (lf 3539301) (lf 972878684648833046) (lf 79174300680324)) (node (lf 4228243495) (lf 900822184887795736) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 109964048269376) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291535) (lf 738671711876317204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981046450943836164) (lf 139647305891864) (lf 7969741127546529169444) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 14227767324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856315781190) (lf 9371954895824997842998) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 17114800375) (lf 855775197792813094) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829783) (lf 15033171975) (lf 8191327243009885143088) (lf 10805829783)) (node (lf 35738356162593) (lf 1116987273641295912) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 9150620998433449492552) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 6493920523659648335884) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3227975) (lf 7674584206371291693076) (lf 1089541)) (node (lf 1333122667058085924) (lf 102258473926680) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 99135754527527676485877828) (lf 8412553061706957799468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029942616103) (lf 134700912672800) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 3359091) (lf 7231844337501482516506) (lf 1302667)) (node (lf 35737416572945) (lf 123151745384472) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502292496) (lf 139651399532616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114718415) (lf 765694409152217110) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143619768341) (lf 327687) (lf 101166076461092) (lf 18143619768341)) (node (lf 103916399648923) (lf 864793387331960860) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332377) (lf 1116994970222952506) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521802424) (lf 855780695350951984) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53328528777241) (lf 837769590141796363) (lf 114361558171728) (lf 53328528777241)) (node (lf 869299194305118368) (lf 100060658843688) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140202699612367) (lf 1144050653250650188) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 7010456379322219577356) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 7453367392674450538516) (lf 13221798021)) (node (lf 26941055131685) (lf 5100601368) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 8043735273822407524396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1071983720075411622) (lf 16443179112) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219409) (lf 3441021) (lf 8191210137324945391642) (lf 5436219409)) (node (lf 12282388643) (lf 1117015860944044056) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 126458467762266) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 882790198487318554) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 125353654517800) (lf 8781650068370359042084) (lf 120409073901723)) (node (lf 35738356244535) (lf 1117002666804314140) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454554312) (lf 1116998268757835840) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544902529118) (lf 936853185225162814) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1008911880453079184) (lf 102259682131979) (lf 8781650087062056714310) (lf 1008911880453079184)) (node (lf 14161633475) (lf 109956263641128) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 8486529217773582450784) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326247) (lf 828753600296828940) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106507) (lf 3391835) (lf 7969714098252183502870) (lf 106507)) (node (lf 103915728511141) (lf 12885426200) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 119858981978166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 738667313829806092) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 196619) (lf 101165808025632) (lf 10134659219)) (node (lf 105015777091735) (lf 136347495235612) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 8412553067204515938358) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 999887087334047776) (lf 958565) (lf 958565))) (node (node (lf 10478164982626875818004) (lf 12483354682) (lf 8191327237512327004198) (lf 10478164982626875818004)) (node (lf 140200686117039) (lf 1026943867054456860) (lf 140200686117039) (lf 140200686117039)) (node (lf 999920078253867210) (lf 8412670170690432434248) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 936859782294929482) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 954873081494143048) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 1035944469373550632) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013430876934635680) (lf 16442785896) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326257) (lf 5682272796012252938260) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 7231844334202947633172) (lf 1335429)) (node (lf 127005875298467) (lf 1144039658134208523) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 116559775957036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076773038304280644) (lf 134702523662358) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 385041) (lf 3178857) (lf 8191210135125922136086) (lf 385041)) (node (lf 11879702695) (lf 1035933474257109016) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 123158187999296) (lf 14966972619) (lf 14966972619)) (node (lf 13503584176538181550126) (lf 855765302188163092) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14228299922) (lf 229387) (lf 828759099465662500) (lf 14228299922)) (node (lf 136352328261814) (lf 15435874332) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 7822284280641524072506) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 999890385868931110) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095707) (lf 15301927012) (lf 972881985465417790) (lf 12819095707)) (node (lf 1441187619047604256) (lf 12885426216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826911) (lf 1008922871206674508) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 828753600833699860) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 119852807454744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 8412580083304722071596) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214782563847118798886) (lf 134702523793446) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 3375481) (lf 720660609754202138) (lf 1433735)) (node (lf 11215908654132681310224) (lf 139646433067032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 15301640268) (lf 14027448521) (lf 14027448521)) (node (lf 1949872) (lf 882787999464062998) (lf 1949872) (lf 1949872))) (node (node (lf 10330573015638421454868) (lf 100064618266664) (lf 7969849213937586257956) (lf 10330573015638421454868)) (node (lf 105015911211163) (lf 1026922976333217820) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 9150593969139103825978) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 999895883427070000) (lf 1007675) (lf 1007675))) (node (node (lf 53330676293657) (lf 100060658843659) (lf 122058139566174) (lf 53330676293657)) (node (lf 1597507) (lf 900822184887795752) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479582) (lf 9150593983432754987092) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522845) (lf 7969687071156861091852) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3342673) (lf 7674737328758622568468) (lf 581639)) (node (lf 59926403915789) (lf 126450682626072) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 8412697176895033917484) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 134703328591940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940557) (lf 3359103) (lf 828752502127362080) (lf 14026940557)) (node (lf 837769598262853778) (lf 1144040757645852696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 126458870415456) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 972862191034892314) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621706) (lf 139647037456424) (lf 882806693175001126) (lf 981886983952621706)) (node (lf 69823216705591) (lf 123151745384476) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961290) (lf 8412724209487914467392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388927) (lf 891820487486259268) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2885984291) (lf 1035930178205564986) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1026930672914726952) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212065) (lf 9372063005305799114848) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 972878683977744396) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1155211) (lf 3318163) (lf 7231862349700968775702) (lf 1155211)) (node (lf 792728653582860428) (lf 14630469656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 136351656640566) (lf 1695823) (lf 1695823)) (node (lf 16040878251) (lf 101164466110476) (lf 16040878251) (lf 16040878251))) (node (node (lf 10403111059) (lf 9060319256) (lf 882793494874718240) (lf 10403111059)) (node (lf 135802102669463) (lf 864785690750451740) (lf 135802102669463) (lf 135802102669463)) (node (lf 9002984002601856041108) (lf 900819986133090358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 792723703497883684) (lf 2007253) (lf 2007253))) (node (node (lf 1302559) (lf 12885426187) (lf 101166479114282) (lf 1302559)) (node (lf 140200551866551) (lf 1035953265466703900) (lf 140200551866551) (lf 140200551866551)) (node (lf 999919527894007962) (lf 8265123239698251857992) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 999913475613114448) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 1008916276754251848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1035947767908483112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 666609718919331852) (lf 1876195) (lf 1876195)) (node (lf 3473719) (lf 6493929535256949604372) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 6493947549655459119124) (lf 286725)) (node (lf 1026915284114751620) (lf 1144024264971190283) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528771) (lf 1035953265466703912) (lf 4899528771) (lf 4899528771)) (node (lf 15504007331) (lf 134702523580428) (lf 15504007331) (lf 15504007331))) (node (node (lf 24740957921293) (lf 3514795) (lf 7010510428015306260502) (lf 24740957921293)) (node (lf 3288719403) (lf 17046683672) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 116560715481146) (lf 5302214727) (lf 5302214727)) (node (lf 15973564586) (lf 936825697434468364) (lf 15973564586) (lf 15973564586))) (node (node (lf 7748434236364146507923) (lf 123154631229464) (lf 7969930276531855818784) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1035922479140667420) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973270551) (lf 8486403093894271664182) (lf 5973270551) (lf 5973270551)) (node (lf 8121147447) (lf 936838891574001700) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 622603) (lf 101166881767472) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 819749693805658152) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241869853) (lf 8412724213885960978504) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 130851011412072) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3178821) (lf 6125057704176870785044) (lf 1204363)) (node (lf 1035927981531652230) (lf 1144040758518464614) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852103) (lf 136350985551916) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 747685507328426016) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 3162479) (lf 891795196571336726) (lf 647215)) (node (lf 16040452267) (lf 1008916274136809496) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 13422395464) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 972858892500008980) (lf 1958063) (lf 1958063))) (node (node (lf 84022336846697872777953286) (lf 5100503051) (lf 792723701350400036) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 900819985864507420) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 7822320309438543102010) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264583272) (lf 855777396816068650) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8191210140627843104918) (lf 15436177510) (lf 999906881764573252) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 15033172008) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523604059) (lf 1026940568519524428) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 666609717644263436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 855785094202769428) (lf 11074084997)) (node (lf 102815948431523) (lf 139646432673816) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013061) (lf 8486403088396713525292) (lf 119311039013061) (lf 119311039013061)) (node (lf 127008828350631) (lf 134703329247300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 3506553) (lf 7969741122048971030554) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 1117009263874179096) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 123159530176596) (lf 15101206673) (lf 15101206673)) (node (lf 1007735) (lf 999881589775908886) (lf 1007735) (lf 1007735))) (node (node (lf 50031738724379) (lf 105562176487464) (lf 7674737337554715590692) (lf 50031738724379)) (node (lf 846779546229620890) (lf 1144019866924613660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762026697) (lf 7822320312737077985344) (lf 136903762026697) (lf 136903762026697)) (node (lf 2007261) (lf 114361558433872) (lf 2007261) (lf 2007261))) (node (node (lf 87046201075363972785569808) (lf 1035927979182309430) (lf 909834883848290372) (lf 87046201075363972785569808)) (node (lf 13356277955) (lf 900825483422728232) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 9371981933915436531796) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293473) (lf 7305631306099873546252) (lf 3293473) (lf 3293473)))) (node (node (node (lf 79174032212100) (lf 3490133) (lf 936830093333495828) (lf 79174032212100)) (node (lf 11068532859376786243596) (lf 94563100622872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698504387) (lf 9371981911925203976236) (lf 14698504387) (lf 14698504387)) (node (lf 57731273269289) (lf 1103503968992739416) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14027071633) (lf 3539327) (lf 8191093047033168429088) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 109955994943516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974708232082422267924) (lf 139653278580836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 792721504474628128) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521691) (lf 900814488306286603) (lf 999900283486847014) (lf 51129505521691)) (node (lf 106115691405495) (lf 1008922871206674460) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350171) (lf 954873077803089992) (lf 122610379350171) (lf 122610379350171)) (node (lf 140203706269886) (lf 107761267179588) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 11208532131) (lf 1026926277485690944) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 123151745384488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 134700241846294) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 882782499758440460) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3244351) (lf 7305604288900155785236) (lf 286739)) (node (lf 30239321546787) (lf 1117012563684425818) (lf 30239321546787) (lf 30239321546787)) (node (lf 113812943986883) (lf 1144040757645852712) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930430972003) (lf 720657312494387220) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 7969741119849947774998) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1026920777309929496) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 126456320278586) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 675621317093015572) (lf 7315693613) (lf 7315693613))) (node (node (lf 46730922074117) (lf 126453166161944) (lf 972865487422292000) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 12885426204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6375923735) (lf 1144014369366573110) (lf 6375923735) (lf 6375923735)) (node (lf 974951) (lf 765703205245239334) (lf 974951) (lf 974951))) (node (node (lf 6375596055) (lf 14228217940) (lf 7674737344151785357360) (lf 6375596055)) (node (lf 9371810785588483047582) (lf 1008900880973791272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6241820749) (lf 8486529204579442917448) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3342661) (lf 7010501419716539875348) (lf 1597587)) (node (lf 57727649128487) (lf 94560953008152) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 9150404810258172526636) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155788124324) (lf 1103500666699710496) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1302673) (lf 3309935) (lf 6051252716781923729434) (lf 1302673)) (node (lf 1450033) (lf 1144024264971190296) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292552) (lf 125357748158536) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17114718383) (lf 720658412878430230) (lf 17114718383) (lf 17114718383))) (node (node (lf 100065692762246) (lf 136347495137287) (lf 936849888569327652) (lf 100065692762246)) (node (lf 11585104749883086422042) (lf 1035927976698888220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120901657) (lf 8486403096093294919738) (lf 8120901657) (lf 8120901657)) (node (lf 136905708437720) (lf 972870987127914538) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 35736342749209) (lf 17046757502) (lf 1071965575314260038) (lf 35736342749209)) (node (lf 106115557105825) (lf 17046683688) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195679) (lf 1117018059967332428) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 6051225687487578062860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 972878684514615316) (lf 13221601413)) (node (lf 12550758563) (lf 102258474024984) (lf 12550758563) (lf 12550758563)) (node (lf 972891882211819716) (lf 1008900880974053420) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805189808295) (lf 134704671424600) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3375485) (lf 972878684917268506) (lf 5435957261)) (node (lf 3959840803) (lf 1144034160575987736) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 139652204838996) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 747682209665957914) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 123154362794024) (lf 8191327236412815376420) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 1008916274136809500) (lf 12953559213) (lf 12953559213)) (node (lf 136354476007636) (lf 8486403099391829803072) (lf 136354476007636) (lf 136354476007636)) (node (lf 2089087) (lf 882809989696618558) (lf 2089087) (lf 2089087))) (node (node (lf 123156108132496) (lf 864793392365174842) (lf 999906876395864132) (lf 123156108132496)) (node (lf 13624729795) (lf 1035933474257109032) (lf 13624729795) (lf 13624729795)) (node (lf 106389051217826615441096736) (lf 8486529214475047567450) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227943) (lf 828752500785184780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109960827576454) (lf 3490135) (lf 8191048005539336503318) (lf 109960827576454)) (node (lf 103915460059301) (lf 1144008871808172056) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 109963377180726) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 675616919046504460) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 9328459800) (lf 936849888300892192) (lf 1543675923)) (node (lf 101717107957927) (lf 123151745089564) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 7379535399074901999670) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 891800696276959264) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521677) (lf 12214919222) (lf 855775195645329446) (lf 51129505521677)) (node (lf 106115691372719) (lf 1008926169741606940) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 1144024264971223112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 999907978054975558) (lf 3260675) (lf 3260675))) (node (node (lf 11476983971) (lf 1144019867529101376) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 139646433067048) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 134703463071814) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 891789699013197836) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 6125039689778361270292) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1117015860944044043) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930430971941) (lf 972858891627593748) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 774698310208405636) (lf 3359079) (lf 999900282413105174) (lf 774698310208405636)) (node (lf 7449468967) (lf 1144016568389681176) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 12885524544) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 747678911131074580) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981046451145187332) (lf 9328459804) (lf 8191102056431446442020) (lf 10182981046451145187332)) (node (lf 136902151184567) (lf 14630469660) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856315781142) (lf 9371972910223507357750) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 16712130791) (lf 891803994811842598) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 15033491552) (lf 972874283515314224) (lf 12819112095)) (node (lf 175926223028272) (lf 1144008871808172072) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 9371981927318366765128) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 828743704692031500) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7969732111551181389844) (lf 1409392645)) (node (lf 1333122667527872548) (lf 109955994845208) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 12101460473106039095364) (lf 9371783753541599313964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 57731273252903) (lf 134702523777060) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433739) (lf 3391859) (lf 7305631313796454940698) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 125351037075480) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 14227767372) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718383) (lf 792716006916489238) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945346069) (lf 1105960) (lf 1071957877390688292) (lf 48929945346069)) (node (lf 103916399583387) (lf 900822184887795740) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 1144016568389828666) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905573990584) (lf 891809492369981488) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 35736342732817) (lf 837769595577647158) (lf 999917876880851032) (lf 35736342732817)) (node (lf 869299194305052832) (lf 954863182198259752) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140202699612319) (lf 9371927890719907987540) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 7231817308207136849932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3244369) (lf 7674728321559367811092) (lf 1105927)) (node (lf 26941055131661) (lf 116553870016536) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819656) (lf 8265096202707324796972) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108012517094375590) (lf 12349038696) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9731940489) (lf 3473789) (lf 855768598575562778) (lf 9731940489)) (node (lf 12282388627) (lf 1144037459110920216) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 136354072559706) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 891797397742075930) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 126453166161960) (lf 828755801064947750) (lf 120409073868947)) (node (lf 69823350956091) (lf 1144024264971190300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 1144019866924712000) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 972881982244192318) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123158188531856) (lf 981886979388424203) (lf 8191291228506517274698) (lf 123158188531856)) (node (lf 15235375299) (lf 954873077803057192) (lf 15235375299) (lf 15235375299)) (node (lf 12986944727638820388896) (lf 9150612004428334268512) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375401) (lf 828755799320117260) (lf 3375401) (lf 3375401)))) (node (node (node (lf 221195) (lf 3440987) (lf 720658410730946582) (lf 221195)) (node (lf 97318390243469) (lf 13422362648) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 123157516910646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757367775272) (lf 747674513084563468) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403094675) (lf 1138712) (lf 7305793446681575456800) (lf 10403094675)) (node (lf 135802505339063) (lf 139646432772124) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 7379562420672666271798) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 87970057879584) (lf 958549) (lf 958549))) (node (node (lf 10478164982626875817996) (lf 12482723851) (lf 999890383721447462) (lf 10478164982626875817996)) (node (lf 140200686117023) (lf 1035951066443415580) (lf 140200686117023) (lf 140200686117023)) (node (lf 999920078253867162) (lf 8486457146985404858440) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 999910177078231114) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 981894675969933319) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1117009263874179112) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 9127813224) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 5903633724897170210836) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 7305631310497920057364) (lf 1597573)) (node (lf 127005875364007) (lf 1144039659006836836) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 119858310889516) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 101165137092630) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647185) (lf 3211625) (lf 855766399552307222) (lf 647185)) (node (lf 12819243183) (lf 1144019866924613656) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 125357211287616) (lf 16040714443) (lf 16040714443)) (node (lf 13503584176538181550126) (lf 882786899952435220) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558232961156) (lf 1138716) (lf 7231916400593078714404) (lf 116558232961156)) (node (lf 16644513974) (lf 16643981340) (lf 16644513974) (lf 16644513974)) (node (lf 5973385289) (lf 8265006138411358617658) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 91268592762918) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 15301640203) (lf 999903583229689918) (lf 14966579355)) (node (lf 175926222913568) (lf 13422362664) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338139) (lf 1026937269984591948) (lf 6510338139) (lf 6510338139)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 6494019607249497178132) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 123151744991256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 9150449846254446313516) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214755541699262988326) (lf 855775196920397862) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695879) (lf 3408249) (lf 6493992588950267789338) (lf 1695879)) (node (lf 11879702701) (lf 981901273039798296) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 15435874380) (lf 15101206735) (lf 15101206735)) (node (lf 15973613744) (lf 891795198718820374) (lf 15973613744) (lf 15973613744))) (node (node (lf 1261056275853262868) (lf 100059182333963) (lf 8191210142822503530532) (lf 1261056275853262868)) (node (lf 102816351084699) (lf 1116994970222805020) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 9371954898024021098554) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007725) (lf 96766150901808) (lf 1007725) (lf 1007725))) (node (node (lf 87045020344130017658339344) (lf 1008906381149601846) (lf 130854232637544) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 1026922976333217832) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 9371954912317672259668) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178785) (lf 6051252709085342334988) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3375445) (lf 7969885233938512265236) (lf 1122439)) (node (lf 11068262641749675245580) (lf 139646432772120) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 8412724198492798189612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 999907976779907142) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715081) (lf 3383707) (lf 7010501426313609642016) (lf 10805715081)) (node (lf 1499191) (lf 1144050653250650136) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 136354475212896) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 999883788799164442) (lf 2007267) (lf 2007267))) (node (node (lf 981886983751221386) (lf 139646432772107) (lf 891813892429758502) (lf 981886983751221386)) (node (lf 69823216705583) (lf 125351037075484) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961242) (lf 8486511185782886891584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773386943) (lf 909834885995774020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2886000675) (lf 1144016568389681163) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1035937872303685672) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179345) (lf 9150621013826612281444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 101164465848332) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1269899) (lf 3375457) (lf 7969732112650693017622) (lf 1269899)) (node (lf 846773498580123788) (lf 15033171992) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 139650191573046) (lf 5436465227) (lf 5436465227)) (node (lf 16040681643) (lf 855760904141651980) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013723795) (lf 116557292929048) (lf 7674737335355692335136) (lf 12013723795)) (node (lf 105015642841255) (lf 900814488306286620) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 7822320307239519846454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 101166076723236) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 12886040640) (lf 972870984980430890) (lf 2214846491)) (node (lf 140200551866543) (lf 1117019159478976540) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810525) (lf 8412697192288196706376) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 114358336946256) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1035937874518523976) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1144034160575987752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 720652914045222924) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 7231799298206673846292) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 828747003763834900) (lf 155655)) (node (lf 125355399856260) (lf 123151745384459) (lf 125355399856260) (lf 125355399856260)) (node (lf 6912811079) (lf 1117018059967332392) (lf 6912811079) (lf 6912811079)) (node (lf 1859779) (lf 855760903269236748) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3539297) (lf 7231871356900223533078) (lf 42334217805837)) (node (lf 3288719399) (lf 837769590141796376) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 119859250413626) (lf 6375989323) (lf 6375989323)) (node (lf 15168258218) (lf 972854494453497868) (lf 15168258218) (lf 15168258218))) (node (node (lf 1220629) (lf 125353386082328) (lf 8191291205416773091360) (lf 1220629)) (node (lf 135801968320663) (lf 1116987273641295900) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376022087) (lf 9371846809433940754486) (lf 6376022087) (lf 6376022087)) (node (lf 8523800679) (lf 972867688593031204) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 1138764) (lf 7305793455477668479024) (lf 4228112411)) (node (lf 9371810785588751548590) (lf 900814488306286632) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6510321749) (lf 8486511190180933402696) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 5534689831825006821388) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6272631656766815633428) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144050653854679160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 139649520484396) (lf 57729796874311) (lf 57729796874311)) (node (lf 134155788370116) (lf 134702523744288) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81605370723245044590002182) (lf 3244399) (lf 8191327228716233981974) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1026930672914726936) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 116561655005256) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 999880490264281108) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488019) (lf 116553869918219) (lf 855785095276511268) (lf 100615985488019)) (node (lf 11585104751532957909034) (lf 954863182198259740) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288921) (lf 8043681238323460374586) (lf 6510288921) (lf 6510288921)) (node (lf 1693419988264583256) (lf 882798994580340778) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1318945) (lf 16644104312) (lf 107764488405060) (lf 1318945)) (node (lf 106115691323553) (lf 15301640232) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 1026943867054456908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 882806691967041556) (lf 13221568645)) (node (lf 11611234467) (lf 94560953106456) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 9371846803936382615596) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 3539321) (lf 7969786158045244817434) (lf 1187857)) (node (lf 864788446912544912) (lf 1144030862041055256) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 125358553464916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 82472499740694) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 105562444922920) (lf 8191246171619522560036) (lf 50031738740763)) (node (lf 855786745484361882) (lf 109956263641116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930377) (lf 8043681241621995257920) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007229) (lf 118759604944984) (lf 2007229) (lf 2007229))) (node (node (lf 123708011454623) (lf 1116992772206690358) (lf 7969930296323065118788) (lf 123708011454623)) (node (lf 13624713411) (lf 954868679756480552) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 9372062998708729348180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 7674566187574735667212) (lf 3326241) (lf 3326241)))) (node (node (node (lf 900799099506311300) (lf 3539285) (lf 972858890352525332) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1008900880973791256) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982089117834) (lf 9372062976718496792620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500738633) (lf 134704670769240) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 1105931) (lf 828753601639006240) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 5100601372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726246480931749908) (lf 136354877866086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 101165808287776) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 1026915279751708683) (lf 101166210678822) (lf 15944730714125)) (node (lf 106115691405487) (lf 1026937269984591900) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733439179) (lf 1008916274136842312) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 909835985507401798) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 1035933476472012864) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 125351037075496) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890896033) (lf 16443179144) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 7674737324360576057356) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3277119) (lf 7674539170375017906196) (lf 548883)) (node (lf 56628003282983) (lf 1026943869403299936) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007083520195) (lf 1144050653250650152) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139264581) (lf 1103472078591655956) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 95117487743109) (lf 3457381) (lf 747680008495218710) (lf 95117487743109)) (node (lf 4228243499) (lf 1144014369366392856) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 136351925076026) (lf 7449862223) (lf 7449862223)) (node (lf 7315497005) (lf 693635715602530324) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182728842672787832836) (lf 136348502523928) (lf 999887085186564128) (lf 10182728842672787832836)) (node (lf 9076626847213796245654) (lf 13422362652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986733079) (lf 9371900852629469298742) (lf 7986733079) (lf 7986733079)) (node (lf 7986798647) (lf 792724803009511462) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 14630469643) (lf 891809490222497840) (lf 6375858207)) (node (lf 9371806279240076607646) (lf 1026915279751708712) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820701) (lf 9150611991234194735176) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3162439) (lf 7231862348601457147924) (lf 1597603)) (node (lf 57727649128485) (lf 229400) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 9371765739143089799212) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 972865488697360416) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3342703) (lf 828750302701420570) (lf 1433745)) (node (lf 35737416622121) (lf 116553870311448) (lf 35737416622121) (lf 35737416622121)) (node (lf 101553310987325458780586000) (lf 126457259802696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 738672811387944982) (lf 17114718439) (lf 17114718439))) (node (node (lf 100066162565254) (lf 136348502523932) (lf 972878685588357156) (lf 100066162565254)) (node (lf 105016045559979) (lf 1116992771199516700) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287332425) (lf 9371846811632964010042) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437688) (lf 999892584892186666) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53330676293663) (lf 17046683659) (lf 111063023288394) (lf 53330676293663)) (node (lf 106115288670369) (lf 837769590141796392) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862863) (lf 1144039658134208588) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293467) (lf 6272586616372495335436) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 101165002719252) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 105557411561496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7969930299079227113608) (lf 1116987273641558060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1108016365720846534) (lf 134705074077790) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288604689) (lf 3391869) (lf 999900282681540634) (lf 3288604689)) (node (lf 3959840787) (lf 1026943867054456856) (lf 3959840787) (lf 3959840787)) (node (lf 745555) (lf 123159932829786) (lf 745555) (lf 745555)) (node (lf 1007699) (lf 101165405634586) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 123154631229480) (lf 972867686445547556) (lf 85232590957989897410068490)) (node (lf 105565801365676) (lf 1026930672914726940) (lf 105565801365676) (lf 105565801365676)) (node (lf 136354006204616) (lf 9371846814931498893376) (lf 136354006204616) (lf 136354006204616)) (node (lf 69826975096895) (lf 891817188951375934) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 123158188531870) (lf 900822184887795723) (lf 972886378143219782) (lf 123158188531870)) (node (lf 14161600707) (lf 1116998268757737512) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 9371981937213971415130) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260711) (lf 8191093036038052151308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109960827576452) (lf 3539287) (lf 828750302432985110) (lf 109960827576452)) (node (lf 95119232770189) (lf 12214255640) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 12214435894) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004680) (lf 693631317556019212) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1812111379) (lf 196615) (lf 972878685319921696) (lf 1812111379)) (node (lf 101717107957911) (lf 125351036780572) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 7822257256844736544822) (lf 121510599237829) (lf 121510599237829)) (node (lf 1108019663920054450) (lf 936836692550746144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 51129237020685) (lf 12214255627) (lf 7969876236634862157862) (lf 51129237020685)) (node (lf 106115691372703) (lf 1026940568519524380) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 8043735289215570313288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 108860778807366) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 109960491532360) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 1008922871206674472) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714698912) (lf 134704671031384) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 936825695286984716) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 828750302298767380) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1117015862219309152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139018789) (lf 134700107366420) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 94567664820362) (lf 3424615) (lf 101165136936982) (lf 94567664820362)) (node (lf 7449600047) (lf 900825483422728216) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 116561118134336) (lf 16040730831) (lf 16040730831)) (node (lf 1648378493358686254) (lf 792714907404861460) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10000416900) (lf 229383) (lf 747687705076613156) (lf 10000416900)) (node (lf 12886417590) (lf 15033171996) (lf 12886417590) (lf 12886417590)) (node (lf 12618104419557378146326) (lf 9371981917422762115126) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16712130743) (lf 936839991085629478) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 15033171979) (lf 882809992917844030) (lf 14966595743)) (node (lf 175926223028256) (lf 12214255656) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305045) (lf 9372062992111659581512) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 7010429357724455305228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 8191093040436098662420) (lf 2483134469)) (node (lf 1400875) (lf 5100503064) (lf 1400875) (lf 1400875)) (node (lf 12101532535098593321028) (lf 864785691555921964) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61029808136231) (lf 1103486373316771876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 3506547) (lf 7674566195271317061658) (lf 1695883)) (node (lf 11215841098488869093392) (lf 126450682920984) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 14630469708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040730801) (lf 101165137199126) (lf 16040730801) (lf 16040730801))) (node (node (lf 48930482233367) (lf 327691) (lf 7231979450987862016036) (lf 48930482233367)) (node (lf 105015911276715) (lf 954865381221548060) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972287513) (lf 9371900854828492554298) (lf 48933972287513) (lf 48933972287513)) (node (lf 1040507) (lf 936845488643768368) (lf 1040507) (lf 1040507))) (node (node (lf 53328528777233) (lf 864791193073483830) (lf 118759604682840) (lf 53328528777233)) (node (lf 869299194036617376) (lf 1035927976698888232) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144037465621479630) (lf 8412724220483030745172) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440925) (lf 7305604284502109274124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3260753) (lf 7969876226739257507860) (lf 188423)) (node (lf 24741897609229) (lf 123151745089560) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211803272) (lf 8412670155297269645356) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1108016365720617126) (lf 134706147819630) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805715085) (lf 3506557) (lf 882790196339834906) (lf 10805715085)) (node (lf 12550824099) (lf 1035953265466703896) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 139652607492186) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 909811796251590682) (lf 679987) (lf 679987))) (node (node (lf 837756402512576650) (lf 136348502523944) (lf 828759099599880230) (lf 837756402512576650)) (node (lf 35738356211759) (lf 116553870311452) (lf 35738356211759) (lf 35738356211759)) (node (lf 52233044189211) (lf 9150539929242110165056) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902398014) (lf 999903580008464446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1335331) (lf 1026922976333217803) (lf 972891875701358672) (lf 1335331)) (node (lf 1613893) (lf 981894675969933352) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 9371972933313251541088) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408169) (lf 828759097855049740) (lf 3408169) (lf 3408169)))) (node (node (node (lf 352267) (lf 3162463) (lf 6125057705276382412822) (lf 352267)) (node (lf 103915728511117) (lf 622616) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 125356540198966) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196222757233557544) (lf 765688911594078220) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12013707411) (lf 102258473893899) (lf 7674728328156437577760) (lf 12013707411)) (node (lf 101717107859607) (lf 11543085084) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 7822284278442500816950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 747687707224096804) (lf 2040053) (lf 2040053))) (node (node (lf 10478164980977407000588) (lf 12483387450) (lf 8781650069469870669862) (lf 10478164980977407000588)) (node (lf 105015911309487) (lf 1117015860944044060) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253801626) (lf 9150539933640156676168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 111059802062922) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 981894675969933323) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 1144030862041055272) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6913040483) (lf 666609718516678668) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 6051207677487115059220) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 7674566191972782178324) (lf 1204359)) (node (lf 819750800901554310) (lf 1117019160485757030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 123156845821996) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678058756990325784612) (lf 972859991139221526) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385035) (lf 3228009) (lf 7969876227838769135638) (lf 385035)) (node (lf 16040468655) (lf 109956263641112) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 126456722931776) (lf 14966972615) (lf 14966972615)) (node (lf 1958119) (lf 891794099207192596) (lf 1958119) (lf 1958119))) (node (node (lf 14228299908) (lf 102258473926667) (lf 7305703376888051138596) (lf 14228299908)) (node (lf 136352328261814) (lf 17046683676) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 8412580091001303466042) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371723958) (lf 1071947979906990118) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12819095703) (lf 15301959780) (lf 104465953521726) (lf 12819095703)) (node (lf 106115691421881) (lf 622632) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701915) (lf 1035944469373550668) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 7674512144379207122956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3490121) (lf 7969759133148945661972) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 125351036682264) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311039013063) (lf 900814488574951468) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214782563847118569510) (lf 891803993939427366) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433759) (lf 3424633) (lf 7969732114849716273178) (lf 1433759)) (node (lf 12953460911) (lf 1008922871206674456) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 16643981388) (lf 15101206729) (lf 15101206729)) (node (lf 15973613744) (lf 909809597228335126) (lf 15973613744) (lf 15973613744))) (node (node (lf 1261056276323049494) (lf 100064886702120) (lf 7305793448880598712356) (lf 1261056276323049494)) (node (lf 855787295844221098) (lf 1144016568389681180) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426767385) (lf 8486529196882861523002) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007709) (lf 104465953783870) (lf 1007709) (lf 1007709))) (node (node (lf 87046200935750735069642768) (lf 1008906378532012043) (lf 7969876249829001691198) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1035930175722176552) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621381278) (lf 8486529211176512684116) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211553) (lf 828750301761896460) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3391829) (lf 891794097059708948) (lf 1237127)) (node (lf 11068532859376786292772) (lf 11543085080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 9150593961442522431532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273498665) (lf 134703462809670) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456905) (lf 3408255) (lf 7231862355198526914592) (lf 11879456905)) (node (lf 34638307581975) (lf 94560953106460) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 139653010145376) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 84671522996250) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 139647305891880) (lf 909828290939273254) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 126450682920988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357895706) (lf 9371954901322555981888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271902) (lf 936856483760046148) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3422871587) (lf 1144016569262653498) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 1117002666804314152) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 9371981942711529554020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 7305766414088694906892) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1400971) (lf 3408225) (lf 8191093041535610290198) (lf 1400971)) (node (lf 846771849111306380) (lf 15301640216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 105565599039546) (lf 5436465223) (lf 5436465223)) (node (lf 15235375275) (lf 882782501905924108) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161207443) (lf 116557561364504) (lf 7969885240535582031904) (lf 14161207443)) (node (lf 105015642841239) (lf 94563100622876) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 8043681236124437119030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523817079) (lf 855774098281185316) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846487) (lf 13422878792) (lf 936849889374634032) (lf 2214846487)) (node (lf 140200551866527) (lf 1144040757645852700) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321755) (lf 8486484168583169130568) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 999917873659625560) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565637) (lf 1117002667811340360) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1026943867054456872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789603) (lf 720652914447876108) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286731) (lf 3162431) (lf 7010456383720266088468) (lf 286731)) (node (lf 1026915284114751620) (lf 126452897726540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912860231) (lf 1144039658134208552) (lf 6912860231) (lf 6912860231)) (node (lf 1859747) (lf 936825696159399948) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 7305658333195195957270) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 864791188308672536) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 123157785346106) (lf 7449731147) (lf 7449731147)) (node (lf 130857051963562) (lf 999876092217769996) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46730922074131) (lf 125351036649483) (lf 936836690403262496) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 12214255644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376022039) (lf 1026920777310109750) (lf 6376022039) (lf 6376022039)) (node (lf 1040503) (lf 999889286357303332) (lf 1040503) (lf 1040503))) (node (node (lf 6375596059) (lf 14228185172) (lf 7674728336952530599984) (lf 6375596059)) (node (lf 9371810785588751548574) (lf 94563100622888) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 9150593976835685220424) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3227973) (lf 6493992585651732906004) (lf 1597579)) (node (lf 26940786663461) (lf 1144050654123114616) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745223) (lf 819749695282135084) (lf 57730333745223) (lf 57730333745223)) (node (lf 134155788370084) (lf 101165808181280) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1187979) (lf 3260783) (lf 972859989864153110) (lf 1187979)) (node (lf 16040452263) (lf 1035937872303685656) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 119860189937736) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 81372988112916) (lf 16040911055) (lf 16040911055))) (node (node (lf 819742003734659206) (lf 123151744991243) (lf 882806693040783396) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 1008906378532012060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120901705) (lf 8265042167208377647162) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988130267224) (lf 891806193835098154) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18144022470681) (lf 16643981323) (lf 999907981276201030) (lf 18144022470681)) (node (lf 106115557171377) (lf 15435874344) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 1117015860944044108) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 6124994649384040972300) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 891813891221798932) (lf 10000375941)) (node (lf 12550774955) (lf 327704) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 954857684640301100) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941351) (lf 108864000188486) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 3187075) (lf 882806692369694746) (lf 2214731789)) (node (lf 1466419) (lf 1008926169741606936) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1071939183813967894) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 109960223064104) (lf 891802893152731172) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 954873077803057180) (lf 12953559227) (lf 12953559227)) (node (lf 1117015867454554312) (lf 8265042170506912530496) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1810621) (lf 122058139828318) (lf 1810621) (lf 1810621))) (node (node (lf 123708011454609) (lf 1144014369970962486) (lf 936856481612562500) (lf 123708011454609)) (node (lf 14161584323) (lf 1008911876090232872) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 8412724223781565628506) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 7969714092754625363980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900799099506311300) (lf 3359063) (lf 828747003898052630) (lf 900799099506311300)) (node (lf 103915728511147) (lf 1026915279751708696) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 102266795671606) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738601) (lf 134705073422430) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7674638256168252833928) (lf 9059926040) (lf 828759099197227040) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 116553870016540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400518164) (lf 139653412798566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859795) (lf 855771899257929760) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 1026915282369413164) (lf 1071957877524906022) (lf 51129237069837)) (node (lf 106115691405471) (lf 1117009263874179100) (lf 106115691405471) (lf 106115691405471)) (node (lf 121510733373595) (lf 1035937872303718472) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 936857583271673926) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 1035933476740448320) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 126450682921000) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709622460577) (lf 12349145211) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 7969885229540465754124) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3309887) (lf 7969687075554907602964) (lf 548899)) (node (lf 56628540153895) (lf 1026943867054456843) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486189767) (lf 100067101294636) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930162520133) (lf 134702523645972) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 774698310208405636) (lf 3506533) (lf 936849887629803542) (lf 774698310208405636)) (node (lf 7449468971) (lf 864793387331960856) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 139650460008506) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 720657313366802452) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 139647037456408) (lf 828753601907441700) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 622620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986536471) (lf 8412697182392592056374) (lf 7986536471) (lf 7986536471)) (node (lf 974903) (lf 101166210940966) (lf 974903) (lf 974903))) (node (node (lf 10805829787) (lf 14630871130) (lf 936845486496284720) (lf 10805829787)) (node (lf 1581121) (lf 1035922479140667432) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 9371972920119112007752) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 6272559594774731063308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 100059182235672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333810761) (lf 7084387488397454164012) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 1103503965234642976) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 3482023) (lf 7010483408616565243930) (lf 1695889)) (node (lf 35737416605737) (lf 119852807847960) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396576851988690042896) (lf 136352864600136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 747680010642702358) (lf 16040911055) (lf 16040911055))) (node (node (lf 819742003734659206) (lf 94567328481320) (lf 999900283352629284) (lf 819742003734659206)) (node (lf 105016045559963) (lf 1144014369366392860) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 1026922976333365306) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 101166882029616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 35736342732825) (lf 17046790270) (lf 972891881070067792) (lf 35736342732825)) (node (lf 869299194305118384) (lf 864791188308672552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202833862815) (lf 1144040757645852748) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326235) (lf 828747003226963980) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 1417261) (lf 109955994943512) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1144008871808434220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720846502) (lf 122058139721822) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436088337) (lf 3416479) (lf 7305766421785276301338) (lf 5436088337)) (node (lf 12550856883) (lf 1035951066443415576) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 125358956118106) (lf 14698586323) (lf 14698586323)) (node (lf 1007667) (lf 855768600723046426) (lf 1007667) (lf 1007667))) (node (node (lf 120407194820755) (lf 125351036780555) (lf 999889284209819684) (lf 120407194820755)) (node (lf 1564735) (lf 1035937872303685660) (lf 1564735) (lf 1564735)) (node (lf 136354476007624) (lf 1008911876090331200) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 909831587460890686) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008911880453079184) (lf 900822189384204346) (lf 999907975907491910) (lf 1008911880453079184)) (node (lf 15235342531) (lf 1144019866924613672) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600452128) (lf 9372063002007264231514) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 738667311682322444) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3359067) (lf 7305631311597431685142) (lf 1138699)) (node (lf 103915460059277) (lf 12482723864) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140365) (lf 116560447045686) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282128667113555558440) (lf 720652915320291340) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812127763) (lf 1105944) (lf 999900283084193824) (lf 1812127763)) (node (lf 105015777091751) (lf 126450682626076) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237781) (lf 8264979114614571089974) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 972865489569775648) (lf 991349) (lf 991349))) (node (node (lf 85837127537679366701088780) (lf 12214951990) (lf 8191246172719034187814) (lf 85837127537679366701088780)) (node (lf 140200686117047) (lf 1144034160575987740) (lf 140200686117047) (lf 140200686117047)) (node (lf 120410684874907) (lf 8265096218100487585864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 1071965572093034566) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 954873077803057159) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 1026937269984591912) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976446263456) (lf 9127764072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309873) (lf 972854492306014220) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7010483405318030360596) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1117018061242564708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177416278150) (lf 11543347244) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930162274341) (lf 720658412006014998) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 94567463469188) (lf 3457383) (lf 7305766419586253045782) (lf 94567463469188)) (node (lf 11879702699) (lf 954868679756480536) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 119859653066816) (lf 13893198023) (lf 13893198023)) (node (lf 1648386740299874350) (lf 101165002981396) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558232961156) (lf 1105948) (lf 828755800930730020) (lf 116558232961156)) (node (lf 136352328261814) (lf 15301640220) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 7379562422871689527354) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 972868788104658982) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579287) (lf 15033524320) (lf 891817192172601406) (lf 10671579287)) (node (lf 1441187619047604256) (lf 12482723880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160135155924) (lf 981901273039798348) (lf 123160135155924) (lf 123160135155924)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 8781388850795878055956) (lf 4630618117)) (node (lf 32438747504683) (lf 116553869918232) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 8265006130714777223212) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798918) (lf 1103503965503078436) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302663) (lf 3252619) (lf 7969714100451206758426) (lf 1302663)) (node (lf 11215908654132681342992) (lf 136347495530520) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 15033172044) (lf 123709085573321) (lf 123709085573321)) (node (lf 1949904) (lf 855766401699790870) (lf 1949904) (lf 1949904))) (node (node (lf 48930482233365) (lf 1138728) (lf 7305766427282834440228) (lf 48930482233365)) (node (lf 105015911276699) (lf 1008908577555300380) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 8412724206189379584058) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007707) (lf 972874285662797872) (lf 1007707) (lf 1007707))) (node (node (lf 53330676293661) (lf 900819990092513334) (lf 1071975470918910040) (lf 53330676293661)) (node (lf 869298094524989600) (lf 864793387331960872) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1008928926708908190) (lf 8486511196778003169364) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 7674539165976971395084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3293521) (lf 882786897804951572) (lf 319495)) (node (lf 26941055082509) (lf 125351036780568) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9371900847131911159852) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 972885279906660420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3539325) (lf 972862188887408666) (lf 11879456909)) (node (lf 12550824083) (lf 1144039658134208536) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 125359358771296) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 936833394015862810) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981871590588432522) (lf 136348770959400) (lf 855785095410728998) (lf 981871590588432522)) (node (lf 69823350956087) (lf 119852807847964) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 9371900858127027437632) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 104462732296254) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2617548835) (lf 1026922978950807610) (lf 1071978764487688286) (lf 2617548835)) (node (lf 46734412161093) (lf 1008916274136809512) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 9371981940512506298464) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 936849886958714892) (lf 3457321) (lf 3457321)))) (node (node (node (lf 614411) (lf 3277151) (lf 7010501420816051503126) (lf 614411)) (node (lf 846773498580123812) (lf 14227767320) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939109294114897932) (lf 126456051843126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040878283) (lf 792710509358350348) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161191059) (lf 109960223064088) (lf 8191237162221244547104) (lf 14161191059)) (node (lf 135802102669479) (lf 837764092583575580) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 8265006136212335362102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007269) (lf 765702105733611556) (lf 2007269) (lf 2007269))) (node (node (lf 10478164982626875768844) (lf 12886007872) (lf 828759099868315690) (lf 10478164982626875768844)) (node (lf 105015911309471) (lf 1144037459110920220) (lf 105015911309471) (lf 105015911309471)) (node (lf 990912328639266970) (lf 9371900862525073948744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 972891877848842320) (lf 3178765) (lf 3178765))) (node (node (lf 55528357437477) (lf 981894679258415176) (lf 55528357437477) (lf 55528357437477)) (node (lf 954873085387358340) (lf 1026940568519524392) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504023779) (lf 1103463281961631756) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 6124994653782087483412) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 7969714097152671875092) (lf 1335431)) (node (lf 1035923583015338118) (lf 1117019160754192486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 125355869110316) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076771388835266596) (lf 134700241584150) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647179) (lf 3309929) (lf 7674737329858134196246) (lf 647179)) (node (lf 11745452199) (lf 954873077803057176) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 136352327729216) (lf 16040714439) (lf 16040714439)) (node (lf 2089199) (lf 909808497716707348) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 105557411463179) (lf 7453277329477995986980) (lf 1237015)) (node (lf 16644571321) (lf 837769590141796380) (lf 16644571321) (lf 16644571321)) (node (lf 5973385241) (lf 9150449853951027707962) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 792727002032767018) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 15436144742) (lf 909834889216999492) (lf 14966579351)) (node (lf 106115691421873) (lf 14227767336) (lf 106115691421873) (lf 106115691421873)) (node (lf 8523620447) (lf 1117009263874179148) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 7969660049559096819724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 828759098391920660) (lf 9463472261)) (node (lf 102816082665643) (lf 126450682527768) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 7822320301741961707564) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526599) (lf 936839990213214246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 3449251) (lf 828753601236353050) (lf 1695903)) (node (lf 12953460909) (lf 1026937269984591896) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 17046683724) (lf 123709085524113) (lf 123709085524113)) (node (lf 1704112) (lf 936831194992607254) (lf 1704112) (lf 1704112))) (node (node (lf 1261056276323049492) (lf 102258474024971) (lf 7674728330355460833316) (lf 1261056276323049492)) (node (lf 855787295844221082) (lf 900825483422728220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622493385) (lf 9372062984415078187066) (lf 123709622493385) (lf 123709622493385)) (node (lf 893021) (lf 108864000294982) (lf 893021) (lf 893021))) (node (node (lf 87046201075363972919820304) (lf 1026920777309929483) (lf 891817186803892286) (lf 87046201075363972919820304)) (node (lf 6644342851) (lf 1116994970222805032) (lf 6644342851) (lf 6644342851)) (node (lf 1144036915530023070) (lf 9150611997831264501844) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244321) (lf 7010483400919983849484) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3424597) (lf 7674755343157132083220) (lf 1368199)) (node (lf 11068532859376786292748) (lf 864785690750451736) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12175256455500754599946) (lf 9150611975841031946284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500755017) (lf 1103500669920936016) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940553) (lf 3441023) (lf 7305649331493499338784) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 327708) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632900) (lf 126459138850916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 738678308946083872) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 11543830572) (lf 936849888703545382) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 136347495530524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 104576584816600607743361050) (lf 8486529200181396406336) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243271870) (lf 972885280779075652) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6644097059) (lf 900825487650652224) (lf 6644097059) (lf 6644097059)) (node (lf 97926090784102505085681668) (lf 1144024264971190312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025113761) (lf 9372063008604333998182) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1663115) (lf 3440993) (lf 6494001593950499291158) (lf 1663115)) (node (lf 846773498580074636) (lf 15435874328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 109963645616186) (lf 6376005711) (lf 6376005711)) (node (lf 15973761226) (lf 891789701160681484) (lf 15973761226) (lf 15973761226))) (node (node (lf 12013756563) (lf 123151744958471) (lf 891800694129475616) (lf 12013756563)) (node (lf 100617327796375) (lf 1008900880973791260) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376071239) (lf 8265042165009354391606) (lf 6376071239) (lf 6376071239)) (node (lf 8121147495) (lf 882795696045457444) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 13422362635) (lf 972878686393663536) (lf 4228128799)) (node (lf 140200551833775) (lf 1144050653250650140) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869909) (lf 9150566955237920948296) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 118756383457368) (lf 3293453) (lf 3293453))) (node (node (lf 94569074278532) (lf 1117002668079775816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026937276696404100) (lf 1035951066443415592) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892579) (lf 738667312957390860) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 6051225691885624573972) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p37561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a9a6c05f0532030a3c5c0a50f1621e44558698a69710f4262478d8f1a02929a4c74f06c14d1e05580b10121483e2e2920e8f071e0c05242098412084a459c8cf11661b5a5d6c35317594d160268114a6870afc1d9534186460d7299fc39105711fbe2e284b2842b1fbc10a533d8e9e0d7a406c8a910191f7e43c87dea67703c499c412b80ba04aa99cc05d033e04a2413c8b7104d4cde0f2827aa66b01740c88128906b204c41a533383ca07fa998c78501494cbe1d6831ea41f0294259920f0f054cb614e86b6a6574c341cd52cf83c64b3a994c71f063d4c9e077812284730c8c11c5325863e0c2a991c57d099a166c2ad52ab80be4aaa990c19905360e2298fc07504714bfe37792fea63b0abc1cd531b86a60e4a98cc18b03124a64193931791ba1ffe46787fea62b1e643df47dd91521f72989c5170bd54c4602d8041253d491e02d8041248d4c3e15f81fe8eff216440987808823018424883c3082109ce3ef88790efd023e03c80d704e6023a986c8bd10314c2e14c821ca6131c8c983c7411176233c46647d7915e1f5a958d2b1037d4c1605580b725a94c0e02e80f102551dc637784cb0a6e15fc3b852ab85324aaa980d2570b994bfe37e8722a5fb2374438c8cf10e14a1e34786b88ffb4a1c3fe48bd917e22f297dc78b01494be625e85f0a5ef21ac44188e090bb233c42e528b87264a2c3fe47558e0e167c3aa52f583320e32979c65923f54bc61648359064d236646d88d925314bbe24a80c2a5b7034c96d52bb80ba067495d52c784761f6e05292c70fb54bb60ed8635042d4bae45b87caa5d30674178812d80ba04b2973c8db0ff94b9607185e703a1024e03c8092a5af1f6c96b82b48ef323243bc52b3a5660ad28ffc6d70e8247fc45852e38eea1d52970c6ef0eea4a62047c049011d4b6603a805703b64b6411d87c925bf23243ed47ef8fde1f2a96ec05725b14b6e03c803f011d1e1e3c380a4906322dc41847cf8f9e21e441952d983b6084a96bc8c90fd54b560208062a5a701fc968c48f01851e6e3cd80a48f3322dc3cc47ef916e1e1a3cdc7890f36048a3b6c76d0fdd1e5e46387968ecf01543b352cf854a017c177821ca59b22a43d552cb80f20242964c18302451e9e46487a6905b231c41652c791921e12962c3a507114b0e3d588a910854b063dd81bca563029495887ba82b301ec0ac476981560b123b3c0ef014a1e0c3c287670ed21eec3d381bd0b36052295fc0d300c51e3e3de88c90f1d4af63b687cea5770bc409342098f9e02943b6878a8403080400c8208a573111c03452b783b6084295ac2b3256702943f492b1918e1e0a957c0ab015a0e32956c05f054a4aae0f1821c80d3016c03452a9a3de1c82953c06107861052952c01b254700b40ff5207808a481a950c7530eeb23643ba88cb91961d0294fc0db00c5057603d815ca3e312742df43878dfa47c21c2c387017a0e123fdc6a50ebd1dce3b987faa53b07b40f786ec8e571bd42a1872a8ee3138443187250ee2230a94dc5890362173294cc6fd24f949b693687fc8edf22f43b7881907254a5e1558392839f038c0e752958e1610142885293818216f2948c7150dea0c4c397528f91021dc440e8394a51b48bc017528b8eea2052944c7090ea94a1e3ba881507294a161ca82e3250720543f9c8db0fe54a0642e88cf10f949fe0db8394a4fb1cd43aa527b89461ada93cc6ef0e4949de264925ea4eb1ed442fc8bf10bd21be43788db0f6149ce388875e8f431dc43d052718a523b02937c8db10dd49b646d88b8a4d7038416252698dea1caa933c76f0fee0b8a932c85b10cf236c43352638766498616182bd0185497e387852524bb0484289525b8542093292cc5c924af22f445f887e8c4b1bdc31252558e120d5c17052538de6146c26484dea4a3005c01583f6a49f079c0f28342a49b0794135824ca4970da419f524980b6491e06e8062a41b0f2c906524581e20452921cbe11b3e199c6cd5241a4823ddc2128f68a48348dc7bd84271ecd48fe08a8029040948f61a48342900f231c403523b86961d2291cc0af017e072a91bc42f08463db291ac0610821019602d80db00c91e6e454879aa46702d405d802ea4631d0444588bf11a148be0f381e90dd948b60308497082148ae38885b4a453018439587130831489e35b86bf053a489625080c2a447124c910c1950b6d1cc638987308b9f16742e7521f81b648760c881caa437036c90cc05b00c5485e06d805b088e019243ac8c710e9074e05480b7039d07360e980ab03991cce2a28732a42b1bd439952138dea1c44397521180b60374033520f918e213a906c07f092e1192905c5d70e9148160ca81cb0bb21d222dcc07f078a48122dac5b9017e16d2904c05b092210fc209520780b6037c2228064a40b123c2325203892210fc20852018e820e4c46688cf102d47fe46d88caa3fb07ac12651fb8dde1c8c30d91f9917622264678888a3ef1d043f288af11a547d62be855aa3e712dc25f80c2a3e31c8c3a991ef917247b646d88d8a3d71bbc380852b0e4947a60808156a3cf1bbc33585390e4d479637787030e49478e26884d3005d478639c82c906a20c928efc1eb053e08928eec57d0e6e166c2668558a3b7148425391d89a8f148c2938d4699ff148c2938cfe845f083c11747218dde1c828ecc4050861) (ReplayFast.packedGroup 6 0x501e96c83f687570eac3a45405a436064400b8128a80701740ce80c2915f22bca00c02902294ffe1d38748a7fb21642595283a5060e4a9fdc6b10eb94fe623684aea7ef4aec9fac01724314fce2fc8624a7e31a7c341536b80ba4daa9f7c0c109894fb600992caa7d706841c153e987160b3c1a153e786ce030a9f2c29b03424d829f1c1a124494f862ff8684a7bf1a8406153dd80a20fda9c1c19d00ba4e0a9edc62d08254f66094802b24694f5e0de808927ab1de43de53d3a5b20fea9e8c213001e102217ec30305fa1bb29e7c49d083148961549224a79b127420b53cb8bf21a129e4c7910ef54f1e1e193c5893a48d29e1c46d01114f062489234a77f171c0de53bd892213129ddc3c307ed4ee610393b7805a0fe29dac6f50e9119c610987c90fa2209445083e30a3a19c2960c78325814ece26e810ea7630b5c08a53af878610629d6c01f03fd4eae0c981c8a753163c97153a78c5a10629d2c04925954e8e9178206a743127c1e18412a73f010c90c539d8c664e6e1dd8408a733124420c5397807e4b2a9cac4bd0d7d4e4e3ad85bca7231d6c154838aa71f48c430f538d8052081a9c5c1db25af0a0c96b5373833a04b29abc049267f03649655319810e1dec086c79102194bc61e183faa5db011c04b52e38e824b8640f8394a5b30f241e386eca5af4b5c11d52d580824862944c8d11102172291fc0f1260a04a2914c0e30989202620d854e861f4b7c404409180920242183c3070dca0c3a3e7c7cf08111d9e0c387668413015c104421580ae08528fac73525c5236e0c193188f570a343d547258dde1c92405c057101508e603a82388fdf11fc3f748d7850e4cfa46ac07726ad234e02c92ec919f1cd497043878e6a0e1a466c6f524512326026923e918f05f49b948bf85164b6245bc73925e122be02681fe915b1cd494448ab809a0472399c6f50e65157639b855c8ab31cdc2ac461d8de2187230fc6f10c3d051e03981468423015c108408b80e2022a11dc075047505260398148829b01cc0a6440980b21022043c071010d117603b845c829701cc0a5421780ae085a109c0570425048e02a812288b701dc22d408980e20222271c6f309c5139e37984e689cb1bcc27244e18de6138211ec0750479117e03b845e8e471bbc39147518e6a1d42192c7390649157e39b855e8ab71cdc2ad48a98e6e47d2195c73906550ca639c8328864f1ce419347278dde1c9a26fc6f309bd1d4e39a87528c431bc431046198de2186230dc6f10c35228e02e92d4912b22fc44a4869917e21a241cc8bf10711fde45f87f68f3f22fc3cf488b917e222a44ec8cf1199212646788488fc7233c3f147b3919e1eca441c8b711391f1e45b87c68f2322dc3c84783918e1e0a3b2c8c70ec920fe46388a29043231c41f481f9042207a402c82110091f9e41087e68fb320843ec47b990421ee23d1c8210f452206441888090d7220c43548639106218a426c883109920f6441883c8f6f220c3db4897915e225a425c8af109520ee457883a911b22bc446476b91b61daa449c8db1125204e40988ac9143204c450485990262162415c813105521e643c88aa913f21e444f4877915221da3e0c8a90f81209646488248e83235c3a048d191aa1d02466c8cd0e8122d64698740916323443a046d7916a1b5a3b5c8b10dad00463b580108ecb1d94008538986460614146835ca6ab015c9aa52c981de0154964538182f64e02985c05f26154c8e39b93228eab1cd43aa53878e261caa92dc07d24b51cc637a8730a49b01f4926520380c2480a232c07f08c9025e03c80968c4f1bdc313421d80be0872112c05f0449088602f8220843f017c10f422380be088a126c07d049947f603e91fc89ef1be427b441380c2104a097c05d025d01ae02d806a812b01e404a412980ba04a2315c6f70c5518a637b862889fb1be427e44f98df213e227ac6f909e913ee37c84fa80cf016c033472d8dea1cb2397c6f50e5d47a603d91e882af01ec0ab415580f605520adc07b02b510560308414882f018420b53858e2649a2916c3cb245948460219210a42f011490b51df80be477a9c1c2a925dd4e0603980ed02be051a9bfc605005d1f9645787e4a6fb0d2c13b5327832204b294fc05d03224a7a3d5c075030a0c8c3d58146a62b089c15a41bb830a4c9c98a81baa64f061402b82dd264d488e2ef9222856f0e4415b409180f20354048537b909e12c29bcc1950bba072a9bbc5dd039910660308418a68306542df47ab8f5608f23a6c1950b791c963a68724a56f0d241a047dd8d3e1d8a3d5c7dd0f55203e43c880e8f970a4402b818526821f2c95b480b8522061419192b706c21f2e3e588b71015211e40988468f4b231c3d2537580e2032412b8035010d4dce075813102454dc601583fca6df01ec0cd9360a6db03cc017412780be064417a8126a6d706440615369815602bc2df47db8fb608f23c4c05b0086019a052c78901494afe01f805b257d4d9e021921aa6cb0eb418a5363808649229b0c0e51663124c0614063803e00640314b1f963e0d5c598529fa53e049a9afc05d02524a7e00b929e80db0114036535d8186008c094479391521e4a9adc39103751e1605288410f094d6698a81c0a6af0f0422f4215842a02929aac28b256d4d4e072935090832324420535180fa0a5c061534f8582)) (q (ReplayFast.packedGroup 6 0x1192aacc0ed02ca0522aabc7190ebd15ae2b5815c84e74a7410e400388ba1a5443c884480030c8c1298003028e0004005827280071eb496687df0efa08e40018086aaab155c0a65349831a0a549a44273850609caaa9c05503164beaaa8c56d2419553e1458216aa9b034c033554b84265526aa487d08fc308ec3f0954990261a52a79d4f30d29551ea2b8726a9470d1ca51554594fa2c5c0848cc4aa87245c0848986933326640fb8932aa8340bc81985031fe94d7602e935caa7f22ec444861890df21bc0b95275810a49d2a9ec71124d154ee1a38748aa731a9438b875caa671a24a99539988a24e6422a5537808201a2a9ac71906de1d82a99c3d90cca1862a98c6fd0e4154be1ed947e89b71b4426d861ea91317e49e594890cfd54b62fb8624aa57196c2fa86890c3211c4426888ea90f189c3128051290d54a62fc82410d01549e3468085116a212c23b552587d20fc4017527582ee49d42725371802e4dc2a91c68b03ee0abc131552186ae0e52a8fc04b012d4f8603f807d27c1547637785390b125102a8dc07f00fa1b8434255198b1a0424a7c47fb8e2e1fea7e9c2571fa5545e0fb8620aa2b1c4439655138e261cb2a88d4b90b991b5e36b950f90c6137aa86c1432645542e44e88bb0a4649e2a84c68f0ea5541e3809278aa0b1a7435c550380fe01f49e55501a02a40140b08f9292df16444b754ff80f2005403e8025040a09f2a7ec53f09e953ee1a5807900fa0afc13d54f78a464792a79c87925f53fce80881611f15263e49b81f7133925be03f807b0b5215d248dc4cb09c1240ea778903123625bc00a80a7243223cc4c58975131e050c090807b1d51262e03f807b0b2653ca481c911120625ba488c91b11e604244c549039316246c4ba8023002a0454a77890312213fc67f88f8502c23fca488c8f300f6263c0a181211fe1240e0118015022a02cc0539219016201fc03d94fb0aea15dc2cc84c7120616a41c694f512220d6474c49038046005408a80b1014e072ca7b94f5120553ee0118015022a02c40538591039653dc4cb54f98992147c27054f7814e005490c88f303623a3aa7ac58d0e1e048428f81090a26499427054f3899e15daa78c015004a07faa77c0b1004604baa76c8b5111a1862a74c27d29c700540128204a4cf1ce444e4fbf80fe01f49f84fb19f7e3ec280bc70329d13efea71901702ca3efa857d26711bd3ec67d890aea9d71dcc17154e985c649e43b9c77311894a1638182c906a24a127dbc16902be3edaa32d4651161539ea4184dea9cb1a7c35d500791122274365861a9f63401c0b48fb0a9c7057c0b08f949f8f05947e354e1853e07ac10f54df8532536aa6ecbef17c20f645e941f183e207cc37654db83c6087a3b2c05703ae1d92a6cc077090a1e0aa6bc0c9019a39baa6ac7050ea5534e07094d18326030aa67c5b90ae613b42f08550a99b03840ca80c2a997127c20b54c9852e0994a63c1e5049953167ed80332099236646c88b8a98747e439154c1a96e030c03d8342a97f11a42338f96a5fb4c1c8f24687a5fa156a173c4650d0d0b7e16f86c905cd09ce1298272a63f013408d4273810e09cc98f54bd830603bc0a354bb85360b12a5cc88111a14ece01d93b2a96f01f415080c2a96b03ac0778f86a967014401754b183b2095498f54af8e361bb2a56c48b0c5e1022a55c0c1015e087c00c8066a953065c07c812e87ff125c1ff54a783320ce41508382a94b0ce492d54a386c60b3c19e54a186b24794a4fd1ef24f952768f68750a93717d430d549989921464270549791022382a4ac85f11bd524e2ca8748a923165427a548f8e2a1cb208ec0f302a9046608e8017023152363738624a917133c27a5489854649321ffc3cb08250fd61fa801b07fd521e1e283f6a90b49a43708626a907218c46854818b26133c27b547f90ba222430c86d109bd51f62c583dd08e951ee26784faa8f30d4c19454778b3e148c2e643c78dce189c3128051078e0fdaa3ac247247951ce2cc8572a8e317e433f546f869e0cfaa36c7b711a151ae43e85c8a8d30fb4312455d8b3a1572a33c863118649e2a32c85f09c1518e37e9278a8c32094428545f8bfa17ec017543f8b1250faa2ec4cf0ae14d3e15d934ea8b70d243a454358afe50d2a2cc6ab0185515e9868394a8ab1474a205453869e0e52a28c2470d01513e3a086c324f151362fc8626a8974c1c3905449848e0cf2a23c3692885511615f86baa8871a7c3af5441a60e49e2a1fc07300e250f60db8172a8774c8c4399439917a49e2a1bc4930986030aa1ac4cb0abd4bd6150833925e950ce02b883310624af43c38007042550c603b84870f0550be03c80d5018550b600b81fea1a30f0c21c9234a133012c965506b86460d82834d06903064262834d06b20d2062c868506b831206140c6906aa133061c0c29098966306540718b308f2f00cc02a80c72856231c3cb8776a85705a404354298dee0812a13c5ff0cfd5096143839125f6203c1ae54238b22055c00b92caa843065c07c8154a3d315ac8f4541f8c5e1a52a0ec08727aa06f2a0dc18905ba048aa0cc0f3031e0552a0bc15502b204042b8541584e21d22a09c04b01255046224806aa6ff181c9bf540f8aa616daa06c4930b7918fe31f86450dd9502e2a2831ea8130f3c1e686ec8fb701d414683230fb5) (q (ReplayFast.packedGroup 6 0x3a8c2ed89b51d41077e2b6955a83bb077c0ee876aab3f083c4aa559988423d72ac9c5f70c4d277e4ef8f1a925b24b40db89e8a16721043e446558bea1862328c6550dc219427e1c17d1f093bc60b48ef09f6b3ed485981651f853ed60b4815f1f69561e37b8748a7931bf43a848098a420184404805b27923da2404c39900b6109421188091efd55f638b957c8f0b1e1422d557f86a64a62764ce6f1d1e39a40b08e8c9cdf55fc73781651d9155fe0b4815f1cd94f2620d83990a9d270605b80a903a22702778c0892792043a508c12113cb083c84049bb80c2016c79f84251e9126d6030805b12873a9c2128e9c87330e6405b89bb0152561c0e895ab00ba016c00e801312863aac2e58543023655fa4a1d587024202dc4dd80a903a202ec02d89431de256942de805b1de60184775805f1dc218ccabe899e92870e644dd95872b56018402f805b003a004c2e58131136a150c38a811b1d4e3a4c74e95990c6655f4acf4399816e26ec054958703a20e6405d806100be0174ade95a50b7a56244a58121136a250c32986550dd21d6c188494b80c2017402d8ec5084a3aea4a1c0b7015207444a189e5129656224f2c0b701520744ac481b913ca2842ac4c06100b63bcc2128eea93cb018402d95889287018402d894313ca562633184051ed9561e1cc8a092b0e56ac39485170732128c030805b120223dc2a1844f11f60f54264858509be216c8f6806100b6128c22784a30042004c1fe957b12121c2c35b868f0ea21a7c48749bb937623baac3c72d0e265694484958900be561c8b155178d16545a79dc34b057e0eda504c901094e23e24e0c05b2b4126eead595851376150c4e0805f00b60074009811b2a863a4a4e0d5852b5626ec2a1806100b60e64251844f07aa282449987291e7608ac4998229003a004c08d806100b6007cac995431d2a3a7474883a10c66081474c957b05ba2702ac9c01d0026046c02e805b2aff550c7454f3b80ba016c7628f3b00be016c78d4f3baafe0074009811b00b6007cac9957b040a3a9c7848131044e3bcc1d68f3aab2756c4abf4a09ab56145c39686fb0e265694ac495931412561e31991b8941327045048a110b0a13240909586ab0b1c54189872c937756ac1cc805d00b625f4adc8939084a3b14abf805d1272016c2128ec5083a3d8c02f8f1b0e520084009801f137655ec10283fb1e1213c41138ea71e7604c41d68ef29377016c49c842500be3c6c4dd84a7080a281a49cc06100be016c7898f6d127208a41158f012b0a3cca49cc05b00c2017449c8ebaab7b018402d95bbab6e3daaadcc39900b61cb4ad295892b6f10947c055b38e2a49a2ad5d5b32b56016c7be55b58992137aad9c3990946018402d845313f156c64b5820f133d56be1138f36ab5b3acc0998e94ab5756949344399ab5656941cc926893f356b4292852913f156b6480852111ed26ee4dd820f1421569605d80b72b4956ae1cc95a980c2017402d8f7d1d86140c7b555a78372074477855a58e2216f24cccf45026a3ad21ccc0bb016e0e642de8998ab43568474b805d00b6568e0988eb4ab43016c772559f93ca06e4508559d9d7e04c4750559b803a004c08d49999332016caba8f78ab2f02dc05481caab2b017402d8ec32b2e3bc24ccc8ef073202ec05b80a90a8616f4ac995952b3226640e883ad0626017402d8ec31f023ce4115957eab3302dc05d85bd003a004c08d805d00b63b0cacbc1311d49252e4a581b91285565605b8399017616f402d8f46ab27017c8ebc05b1e3145d68e8917322de18bc8ba51d1a3ae473c31891d0a3af18cc31a91d6a93b527443d558980c2469aac1c357115a3cd61c989e1903e238a4efc2271e7526d64dd81b9136923a6abb925e8b9727e447b81b913bd0e66a8a85170b960e6418988e913c2017402d957f1d7d2836abd83fa93c3172caba48e98a2e172c1cc80bb0152131402f805b0026007cac181ff1ef63c5411582bf1e690e6638880bb015223a41cc89e1141a131447b806100be016c7b38f7b1e2a18cc33489092af62412506c06100be016c0dc89f92aea3d9c7bd8a0d1e29278605d80a913be1314030805f00b63d9c7bd89e11e290e6605b80a903a21c44030805f00b6564c1cc89df1dd63b8477989e18c6619a44f2957b13c10e66ac485d1110a207c1cc559380c2017c02d89f91dd63b847798a0d8c6619a4508957b14190e6602d8ef300be016c770822b1dc60e6435a834f24e523a605b80a903a2016c474894b128606e4aba8eec8b97545428b85430b95562e770822b1dc5266602d8ef08b97172c4cc8992a4ef0d1c1d9499991de06c448b45cbab160c4c2e5898692bf26644af45cb932616142e5887f10d225ac93b88eeab1702dc05481d12b16564600e801302365634ac7d54311dd563602d8e8eab17264c4bb81b911dd562602d8eecab0f144c93284deab0b004c00f930f0629560e02d95831e06017c02d82291e29560e02d8f7aab03242420288f6aaff23a449cc121127155f6030805f0d4a1952abdc06100be55e62fb8652aaef219c43d5575817602a426255738ace1192ab8d2192adf006410e556d8cf619f4326556b850a0822ab4c1970251559e0eb95658526084aaa6c03f2a994ae602292b8aac7006c0108027005a478c27c5561893e104aaafc6af2abb17fc326555b878a) (ReplayFast.packedGroup 6 0x4e12af1c53f2bc5579e0fb8934abcb1b8c93455e3899e5242af0c36f2aad577e32e81f70d16526aaeec299044508c6118949b0fab22243ea55db8052005c10255d985d60882ae8c1e30441573e375830c8ba306942e855b7875a4fb2aa7c0d9012942de0ed954e96af15fc5ab4fc79b2e1a346284b578b1a162c5ab4deb9bd63f1c85b4ddf8b2a13da55dc70b0e021c1c6ef4aaf957615fc2c58aae95772aec2c18a36ab57039407085eeab371c6c2fb864ca46f3dec91b8f7eab2f0f741ed8bd08ad704042b5522580b6034c91255958b2256262678572ab03066c08e557b8c0600ba954c6fd25521d42ab2c3bd08ce116aaa1c38d07160d1c1a1403d807a10ac30a83e08b7712642b685baaa7f2b7c57a81f7162d4fb607081c8860b19443268305025d40fe0f182249d8f091c13b4e858532087a6f1d03f1d2e4d8c8144a0d88fa0eec214846d006e032c28f852507be518425649bb8a3e14942958db8929701ac03480af11cf006c91a48098d1218623e3c6ff0bea54fc39147a58d1247ea3b5c6352ac910ce3b588090866017402d8ec1084e3b123b5c76b00ba016c404841b017602a43d284c51d7d1e96404894a8ed7239c02e805b1012378caba93ed1d0a39ac02e805b1012239c6f184332aea179c2ed8ec32ba23aac2e0876b083602dc00e8033018e05a476284211d721f1c127834928565074aa181550eee13ac2a08ea90f4a533caac89398aae3af23e3c05b1012017402f8eaf086618cc24489391d5a08a40eb95a504123acc14986b51d8d07e63bd87c703f1239e404805d00b6252c75f480991ce10cc20d88092b02153a404c80911ce10cc02d95c70bb6142c7b084211f0124062bf84cb09bd2026404841b11ce10cc3b58105017602a402d89011376283477684c50bb6142caca4a0d8836016cae795970bba142c7bc49bb91ce10ccabd89bb0a8256024ddc9bb11ce55ec394841b086600840098a0caaf7239c20d957b0a9d2406473841b120217042a789010b8210ccac0c50b07312836506958092031dac09889012af7239c28b84330836018402f802100260fdc1fc85412b022434285850f0ca255ec3478717121e20de3a891ef24f1202620d959b11ce26ec219876b0042004c251958902622024480883707ee0fe42a095810d7e55ec9ff95aa8a1b00cc28655a583ae5692ac4c43311ce56dcacb9588ab6f016cac485dd0a1656daaebc76f0e4d52e6a5c85d2abab176ca0755d38d3a1942ae2c267058956e62b68156aaeb17843a4541b865a49327dcc1ff0c513bc637c86f50a8d3a16039807100ea02dc02d801d27da39b473a833302a91c9634c83a10e4937ae0b4815f1f71239e47385030865239e778805b0ed637ac77793ed1d0a05a44734deb88665714219841b1bd54f5e440881ca75b1b8c37583109de310cc20d876b00b604c477795c51bd7016caba85df0a163df24ddc05b1bd626ec7a14deb883602ec05484c500b6017475a84330a063d1428585db1e8d15562aa814891f723ec2dc49f984e224e2404c5c1101124e600993ac90131714404490582d2031c04447258e960e2a219c05b00c210cc7b38725246e3da247dd48107ed23e608787910f5120de01080130b2a0fda392c05b00c210cc49c876b00ba3aec79f8deb0e4a04c477585e311f2106c01080130a820fdcae9472592721c942f1883700c2016c79f8deb11f31d241d4831e8e4b24e439285950ed6016c0308f3f1272170477584331ece033c47c8deb0e9123e602d806100ba3aec0be80eb00be3c4c05c80b700a623e40de87bf0f7a1e643d388c728360b6c7a6839d07060c8419793811da523e6030805b02d239fc05b80a900c2016c00e801302be56e4049450d82d24f5a219c93900b6018402e8ebb0ed604144fc8eeb02623bc42ed8f6b0a1a016c03085db1ed6145c2518433121a20de2a0872591f6106c030805b0042004c47c83f707ae3d62219c06100b63db402f89050cbe0f5448484330ca255f441b883b0d1e243c8f688c10e4a1d4a778c05b00c2017475d8f690a02149c28d8f6b121a23ec2eb92690dc613da504c033018e3bc24fcc05b00c2017475d85df0bce3dac2808f689273016c030876b1e7e016c030805d1d76106c05b80a913f23da42a783992aea3d9caea8eeb03a20c4c49c8a08abab04c42e28900aba7018402d9599ab8e56647ac55c7936a3d8c20e8f7aab333d9c2158f6c8ed7018402d876b2b7a3a724dac4252b311dae4da95c70ed5378608d8de0ab8f017402d95c70a163b12ae3c05b084256f474d408b84ae022a482c65f0cca2424a968904936b571c3b589b500b6106c010801307ee13c402e850b1d15574602e805b0302062c75549b5ab8e26d4030805b1d39573e2f39574ab9b109c2168f58ab97109c75355c78ed6571c27f95caab8b018402d92412b8a108c7bd55cb80ba016cae4c50b1d81571e030805d00b63da42808ebaab8b018402d92411efd570e0ed8208a5bb0a2c96e55c1846a47823b5d5bd0ed556fe46c92feab7b00740098114ab733b4c1a48154ab633db420f8f62ab571c6c18b53ed81524fb2ad2c2272ad5568609a817d0381566e01080130df21bdc1fd537b8f064dea741cf7108d63a0a48dc57f123526d6278959a8ed7018402d8e9d00b63a9420d876b073227e42a78ea28ed7016c02e8e8b0a06)))) (q (q (ReplayFast.packedGroup 6 0x205c98e572b90e64772b94d1ed2a115c9e09885ccac0f1bbcb03546b913a47fe43e88dd23fd15662be946b0ab149be937855aae4b152490a51ff8e0e167c8ff5723899a166c92f5721aa4a1892951d2a307ed5c7e177833cae3b02bc2de571b913a23743a8525387ae494ab8cc5f70c515156380945480234b34008571787ae240292cd25924f15c5600c802d07ed5c4e36394e6a95f1bdc2fb94aeae23358c2c38d6eae1f5c3c32f866117a55c3e6b9866b17e136ee6dd853b15895c361578392ae17198c5d448f7886623dab14c5852c515c26b7d833cac075c24b01852313762b0ab84d70b0a3a5c22b85cdb90a4e35ba991c57d26455c2628d8d869a2b1bf438186ff1a295c1e0948306a6474c8c2cd946aae0b14842928a72ae07167c2cd8cd4ae03148c2958a7aadff0cfc1a0807d2df55bf6295852715455bee16a82d7005d513e462944eadf3043c3c781bcadef0da43b056f58b3651ac8ee56f38b3e148cb2c93c8ade31b8c27592689e6b3cd43a956ef8ca6193cb76c49f24694aa62cf852325515bae91781fea0f344f42859078add3167c94d487390d221cab05c5892c155b9e14c86b8a8df199c5d352fd8dca51ba689c6ef25fa344aa20c6ef28815b9625385c8adc719945e1544b8dde512ab70d5db27d15b7e374833cadbb4c0493c56db8b26133c27a94812db30f1402783f8adaf48b432856d5adaa2d7c2c38b74adab163c2c48da6ad9f5b3cb69c5870b122d6ab68c58f15d55b3e6d2858f16e15b360db9520ad975b2c65b858f16295b2e2c38589161d5b2665c858f162d5b1e2c984cf2d8b014402684faa8df167443988df0aba4a640a0946ead871bd416787150dd91dbe3b78722ad830b3c1a256bf8d162272a87d50f111d5986b308720ad7b087432b51ff8ea259ec2e4460d8c1a47fab5dc68907ba539ab5cc88b10315ade1ee947ead6b30b40908a6aad67042454156b18db21b6c32653e982ae4fa41a056af8a163e82aecc0dd2bb15ab644f8832acf359e444756ab8b3e1d42979c5f50dfe4bca996c52f19b14a5e1a79296a4834cb435f486b910221ac43187070992167c92056a98e2a152493454e78de6539ab53c8650f4604fab52c6f52a755a8e09096a190ca1e8c09c569f836e06bc53d569d8e221d72b4dc54524d159ce37f9672ad33162c2c68b0ead2f128cb4ac68f0d755a4e34782ab0d795a46ac986510d7a566c95543d3805a006c1e9568f810a11d2b46c0e505895a2e25e86b6ad13163c6595671855659c2b43c347059e0d8c19f5685a3ee09827dcc08511a2213423a43d387a60f147dc5683ad065a145aa858716c55a162c4858f1b315a0e2c585850b1a2d62b40c1b725c559fe1ab92e2acfb0aac13b543d84ee09ec02492cb01b21afa1cbc7b9103e06dc1a4923d067a05041a7943d072e0204155827aacf71a3c93d567990c6139ab3bc34f0ec558ae247962aaceb135c0a98572ace71964391567189461afab37c3790e321d82a41d48309cd374e28c8dd2acdb0f74ada566b8b3e5442b34c44b008a114a970d2e111c54fa60ab93e8abe757cc3b05667a47a0cf40cc8156accb48c430d5663839217b2b30c8bb10e24772601c66b0cbe300ab2fc1431699597613386baacb71c1c2d191f4acb3525c2e454b98e6a52e2b2bc0bf071559562e692570e414db603f84f509ee0f149b65653835e592aa1cc6fd287159461a593b4ac9f1bbc3788ce0a83350642f549fd886627f2b26c1b72c970d5cb10550b8e02542ab24c19907114f5e9eb839aa8d721c4a3556478056006c08d532ba65649e2b22c31f1c65590e38483570ea559069a786baac7f218c447563d8e2e195ab1dc3d32c730f14312563783e60794313561dac3a237ab1ac30b2c67065c07c8156ac2f1cd4b0b56318bee4602a36d46d02ed4606389864ca1cf45f487385c5230149c60909270a483137c288841d0b9148de92092368ee304243b8562f80360812b16c6d90e9158ae24d86baac5314bc2734727a4ae1c9ab13d2570ba5589646c9278ac470f6c9295621a8ae4792b0fc1fd0c51587645e92feac371bbc3798cc8ac33063c0615617913a22ec97f56158c664aa2b09c735113a22eca985611886625f2b07c8bb0e4158362198920ac1706dc0b85609837228b298bc43d0ca138be38887609c574c5c3a945c39c56170c2e38e2eac0f1cd437e9440a60f4c1c3934e638dfa1c0c63d4e2b9c5617147315605862e392ab01c52d0a5e32bab00c52f0a622a0293ac58d24e9000e243800280030a1c00055278b1e549aa50c70929415076063941c8fb706143ed47c78cb21f1aaffc0db00d554ae1ec952aabfb034415c506b851a41aaa0fc48b283d236e39a88daa44b01e4912408b806a022aaecc2992ae155560c39554a787032c9e154d38536534aa7ac4c929e950ae019942a8abb15f42ae4239851a08e23f7c0cf0fdd235e06688d691ab120c46a48d3851e234a1c3c6ef070d173e2be85cea9fb1654a7e41ed83da5762ab2c47b2ac916ee0cd85baab73066cadc490580662412ab4c0f92ad157ee1ab88aca72306849c854998b0a5262463c055118d492e1a3924a8ad7066c2b5541b8542506a8f4c19b23d147f614f91fcabf31284afbc2a3018557d624e90d0abe71b9419e55f18a7e17a2af7c1e3043957b61678308abd713342af55e98a82) (q (ReplayFast.packedGroup 6 0x148c8eb871912d649e445c886724be23bac3ec71912d61c5c4cf9615841e24ca8ebc993017602dc030805b0b7a26ac2cf8f6b132626ac2cf987b0a4658544c989ab0b3e017c05d80b70b7a475ab0ac06100be58544cf86510d1e20dab0ac6352c2961ee4c989a507321c44c3cc59f1355243e2cf890e944b167c5125877a4622022b6ec5850a5e5b72c3ac1311de561ce02f805d0dd21b84186587185920d44170586f857e1ae2c36c8bb30d72174ada586980c2017c02e871b304a1ba4188544986925122b6fd451048e5b7ac33c3d530cb128c227586387da54b2c30c1a1272254ec1c6585f8c925f02afec2892bf941ae0c2906aa44b06849124ec786923b1a045c0c9011550ae063942aa917164ca45479b80aa1e6aa67c443299d50960bf94248ecf01cc3b347cf8c6a1f3c3b556bf8de25afaa4bc5c9292e49f2a41c6f32905401e3789006b0bb160445858418b226102c2dc04f24a2045ac2cc7110eba0aa4717585780d65f8ac2ac4cd0286156ac29d75f0ff5494e2c59252b0a3038c977584f838e6112c26d4570e4551663549458b0971aac3b158498b5a4feac23c29d299961161b983710185610e0e383b2b08316a42f6583f836e16242e648d991b254c2c1ec59d115960eea51836304ca0ecac1cc68123fa195abe9cf5f2fa63dfac1bc2f30dd960d61a883929b8b1b8c37281028bf717ec1f586249b2b365428d8dc48003032400057ddafba18aac19c35318fd60c60988eb2b05f1ba4370830ab05b191c376582b8b3217aa542c353150960a60d08388ae235c44c13c5850b163592c12c71b0ca5608e2c3950ab04317f40fd8626b03f02b406084c50d7960762fe8626a513167c9444d998a763662c0dc6611a955e7e28e979eb0335c3c29b853314e545e68988fdb04aa45e2bbccb572ef23302c0bc8371505605677295a3ab463a5a8ecc78f021d11be23791d8b0272e7c5cd83d71739604660c858b182d5bd62be96f4b01f1ce464744d187d6134427d580daa5a564c2fb83f3266645de34e8680a22f01ec03e83429fa745dc7e99116afd701fcbf5580b83420cfac04c353064d601e0218068b00b0d4463d5803996219ac32f8c0aafdf0304bf75801852e0a7434057ff8bf2564c34e97fda9921a02bfdc29704995fe60228068ae6b02acb9a57c58bf2189cbf697c4afef0abc11957f5817a1da2bf9d3332fe317e4bf657ef815e0b129e1c03727855cfe37481e72e7d50b6014942cafdb014431257eb878a00babf4c3c52c561192b09c6ef2c255f8ebf18ea2afcf1a5c4098810afcb0afc13f57e39d825f860988eeeafbf0c6c79d57dd87ee17ec31357db87a211926e4c5a30b3e3722becc2a5043d5f5e1a98394afab17e4a38868503ca5f1abe9c4211ed15f468cc91b30e9e46dabe7c661188553ae37e94eb28c52ede38d97c30dd92ebe1a98cea975b2edc5d68baeadfb148cb7e57cd861a5f2e07e86ecaf93109479f57c78d0a1a8c12657c58bf21a149998626a93f1bf4a98834f293d5f0e16897c2af53017c05c97a8af870b4c01757bf892613128e8d7bf0d7d45be8e8916e9e733c641158f38976f0d5c1ac8bb6af830a9c10f57bf898a125435c57378dfa5cda41bc6fd106d5ef62c384a70ba55eee22197b9a4d25ede90a871506295ed626685a325295ece37583089c570d4c7158328a2ff46648bf839121d95ec61a9832495270d445494ac78b3e168c563573b8a325cea565c59b15955ebe16c92d89a33013c08d4cf59a320d6467a57ad8fee237a07ac0f501ee1bb2bd2d70117513cbebd28f2eaf57066c2de5255841e49522acc59d0ab11f6e0ed87daaf53017405b8389060d5c1e18f9706af4f1c0439157a584563c3abd1c20f18cd58e62fc82470d021a1424d963908c95876b0e93c8a7cf0d949f357a1996214a45414ac5958a146cbd04ac5958a14a46bb4a97952e146cbd14a979a8614a454b57a38a3e2a52bd0c51f15555e7624e8452af375e7428f979aaf3f149c6a1579d958614a46ba579b8a362aa2bccccf302422a52bcbc4532cd24862bcac66717355e4e988844caf230c7c183578f815a02ac1c554c18976130ca60578d897a114a92ec5a324b95e2e0909090af130a6c1c557878e36193abc2c35707254976266925c9ad30f746b45783862a1cb2bc0c3dd2e8d5dfe3bf84b0aefb32cc1ec8ca4aef71c54b4d57798b0232ca937d26f11955dde38385130ea15dd64f08752a5c30d5c9709642aee71c4cb4d46878e0e168c26686870ea135a61ed8d68aee30f643349516aedf0dec355875eaedb16b43b1557b8a562b32a85c6ef2a154ee6300957aa5ef01449dc4513a5ee144abb5c6d50ab5589637e9624a8731d54a1c88deaed306e4090906ca877148ca1d57678cce2eaabb2c7e3102d5d8e3bf84acaec30344257575f8d4a54e435c93e50d6d5d7614492b2aeb719643338bfeaeb30f7465e574d899a5d342ad57578e0e13342d1868724f95d5618a9514907b20f4447575383722a72ba8c2af04b95276a4e85ccae9f083c31c574d90e6144aba5c4990b6d5d263cf8818ae8f0f6c65157458d7e4d8c2275743a8121062ba0c2a704e55cfe312973d80a207fab9dc5210a4a2a7ab9cc51b0a3e2a8ab9bd27923de1d4aa1dc70128755cd605f84c4ae6712842db573181fa04aa474c8e90b915cbe38b875eae5b) (ReplayFast.packedGroup 6 0x106cc52816108223b6476958b3873e1d228f4c5eb23d213daad1ce8b248b142c752500587f200ac08a4ed99db2109c76e5003adb615da487c43708211e160d38595034a1e1427885eb009e0584c5286f92a765604801890f086e491476c90050a063b4a802c1611d51400e0b0811501e231166228ed8921f165437c923b121d311609a8ea88f0b165437c87851bbe14fcc59490f953a02145304785834a62940b481610b2a13ac2f591e91d19069ec5281a50b2a1be42f8854109e2243c0b481a50be217b4afa8161018e01c4a9d874924763a340cd81590aa615b462281a72b460e9c1ce8e9d1d423a7c74a8e9900b211f41e08469050e1e12622cab7010a29a2487d8a5034a16542f884f109d6150429f85ed2bea1be4c5a953b0e9248ec4878169034a066cab4815902aa61042b68017005603fc1fc8c451d3a3a847458e9f315611a4a5784051b5d311662280851ad5243e0b48161018e020403881a5071e402c806900500b211f41d3839d20063ec4143817f014a2034487835eb1770554c54c017315162e63809440b16f0b2419358b5b14a05a40d285950be213c428b85ed0b321be441b868f0d764ffc74b55a3ab4655a480258b3a47630540428ca2b163067c09658afb0623a52c56cbe7010a2e3ac40c051005e0facc4058a5834a165402298a501be17c429f8068b1575ad40428d0b02422ae2c53c0eb314d62a601583f8af5f00b401597aeb14f05f40988169006647668ec81c0a6b305f4c5393590245629e0988f92b14b06942ca8045240e019c22385f0b14720ac3c0541181be5042c50c0430c4a08125a0cb73147e06e45a0589f94f6167c541589d96a62d2c2ce8b48a77f033c9df589b964e2bac1078b72b13307ac14f821cb12f57bc02180ad2431625611180bd0259624e020811ab12304b409580ab002e019ac47c49707961062450c6312ace1f44450866ea86750cc2048009001e0822c46d88d1aba2a6c0d88b42b11b62345bb81af15a562360dc81b714851a6e246869ab11716442d48572b1130a9c1115887854e40fac42c47b095d62060288206b0f70144b779879843207faa1cc523287161b62ca84bd2be1139e2c6810909cd61a64f09642b0cf219442e881f10fa0e6cb3885d2ad4f5a9c273576989321192ba1c5ff0c9d58aeb1586a10cfd58562c1889cab531bbc2c79616a6870d2c9a153078dde163c98355a780a25faaacfc51d30da518a968c6350c6246a2857c709215e22b2962c18f00f6038c96851d783264b12874d29d044124be03e807904f224ba01ec467007941b60f684192e8600b417b8220944b036c2f849ab80fa0a7c061499f886e4f1a4b8c0ed02f605220f9c24d03e619fa48bc0f92b71239626e83de8e1f112406f83bf8bb65efa0f0c5f90d01074e34f86b882171a7c34041078b265622029d16105ba4662008c011122e0b6c05d899300ba23bc2928121212254f418d4011922e1c3c16d80bb03a6264c05c80b700a6145c4cf83990b3216842cd8761069e23bc09088e52c22150c4c386f30b0a13244d5838312e2289439c82c90fea22cc3ff885d293256d40858109020e0efc19383250292078400849ab83a6264cb7b8977037226acc3d499f91de245c16d8121133d28963b096f7069e25c416482e2933f017402d831b1d69245e4cf85990732264c4778525134a47ac4618881122d267e05d899f2a6a25aa4cfc99f11de264c05b80a903a2017402d897703723aac0dc806100b6142c77549abac221494030805b102e206440e885d117a22048f589a50a86261c2c295b530ce174a4cfc8ef0176264c05b80a900b625aca9a95a712ed02ee4c980bb0a2e267ca8388c3110226ac2cf88ef122f4a6c48b49eb869e61a24f4c82707c1271e2ff9450938b007400985430235267e4c989a5135624b62cf8398921f0b6c18d42e58e0e42bc3aa40bb935602ec05b85bd30f256a20e9c99303a60b941cc87110a4a243a172c1d3133e0b940e9490d93c25f5a172c9930a4a24320e9c2e523ae27a40e98399138e1c644e28993016e02a402e892c938f0b948eb81d3017602dc2de839913d2264c054890d03a206e418f90ee925b24340e883192ed1074e4e391d71326289438c82e50e2e287418b89c5132601844f5892d03a643a24f5c05f00ba142cacf9080938f0b948eb89e90e2a264c2cf8711138e02dc054805d03a2243c0dc812120da1ca483849e9932627a41cc87110b3e27aa8ebc2e512ee475c2cc89932c2a25ac8f288c5103e61e44d5987b069e1f72c3ec6e50dc615cc3a3833eb0f749fc48b58798b3e264ab0ac71930f1497e2c3889ca3af0b948eb874b016e1c7c05d805b0b7a497c18c8f46a4bf475c05b82e50e3e017c00e9625069e5c1a8ebd1d70e3226aa8ebc99305ca02a405b81d111de1c7c18c805d12ee5da44b5499f8a46264a31ec7392a150b964c9925f23ae61ec2cc85230df649e446088b9112e1fcc31e987d0e3225ac38b899f0df60b9416f86d3069e1d8c34798810c7118f637d8717133e1c644b585990a165854291927911721fcc46088970c7a0d3c1b4897131070b24170463d8ec61a3c31e98818cc224ca92fd1d70e3225ac030805f00ba61f492f9087024223bac3fc4c90a21497e4c9987b23ae61f438c896b0a461bec93c88b90fe6497c36a850905c9497e37d987b1326))) (q (ReplayFast.packedGroup 6 0x23ac0e881b91dd5634e0598015004a634c4a858d9942e19744ab58d7804e005425e84532162113ac6ac9530166005401298d3843e3c4c11482051e01597634f965d02156346016802b05b15c261a4826905360d0c0cc80c284870d24c6882432e11634601781532dfd633e2fc802b048e0b5ca2893cb247a126c0a98464ac3f0fccb0f58cd848e0d24763827d3197035c965577586a65dd4beb58c98b122272c63c6ff14fd5d66bac8cc8b18b036c3c458c38ada4882c60cba319ae07dc60e58a783ee3062c52c6f91985241612394a28ef31de448258838286329ac23c82d104560c62fa94ecb0171bd4657577d8dee1be4bbe8cc4af671c0cc2652f1808a4bc2560cdb70a762b02bbfc6f912215d3e8f486b69597130435f4ac7958e2b2c56956f98bfe1a02b3ec2470496080aad1c70d2e9d565634f901b8d6e406c35c5559b112577435c54d9a2ca425416e919ca7fb0d448f08393046a59f29eac73924014f2607a802ea76f51fcb07537580324eda99dc2fb04394ac635695e0a53b13b42a4528b81b6072a8f4c4a1308d47661ac87030cc242ec3b992fea307128424c9426a2ef066cc0550bb841e620a4efc9df1e1142c61fe853f07f142b637c85930e91406eb4e93e524e540662ce93c88a27132438387550b3e1464289501381d605f4b7c500f8b22055a805c74704f5402602784f4a0030d6416483249f671bcc53b41f98bfe45da0efcfb303be07e27e0c0f301ee15ca7dec69d284d3ece0b481f89f5f465c31991569e831b8cbd94f218e1a083cc384ed98922105a766d1e106a24a2a74fce9f2262460c11391649d3f3a7c116822922a93a7e88c822b221d3a361ec880893c32784a904c45805a15cc23249718a8249a24a1cfef08d6472249cc93902ca057c7e049399f6605a4858450d8a1a3e62495d3c110eb006c03347cf9f3e403c0b0901e8f8b40240b090188a1b406c0b0900a88b340040b0901288233e5c7c68f990916075c1dd841f0f9d07e67de815f1f5d07c620f84dd168d077e0b290ac838707dc67041bf98ea07dc60741a7818e05a448293d50385051e0639027217605ec2864035806a095c0fc808a810f165437c923b034a629404384f103be07c42ca85eb034e170437c8411009e031c1c7874927fe62cc1a381152b0200a40748c4502f606fc3de87a7028e5fec79083231e79104622c81a50bd6170402780c7071e54ecac08115188a05ec0df87bd0ef24dd420844599d6604d479b4411a85a3c1409a8eac86b7088c10f82f7253907c60d38a2c822717e408941df8b2a069404384f1267617aa089d80126c104460f8824c810f62940d285950f8a044c09b80870be217ac3c297e2810f1f140898137018e62940d3803309b217041c798a7128601c408885db2bea077cab498b126725a1c014835b02f606fc3de87c30f761e9c3bc880f12e202240438553049e1a3492284111e8611a47a044118b020b6c03882f105ea21d47b88f5108b2104243ac07108d23d947a7847d08234e24208878306be581c495441185020a441268f0a86b73b4c7668ed700b211f417882f51d9e3b2c0bf82912561077e063838f0b823afc75d847d06b605ec75481df1d7a11a4bbf890483bf12640ef435b8066031c0df87bd0f4e1de404484691d7a1264aad85530ada5564754411189d614fc3e28113018e62940d3803309b217041c798a71286069403885950df217b420881111d863aecc0a818100b212240df87bd0f761e9c3bc88750f06021c1ad8ea912723a347588e9f1d6e0a1c9ff98ae9d3f066419c94169d1b0a341298eb7074262ba49cc24f030216e49ff85532a7660c42d2828704a61d2c75b8eb125ea0bccc5a435b9d8605044b894cf1271044629f81a50b2a17b420884eb0f8a031cc5281a7006613642e0838f314e250c03886f92ad2533c088817b037e1ef43dd87a70ef225c49c08089010e3a3474f80590f060d6c7a085571e8d3a7e7b585571ec93a3622c8f7309123d921adc24f06420a0411b835b1e5a155c794435b849a00a40f882f90255044606398a52ad21f1401981a7071e170426c8edb1da63b3476a818100b206fc3df87bb0f225364088956901d204ac95d95352d0e3b3c584835b1639044e06381a70f8a00cc26c85c1071e044a4a1c1a5071e16542e084d90a824a442f591e931623aa4760817b01da04dc8ec411383861efc3c881128f8b1654c5281a7034a3b642f887c50bda3a84afa89428f8b06942f685f12bea031c1c785c11d423a7423e8e8d1d1605f40df93fd0f893a36afa8e9d08fa031cab493391d1a03a40bd81bf0f7a1f143d38859029212b42a984691d3e491624c955a9db362940d395a3034a3b642ed87851d46491474581351d3a10dc5194ed98b2a17ac752853f0a8213ac2088e9d0a163a2cab48e8d2b2a533c76c8b48ab470694c5298c12ad247a42ed95a30836104474e58c188361044c528e9d071e031c0d385c1314a3a340bd81bf0f7a2104c6085db0f0a4912c60d5951d4a16e42448e9f317f0f042ab845ea48b3a8c2818e8a9db3155c74f47858b2a176c0cf84f709a604a20d3c1a70f0a106c76c8411034a62940b081691d3a3a34ab48e8b23d2176c92258bd8aa6055a8f4c59523d13b662ca86f92a763b62159c25305060acac5ac1f124b53b662ca81a509e217acac081a70f0a) (q (ReplayFast.packedGroup 6 0x23e628486b70d3a4f3401c88f9084a3afa47ccec50a131afc35b869d279a00e44f389ed004e1a8492096110732067c4ff80c287f7584435b86a10d7e1a749e6803913ce27b4013839907f63d5c9f181a113c50fee35b869d279a00e44f686bf13ce49041fd82dd1e3623e47a443fb9e921afc35b869d279a00e44f396110d4249044f68027299a3dec779817d019e37cc6f7847d00b20aac1cc88f91e360a442848edd03362784061934f01ae3a241fd8071009e1e1c7538799118d1426148805900e61e1c20285090a1e4bac10a821703ae07743e9823293c70b044f149ffa6d227742de49ed8d6e1a749e680390f56571a4f3d23701ba019c02289e7084e108421291c493cf279c8e3841f23a9279e20e8423239100e601c87ab1ed9278e4f083fb00a251341fa49e18a8216f21fdc3f525465132013c015004e540c47583fa91f31bd44da84eb06b51eae0a586be80731afc0a5803884eb0374036414b81ba01aa01cd6110d6e1a8492086bf0106533434e83990dea48dc7b38eeb08563d640a593b5007216d42a093690b7e26d49f1819f1e263d3475d82dd04ea39fc79f93ff2fea093c3cb81191d3909d613a941280730e6435f86b724821a8434e9611299a3bac2a989dd0f563c4ca6f89b51e02136427885bd1d3a05e40cf819b00723aec76980ef0262057c47c814893bb1adc35086bf2c2215042d5934f13ae276633b89ce8f570e6435f86b724821a847b39611299a3bac0a597ab0f55275ebe283f48f573b4c4e586770cf63c9c0ed89cf09e216f474e81a101da057c3d58f4c939f521c1fa49cb8aee5bc42a4414b89da17544e18f6508f616d42a9856307ea3b4ca2693cb02f6014404794c907ee39fc19083b902c2117c961814a9387158492249b5a9be51344da8225003200b41fd49b58dea1c54396821f03da00649e949b38a3e5f8a1ccd53d1f7e1a7caca969d0d6e16642ed8398935f16342c78d9c9347207c98d44e189921474270498fa3ca49b48f047cf9bd61f3a4bdc53f25f1259e1f6948d29f9257637e92a092af14fc6ef4083aa06020c49b86671339254e4f095fa8107020c05a802727c210624a8c25504a6409a4a6c347222d252637286e90c9911de0428476928b1624b404941a19e18cc860493d9fe63ffa497cfbb21560594808490baaea1afa475c0b50162262c2a085b68ab713342ad48458c663dba309c07d00f60b3c91e450d9f6a1432187c94d061e39c41288e76861f094c12a8ef88107540c04141d99f1618547cb40b38b7a16442bb40838106029c00a92188107184c422808311d6268cc6c862f0c661d2c16d80b300f2005403e802500f6545410f82051dea3c2c7658e731e3a076412a890b1e2241ac187823892170bc43ad8eaf0a163c62309c845010602cc058890b0c26287c51189d92b0a0e244f3835301660054012821f12a6081478882291df9184e4858845010623ac319892f0cba255c05980b1004a56141c4821f12ba25043098f10925f02cc0588025142e286c4eb95850712278c1a9821f1e21242e422808311d602cc00a807d004a01ec167923d040e268c319890b12ce263c10f8ef49217197449b4845810623ac0588023002a00947df88450c66270c485812f12a6081409082291d59244e1ac91f4908b02cc0128225016201f403d8f0b1d96210c37495431e223c7c1a28323139626cc1ab89dc908701fc03e8684810702cc058807d00f61a9404188430dca1c6caa148438bfe020c05980250ca64cec32980830d4a24f439686a5108a210c50b8a271416255c33489ff31ae28542ce8f46908b020c352807f00f621142bc86e30dce1bac329893d0e5a26a2422c6a50106244c03f807b0b2215dc37186e70dd6194c49e98d70e5a285c4ab866913fd210e352894882cf05840de40838d4a23ac02c807f00f201bc03e807b1352059ca778945125e41a44a88ea91cd63ac47618ebd0aae12241e0845f051a155c19188451086211c3ef92cd0f1a55540a58083001608e24bac831081124be0b394ef128a02d40588949131625d44bd85bd00fa01fc79480791cea1c4c01380152ee649a41fd85db125e3c924bdc94913161c4c03f8079004e005403d83231cda3b54489977324d20fec2ed8ed1125f26d44974975929202d405885bd13161c4c03f8027002a01f403d97730b2249a41fd85770bb61bac4da8345139d25460b394ef128a18b403c802300fa01ec2858e871db63cb4191828d12a220bc96f87a7296252f47838165268a3a924a8c07f1ee60f042418027002a102420d842107f23d824a2c9451d6e142c7aa494580fe3d3c03c8e7b0e26009c00a89132ee625c493483fb0bb626d47a5892f88d627b2489c0b5016216f20b3c7130e5a01ec03e96c12b0a059c4d789750c270d4c4bd4167802a0094102807b00fa5b0403c8e7b1d9e3c8c6f48efd04aa184c0b389408c2701f479180791cf63bf412a82db0162008c00a8229045a3c4479882f527da3adc7738797022a3a620b3c951128a24bc30982ab27aa059c4894f1f92060d0603e807b06813bde03e807b256d0d061a38340929b39d477b82571e3d23ae9f088ea8d4b1c5c352955c929302d405885be927b02cc058807d00f60bbcaa148ebb1aa6364c69865d0cb602c4011894931ae2534097893d1d760484475494d929a02c40539585128a) (ReplayFast.packedGroup 6 0x54ac4f1894293cf26ccc2b49e38c2a196c8b6909d237a0b7459549b3936614a428f8b46936728cc3e1c51b146d07c61fa87cf0a1a1f0c0f8893909ba107c54f47c387ea07c409b8109127204cc20f907304df18546b841f18a063fc20a3d51b004e58441cc80390dc21424a1b819b13ae177c0dd86b90d1e176c0d0819f09861c4c9e687150e8e138c37a814703e21e24926826b2a7626ca0f8d44d07ea07c483d9033026243820f8c1f1026a04dc7fa4147aa36009cb08839900721b8428494370336275c2ef81bb0d7219ec34787150e26477c0d0819f02f2176c26185c1279a1bec3a384e30b321bd40a3924d2a7609bc3a8c7cf145909be5628a970ea2237442e826f1f620d5c536426f946628d49298a36828f51341fa806b028d06ee137954e828f06ec4f381f1028e278ca6b8f0903821f0c3b689b511ad07c686e90df202224bc0f849e79f6240ac89a81f1226d278e1c88147a23e446c7e4846b028d06ee83d87cf2242438489c9111217a03341c881ba93c30d5c5d749dd9a1a34d41a88d5693af0464271c027073227744eb84e293bb124c93489712e6a27824ebc027073200e42a08399004e00e4a8d96110dc21424a1b85ab0e2a1b8c3a386f509ea16e433f89d72a7648ecbe293752f8d275e18a92149397277c11682291e1926d61158ef4936726cc6358a73196232444e58b0c936726cc5368c7718d22c1c2948405035e43f24d9c9b51365272e0d792e0936b49c453a8a5d14e229fc5168357080a02147ee49b395065e846508b1d024206bc83849a38d1a09824a0c4cd0a211426c0086a30d7100e624997350b79009eb0883990d7e1adc92086a1004e49a490a86e32a36533401c850909c61d1c2f8922b0b7a02ac0cd85772db6513413882c489c71bd427187488a131bd41d393ff09c742b42ca922a8073584435b86a124821afc01392692a36533438a86e5242a00e42cc83991346138c93082bf07420b0c0cf819b22ee01ac08c80950a1223e45a389b3146523e63e78fb111f20d6467d851f151123e6548851f1a4514266bb8d0516a653d455544e38dea268c3a4857b0d7e490435b869d004e485493486e306b61c5437d86e500724f34350868f055616641cc93910a1216442df819b22ee23e42718d931a0a34b45a98d8106a2050c4a090d291f3353468b8b3f1a8a050c34345098dea268c3a4802724d21c5437d86e10dca00e435b86a10d1e1afc1558599073248ac2de856122ee1a1447c94c9289a14224d1d6110d6e1a8492086bf004e49a4a8d94cd242a1c5437d86e10dca1b8c01c868f055616641cc86f50e8e0e9c2f89861245616f40cd85770cf6521c1a288f90a13142440b88dd0ea234146a698351a5923e639a87391a59142642e971113ae14242718d771b1e35ac37988f889c71d4427189a311c514266a185191369138e67595831a2d009e01c86b70d3a1a8434786bf05561664b088517004e4fcc28485410baa1734383875111ba238c444881f09c656144ee89e3139635241cd81af1699272e3f1873505561bd463f945b1396352c6218bdb169e0e6cb5f816b2a45278e98d8c909397222437a945b1396278caef8bd30b1a2b8a4f1cc3f0b1a2bea4eec6f5154e2a9454a8a4f2636577c548945b14c1138e53985990ea2237c43488dd111227744f88d731ae233ec92e8d6d0b564d3c27149dd89925ddc0908c6a8b9b0e646584509804e4fcc28b80390d6e1a8434786bf0b320e642de85b50342066c2a48593099e42b42bb867b073217346c48aab1ad6363c2c386890de2142439686e5068a34b439c951103622d4a2e6c7070ea2237447088810b9a276665485871945173639a89d70b9a2764552929b1699276639a89d70de2272c44e96510d125d4c64849d79aca360c34486f11139272e37896bf113a1a2461e49b59a823524b368d4291f31a2444e450985560e9c1fd8d4c89c730fcaef8bd287f706e49eb85cc804f1adc35086bf2c220e6401383fb033627849a784e30b76275a271c3fb0336009c35b86a1073227742df43fb87f6584435b86a124821afc01394cd07aa145c01c869d0d1e16641cc85090a8217544da89dd0b7e067c0d084e3154e2a7c5558aa10e1623e2271c3991962145c15589d913961cb4c0a86fb020a1d4446e885d0992138a4e5c2ab0a2e276437a872927fe272c3a888dd11c6217440f89011a8a13241cd97770262138a4eccd731ada1c2c26687512eee238c090881f19f6561438a8311059e350c98d8d228a130e6428485b493971c143848d731afa340c480958506220b3c4328d4b134634aa47cc751292a2402284c3fb2c221adc35092410d7e009ca6680390d1e16641cc929d139619dc2b489d909e227840cf8509302a29ca284c3990dea4ffc15583152d8632c43838c910ea2238c4d18c7e87f709d435f40398d7e27b413a96110d6e1a8492086bf0d3a4f3401c89e713da009ca6688f907f6109477689e303363b5c28484f11d4204c40af8405147d142635b869d279a00e447c83fb084a1afc4f385090e523d0a284c6b70d3a4f3401c850913c6068447c83fb084a3d4435f924113ce27b40cd8ed7136a3c5431982dd2c221a8401394cd1dda31dc35f92410d6e1a744da831105a63464750813102be28fa4f1d2410d6e1a8435f869d279a00e44f389ed004e5844061839913fd))))) (q (q (q (ReplayFast.packedGroup 6 0x78c7c58e3900c539267c78f8b1f2209e41288e489c7307bc0f58f8f03ea02bc06e8f9104f2094471c843b1f4618a40ec8e49845a2e3271cc02d246938ce91a80af00cd37960c993ec8cdb0eb47c9403d8776379423e80830cda386430a8f9101a235cc3198f8d054e38cc24d8f9b187a518401e4e3381b6016c9b580c31f0a0654b574e25845a39a470c8f909ae735cc2044e199f2619b402d808323d23e841d693ed0322380e2858f849bdf3e6c44fc67b1f1d19b66f58f9f242e3e5c1dd8de51f4a06b431794ad1f2220cc9b1889f03b219b438f932f1f2537ae06d84010946145c6f5844b00d537ae022921a9bd303442594de5884610747348db59f3e485c7cb4d9384a24c526c4c2f51f2535ceb56866e8fc30a3c3f04d4b85de3e4a69ac3c1077a3e647cb8d2b887601b268dc0570f1a0824423800f08bd1dae03a95c28b43037c2d0841b0f111686149848b0c6a34343b585a09a1b08ac7d1476b8c6a122c41892eb0812003c3b54cf7819a06045e34c3f987e3e3caa492dc987f12740d0805b296e0ce406d8f8902fa50847c24bc78c6208ac1428bc7000e552a5e3c28500ae53ca41fcfa3035b0a24068847d00b210945e381ad2bfa08ac1168e691f263e347c59367259e3e247ca817f107e52b4004878d1026507a41fc289107d06b60d6822b045a39a47c98f8d1f164d9c9678f8907223e520d6c62f084a0a2423e81ad081220fe4198879283d06b6144862f08fa06b42d0c8a50d2906b6004828901a22f1c15a862f084a11f402c8df51bf2220c33786730d16507c409883f0f1a213cbb084b30b0e06b42d085232a212f1e14487e9107e507a595cfa304524d8c7c54ae19ebe10747bb4ac58a7a14e455e4a6794ce2ace3468ab295371a2c3448c4e94c71a245314a978a6e14ec6da41df83be5402549c35706a633c2546c9f115262a6a526d737148127c64f88a8c947b33dc1ac8d1a942f0d2450b4a3594ba2bd40848c1890ab52fc82947c18f82417c2358f9c8f8311b42338f9a8f2f00b40f7862707f90d560678055026a171c21784b310a6213c42a87990f061f0496483552b411df615f8a610efa1bdc37a82bf146a0c5c71287971656485caec936728224afc61f8d351a56293471c8e490c2a08a42368be48f2f0afc37a8a35062e1df4712929f1c32016c28185011c8a39340ca8796946b1bd415f831f0efa1bdc15f8e2526c638cc51a8e4b242e504495f8d351a563944724861508da32e251ac77d1c4a016c56293350efa389436c86df1c320c2c2818501032639147268797893a2f1a3becac50df20afc3cb82db152e624c15f879705b62a5c37a8317049e383c51a8e0328561dec418877d0d6a481c51e8a4d1caa390c686843f1c8a2a561dd94ac8efb0afc37a879705b60c5c707824f146a380c54b81a5158a1d0c724877d1c322b8459585f1150d1df6a15878110b21df43e081690066031c37a83170df205f4098941d277e170459585470882111c20d8e451c8611f49fc4a35857e1e5c16d8d4a8f2f1e5c15f8a3505820aec54a8019043e2d6634e86b6946b2d6416082bf1ae62a5421e8a349ae71ad43cb86db0db20b0415d82bf0c9a087c00c8a9496b3069416082bf16b235ca6c0c49f30be192401684188f2f0afc5308797034a2b1416082bf11462b845acc7430dea0c7c0358e4b25f22a1a570c1a50e864ce46c09411257e4ae45708d2b1c9a17b47018e4902d211b42e28b589b031bd418f4d73857e29826a1c47d0b8e108c25947979a861bd415f831f0f2d355e00d84128f2f2b1436c86df0df20afc127830d152e380c70c87973126383a6a1c6d90dbe0afc6a1830d1a974afc54b4d438dea0afc18f4d4181d61e6a695c6f51a5534d637a831f1c0534ae18f8e429a1b1bdcc0597951955340e2338c3d19df2144420845c988701441fe4c3f8dea591261ec46731092f4e916867e978f1bdc3a282c1269e4d4403c94e8975f127c35b4b2b8dea5812570c6f5063e383a562c01705820afc54a4a878dea1be454385190a463322543c6f5150e6292557c49f08312a5e37a83171bc92a5690c8a60950f147466d477f8efe12ba542c3f51cb128f615f8a3d14c31bd418f8de4949b1bd418b8e50947b106c0a54a3580364f02514c14b1be1289e3898a238d3a5d0a50fcf491e1e08a477d4a1babba62640fc4a17a47a066419e4a158bca48a2505ce891cee08ac73941479e5e3d22013c3990dea009c0a3920b007127fe0cd856302b127c65428a8693db562c77949e7ad662c724f1d73f0401277ea0881ba92870364bdf48f9928623e24ebcedf139708a477049b58dd219e4aa149b386a60d5c6774943928606e40d88ae092872f1c0d78aea91f3295452681b71451051e013814724d20e642ed803883e33a540f88ea689c703fc0aa41f184563a4a0ddc9df139626d44e58ef8828f138c01384932c220e6437286e10e261c54a8d80390a124f3426185df0bb650dc0cf81a1033616ac0a38685068a4914232802b00364cfc08a8067037614343e78067158a39bcae588f8828f009c1cc80390bb6485437085090986051c1d395c4837726ccbf197d31465051e01386e10a120e6401c81bb0e2a1c4c8ef951b2c2250dc2d5819b0342067c2ed85df09864f3427184a313ae051c0fa944d07ea07c44d989e7155e28f45198a35147e) (ReplayFast.packedGroup 6 0x12643228fa50cda3e24c32805b01ba3ac49a6935105363e347c78f950c6a05fc4ba8ea88cdb128c005803d01c211342ee866d03a1191624c84a300160a74758844e896b39dc25a8d431f3112d620d84b50fde3e8225ac3cb0836171c28b84a31bee11546f484811f4a19dc90684b50ad23e2c5578645245e6282337ce7709463e6c3e0847b095912d67348fa3045a020c0fa841b00c210ec7cb81d9096a3e5477093e2896b171c73b84a311ae1fb43f8888310b219bc25a862d311e1f026f5c49f00160a7475e8eb0953b0a7497748e781be01aa338cfa3278a0f2c1e18f970ce23e743e0842b153919c69e280df10e90196005828105123ac47c8406382963e42005ce690016106c7128f99017e02ac473400b9bd63e740058e251f3211ec7cd83cb09023e9434e8aae8017002c7ca819d03423e147d086711cd238947a58f98801737ac7ce8e771c9a39a479480651f12018c7c6805702f20a440058f85033e3b6c7d0400b80c63e3402b8deb1f3a39dc794817905221e1c9758e251f320b7410b800b1e961e6c797c1351f3d3ca67128f99017e01dc0398f9b1f0e0f2c0cb819b1f0a3e84280923508823e7a73bc0cf100d39363168e251f3237ac7ce8e69007a3e24726843b08823e5c7cf85c71c4a3e64c478deb1f3a3e6c3e083bd19de12b2726ce251f3202fc20b4e259cd238946f58f9d1c9a3e140cb8f8700e605e40318f8d00ae06447c480cf033a3e54148819f1f42106c76d4e4d9bd63e7423e80631f1a015c0bc85031f3e01947c480cf0a163e840d0819b1f2a3e1c14880730f0e20c47348e250836111c7d1939d1f2d019603180651cd137ae7268f911cd2052c7348449087e3e7c7cc84ff1bd539367d18e69007a3e240318f8d02f208ac14280cd1c9a106c224843f1f3e3e643199433091237aa726c0631f1a3e8c1158e690156481c03387891f2e076400d862b17b210849018f989c4b02ac0354d73887a3b62417c0cd100f3e2401e8e6880c73ca47348e251f4a39dc0558fa3100e3e643178d7300c5201e7978e251f0a015405e8e4d043e00c438d86431f223e4c7d28289007a3e2406682db1cee05e46fb82ef05d63e54376839111ae1fa4403943106be3e6c3a78fa10ad24832031cf2f05b600f47c48e251f4a3e1403180311f2203344178ef99a963e52031c0ab00c5389673b80ab017a3be410f8e2530be18b47cc8e691ae73e8c7c2803d243201ac7c48043008a106c09a8f9703b23e7ca0883bb1f3a11f46b94ef981563be27a5c0bf01561104473c8e700cd3cbe05580bd2ae13cb625e85ee9cef39dc7c28f29815602f473492190032362410e4e779e5239dc7344f29815602f410e8ef9803207aa73bce770156086408f8fa300623e44116939f1f1539de05580bd00c6087a712c0bd043e02ac7128e691f46486495c80432e32076452b4e25b0be3e647cf8e251bd73e840cf8dea9c4b617c27f8f989c33165427d4907891612042438f991f3a3e6c450c43d245920be0bc82950916142c7d0819b1f0e52d4039879a904b0b6c10e445d89724d320f5d2191cd100960f58f8f005a009400f828f1f4a11749f18fa10a163e64324c649155d11761418ef91f210d5624c8fa08063037414c821f24321c6c7c2803d1f123c947d18031008601140ec97191f260bbc7ca845d1f2e3e8c7ce842b007a3e24067805501ba0a64035835508823e6423e83bb1cee20bc41888251d520f847c7956d0f810d567ce8f891f46020c02f8f9f0896171c09a8649081e2b344838fa5018617bc240819b06aa3e1a22ec0dd28223e7c035843f0a063e6217bc0e126d5049e23d83bd08b900f645082f71f32019401e8f9f1f26486c00b81271bd7140c7c248a19bd63e1417b8f991f464d9c7c58e251f3a50442818f9e85ef01947d180db11423e4c9b3806b1f1611041168f912bb20eb417b9269063d22864508deb80ca362494f48a19f46019402d80db11423e840ca8083093a030c153934d00d610fc35e4db5887e21d490448a19f0a00f4338c5011f3d01967c68fa301b601947d286711f224d8c03592191f16106c0228229114119c63388f991f4608ac06d806b26ce106c21d8f8b1143076445040659f1a3e8c06d8db51f2219c47cc806500d64d9c21d81d90c563922338cfa3045600f47cf8deb1f3a481c7cb83bb084e18cc14280db24324d9c0188f8b03b2075c338403d9f46036ca08806b26ce3e742208f8b007a3e626dacfa301b636d4a08806b1f3a110470c8f989b6b3e7c02d8fa3010647a47d0829d01b61ad47ce8e191f32127c9b585011f0900f601e8deb1b69019624f80db00b601f415180c326d606547c28fa10a023e7c220806500365bb2793c29f1f1e01d414c8f91054e3e9402a828101a21204a794f2582fa05fc7c283011f293c3612882b49e170c040978efd81f65f2a77cc0dd1cd13bd67cd988f1f313b9e1d093909dc30aac25181a51d86039a76dc47f241d3b562408f9c9d9f06843ad867b1d9702cc2df4ec381be037435f4ebfa4063e7275ec0831f453ac602d80dd01853aa603a828d0f0d3a96142828b1f224d4c7c74e89892a1d6c2ed85bc9d0f0f2c9014e7fa5b252ca73bc409295a18b43198fa51f1a018cbe04e7581a210744298c3c9ce73e14ab48f869cdf10747cb8045083601a2735c6331f4539562408fa49c9b)) (q (ReplayFast.packedGroup 6 0x1062325d3e501ca3e549a682dd1f1912d604d8f85093a3e840158501082a3e7c2208e688247026c7c28055013200ac0918479093a125c2488fa11f363e740c580771cee1e3442c85011f3e12d420a841b087230f47cb44b5824602bc00b840f00ce39a2091c02b024648d211cc03d0ce204d47c441239cd2048c3ce8859083600f421f843b08823e247ce8f971f3e171c33784b51f2208e46f58e548247026c7c281230c7f05f4403412381363e1407481231cd200f42208f2f1f1108e604d8f8500aa0264015863f05320a6c14b8f8d1f2a3e3c0c4807504721e1c73b8f9d246a10fc734463f8046002c05142b98052209211cd2eb274e42da108c2db044107ae3d6880f0fbe1ea497581db05ba08e410882af2711026e04d8145802e02b40f540fd905e18d4ad28f8b107e16847ce409b803a008c00587db018605147d2809b1f12038c17b96931f21026e04d8f99028a3e94011801d00161f6c061802b01fa12047ce84c1278103f607c8f8702f6026c7cc80fd1f360ae42d2c62d311d0ae63258f8d00ae03e47c380730132008c00e800b0fb6030c06292fb10f2051434a8fa4813705147d28f4f0046007400587db0186031404d8f950c963e3407c8f87013218d42458f7281fb05147d28f4f0046007400587db0186031404d8f950c963e3407c8f870132121c07e8f990c6a3dca07ec2b90fb603f407d802b1bee106438b8d8885730ae47cc81451f4a121c22b8f4f0046007400587db0186031404d8f950c963e3407c8f8701fa0264074802b083218b47aa8ecb1f410ae60a28fa50c963e3431a8fb4828b3d3c011801d00161f6c06180c501363e543258f8d00ae03e47c3807301fa03ec04c802b1bee3d447dd8f9b0c7e0ae42d286ed0cf226d47c782db03b64d543e492eb25be21043c3823d028a21da15ccf510fb637dc00580f901f603f404d8f951f763e6c7a78023003a030c0628f87013203a41818d1b071a0e2c190838f24c23e4415c87eb0f4e5554358463f9bee002c07c80fb01fa026c7ca8fbb1f3618b431f8fb51f313eee33b867b1a361bb27dacf4f0046007400587db0186031404d8f950c963e3407c8f870132120c7b9cf7302f6201a7b9c073042a0b6c9b94f5580ae01cc0c38215014a0b6c966838d064255527a8c023003a002c3ed80c3018a026c7ca864b1f1a015c07c8f8700e603f407d8099005637dc3ac875b0dda3e840c386771f3612142ab878d108e21de2ff88769e9f008c3ed864b1f1a3bd67708fa29a371d6418195428fb702bc04d8f951cd24fdc7c940b388f2127c250849b1f323e84c5f8f9a8137192c7c6805701f23e1c0398099030a026c0da80b308f2127c250849b0f1a3e647d08f9b108e62fa059c09b036a03e47c381850c963e3403980fd01f60264011800b1bee1f6c316863f1f323e8c7708ef51f1e02cc33d8fa11f3612242ab8d1a9deb02640ed832325ba1f2496f823c9dc3002c11580a31f2102ce33c867b0d5a1bb40598f4e8fb7008c00e800b0186026c0da80f91f0e192c7c6802b0b4a1f6c7708f9a8fb700ac04d8ef5155e3e640da80f91f0e01cc04c81850c963e3402b80fb01fa008c00e800b018616943c688470782015c0058df708be154c7a786ed0cf21f6a7a7c7570b7d3bd604d81b501f23e1c0398099030a192c7c680570056008c00e800b018616943c688471f423bd47cd855710ef117c1e088769deb3e1c770c0570cf61f6e3ed8f8e8b4b16947d0848910ef2abc7cc45a580162abc7cc847d1f3a130c34f85bc836b0074011800b018a39dc06184951f39026e07c8f87030a192c7c6809901d20074011800b1f4a3b840628e7701863e7424884931f323e8431a874f0136229c34d409b9cee3e742498fa1091e3e6c2ab809b259a21dc0a485a50b8206d491c8f889dc33e9477080f91f0e01cc04c81850c963e3402b8ef525f621e47a78fa11ea218c47d14f518e9e026434d4f4f9dea00ac9e78f991f2662c43258f8d0c6a015c07c8f8700e602640c292fb257a03f407d80171bee0b6c17c90b7042e08543768f8f03ae34347c58f910bf259f4a644ef58916121c77a4ee180163b8438d812c9dc303f407d8df71b1317fc376464b9b123b82324c6430c961bb204cc28100520264324821c9e973e7477cc0df1cd1192677c8fa50c923e6404c800b1bee0b4c7a586ad0d5e1ebc07e84d71f0a16fcb574f4b81320a04794c029043d3be604c82810052087414a8f4b1f29192604c8f291df2026401582950c923e927a5cd4b01313ca604c82811dc300a410e4ecf9cde39a2752c21f0f5f1904c1646b19f420a4e3ad8ecf09ae16fa04ccf8d050a3e44005802305020264051ceb11cd1026600e8f8d1d4a3e741458f8f050a3e441488f9505263e9404c828101d2002c6fb84a11f421ac4051838d23ae0e2416d82d31f120e3c1d086790b8a5f3418193591f09028e1498fa509363e6c24f8f99078212847d0828b1f1e0a447ca80a301d20c8419c8f870aae55543d7884708bd1ac614986b11f493a961498fa5001612547524edb8eba1b8433f4e738316061c7394ebd82523e12677c48109463e6c3e0866f077a33ba726c1811db51a661c5874b0d31389600581288fe33e643f8862f1f451fc67cc83bb08fa106c336c4091062214c3f746459f2e3e641dd847d00b201fc20d8e770016) (q (ReplayFast.packedGroup 6 0x3e7c21f823882bb015c7d1808300b600c43f687e925d650c410995671f3607547c583cb008600ba04dcfa30106019402d800b01ba4d447588f8f05363e540ae82dd0135057696e87cd101a1f2442080dd0062002c0e081d7101605741b041d7a5ba1f2496f81db06a608f20e0c03100161f2c1ae815d9f0e0c840ae85530ada3e6c2438d3508bd06d601e8f890062235c7ca92bb1f250536142847d084a18cc6f4885310624bac9e8414589360a7475841239f1206040bd8fa1122e3e1a080c03d1f1200c42e293391f4103f623e841d273503a601e8f8908fa12847d08e6f0b8a37a2059cf991f1a0a1473b8479107e3e942508fa11d9e39cc73594328137026c7c240a388f6340a04dc0311c4902660728a9c806300ac0918f9901463e1c01884790912120c7d081b51f3500c60188f8d01d23e840918f9901363e1400585031f3e026473b882f01fa3e747c880c10bb6192c14e82970b6e3e947c78635216e42cc0a6409981363e1431f80311f1a048c7cc81c11f2a026414d82a105523e447c78fa500ea076c31a8d0d2ad5026604c80b302023e9204cc09b1f0a00c47c681451f260b6c0e08f9502463e640748fa100aa0264005878d102639ac0eb8d0d1f223b9c1d086991f49075e0188f8d01463e1c04d8f8500aa0264014876b04123e3c0eb8339294a529c7c594c9049e0e3c95a8f90828b048c7cc80311f1a03a40a28fa08383048c7cc809b1f0a00c47c680e91f420b740a2c14503823e9405984a11cd602640188f8d00463bd410a41c1828a00c47c681231f32026c7c28055013218d40808787042a4bac68682171f22075c7c593631cd104060918f9900623e3431a868f01d23e840518f87003a008c005807500ee26847c78f9b093215b406193690cfa58f2018c0e91f4200c414f8f8f00ea026414c8f91105e026c7c28055054a3e540c4878d108e05343c187bb25f6203c060800b02023e241c881890b6e16fc2e0874b038204841af414d81463e1c0918f990aa615b446a8f9a820300c414f8f8f00ea026414c8f91105e026c7c28055054a3e540c4878d108e03040748fa101463e1c0918f990a063e7c2ee81dd24423e6c2a988d4806305340808fa5006239a2080c0a31f0e040407f80291bee3a92018c1231f32026c014821d1f4600c40d68f9083bb1264c6141b58ada11920a6c0e91f420074011800b1f3a124c33740fd803a008c00580c51cee030c2498f9c816701d403b8dee814702cc07e8fa50046002c14e80a301fa3e9404d8f85024605347cc40b381fa3e9404d8f8502463e64059814d89425aba074c1231f32026c70140b382463e6404d8f850016050407e8fa51f2203a405982db036a3e3416e8f951f265abc011801d0056005c3ad9391071a0e74b7d8293068502ce7c880b31f2a03f47d2809b1f0a048c7cc800b0a16140c7d08f9f1d121afa059c0e9105e03f47d2809b1f0a060c03981231f32015404c801d0046002c0a6933125f612d4420880f0a16140c7c78fa11f3e02cc061867b1f360f0422f855326d216dc3a585dd06be0e447c4414d82463e6400e802300160ae2074c82f01fa3e940da8f8d01363e140c181231f320264074800b01820aa41518f951f1e0b7419181eb096a053424485531f421acc2df40fd836a3e3404d8f85030601cc0918f99091603f40ee80c102463e640da8f8d01363e140c180e900160a5c14d8f8f1f2a0c8c16e850b0a06234c1198fa11f3e1f2473b87a71f3a57540a641dd8422048c7cc848b036a3e3404d8f85030601cc0ee80fd9f2203f473441dd81363e140da8f8d04663e4c16e8f9502463e642458183013201cc02a92fb10f2077431a800b0e4908ce0918f990916026c7c28183013201cc02a878d106a4bec95e81b51f1a18d410a82171a1a003c0eb8f9108123e2c20d92111cd107760918f99091606d47c68635013605047c2818300e6015404c801d0046002c6fa8df905b60b4c08184c704224bec3c68215257a20d4285850f1a1a085c7d08f91001e075c0ee936108121f4c7ce8425046508460918f9901363e1400e80230016031473b80c31f3a124cb5741b5805206d4108882f1d0a3e42108c1b50ce200a4358829f054a0a647c78f951f22084425a46b1836a3ca2338c1231f320074011800b08f2122c23e8fa51f3a0a9c337cef9018506d601481b5054a352c10e41b5836a3e8a25ac1231f32026c7c28073030602642818f9f0a163e8402a92fb101e0c8c9c49425071e4ddc7c441b59f2a05040918f9901360074011800b096a0a9c0da82b988f211f47a580c2836b026c0918141096a0a9c0da86410c5a3e140c180731f32015404c802b002e00740118029001637dc97d878d101e20d415c850b1f4212840618f4b084a10241e08f9b0cde1d2c2df84d7176e0872337d06b113d12d66e289490c9a1b9c08141239cd212d4316812305b6026c7c28029007a3e240be866f1f2a0b747c68671043a10fc7938f9c8cdf19c404d8f85007a3e240be866f096a0074011800b081e10fc7618f9d1f46030c73b82a905360a947d28f91178e3e32338c02b002e38ca337c6710cde3e52338ce69014212d4316812305b6026c7c2802b00520b747c6821d1e4e3afa337ce6908f200ac00e802300163b0c06182a91f4a480c76a464b81363e1400e80230016192a25ac02b096a) (ReplayFast.packedGroup 6 0xd560848b14860b33040848b1285734cb456042b5831e4a2a147c28f15a21464561429f83365d2a149cf451d6a04cc74b428f8a46147455e4285955a2ac42978ab684735f043404233857e0eba10ecae11ed1085e1a38154842b1c54ab4830a842337ec6fe946c8017017c005420993323b920f5c68d1f71077634680850b1e5a120ecc6e128d1075e3c8810e8383092ca9293f2836b6264906865082bb0b8c28088ac829b0d6416481210a5653aa0a2c3572e19048e28e810189920f742c584de81d3481c9b186be816706842de409b848e1a1204cc6e90dc20c22032c2a929a1018e08c9814807b0334091403193e22a341ab8359151d00962ee81dc8017078c73f40099cd2002c02d8fa30106018c7d28099001200947c8829d0d4e030a012c0651f3200c400580251f3a50447cf85031d79009600480990c5a01947cc80631f4a3e8c041805b001611f4212809b054e030c24d80e91f36214c1e089748013026431680651f32018c7d28fa30106016c0188df7015a037406f8f911f3a11f421280b31f1a191c004822d1f163e4c02195ef03c60bac01787af1cfe0ee41e88f9708123e6c4188e74801302640318fa501663e3432386411f4603747c880df1f3a01947cc842508fa00f47c4800b1bee00247c281011bd2215c3b688d71e163e52004c0b31f1a3e8c06e8f9101be3e740328f99084a11f406280990c5a016401e8f8900b600c40be81451bd2214c42b884f10621db420480fd11ae00241e08f971f2a1e0c7cd8045004a5faa0a2c09900c63e9406f8f9d01ba3e4406280af0c5a01947cc8fa3007a3e240058df90b8217147d08145050e4e4c7ca414582fa109423e8059028a20b43c1800908110516212847d0fd2213c44c82b5095e19cc3469822816701947cc8fa301be3e74212847d01ba3e4406280af015a02643168083007a3e2477082850166053204cc0651f323e8c041803d1f1205747c68633013202b405780c501ba037c7708f911f3a0534142847d084a02ce0808fc3286502660328f991f4605747c6863300c63e94041803d1f12016c005809b1f22026414e81451f3a030c7cd847d084a12841e0866d1f41026e7c6806500c63e947d1808300b6002c115809b018612540598f9c81373e8c11580651f3218cc0318fa5007a3e2415182a91f1e3e5404d92dc835b011490c415d80c63e9401e8f89054e6224a7097c129b63c947c780191f16486403a80651f3201647d180c501ba037c7c88f9d05060944116847d25650286021933280cb3b0c0318fa51bd63e4424f8fa3010600f47c4805b0016030c14082a705460aa47c68f8f1f2a08ac0ed80650c5a084c04dd2eb0fda235a032c03d1f12018c7d282a91f2a05fc1518f8f00ea37ac7c88fa3054e3e341158057050220bc0328f9d11ae1fa43c1847b1f360f2c55740639f46020c02d803100c618b4318862f1f1a3e640328f9d1cee12040508f8b0086078ca6d802f015a0ee41e183cb01363e5c7cd841b1a0502867d180630c5e3e643188f8d0c5a02840568e39043d02867d180630c5a18bc7cc80651f3a120473b86311f1a53847c7828f010600f47c4800b0136106c21d84411f2e3e7c2e384b319de215c24b876d269a3e441168f0c8137019ca558d5680cb037c6da40639f46026c0318f9d240e50447cf80a11f1a01947c58229082101960318f9d01363e642458fa3240e3e5c21083bb081220cc95e806501423e3406f805b001616847c8815d1f1e2cac96e415d89724d42050c0a11342019404d8f9909163e8c0318f9d240e3e5c21083bb081220d406f8059010600f47c4800b29c23e3c147815d1e4a1e34417845d1f210576a708f8f1f465774ae88f9104f23e2c1168251171d028604d8f9909163e8c0318f9d240e3e5c21083bb081220c402c868f010600f47c4805b0062002c32880a10086078c01786010c9a0c1438d8f8525566264956817d1f223e3c7ca882f1d510286347809b0ca201940318f9d240e037c02d800b2e32028425c89aa82470a243c340a19f46018c7ce920703b2019406f808300161174724406580c6239c7ce406381363e647d181ad1f22052c0318f9f01363e647d181ad1f22109473b803d1f12111c7cb80fd0fe220c47d088530c8a0282031c0631342026c7cc8fa3084a39dc2458059010600f47c48d4310a621644188409078213fc2818f9b1f423e14091849900ca1e32031c09b1f323e8c0d68f9101ba109473b848b0d1e020c01e8f89001619449a6806302ba3e5c2238f9f1a86214c4188409078213fc1aa8f9a82bb026c7cc868f0ca2018c7d18083001606b47c880dd269a109473b803d1f1203f43f888311f42214c24c80a1987a3e6a031cfa3035a018a04dc68f0136124435b409b9f46020c02d8031013602847c8822b045a3e347c5804303c600bc1e183cf3141028604d8fa30106002c06e934d16563e3204dcfa30106002c04d8f8d01423e4406e934c81435a4c06f843f00d5026e7d1808300ca00f47c4809b1f4206040508f95036a3e44417815d11ad06d604d8fa101423e543a78fa30106019402d800b01ba4d447c792dd0fa2204c34d40a1891a3e8c041803d1f12002c67b8f9105363ac204dcfa30106019401e8f89013602840bf817b1f2a30fc7c3409b9f46020c032809b1f2220bc0ae81b51f0a2f1c24089071f3a)))) (q (q (ReplayFast.packedGroup 6 0x536c07481e30c8662825aacb5516be2d5c77a511183c6566c1024d87806604dc6c344b3890212ca87ec0f7263d437e2f881950bd1437697c84bd2f25434e3b085eb1a0617a2314d31f1a3218a2867c09b09365142860c049040942f62c396d0a16f130c35d4d3f8e6a1ce469f50b38c0e091434050ab86924276123827aa0e7055c1a24d9d82a6135c08144e380fa57e219bc199066e138a590cd671b3a0f6c6d44b1f963e2c8459e506b8b463372834c5a31ba9417e1b49041868e0cf281ed1e523de590a5bdcb7b15e219645774b7b8cba199c5bd502780b601049e450119756402e0fb8c249fff163c2c58b469fe746ec968916484a7002481e825320813fc628e8cca92a325440044fddaf8660da7e4c253117d3f0e0ce819107625fd26c3c0ed02ca4c62554d6fd1b0e14945544fbb835e5dd25a1cb433042549262fc24703c127fe2c583dd2cf20f422b5c56b2b0227fc27b4c4d989a36ac3468c5e989b1a2c3448c4c9f731a2c3448c169f6b02bc05f81c89d1b196c2fa8e8c9f4b1a7c3ae4fa38e6e1ce464248a982863e1a193c7ff10e20c9c36a88a88ffb0d443fe8f869a5b27846964fa18cd62e9a737c6650d1239ba7cfc6ff0cc21c8a7cec3531f253e6e5a7866115c53e5e3a385e90be216647cb4f99893611927cbc1a512a53a2e09a8e8a9f270e5498692fe96872d0c31249e793ce332a6a4cd491f253e5611a81f89a93199c3358d489f275b8c5e44b43a8be07f43154b2fb0425c823f5c1430b061faa58fcb21163d00060b2800096432cbc5a1835916410c161828a789f2329bc0848c829f1f0694c154f8d95022c6c0848cc89f1760146474f8982064ee2364d2e70d9260227c3c351316d2cbe1a98351165d3e160db97d69ee747b4a6a4f55b0ea41ca7a8c6f319293d3e3798b9e9b3314dc6cc4f4b836e5dd2797ccd7162e06dc64d475b8eb6518a146c291051a454a2e5c4330b953ca65198b3f03722d2a793d1df044a0a9c0f04f25862e051a78ac14128e539fe64483531935144626685a30a211d561ac87549b9337246e7416782f6059a6a5c6891a95340e0718d02831b063473f486b8a3621aa735c1b91cd512d616984b49a87033c6a14ed58e0e5aaa159c0c9056515560c38554830b3b543fd4001830a0002093c467024d0cbe1cf832e9287175c4a14f0d857e4df24d5c05f13552aee38f8aba9e17164ca2e4f0381b2426277cc7352cfd3bd637994548daf1bcc36b4ee78dde513a770c34b30753b7e383925c9dab55f4baf4ecf82665f82765c34b2fc92ab6556979a980719946014ec387860f3427d4ebf8cfe1a1424f95f69d7b080410281e520153ad606a90989d531bbc6694ea5886e4ef214fc56d053d3a26026928c82cf031c0b34e85822a0464027948a9cff0a5499e4a9588422a5273bc6e32b9d1e2e0c6874f0f152b8625c86a7081e5a4210ec21d15c2108c20f8f5c843b08747ac84291ecd39d61528222987f17d432c851d187d0cbe19793209ce7161c1ee852f276d1c9e29d8727253539be37788b12896222c36295329cd75f5c9868846904b209413f4e698b3e525a72ac59f1bdd392638690ba9c731bbcc644e33843e537cc0e4e25921e1942565c2c31595244e2cf891285cb04841724e038cd23a326fed3012a0d37e615f88252fc937de38996312af2564c15395ee987f30fcada4df588aa4ebc22942e586b20b24172486b8b0a21aa6f7c1b712a537ae1f784f89bd3577cb5c931c8ba351149a184a30ba136d637891f49b13160c0a1926e9aaf06bcbeb4d4b8b165ada69ac6ef2c2d346e29997169a1b17d4ad14d03892a019267bc52b2f1533be378865b0bea1a249188e8c90db1e8c4364c3fac7e186261ec6f929252f1e0d791eb0eb74c34beb43b58b5e16b4930875b28b2071c1da4b2bad8e4e8a119c34b0465186e444885d0c361cfca7c4ad1810a163c8fb826295831ab4a1342d981f60b6255ec54b097a1532558c68d31912ab6293852b0a3a2a7a54ed74f0d7d2a3eb9d97391ade14a455e4a8d80ea4b1a4f8c5e72451272ea16931e936b03840e84975a2a60c8c8ab49078a82485246bc5f507a12356379946491a71c0c459c6ef2611227e39c82c9116512be23e84ae913300dc1ef98a3011121de2f986c52a121a02423c53b28c520fe471927c906b148ca8348338a320402417c3530ea9209610093370409203e9bf86849017111c1fa48078b0e5b923f8c13727650b4637482d305a25c823f5d29911ba1ffc438976b064d1f7e0aa815b033615c23e4cf5d08d23d6a3d6c7ad0f922f923edc08104a63f4a3e9d40924691f4665587cd99461f2e1ee8ca48f9353743d683d717b11eb6acb94dc8f3b2c64663810914fd1e3e06a80948ed71a7caf040a184ca0282392c35106b23532359c48f08c91ac609b93bf0f1e4eca34dc8b10d96186234cc349048e633cb334673869642b2338d88d039a43b2337c59d293919b6346868918b1192e24d955a8c8b37246ec463f8e725102300c5b503421fea13ec247069209f22dfd7f1289916862d085bf1dbe3c1c2e28f028b7f272c1148f190b8a3c522d0cf7b0a1f3bcc2e28f80896b5a1ca51836301f25384188445f9f7a07e4906956c88bb1a744e34411857e1afa204c6a327bd0f461ee880887731b2c8fd4391835e4ea21b0c58d16910d7e015801b0229) (q (ReplayFast.packedGroup 6 0xf241a084cf0b26013c27d80450b5259bc18c8de68793004406284cf0b26013ca40898b0df20d042ea83c90bf21344b7d86ed0e321c442a785a9311655a418c89331c350f262ea80c50df2133c2c9804f09f65204a2d83f9078a0f2478585770b52153c388976f180a4fc246ad27f307e0d3c2cc87dc842317e4085404f818a013c4a38105068217540e688d5009a011c13e8c1514e6324439e873b161a328c04281af042123561a080c5009e251c0e685d50b261c4426786f927621bb408a815301e215dc33e834506f229cc6488c6b161a048446a49478e22164c2a08946809f031426783410baa2564916804f0b52622cb3795690632391c727850b1c35013e00880c51316164c267854f09ea013c2ea8959078a5bec55486f9068207347168f292db617e4376871926063874490979892b303142c984cf0baa3c2c2bb85a902a6153c742495580224dfa4a3c0110b5225bc86983d09267393c785850b245a391a490c1b7035e2a8a367c6ad138d0f462d4875c85cf0f44b1f8100818b1cdc34f80c51af20d046a2873d0d861cec0e986b707320aac2518d7f0a463b9c92c881f0b3259dc1c940c58d3e1b3c37086e50baa031405e80c106f60924173802b20e5031600889210e6e27dc49987630b5e030c06286cf0e2e105c2ea86e128a231046be871919fa17041a08d4513ea27cc0859437216e2d248ef94cd01ae2f541078e411c7a388c71d8e011c7e122c0d48295010a4dea499c01112421cdc2ea89f706fa030c26186b69243175436786e128a20d0405782c52c551b3e2ea976f30921b3a46ac1af1c2d1b3e0088737068235144fb85d50d9e1b0c34f944330a62f541a7837906fa35f467e80c3041e42dc17082ab25051d5e3029768868317541b49443002223543ab85ad0b5e17541b48341068e1b9482f82490186071c931475791aa175449086e50dc21d5c925829f0cfd2486a2385d491ab17541b487dc8f935bdc37183690ec60d1caf985910cf615c22eac73918fd0ce694785d284070ce40ac4117874a3792054c2192f0d018677e812880bf1f2473e405d89922352008c0111265008634489a480230044b08401fa1b244bc2e2912a803b3b947a385c51e85004e2c492588023004405484bd0822004c00f801d03fe513200ec021097a16544b585d50026007c101801d022e018402e958f12be016e7fa902f0a1640d2010c4bd0152018402f805b0042004c00f81ff272a271450f844f074e561c85845cb8a6e04244ff443382123fda0e8c65d0ca907262c887488177164ca3d40b99d5e089c75640b792e215043718dde8153004405480b9187a02ec05b93ed2b2102e605d80a9017202dc9f685cb00be017402d95bd13f256344eb8f54817725dc2e581b9132606bc05d960d28162712054c5cb017210cc4bb805f00b607449ca80a913da06bc49040a9816e02a40e448f793da05a450541d18b9602e44bb80b70152017c02d899303a206e44f645cb802223dc2e58545138924b62a98464817310cc4a38011138202e42a28954921306bcb1045cb863e02ea05cc0b9086625dc030805b0b9655f4a9e89fb1212287422989c50946264c50381b90a76161c2e9887f117a541a2e5c0b9125a256405c84330b9627144fe88f713f614ac02f80610ca21a3c2198977207a5cdc4f589b68b9702dc054805b132607444cc89fd11ee172c29d8eee9333264c05c806100b6114c251899912ee242450e8a070a7606e442385872c4d24b6219938513f628844e2892c81732804a9e8959017202dc500953d24d21c541c5843312ee018402f805d125a271447b89b706ae048484190970c66426a500c9c112a924b64968992938b018402d978c93834ca405d49a58e6e61724ccc06100be574a4c3c5231bf925f63448e7292d7018402d84528c1b1834a7348ef8d1217d4c3b411b8d1222ca05dc8ef016e02a402e805b003a004c05d84d902360724c0a40bb930e02ecb08897700ba25f467b805d00b6266402f805d12d60c1c8f5834f28ad25f629f8010817702ec4d2405380a6424205dc05f00ba02ec73b98732d865ea49098a0111ee10cc4be80bb00ba017c73b98732d865ea490989c50a8a2702500c545002102ee05d80b9016e54541c589772a2a018402f8433136e28041ab8c090e5a1c4c7d789fa81771ccca8a80baa25344a48878635226545b625e86ba9bb71654af84d918b2a17a2604c05f00ba53624bdc59512f53016376833b02212f765ee8c051bb619a46c84c058cc619746c64bdd97ba301432d8c08a2731ba437286eb0ca65d044a450bbaab2083c78d501d8cba08ba7e2c5fd03c6189a3b9c35121761dcc7cf4c5386f2510a49ec5230a3a314a497c92f127905867e2816502c240727e2c00902be3f125b5cb6b0b462dda7d5c07b2c3124be497816902be3eaa89bd70320d63332064c0c91fae03447ea40c98192032c8be51359fb605a48785121814e019a7e5c0850011121e240848d090e474a128c2511f952cfe59f81431a893556bcf851b1aa90eee2368037083a0eec07e984707c115a62b484992fb5447e0a19756a2371a24b2d49bb8a7e165427e428f93760a3a1f1c4dd00760f8a88bc6ed09ab135c26a802e9f131b9c7c451118086486405694db01d2078c88886413141444688b989700864864056911129b5445e0219219015a) (ReplayFast.packedGroup 6 0x141e0ed848d0e061bbc02796bf0fc217d4283889e86c3518c45d87ff200208d445b8143028222e43818359294216648f686ef19560d842c88573098e21dc44f43618dde013c1b0860b1ad915aea3188bb169a2ccc1ac97370d1e61bc5a3804f15f6264cb5f42e3951231aa0deceef0e4a0b8c4848a89037a15ac80d8d470c7e24847d5463fa8722d2a2b5d4632c4a18fc45d88b9118a1ffc7aa881f316e62740a18d451f0a35e20dec9090e063bbc39286ef0ece145c5488c910592145c2ca8703009e15ac0de8fab034a17ac2cc95bf24fa196433388dd11be1ffc3fb9001316e0b840b196bf117d06f616485170b821c0c7d581a50bd61664adf927d2b0642bc32c866711ba237c06688db026a1ffc3fb81bd20020b846bb87be8ad716545a687fd034a17ac2cc856b0fd635ec26790028ffb1ff47c489e0952316540278d291a2e2ccc54881a50bd61664690927d0d12163c3ba4a919a52254c69385991ce634923b3d463117622e43ff8a911eaa62dc59f946311761ffcc5b88b91eaa592c3b381af02862a82544ceef1b1e2d4c381804f1ad61a242c78bdf1165242677787251a0a34046758b2319e6242467f89090a2e1bf4377859515125f5c0d285eb19f21664344858f23e92a26377881719f21a242c7926692131d6c0d78a8885c70b8c4848aab1dde1c946b8979f009e14746b186891ffe35327d5c9530a024a126bbd2eb25b935c628e8d709a9b1bbc44e920111ba0aac94396429a4f013c7e092e295570b8c7778a9f8a3a35da484c2e30a3a33ea31fcd171666593469342e38c7e3bbc38187251212518c45d88b90ffe21743f98a91059222dc17197992c962aac5198a9f02c6057c2704aabac9606bc3b34a919a2e2cccb298a9092132d4c6a68909155518fe7778d051a0233ac5918cfb0dfa16347d5863e97bf199c5ef47558eaa360a80dd4391a4d3fd67778cb08ecf053416491e5294240f43ad90171176231424687ff103e4004c04931b05061d9a7eec5ed157a17aa7e0c6891a413eae3448cf89eab0d648f692e7115a16647aa98b69f13254c3fe85991eab05040834f298b3a254a3b3c0cd0ecd34b6c4c96d693c3597c6bd436186c227845a34b5196a22d1a4f0c58d0b0635b2392c9e119e627843928d168d5f1abcaaf8497284d2786696835113c2341277ec6f129d93bbe1cc886e91d74e14a9c88eb03093b9e388869f28865a740d0869f1f7e510c3ab82a112d53b6e9a1869f0fba488ca22486f90de29ca6c5c6611b1521be586886f0b1e328a75fc69f0d6d21be6578cab136e3afa2afc86f0abd3afe378804f113a22ec8f541f3a8861d740f987569d0b16542679481311616a4a0c4e839f823a12692cb330b063492740c1f71955017e02f8e8308ce11b47404e8986de240c6bf4e7d8b5e1d8273bccaf0a5629ca739d6db1e15395e2918d849c9f63443e94e478b5e391cc218cf69c8f0b0c72344b58f921c64b439535096a16bc0ab4e4793f633dcbb64b518a3a2d423e4c5a90f9137a638088b29123035c04a47d983ee577c15788910fb24072271c1b71bd10cb61968756802300442714e4180223eaa71fc011222d135600884d49c7b00447c44e3b80223a225a1c011168538b60088fdc9c47004475f4b2f80222cba681c0111a050ed600883b4953b004454e480f8022203a0e0c01103810b4600882d09c3b00449dc44098022102270dc01125a5385e00895a680cb00440324dfd80225c22121c01104852ede0088bb69bcf0044a2f4de58022406a089c0110225363600898809aff0044c224d7d8022613a6b4c01130a133f600892c499ef0044a2c4c41802247a261fc0112fd5302600893e6980b0044a604bdb80225f0a5eac0112df52ee600896fe969300449b64b3180224d42560c011296d2aa600894d2954b00449a74aa3802250ba510c011286d28760088b30940f00449f14a0180224f924fec01126dd27ee008926093f3004491340c38022030a4fbc01123e500be008802e93eb00448f149eb8d3e091c4f549f38d3e514412386e90dc24fc491e829f0eb927ae3ab875c93af16a4b3749c7821229ca4e2c5492709270634f986e936f1a2465149998d3e1f743ae86e30dc21c642b994a70215264e2c6858b16891b5e1ee8c3e87a31a7c2d483d107921f7437187190216529cc45460fa82e15d2306c1b91549182e38084c90592183c306860b0c221b5a307c7010992512c39088bb10ba227c30795b48d8f539c363944092fb199c5dc48098b160f744be86c50d8e543c404498b9a96583a4bbc235021515fe2ff983886c315fc1b0496b80226124a1b964083e70a840f987d131691d5e9f88757021524ce34f81d312661ada4acc5ff1f7a460c906895908c9257e333865917b5256601696bc928f004434f86b703a63efc76d867f27ca1b84a21493380221c64aab93e50eb91a96352920d15811f4637197db0ad24fea1dbc34b076d17568e591c30aae4352268c6e9059e4e4434043f9812e547c02384fa818b025ca8f80490c55013e39a8cb10022013c34f8fbf2035013e06285f9009e1a7ca439470868335d46b48d8c818b03140279603018a013c2a3804f07ea1f4472b40c5818a0d041e4c5910b521b9c37085710cee0f421a0c0c50baa16442d4869f0ec6042c1e8832d2c59013e1cc80c5009e52042a785d5018a))) (q (ReplayFast.packedGroup 6 0x1adc03095e116f6128c5a686fd188a2b1c291859f24b10ed62c78d9a86df0ed44d5806112be12f4306836f1a2d0ed64d5806112be12f41da85951bb625ec29f81c70ce25e5c90c849d275e11521dac9ab00c2257c25e80831a0a345ca9a83b51c8e0e9c35f4d1792be12f42088b4d188a295c5e78b171a2e14dc6de866117dd345e2c786fd0e6a51045ecc68d183d2d365a68bd89a0b26ac030968b12bd287650e9342935701844d5868f0d3e33ca680c6590cce5d6cc118be699e733ccbad8725169933ce5ec8725158d2b5635089fa958f2b1c5fe4a5794ae198456a4c458cb251ba601d0691b8d26ae4d580610106257c28a86b697b3301c3308ddc935726ac35b4bcf9b5219845f24b7bad9e2d8632c8667217a2f9a5a6c6590cce302a563c6611ba126ae030895f0972020c5b086b9017a01845a6895f097261bc1d389ab0df242b456386e70dc2181408884650d052b1e33f868108ca0936016824c935701845a6895f30de0e9c1d680bd158e130404a8bcf16f650844d54bcf8db21b843a4867f1356159c2cb4b7b86221bac36f86e902221a0215cc2b90cc2196454b8a56969b020c35c82bd00c2257c20784b930de2b1c18380991e8250840cf8fc30cfe1a043a38c4504992b1e10f94e10c0e1a024d5c0610e3e04642a5828f0f9e2dec58b495f9806257c6018d8b17b11abe05d98bb020d1836041897b0c1a376a030c0610e362d6456382cf06c65a1ca5186af098612ec4d546af958e2d64030871b169a5cd404186af0d3a2d864fd86b8969b528cb438363059e1c6c25c84c1135724844d5815108bd2b1e030871b158d2b463738570958f07e434e8a2330de47f2463cb572486163c3f7c58116c11e2e055971c8c9b0d2c6fc46438d3a61ba320c71f0a9d18360e383a5140e1af210dc71b043514561b6836b081d086e184830b043604949ae443d87020dfc207440d8df2133c37640618d3a0182180c08305f72a9435f40618e3e0c7c306806105f61adc38d8083097a12e426085150ff6190c2da85bd0432133c2c9819f305e0c2c32682d3081a10f459f802e85f71adc320860d00c21c7c18f95390f160bec180821b0e36020c25e840f0326066408387ef0c9a231c22491371e8d231e08388c7260a08245639093234e140c8d948c78dce37ac71e47ef887e10f41048ac71e8d1e6637c89f5176d19c61f78455008213f2320c6b70e365574a9c871f0c1a12f418f843d2e0219c2207c4b90982030a17fd86b11b909a615586b881df148c5f640618c1a1c6c38f8b4d00c212e4353840f15a219342a5864080c309a42cc8b4d0c1a1c6c38f80830f160a3c2a580610dd20bfc17582fb21221fec2de80ab032a066c865807301de1e648d7979705d643b406782fb23320bfc848818905b610346c08bdb236e120414a879b041204c4020904a8f331fec3cc864d0d1e1ad441b917f179d1e6621f8f4480c32d3438f854b051e1e2c134860d0f321904041831f1c9601840c280b280c31c6c0304799969a1c7c3c5821b04d2183438d808309821454061819f26491e2e38d8a228c871fec2de819f2f21145605981a106fe030a134cb4d0c1a1c6c38f854b04d212e4353840f15a21904326426999e654e43808b4d0e3e152c147860d0e3618b418f8e4b24f222e44628867103e07e434e8a230d7a46dc10d85150dd60b3c17f82fb022242448cc826900aa0a547ec8071233246cc8d7847f0d7a46dcbe882ab0f162f3c067839a8a2b392c38d85151b02112cb3492d907f9145638d8e4b0c821bb42638219235e46cc20d82db0106193435e8401081a14541808aa9212243b43f788530f32231c82580f5204e346422a46418c861904229966924921af2679cb4d0e3e152c147871b063e17fc34e8fbd0c9a3a1c7a24671afa219c228ac7010e360c2c08f8514969b1a745a64ceb889e3464c0a4bcf979e199c6b04b4dad1618325a4cb3f16912d1e50086b6929316f40cd85768c1b252438f831f0a9e5bf430649498d3a33cc5a3859519d625245a68cff86be3b0a679c4bb0d6d33ae38d8b470df21f4caae4061863e0c2c0cf806097bf09dc860827a96a712ec0614b4da7821ada5a3c71f155a15345a3460d839a43b46a488f90cce19ac3068d8296971df4bfa4b4787ea1c7c18f91a10f5a199c3358caa967f402427b4b3387260aac35f4b2b8dfa15f42ce9258964738ec27d4afb8a3a14ac53b4ad18d4e103c32847fd899e1ff2555c4910fa52a860d080c295230b3c1b196352d0d2a2639c96be93ef1a3456849e18b2217c42f585ab13ed264e2c1911e92fb14ac28e8abe924355a418849098432609246dc5ff176d22fe1a794388ffb1be459547eb8e6a4a823b3c0f10f9d1d561b680c28e4b167c29188368c7f06dc2cf89868c172f6c376456b86925b7a283d6432d265e121b0c9931ffe358a193c13120250b8e1559784837b0d64c1e859d02860c9c46e415da5c63e3c8fa414d98d60b8c0ae8e7728c622ec45c87ff029a31fc1ac98b71eaa620a0a6cb33029a28ca0aec2e318d606f45a883611ae205747ff858d1ac5057616483590e061bbc28e85070fea23740ae4507a4ce1a246b143619a52348c2c68d210d1225f469a41bd85c631ac38181bd28c622ec45c87ff23da1fcc2b58c7f06b20b24a509737202e0b8480083610eaa141cc1385891add) (q (ReplayFast.packedGroup 6 0xc242fd8595135e2f6c5c282c524d617b42f885990a2e4da42678837295e600a5c2c6b70d7e165437b8b8509422ffe1d585ec970b1afc16192410bf6165404180c32f8a07142328b238b5617b24d7c01707e62c8c69043618026018425183090b2a0d84c018735135e0f54315942d164526be37789af1f362ffca9397cf17092ffe5e886611acd2c8e2fd86f70106189437386e116450d862fd871b2a5a564c2fb987a86130c24c01970f06c21bf468083d517fd34069f9806097ff60645ff4b8f81320674681430980c254b42fb830907861a74acd49af8dde19ac32f8b8f15de549c5f3436186c219ac32f89af15dd311626184bb28052f5e643835319310dbe0418df508a602bc1b74239a9c208e23b3d5690ecd2d765ae9796915f56d4665440b893e5e5a009c01300c2102c28ac3ed27e5102e5eb871f0026145405784b90a965e5c2058b5c8a2b2f5c38f80130106152c6808acb1a8a4e9428a88af30de104415f834b270648741d948afaad21c7c2a58d2902325a0ca16812903221f3c56f8661115e581c5be451597ae1c7c2a58d011a8a01840098acb274a046404182d1188a61bc20882bf06962d0cc108d050a2a09ec1d98311054639046e24c4597ae1c7c2a58d011a8a01840098abb1a525a0c9528d170dc218941ea83f101d24ccc6a386810d1e2ffc622872517e9351e08c86610f3a3a8a680cd290e3e34026a2d44d00c1087e10f97c12dcd345e04182d11a2e0c3428a8d3d87421afa694c51d0a463112692c265154a4f2c0a7955a9a4702b49654c459b6e19845f64bff8992519c26f4bd780c2004ca96871b2b262f0cc31871f17ae0c7c2a5828f1e892f5e03080130c8654b41f8959317974ccc0fc4bc388764444abc4b638a3a2d8a5aecaaf0d6d2d3e5a081af036e2b3a581c1b72f7922be581868d16b913ce3469482861318949ee8626843313ac37640138432600c18488af0dfa49e400988c309e622045e186611b0a2ffc5a74bc395c62ffc5eb48af915e2f0c3308e569787148c5eb48af8a722f2a009c6fd0cd6197c5e58d2515de167c0094641ae6a073a2fed3a504f513cec0d8bc286130864c0180610c820c242798d270bfa0bc49a18d3c8bfb018452c86f7115e1b9c37486e10bfa5bf46948d22915f018455386250c4e0fccb7e8d292fc64d0c45744f380c2086452c8641061213cc6228d3d8bf2189431383f3285a0454a408129017e556cbe244f3954e1bdc14982091a0648e4312922909e60eac35f43098c820184553821914b21c7c37b83c72c060c2408c8d272fc60be417685f90dd9349e1d6923924521afa184cc451a4e5c54b9e8d2724a25c54030821914b2190469e86270dd21b84184836d0251349e030821914b2190469e86250c561ba437085fd06120db46228d269a7b2a9c08c82929a4b19ac32f8bcb094e2f9a68bc0831a2e18940288bdb1a4a0c4268bc6e91a2d34a61a783a1250e5cda681c6e91a053486041862b0c4e0fcc6f34cf38dd233ca553d8072ff218aa52cca590cc219ac5534a59949e197c52c43098612348410f4d27a85a04a2692cfc52f8261bc0ff4d2386220d6c690d7c1057a1ae268bc5fd06223416be094df0d71340e370830c9a030c7c0e68119209643b43ce866111f133ceb9f8626988b3cec0418bbbb0de10446818232861b0c345dd830a97ff167cc1f4bcf85320d6a5e5c66b0cbe2ffa5ddcfc52fb1086603080830e3654b4ac985f700a2086438f80612a5a564cb7e854f00a21c6c1fb83c700d20f0cabc94af05d63d1210cc5fb2dde08643cc4b618e320e0473e4acdaa3e4b6c22a4a578d1a539a463c083126512d6566852f157d10f6344925e86df623c7114061887a211c5b08bbb0cc2018425a8b4d0dfa0dbc4638a5716f2257c3308b7b097a020c0d7932b0a6e36f45e4cddb177b2a744bd4bbb80c20dbc5b084b514ae231c5a6895f15da06bc29586fd26562dee155939496c301846224ac788121ada4d5c659174d12d621e84b5108f0de429dc719288512d6030836f096a231c4238661158e2d3429d8b78908f01845a684b5158e0dbc4638aed0a7716240db8ac71356261a25ac061169a1cd425a8d00887b01841b7843d0d1e14ec423895f097a1bf45bd8a5716c219846af8d3d1f762de25b0c6fd17762f241a9875316c2238a5bdc6fd0cb2199c5de8a5917960d4cb9b97750a6e06944bd8bf096c3207c599453b887a018429d88478d3e2d3229dc0610a762b1c21e85d38d1e1c9229dc6fd0e6a0dbc21e868f00c219643338bbd17960d4c3a991ed0dde2d8425a88ca887b01844af968b0d6e0184041895f0a7610f45a6834f188a50e4563453b80c2128c1b79557169a14ec5bd8a57158e2f3c4238587118622042e981b9118d2dee32c86672eb62ef452c8e6b179514ee5bd86590cce5d6c29d8a5896f7295c29d8ac6935726ac2cf8ac69357167cbad48c79abe19845e4460da9c2536c13b44b58cb2199c3448be686df01844af860d2d161a84030860d06de12d45a686fd0e6a5a1c4af968b0d1e12f42088141059e0d1c38f8b7b02a245dc0e28ddb0bde31144638517179e1a1c33694408c1b26ac306836f29465a1c1a3836300c2257c15186710d1e2dec3548cf296f7020c4fd86be93571834347806106de0b3c1a391772a6a33ca338c4950d6a130472083b28c1b) (ReplayFast.packedGroup 6 0xce60dc833898c336b43468c609b471cd439b8dce8cdb19b46d14c358d121a2c61a4e3b8de260c2719d7d72eea205c34787ff2b820782712c58b2d75388e19e838b06870cf40cc83429c3b0ffc9d0867e9c0b03041124dcd9b9a3a9a6fed4cb1b673b6435b4d9b8d1a2d6a081c14f02052c866768d9b0cbe2c8225fc4bf0be1357626a85729a770304b2b485b9ee6216a317c6310c5e45a226dc8b52906539c44684da9a2334ec6ae83511a2136ae39a971a9b3f56ec7bc4d9b8cbe19946de4cf58e6a1cdc6d94c55a50e4a82623cc550d121a2c6234ced9b3e36ac6df4c5598aa1a346cd49dd93ba33d41a9835719d934ce39a87391c0a2cf659e8d33010a30ca6d5c3d707b636aa6cfc3d907b6367a559c68b156537e60ef8b1e90871b9c42189f49b931bc4b324a99969e2a620c5c18b21991916322859b1b9137ae278985a946328c41ac8a429bbb155c7ba4dd7a46e4eec217cddd1bae10b42178f5c947f5f4cae695b08003464c86b917b238241940008fee91ef23dc0f84855841e28fa3e0c7c110aa41426efce91044e3a4a6eecdd71ec610a47bd4dd79ebe3ddc2158f7e949b29345214dcdb0ea3b12696c69d1f7a34b40fc457f8d3a15fa6e3c4572a5536ee2c796be97772eec79d4adba45a532ca384ac99592168c56d4db7a47248a26cec5952475365e6cb86310c6646aa6cbd15b0c5e459a5c8d1b1234a11b47ed4845908a3c4c3178f1c97172e445c58725172528e63e78f7d1472168c5214d938d021a0c03f89549b1f5bb43554d8b9e2e56bc7824cf7838e33da5ddd4fb17752116318884485bb466c84982dd22c5072e05680bd0395021e4f680871415259e4b38f489b1355dcb914d8594ea160453c4d5f8b2a13f425e986d21ba437c8f84d139abe163c6894d839a5e163c59c4d7b8e02148ca254d798d1234d26bbc5392f7a495c8f34d718e461a6e45d88bd11121a6a6b7cf21174535b6aa68f0e9ad7161c459473d8e7e1cf26b2c5270a4635926afcb0f0b022c4a6a6d83f1e2a582a6a4c51d0a46330a311c6231ae1351e38b8d45866e1bb261bc1b1186d34a6aee98890d75349652381f714b934865cc81f718252f5e5eb8cdc9a2f608c66b4bddad3e345a591c5911645053638f814c92bf0da474448098a5e2022259c95f17b9034606884b28ee71bfc3b945118e0e14421dcc6c307711e5e0f18796866f1b9419b40a98c0602a2101c1990405085618982148d371bc434d43978b120e5a0f5c58f03d519be2be866e8e7701e46fe41c1853238ca03ec07d03810ee639d83b88fb70aac3ed479780321e5a141c2831b25090e77b82428227540c0894d17ac122c52689c58319692d8e2918b629a0b0d3caa343378dd60cdcc454a9f8a4e2a7a5abc5232af52d5665d858b198d1fbe095930309a6377a3ccc4cd0b4636223bac7990b1e1dd239ecb570e7a163c2c18d968e7b1cf45ab87ef16a914ae2958a8a940328043ae4d0387de013427e4c038b3e300a680c54b16b933ae1ab8b94978714746dd4bbd8dbe44e21dacbc307692b5e6e0853715ad2d9625e8ddb01062ef21dac3b516c92a5e6e1852f1bad0b5e16b8d9c896b2a5c25a4bfbac0e344a5f3d0bd17c616245724bc38b1a162c5ad4b23838a2c8a5d6c6d10c3d0b06b4c96891621086e160858d04352ca6594858f1a0d2b36aa78acc971f2bbc2c78be696430f5c5904b7d8df2516a5b6c0d504f52afe651858f16190cde2d4833695774da42f64337866e1d8252ccbad175526be2138f4c92cf5f247a148c7ae6a0e323cccb6d0b022d6a3bac5831b451dc636684de8d57389435b464f869217f62fe82768c4714f42998abe873b38743274013918e004a10cc6f70c4608621bfcaaf279e1d721b7c5f72af20f0cb77430d86fe1aacaab406187d60182184c5870eea3b52180c4d50ae10b065f0858f15cd086e2c58ae481df14740774209873a1d22030c5f707e61e62009c06100260824b45808306122d0c015821b155e005c9ca82c1097a104416889670e3e486418f844f02320dbc1808125289a0c346928dc486df004c030820912ce0c240418b43002e4e5416092190e3e12f4208831f02324b2cb45802b04362abc22783d516ba145c55d92411c661a3c2508fb50bda15ec2c8836f2e6e518c1a788bb060e217407c81df2b6a2c4210dc061002608249ca8309058212f4208808316865a2c34782d112ce1c7ca96871b2b262b845e18301024a0c7c10d834f00ca06842f780630a2e5cdc541436f86de26bc3308dcd1b861dc456c49af97ea296c3b88bfa86df2bcc3308b7c8613018400982092d161a3c25e9241272a259c18482c524d65fbcbfa80dd06c217e4a2697c5285a4a94232988f06de164428b940b0bda04a46758599302d0d8625e8b588613018400982092d1612f456586a12482020c06181c5289a5f1495284650b222c8a104c01300c21c7c04183090b2a17ec4d78bdb06c260844fa820908221afc35b82c1063e2e1461e94af2f822e3a104c06100260c241b08595135e1c7c2618d010dee17ec25d923b010660844fa8a59043e019c017945b063e30f45c786b9289a4fcc20480bd024a0c1ca44964900ca60a4a678208971f020c5528271171e189a680c595135e020cc1089f50bf62f6ca574b858b2a02fc250966286c3004c03083610d6e1a3c92086bf0106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd961b2944d0e3e3ee418d91312a7e07dcad48c16875f3ee469a43658b2a1be4a2682b9aa761dd212cd6c91a6905b6333866119bd03bea26816d2d0603bc5a682b9075e581a077d6831a2a09646d294c3096a03bc69a8a972016526a12cd6831a2a1c8445d8365075e584c12c43af97b232e43458c1686cb345439088bb17c63d7c5ce8b8d1c721cd43f08c0684b322246e18ce31a96402ca4d8dae834f0d3c1b383652e6e103cb4a416d8e3e513412c831b0d3605b468984bd034e2d3455986bf0d6e1a3c1d785170cda581c3088fba875f071405f90df0bde1d1c0d083b0834f1c7ca268259063605b46898119075e069c25595dd226241348b281bf041e1e721d8cf1f076207144fd44abaab23a7a1d7c71f0636513429b8d3515ae404408c91272052137466541a7971a069c36b8c06834f2e34b09416d95f61c7ca2682590636153425e8b23156604b408c85910b820e3c0b683af0bba1cf4878904d172242547ed8131034d0ebe12c85910e3e513418d854d097a2c8c0968ab30232106c2e085ed0f2e071c3c78617075e030423c8461044646948268b912362425489894c51fb646b48b280eb095601c41de8765109d185e2c8871f0636153425e8b230c1e118459185910bda071c3cb89fb01861a8c35d43af868e27ec60483ae82db046438f831b289a3dd48d0912d1fb2412c848953f02da5514c5586171a691e5e03d807f0ae91dc600c82208e7b2244aa786be8d3704642599131209a4694aa28a3503ee1eb2336c79716990966a2683d504b234543b896831f561a6cb038b4c84b351341fa83d50e3e096439e866d097a0f545a68ab3015602fc9d797970a2e1e5e48094628cdb19b43cb8fab189222ec97f8ff08f2f299c7cd8ad684b3513438f831b07ea34543cb84bd16460964559c4bd01061afc56a968a84b32bec12c49019176217455986590cce2fe44808bf095672fdc3308dbd1202372a533c3b517f514de623853714c7299c5598a628f2f1e5c1104c499112195469a8ce697f734d4671466d9a2a1c8445d888910ba19b45fd865528fe331a5fdccf517f519b639088bb10ba311c480866d0d16312212cd51f289a4dc468c83d50e4222ec444885d04b2202c8268a1f2a8a1e74697865484b3412c8968fd92a8a1e7451a82590ca91a6e34d87208ee3345415c94c32d061dc46d2cc4717b214bc6d68da48ee31dc42978d351b851dc6c6086211a6a375234dc8bb0dde1dc469a869b1b812f663448bd8987f162c29983d720bd0c0661f8300a1070d3c15595d692430b3c490833ea0e75b2c69a50698bf21a1432581e0a0bf1bbc3b888bb0e421b0cb89477190ba1dc2828c04b0c551f463e8867ea07b528cb4394e1207918a607a8628a07b58cc1834abb8b2a2aea4aec6ef12b9409e7169342a04b32c46738cbf23b6337280ecd351755406e92f8b9ca02f0b24195501381ba09fa804c3472159400e5588b9c99ef071467b4fff8d7617c486f8fef838e10225e0c739178133d636684df19e93f0e24a84a10bd13f060a183289b531d1c13f404bb19a012c13e4d838336030a697c73f1a5d30c66188b9c9a5f56d4683cb890d1a2f82618c68d17011dc63b8889c9853163cb474c0b810a32fa594d4e12e3d262e29989008b97172c29b86c513151f864c5872123f2370a3bad2ff11721bf439a87751166302c1058c290d1a341a105c35904151dd63ba8d83076a3d54594420ba5fe22e43f988bb0ffe0e1cadf848d0dfa4764164900105c208d410581f90fc21a346d44c0b9a5e1a346184b8d9f722e325c3c6fd0e6a4bfc45988bb171a5afc3448b8697eb1494b7446d798162fd436b8bea98ab0aac62a4b8d971a1a345f24fbb92fa19b42d188369f1f22cca208b570cce5e92356ca1f24923a7a2a6c54d155a1ab278ccf0704523c626e1cdc31b823e3c5fa41b58d3a07e40da8fbc9f6b1a742ff86b90a125a345ac4fab95363e6eacf8c469f1f577c62b43818e320e027c4d0b7018512fe25f953687030e0409283109eef4afc9b1827a9eeb1e3caa785f087ff0ffcab086829e833c4c1138f3284bb0974bb2970c97ef2fbc4808bf693d7091c7a089ea942f285c0ab4f21913a1fd47904f5f95da2bac573880915c93b6e05682bb054217f26a3c4cf0792351a761c1f71b91376e9b9812d03224d0a6e9cd371bb536fe6e98dbe91df0f7447743719db61a7c1b883731caf103ca224c519f8a0882624cc491316314225fd311097e48620f7c221313207bc0854df581de300428c8bf297c72ff45f18bed2eb6262a69cc0e50989347e5ba851916cd10ce107812108651ab625991b487071ab4b7c95392e5e09041c14b3b9676347c0db8d389a6f5e746fa4ced8dc21b8c72b8e76868333b41a04d1d8de24e3a59cc69f1d86510a49ccd1d1a6e06dc59c47c592721f140044dcf928e07cc6e78f418dc2042a1c1c5af07053c762a896032fc53c5634086830c0a119277bd8b10ec13b8ec66804704f93b0e9f5875c9d2762bc7714e8992a2409273ec58f19dd3186204868095372a6c6304e77ac9260a42b94e73805e118c4074e6b8d162bf272bc2a905421a0257fc1b915fd391e3628dc89c7b17d431c4dcf8d3e074c35b97fb005a1aca0f9c69f03e505c60d7817095ff06bc57f4d1185564a1a51ec6890e8126ce68889b3147936b6344868b1895) (ReplayFast.packedGroup 6 0x22ec45c88c51f721ffc8f687f3103e31b41ab95fb2c865e141ca8b0f1306260424682ab05620ab40d48ec70f0632041c287e923c261c41419124952f234c0408c9291a702044698a972d960f446894a9791a6163c10d8a970cce0b046898b07163a4bfc1ab88b9118a3d5440f8b092e1a012c57a48d38d12086c33386c507ba0d94040871f062e2aec72988d287071b3c1c14abba89a06fc637804b18ce2ace39c8de8952f020454b858f16152a5e54b870304361a24333808106ca1b1445981f707ba1ce46098c95009631f254bc08118d10c6611a97b084372e7434483190cb2199410d493195de0614498421b8102086c4678b988437086c5f3858f0b022e3c37c89311a8e2ba2533c7030dde227440b835718aa5e12498caef15c62bcc1b0873530462baa467c083172a24c456f8935174e233c0c28baa86330204a2683190b1e2b7a18cc68917321b141ea83dd07b234d438f8b951fea2e7c46987371742133ca7e81cd06322f747134a179976061465f49fda87232da4d5cc9318da32dc5878703036e1c8cbd988c3118a0d5c440881f197e257629188d4919f1bbc39a8ef906ae48040d481b312ba233c144848d29e51b163778d710d8a1b0ca76417199262c3c65f8cb50b52041c05d8141020a05c453a49598a7e522c68948a9992631b45878c81115232d2150c0bd05423182489c7391b9124066cd8b00912332ec2c78b18909f02147e74809802a030a3f0c4f7167e401427a47cb8cba34321c0c2d3070107660ec872a82bb1cd40ae47ad8d3a25623d0c7071225193e055864e8eeb02bc5c2455f8b06157a3b2c0cf1c99028e1de80a28e7b0e3c5a744d1866a134239dc41b1aa91c9e3838e688e43035c39d46af8b263a0ca40411d820e047435746d7946a1a2caa246ab979e0c421b9cd171971020604082bd928e074c34f82bf057a0b0c35b8e1b06e61d7c3ee86e50db227f42d9924b1b9d1a6e041869f030a5a2c259466da9f661bc67b97de8caf07dc1b245cb9f7e0612025c247319a012c7718017003602ec0b686e9142e51d20b6c09b219e1192077c3dd19950206040944d19c632fc5d580ef163a172c66e86670b1e1a2432b816d191d195e39c8d7a8b970204a268ce31756199c0778b1d197e51346718a830b9605dc665416d857e3b1a040c16d01de020432c86670c2f61bc34e8ba6810303bc040816c82d74064b4b8b2a8103020430b96cb0ce635e45878cb7196a16743938a748103185cb6592ff11761ecc6bc8b0f196632dc765808102d629d230bc17705824bfc45d885d1af22c3c659951914e90ae619a8c0482db03bca2682b902d914de15f939485732e94330986f0d3a337a0b6c0ef289a05b458b817719ae19cc667859d0e4e29f20bbc6f91b3905b6a268cb9198a162c97f88bb10ba5514270416b821206c40bb40efa89a03bc0b6816b1536004c5d58cbf20160ae466e858706cb0ee472388b285735134077816d02d6004c5d5900b077232fc6128a9b0dde2c742c7923129365dc46738361196105ae077816d06ca05ac009869a82d703bc0b682b906ca004c97f88c30f4222ec44487350c2e14dc5ce8b0f03ee545cb5f83d51a26133ca4580bb29fa145c082953714ea04fc0b58e708a6f4bfc45d88890e6a36ec56f95172ee20f5439e8b0c86cb305c34480130a6d0ae6077816d289a0ae41b2801325fe22ecb4187352d7d0d9615c80130eca4bfc45d88890d1607dc1b295df0e6a5afc1b08b548573004c15c416da89a05b46714617aa3e553c3c792ed012a02ec55d41b5a45a15fa0b6d44d01de307c00986fd0e6a185cb6488b281df5134077816d036a5d9c67141b58e6a1bf40da86570e3e09643338fb917ce3e3a32bc2590c2e2d5c66b96d32c0d09661b08d2c836b1bf439a8d2d182e1a740fc8b59036a0d84c4c86ab262e522cb418bd9127a51020b6c16d289a1bbc12c8b8d0dad0966a2680ef02da096432b86ef0cda402c1dc8c2519ba1c8445d8cbf15622c72336d44d01de05b412c866d0cae1a6e97f88bb0e6a5b2cb5f466d982e5134077816d04b2195c7dc86fd0e6a35ac60e46578cae1a6c5d5465799c632e437e87350cae1a346b58cd68caf1dd462d92ff117a0d1c37c87490bfe3ef434e81f90b26115c906989918b24bf432b425982da513412c8ce3075f332c65f880919b90966a26816d2d060ebcb41866c82db05b4a26825917551d9697f88bb10ba1d945cf812317391d965f28bef0b162e1a0b6c16d0e3e1d94805831b22611d960b6944d19c51c86731872286cb2224390862082db0d940b6473d8a7e522c68996be82db51340b647218e425d1c6594721aee21f2a15ccfb905710ed61ee8620876314cca9742b9b02234d20b6c16d183e3ee41608d3482db4bfc45d873502da0b04b5f416d876a185c69a40efa89a1c7c07782b9169a12cc5b2816d171a26ac39a8be72a162ff20b6d44d02d90ae6a2683b105722e3437786d797561cd497f88bb20362e8a34dcbfd17ca161c5c342b9a89a0ae454d8ce320164bcc67342b9876203bca2686d70df21a6c15c46d79f7241ca34dc57b0cdb34d460f86178d1a32e2308c539100d0ec61d88bab289a0ec438f831b19c6402c898454d98162c721d8c3b1289a09665c692ff11761cd412c8b81173a36ec56f45379a6a2bd42c78c168957522c6af43b181de)) (q (ReplayFast.packedGroup 6 0x474040944d04365b3c156801319ae3cbc38085231af65954b0987390b32338cb378c88855b5134040811d0d86086cb67814d06e6195c66b8f2f0e6a1cdc4c38ce3075e333a10dc11d289a5b24a26811d0436004c0a68d350e0222cc39b873919c6333c4eb8c888437086c390858f289a020408e8701029a338c1e8869f199e1cdca2085272d1632aa10dc7210b1e513408e86c3029a581c39a8a670a5506ce37387d0829b0534346811d010251340d9821b055a0b8c1678013023a51343e3804b1d8e512425a908285c730e44f98d60855b5134040811d00260b3c15692ff118a207c165873f023a5134480863f18b50ab661c8d592892148c2cf949e8437513408e81b30102326c156811d289a2c5c10d85a6855b32241a983508417115c11a86848367053400982ad0d850536361868d023a51340d9814d04160b8a1d7c5990b262662171c081289a04743808b1705c6086c1d745a7906a335a171c70105c60ebe5ab927886a350e466b42e395261d2c45c88c518ea47b440f927d2a42300c7aa89388437231440f88c31102338c4ae8cd6829b06cca26811d0d861a340a6820b8096307a0a6c20b029a513408e82e2829b513408e872104362a4c3808c3d066e479428b8f97097a149c0a64337917223148f6881f0ea634441c9421b99e22f1c545420ba89a0474390820b18ea0204a26811d0e021c8c45d87ff19c60f446448f870286333a105d44d15263e4c0d78a7c83670204a26811d0d86195ca26811d0d1a1b0c10d872103661fa410582e38e3e1a6c671420b98ea1c04549820b0c4612f4b458b330d1e61a2105d2792e6e231434786b9103e0b8a0d9c21b0102513408e820b19c60e0c0d983af066e169a0d9c7010e46231440f88b90fe622ec3ff8c7519120d448f09871072a0e4c0ed81b325ae083c66f420b8436082c3f4c3490791082ea26811d0e021c8c462881f11721fcc45d87ff04362a4c1ca95bf072606940d9859918ea32249fe98710e8e4c4c08e944d131e082c9c54721a89a047458b46c38102513408e8c9a8caf335c6628c751e5e12d438196dd2c42592c2cc834f0fba338a1e4cec7075e1df40e443af8b4e6334374801b02d90ab6a26811d162e1a3410d8657191229f436281af1f3a338a10dd44d023a307a0d4c3dd09c904761d782ad023a086c0d480132d9634d436143af875e0ab439f81a90102047410d944d00961f1c5878c350c7e36b2156c2ad0102047410d81a919262c3c4c28cbf196e1a7c0db9557069e0e5440c88bd030a59cc65d421b879204740d4821b0d87211c65f421b823a0ebc1e486c30352004c6408cbf0e721c6410d86cf9a2637a2361c6c3035117ce2ca8b7c879306a41d7811d01022c3c156804b1926004c60b92ff118a207c53a81af263a2e721d7c3c90be604740d48081161e004c64983af196632dc38c852f036e3414a2143c98be65a0c08e81a90026020497f8d35118a1a2c40f83c925fe231440f8b0f192632dc7c28c808be70b042f94657859e169a2f9c11d035217cc36782cf0b4e195c5ce45a784fa6334a3a94491d8e1c8400b819902ae403c86785a708c22b423e3c84715351b3e3618cb319021ce477a46c38d161b0c60b46c58e322d8434f8fbf0d9d1b0e4c28cbf0e322d843f445f3823a06a400980811a6a4bfc34588c5103e0ab41e4c2cf1926305c165d449252e3b1a156c1a9002604740408b0f1926320453a81af1f3908ee0429522823b04740d4884703520474167823b0582163c3448013163a5b2c68992ff099e22ec44482ad0f8e186444885f30e361032156c3d507b253f4586423b8352004c040944d04761a2469a8b1d19421b141ea83d91fea37a439b86c319aa1c8c2c984cf291602ec45d88c329fa145c08287b31102353466e423b8352004c077421b8df2133c1e48d44823b086c12788d30352004ca26898104760ab408e82c0855b06a400988d30d12513438f86c507aa0f741ec886f055a2acc0098b0905961b0c54b42cb802637a2156cab3190508ee344896b01de2acc2bd858f1a26246448a8b1d099e4bfc1a98f9d11762314adf83870ffe207c2cc848d03024c6c2b982b1055a0504998980928f24b7c165823a9303086c46981a9002651344c08abb15aa0476b658d1316c23a142d4853f02392b560d48013172e1ce43448de8952f1c8c7d188bb1186164c267948b01761ecc44094fd0a2e04146a68c869303093c344801312d626042c78919122a2c7497f83531f3a2314adf8387103e12340c0931b019a5d724c0c6890026407210dc1a9002602041a68a9713021c6410d868905820d9436281f707ba30624c0c68901de1be44c08b1d2016163c1b24a9781020d340d48013152e1c6410d8abb8d120b0436283dd173d2a5e00980ef0df22eac4c0c6891a6a15ec3a440ef8d120b0469a80ef0d8925ae58495a9191d234e0d480810d12004c5858c7d0b1e2aca3f4c69f0d9f0c344b5875c84371be485681f28353086c0d48a9711a6199c04082c12d96344c63687030e4622e4462881f0d9e0f4465f46cf9eaa0d5c640970d0096305a0d4c8d30436199c040871f03520c5c63687030e4622ec3f4865704fa3b1c36792bf2bba287a32bc667182e3ee432b47e98ffe020445483d113550a0e2a9920c8353234c65f80810e3e086c18b8a9711a6199c37e92ff1a6a) (q (ReplayFast.packedGroup 6 0x2b5447b8a5b14920d645254a2f82322b545188a2e978f2f045c8cb911cf52f067ab8f3104563c425c8cf4d1e623d5c7888f230c663f225c7c9dd1366161417f8f8b19411d4638e922f1c2e03d456a828f0ea12ceea3480ab0dee0b44b6086ed0e2a2cec4e5828f15aa2e1e000801301292cee37b82d10dda1c54a3481fb2686087c59d8721002658745e14b3b9efe3d4c0098b8713da2cec6748353193d2e1e5e68bbf06a630325c2d3f3289a01442fc86f70d6a1d243408b7d84d658dc0ff41138fba1a7c24c93f30d6e1ae4aad85b302252db69a1834b13551ebe153835b0f5e0bac5de422984522fa25b2d4110d7d2d866908c9a969f40ac098907696832d0439e81b11ab52d362fa865d1b912d1625c8ac696575fcc1004a01826a3bca14bcee908423baa103c69f1f7e251c0e98ebf01ca123c103829702161b845009442852f0a5c59885b30fba0df4a63811c840f251c75f86b3005a006c1e9820702392c8e291966090ef51d4374809a86331b4c18c88769603238c4174afb8a32167c2c284c91daa5ddc46e88e110ba2204b9394f895df393c91a4ae98bfe1a041328200953f2a7c6ca44af883a12ba571c12b025a005c05592189447288c56b82271e82140c7574ad79e02140c7564ad5afc62b4476781371d552b467458e8e9587452c8c8822722e10dfea04837e9577147c2928bec9447288c2818eb284bb0abc12e485590aa28ba559cf531d3204cc75b4a9b83e22a6c55981331d6608ac7574ab39e2e08ac79b4a9b9efe04cc7624a97b132577413c4a93abca13e2548d2bf202601aa512c06b01be2892546c59f14b52a2e3468308949f5cd40aa940d0af1285e52788f7142e28ca534c8f7163d299e05693ee94830a6c9394a239e82447250ece75311249ca50bce931b9a07c44f6822b02623aba219c05f19f22f445a28d630866359a4ffc20f02423fda43ac417082a02bc43a472f8e2a1cba4feccff0829275e29f8dd28f8b456c24491628a1b004c1c3428b880a02147f341db83b60a2c54641618f8a143420e8161216a05847db900c867b5384bec833c8a272dd45b3851316fd2706373961f13e926ae5b685fc93331bdc1d5409594d22adc08c8f8d012a3f2c520498b88864fca4c2c40f158d260638d952d2b260dbc028987892d714843468959894e1b2a4a8cf8d0232094a48dd265123508665ed82188473078c11c460b8e2a1bd41f984eb07d6182a49cc6f3198924c625e8bc8922b0fd48a0443d8de210f2480d03d0e362a42467c5950df2233a469c71b03f247f451148cf897a14fc4bd83ab1ffd22a64ff8ca2912352649408bf48da3539c3688efc89b71bc426d47d78e6a2f023e8c00912a2095c81d47cb8e6a59aa3e3c14319a51dd65618db903622d9a10ac2cf06c60854b4346cd8a824a421edc3db19651b2e39a928885ff0bfc76a461f859e512226dc4db0d961b34a87861e8a5b14b4264859f25291c8666d960119910de638c83788d8712ec3ba86ba8d371c6462981f28cdb336c64f8cbd16062c6a332d6c70239195e2d19854836b06d47de463f9b261a1424d80648c47102472b42a189860a84622437986f257b230bc0e11c81062e34e84b28307060c0c590668307060c0c390928b4f00b4b1742858e3e3664142452b938213ea283c60909f7080404044ab8d163b0a1d8cb090b1a320a1d7d1bf0c6a45aa165c1f505950d461238e2284670c6c11940ef8c1203ba12cc3db131508be0e28fee843714fc25541a7a9363dcc4434171a9f651141198f3b0d42071c032414d848e0e5a077c0ef18da26140a68c9302e2069c32c8a1706ae27f20d3c17101de05344d5417181de05c432c866519760d84651417181de05346498c6d0e06047439188bb0ffe05c40fc823523c2320422e820082e3324c63687030e46231440f88b923da23043eb88bb111204740fa8cbb075e17d439f8fb90c3a05c425e8507173a32fc11782ab29c905c61ea88bb0ffe1ecc45c8c6d19460f6c659977d0b2a516c64088a90aa63d540b8414d81de086c077814d2d9631b4381811d03ea0ee439188bb2d7e305c32180ef029a5b2c08e81f5077231b4381872311765afc60b834b111222e48f688c1112e1ffc4c28cbb0bea187415f81a7197e53949ab90ab04f6320411a824105920c941a78a1d0fb9069e65b82590a460afc65d898518da2e743e591d90d1e32040d3856a84b30afc65b8ca31aca0f6c0b58cb30ce632d20a6c0ef029a086e3338b9c829b09640a680ef023a086c45d836106a2328c16083b1196509660a680ef023a07d49798cba84371c7c97f8cbf0cda08020a6c0ef18da04740fa814d04b232ea0a6c6592ce617d47dc8177196622ec4608889112e18741ed8ca3097a2e74a22868f0f9503be0a68689023a07d497980ef0cce086cb6588ce843703bc3338689023a07d49798259174d03be344811d03ea0d942c796cb058203bc10d8b1c875f04740fa92f311220d920a6c14d0cce2e640a686670cb2047430b8200809b13ec0268373a71a04521a8c177040105360a6858f0d120b8e08e81f506c905360a68b0b057a2c72156d6cb1165086e37c811d03ea4bcc1b28b191a8e344a0a6c0ef0cce19940418689023a07d4979893081df04740fa868925fe22ec444862107b20f543a5900701de2c344ac96ca823b513408e8cb9029a) (ReplayFast.packedGroup 6 0xeac87e872d03be0a140ea8b27166e0d645bb41d5ad06075458e428596c6347a0eac1d506b20bfc59241038dc6023c92081032fea4ffc1d590fd0e5a068c7d8811f0a262d8c79e84472331040e75889fb2f060c5c79e4031ac76014c00086f70c4a1d24856856516b2521c01881e702060004b1d805100a64d8c2088acb0dee2d742a58f3d0e525baa0f3cacb16b256146804103820600c4856948715961bdc3a480012c762d642b28053012a1a3c31280510226079a129c253167a1ce41428a6b09e62ae2142c28509e62e4c6168c632d6a2792142cdaf1a1628445f541e78822537c5dc808f03fe50b44e5922f0e3a2d74095872901e2279c0f3800884a72da462b80851b41079e2a68c2481e303c416e8359313e320c57d8c8681e331cc6378afb14d900c6081963b093642b4a438053012a18940288bb92992023c089807f00622cbc55281e7024a06440788f77062a37e479e41e7839a068a018c001020658ec5ac94df215a1bdc3a48565053a023c31280511772044c162926b2fea0374a16805100fe1bdc017922f0252346401841d5966a0bfc59b403180621c54b834031862a60540188fb11459040e00086b6812b15b42b48561289a023c0298001022601fc37b86b7153a561c347867704e2189433d83d503f2537c04a819f02064ffc18389e30dda1c74013921528d2145c95c81192d060386c0a81df01c1040e2b0944d00024904ac382710ed2025207acbd50689038651d8a4305fe28da04ac49900a6044c2de40878b2215b430b85ec80a7000435b86770226126c312955b0d7e189c33d8b5900a6521cc47807f0dee07249b184530a8a537c13880512482021c2b485ab13f607fc37b8029245e5c1c38e40878dee072413885910bda2ffc93540538d6e126c92086bf00fe014c0708a9d1c82041a029c6bf0c4e01fc35b86f7039209c42c8849b0bda16ac2b689fb069a278c1a24001822601fc37b848f0bf24fcca2687512ab60f140288001097a164426181c9139e14249d284cf020e386c0c781511442065c0a785eb056600bca0884f10a8207e40f081e303f61c7435a834d010e014c0098ba880a737345234001a7e65134247955b0bf201fc2a7946909824e9402980f50002385c45586e30bf20b44081840f30020252081c1250205025626080951b8a049420486b8812b13042fc93f3289a01440a7840f08123184a9493328003014c24793f32ab6153ca2684c1274a03d438a807f0bf251a422184450946044c01481e303ca07ec0f08c610d1e1ad4b418d1903aa00040c78ad5051e02540098f7e800351349f985f90a9e51a4014848f2ab613049d2805301ea079468c81e10d6a1a3c0fd87150886044c0f38df51716000412980131f19079e03f81130ea2153c9f9944d091e556c26093a500a617e407a871503ca3184251844503c6078434786b528d25a0c0148d1903aa079c0fd844303e2282c0b282850002431411590c2850b4fcc22285f928d2586c1ea84570e42004c142893d1be607aa0f3d44d27e617e4a3480291a325a0c0f281e10d6a1a3c0fd81e30982110c22284370946079c54d8b3b178e13fc2fc9469170d075638a82f9032e06440ef814703cd03d69f9944d00a21bdc03f85f905a21304a34844324d21bb471f84d70ade078c0f281fb275a078463086b503224c7c14780010f9e004c4a88b0480a701fc9f983c503aa014c9f9944d00a217e407a41e795e22bccb798aea81eb079c5ea80f483cf1bdcb9886ec81eb079c16c40538a9e4fcc22181d524d251343a8848f2ab613049d285f928d21114028807f0dee03d40298e1709aa38fc16b8a210ae60acca26874703c21ad413d89e2856719ec11ed4c90d71014ea2680f503c607940f086b5051e0c6c02981470526292207ac5f90dee03d498f41d58a9e13042fc946927e6110c2228437289a0144247955b0ea2044c03f86090c16574c4ee802903aa07940fd81e118c2024c34786a30d6a346411e818f02a2065c56a8fb3145e2f046998a44847b1b8c03f857330fa1d1c53481a30e3a08f459d8bc709fe572211ec71f08361f5c7a781cd071e291455d8ab300023cdc7958675050e226c44192df0fda08f415983231cd929165288a55148a2a2c52d4a69a6d60ecc5348a591f622b7a4eec4370dc613042218445091e556c03f8e171e062a342b9987d0a122d249b589dd0d6a5ff24eec0f10e8e1ae41d9867b14d22e444ee8031163e147c3b34a6994d22f025a4c8ab1b892a360a78a4b8a12103a305d2ab03c65414793454fa7e65134247955b0ea217e403f89cf14ce133c2c981071496078c5a495ef0c16153a525d44d0ea2123c9f9955b0bf2273c52586f7099e041c51087150a9e1aba525d3f3078a123c37b85f9289a556c4e784cf0ea2041c51092352ba6131407280df2452044ca54871d151a292c3574bc79e723e02525c4f10e52292a5c2c2dd14912a3608394a90d5e13c43949815028e2a3452a4b3b9e663db41158f1294970b740a39815149128c69a1831e94431bb491780ff1c2d1d4603f85f90ea2044ca0685091441270e0278caf161a328c60a86ef03d51d4624793f32ab615b4a268051138617e42b48599022601fc37b80bd015606540cf85ab1d4a5cd4222844328d22e1435c868f0d3a19ec99f8b3b207e1d4493486e5068a2f1c517ca2f0232)))) (q (q (ReplayFast.packedGroup 6 0x11be00995be8817067ca0643ff96822a621d5c2bf06961044c3784951812036484e435d82a639ca19ec40f08210c1e5518eca822f47744398510813317bc08b8099023a024419e830706ba0ffc00483ab20aa41842368ca287ff364408c43ab81321c7c08b8d9115590d7619e83070bde026408e8117318a1c7c6c8985b155a3a8a19ec5ef022e026408e98c51b220cf40288dd6867b045c2f78099023a631421743079b22045c114cb0d138e329204cc3070132045c2f485910af636446698cbd199232bc11484cb03522184446869d1d1a339204cc099022e17a42c88d910bde06946708b1b19a632f46648caf09960f5c1149275184607f4c628dd6845336447c640998bde364408b8229060e26a4117831f01310c1e2f786bf24d2485438a9364858b288c6c54229a90a045cac986bf0c5609d49d09237195d045e9ca82c50bd216446c88117060e112c906833d0232047415595ab057e115495f92190032006cc2f88cd1f1a0c7c3e08de3209a08a481c42c58bde0c1c19e9395053a1154ad582c5038a202490c433d893e112a183c307015e102a183d3950bde3ad46c88119022e047414e95ab2f2e0f0c21d88cd1f1a0c1c9f680c3166256dc29b808322f225a2183c1c5063e3a5a08bc5e90b221d1c6c885ef272a56ac18380510c964d8c22983c318860a7424f8e41022e2ee4191d4c927950c1e9ca936308a90bfe30f8c8885f3167cb2c8ed485c3124c55042d985b6048416c42dd883621d420a802b02563b0216cc41b05b221d420a802b02563b1216cd0a331223db216bc51f0a3229ea159c6f112710a163e88e8884930064a0041d5802603ba0c6cef31dd6109477641898aa616d204cc11907ea04741a08f8d2089016e48282b3040202040c694a304925a1c1a3836300b619ec0c482cf129a27ec0a8876b03aa24141598201049608541c781c3050a02648a882d7187a191216bc1191f1a40da142ce35224a1d242b39633075a436c89d846506be2d3c56441898d7633f41d9409986420b6c0c4809883ab25341a391770b7627ec7c44189852a12349a4874f2fcd026614a832105b638dc3a485672c6641f40c4835d1022204c04c848b241a451204cc295059e1a542d28098831b528c02d867b0cfa241415982010ed6092cb438363068e0b3c10a838f05b602bc05f84792c56125c24c8461010224040ab81c3075a005c90c82dd0c8a454489d8321052a0264453880d06ba06340bf90e281330a5434b86950e9e18b48a2833d0c6a444a02dc3472946092c1678fbd067a0d8c02d86e103aa026202dc34729460b3c48282b3040209244a6968706c6085433f86a100b6054485689fb01860ecc06d82d880b71a841a394a3059e3ef448282b304021dac124894d2d0e0d8c10a963305ae1024720819b07660a1495f92472432006c20c808103860b8461e8f8d00b50b860e182010c8a438c7e6903502d22c6a142c34729465a1c167894d0812066c125833d0d1e0acc3b58905042a0a1416ec201187a0b6608c80811f1a070c7484285840202046d18645038631348a78f1905090b5e16183b301c61afa159c9052f8a0d8c00041c39752070c61142a78ac616d2142d64f180230341848be884c70684560415d8d120572129c70905c25eb445642438bee1c4cb7795ef01820a9c91a963083d3243441741d5868e07520f3c3591c9107561678b291241040e1a7861e80930d1c12382bf1e1a42ac5ef95db0b4e01240f4924f101e433cab940f18bfe3ef49169180812b1bc4655407d802a4482005c349048e4fa2000c07f000258ec0058465015e02fc563400b8002002c35f401db0663242005d63b00a6044c03f86f7001616ec2b78567012a0074a9685f700a22edc955869d2ffe07e4b6b967500f9007604a808f0016159c2b78053022616ec00086f729be040c00e84112a764ffc4f189cb0d6e50843478677060e189437683d526c61c7490a851703aa03c479e41d5860e5a0c4f382530011007604a800b0ace1bdca0a809500160074bfa942d02a90076081809529be023c00585670ade014c08985bb000201fc37b967502a24c7c4f184610bf2600475886ed290e49ac03e8129003a053e18a8715063d007620d9815003a23fc7728f3d1e8e39e47a1828d00e21d92081c09503ea002c2b3856f00a6044c2dd82ab2c76000403f84570dee5b1c0818bd52cea090ca9d81511bce00bc31294690dda079413a83ff30021a04935868f02521bec1ea81d509ee145c0a78d9f050a098c4b39279062e22ec46080130fc620ec81287350b3e30740f38cb684c7367c142851704c6308c64f8b1b0cda33a465e81b710fa1cd42538e2915610a163949815313d098e66d872912cd079e34693073172098c2378b7283ab0f542789237029f270c6488b0d195232c4b6181b725c231aa081c0952d8e002c2b3800100fe1bdc08186b7093619dc3129469274248440f393ff075627eca10814f022a07520f3c27106990756c0a896714e5040e00585672b0d025600086270cee1ada018c6e10dd21aacc17400b8bf2189c2fc86252c76014c000811300fe1bdc01880510e8e1adc1388095093619ec083857301ea521c37186eb09ae2d64005988f02064eb40f397f50251040e35b868f248209c43a383d50206075475889fb08a6145c5c741d58dc6023c1ea97f527fe) (q (ReplayFast.packedGroup 6 0x20a4410879308b6043c2a9815f2c6642fa068c46b1411031e012915d00ee028c8ab817f052a3c3c23f903901a203f47e880c708d61de499840fd88365532068c03322c2028c8ab8f0f08fe40e426e83d522c6034406780c7019a457c7e8915522ca03f4411882d152a456c21f92111286443c31584fd04dd03f6012915d077a11fc81c83e30c2a023c88740d1804a457403b817f052a3c3c1de847f2072137401d8787104e0f7c235856e81473c3c23f903900664584068915909ba458c012915d001e132c0519167244a281c7e8807b08d6282407690be8147458c0d084cb0146124c56080250d1e1a0a068c60b01473c3c019916122be132c8b1800d1fa201e4503916701f2033c2e380a322b600948ae83c122ca52b441888531a85028e2658079140e459c0d0802522ba12740618281053645540688857014621e48ac8695078610ec9ed40f9a2c2106c214842322b24f1c8ad4033a2c600cc07c8089801a022207cd1630066132c1df400d88fe40e40b4800c811335b47e8403389ea022423f903909ea456401d841b004a4574019915b0782120c00785c10bb615148af80cf08ce12b44298831104e459407e83e10c5a1202044c08900664564012915d22be119c067915b22ca03e485f819b095e214c4288831108203f4ab28d970aa65cca07cd15f019e11fc81c800f01f2057c076803b021a214a07cc02522ba119c2574033834a144c265847f006657d424e9235079a03e470c817c81f34f34a8980f882cf25242da40f9893a48d400d84cb08fe00ccafa8547017616dc965819b1fa2077c0064033893a176c9a5402588fe40e4019802521ca0ad47e88169001a228415a8fd1004a439423f903902d200340b3803281171694840408988923c3a012cf0f0ade11fc0199039004a42fc0b2800d28223c3a012c0330112420401291630a16456c289922c811303e499a404587ca458201ec4cb213100ce01982b51fa100ce8b0847f207200cc04590e5018e05a4044800d22c600f485f856d0b72456426e891721020c9c2e0829e807b022c872808922c611fc81c8169001a4584244819f007a1e44022403d8f7e00f2045cf0f030e0f2c901818722c211fc81c800d02ca42fc04590810a0255448b141d7899634aa0c3d15b22c2061c0eb9081049a13fc8b1424d8bbe487a0ebc50322b5061e8ad847f207200340b290bf0116420428591630ada56e401597688117063c48b921f01f2403c2f440899e1e11fc81c916102d2003427f824c801b457c065847f207200cc007808922c2022c8ac842909ba4f0c2a7877b001a075a045c4cb011500d623e803481133c3c8af80cb08fe40e4019818722b61104916915d08d211ec04487770f02208442c84b10552485cafa90e50b8a458a154c5c1088248b48ae915f22b255942a982a90b36458a154d3cd093a18042db4187a2be11fc81c803308fa061c8ac803588da107401a41879e1e132c223806c82cf456c24784cb02ce3c3c224870f098a458c0c3856e82cf456c78790bf091e132c224870f098a458c0b393971fa1011623f903902be03b4007916127663c3c0229158807b132c70d848f08fe40e43d49381007a4554598829b12e900f623f903901da05ec3d481490aa6132c70d82a922ce00f4906915a807b05ec0398059091600f2154c00f053a0aa48aa823722ad01161e28045088a23ea244c4891e1d16ee2a985b889134204281824d9d0e456a11bc0cd26b5061e2e0818721ca179c27f9160830f01c4244805908fe40e400784cb0302031c0b492c10502386c0cb850b2101059e23f9039006601c424480590b82003c076818702ca13fc8b085e721ca031c0b3941d25821ef412782810f4e05249c08553064208dc359824d22a5125e285849682fb132c2dd817d09963c3c0cac44100d505f623f903922b2457c26591610c8a4204075819521ca17bc0be86b102d2057c7e890bf0336508c2f841958c8a42048b0866d032a14048b1466da2b2458423f903909ba003c26588fd158d1916322819126be3c3a322d0e522b2458423f903909ba11fc81c800f2ad228dc0af90be8c2f10b48b2460ba40e3c3a2ddcd2b1e1d158e21d93c68a9b481c8ac44f5888e3c3a240cab70cb22ad223fcf0f09964b52007c00f1e1d0eee35a9154801f003c8af9411001e457c2a690e50776177c8b191610ac610fc1f2c4ff22b50eee2a690e507764c4481c40f78232045407b84f4877745842a690e50266487c840400f801e0ad695f8f0e801f132c0079159011706b4787403581961dfc044400f8996003c20d806b1e1d003e7878fd108da00dc2dd8015002e010c020910f2072459430a8563056a455474f808b006a1dec00789e8856b11b401b854d21ca11fc1dd82b522b6209c22083e509ba458215ac46d01961534872877b10a64f0c25681650b820ad485f43bb8a9a439420083bb1b2e31048b1850b266a420223fc48108fe459c62091628a9b132c787854d210204c496a90388b77132c90c454f88da22622a6d5691e1e132c2a79039026e15348b045a5899615369fa92b922b242fc81c815f2672458c2b1841b089211048af87c5019e17142a6856fa57e3f422b1c4cb00d5153e78784cb1145153623697632785132e78780dd09961afa289c4411e1d13ce21d8f0e8997037c7874497aad2420223cce150e91) (ReplayFast.packedGroup 6 0xc26077801325fe22ec479868f070e0d3c9a1822f14f610f453a430394ea161c6c283d114f50bf66778a7e81172a0417e8a7101de004c97f88bb11122974181808b14fd0c0e52e860901de004c97f88bb00b629bc544871b14ea36142c58a770ffa020217eca81071e0bf4051c659014629fa17eca5d15021cd497f88bb14ea36ec51642fb950229d4344845d14fe0bb697982e183ea047215bca8114e203441c342b580b603ba154d32726e60eca150c4cf078d0a7e176812a851b08a4202879c850f3bac140c1311d7509a63ef81de849b5a3435b409981321ada11ec7051e69014e2fc826f00a5068e2c7815b8d1a22c2043c5e50bb2026435d4053810e4e54a8285f92c56105ca81944d0c4a142435c86bf03a6130c204815b045e4d5c11e80530e8e16442ca85d70766616c3c493830332178456a824d14720d3c0d14053a89a1bdc3a480532911093604386b92a061afc261822f289a4d5c9ca85f90a121894a8287470b2a0eccc2d94db27062b5450b41a38a2e09a49c182e1033217ac2ca985b15aa3b243e1415b810e1ae4a8186bf0986102434785f90c4a0f54a2681d30a124e54a82962b082e0a043a3857b0b2216542f085e50bae4264bf4828729b61e240ad828d30b6068c150829f01360cfc167824d1f623d4c1348b50849b093454f8ec916a21cec1ab8527165909363e78b1d049a2c6a14fd44d14625f520d1c1a3069e2b5455687cf14990a3693486e50e2a616c14f8ec905190a7e26181d30a1258ac150833f14d10a3656a8a2c82b717e4312925102b6026cbe24287810e1afc26182810bc24e5490a859500ce2ab47a242818bf2513437b874900a62df43424269935e3d5a029c0870d72540c35f84c3081217e42848625272a014c4e797e905c20664ac440878bf2540c37b980104d20a04b458931289a189425e83e907e20004350864b011e2aa42c881c913c2021c2f698b304e2111c2b493911c5a0bf44e581df00c628b2140c28104d217e437b862500a6273c2ca98b2850316fc134922d0bf26004a8186f7289a1894029963b139e023c9088595187a506c08581e120d20cbc35086b5099e041c5548e7709a24e442f886ed1c5a0c0c6f5896703be6054519426fafda5132134d44d0bf21a1413297c4849b20dcb03959f0b463f1a11ec36724ed08dea16862683af08f40f04195affe54120c8cd971fe5061e0df8b9482ff4044671417d9a4a29f20bdd53f318206dc5b0412fa6e63bda093c7ef1f51043e2158e9a821b042463740fd817e02bc05a89f881f30c6c075402f8bf2026c0fd81fd319e118c01740ed87aa4fca023c04701e60452075c20f000903461a7835706a629b430f8a6e819f17dc31290d11bed031e134931a81471a740fc80a303ca031ca96805103fe099435c40c781461a7457486b881471c7c18f8a4711e6061454186fd03f208d434e8a7111e2564c53e86670e4646ec89888bb1172231469287ff23da207c22e824114de0d4ca3c957f26365f5cbd882cd23c246740bd848d05620a241c4879b033a4252050c1f90d3a61bc595409394f62a0c39a86cb2cf60c22045d5df148d02266068bcd2eea2efa03cd7ef2fea2cc202cd55922290156c038a90808b54b4ac98df700a24eea01fc7132f0500f6370978280770d4c2864033881e0bea012c2af00230d5c79a400f9f5e4672002cf0f001e075c0089161000a457c012915d08fe40e48ac803b077a10a423384dd07be208c41081268023003c2658194800b5044007843f092200148728011210206449ec4011a2c2003c21f800521ca132c280800d22c5003e787800521ca50148ad800521ca132c840850b0a06458c9bc9160801b177cbdf4005800a00340444005800a00348af85c5019e00948ae848508fe40e420d800f22b600448ac803b077a119c2568f0f10a6110441388e522c1004600784f322b5003e0078f0e801b00142658f0f001a003c495915a801f001423f84ff092e142c0459160801b10fc2248044800b3c3c8b18033004a4574002848322b611ec8af800d22c211fc81c843f278e456426e800f033e4f349e087310056558c8b28d75002604ba007c47f2072458426e802522ba003c84080eb2a9a03447e8400da2c2106c9e3861722b100160199163000a003407c915e801b3c3c2a6803322c2185c002cf0f007a459c0519157006645848b1802522ba11fc81c84cb007e00140068287051a455400880a10336443c85f80ed02be0154903916522b218541de87f107c620ac3ca405588fe40e48b1803d22ce132c0519157007e0014006828d0022066c85f815f01da067c840817f006645848af86b10a0645642b1915a800b00cc8b09163004a457423f903900aa001402c908122b601e48af856322b2137423380fc80f301648ad916108fe40e44cf843f27824564ab184dd13dd00fe06780cd018d00368b1803d22ce1284051915702fe00cc8b0802522ba01dc23f903909964bec3c1876d0f7600347e88079007e04340af8093217e093c0cd80c3053a0adc8aa410d82fe00948ae80770f061eec0078237277e031e8aa86b522bd00360bf847f2072003c0b4800d046e0eea01ec0c722b200f47e8860b001900f6063803d22b1031e0199161004a457423f9039001e137478780c7000a03442b740fd804a45741de847f207200ec00783df1046))) (q (ReplayFast.packedGroup 6 0x5f5c98d91e130e2060406681da8293009462f80ef19ad02960b1873f01d6016466d97a7118a207c45c91ed117621743ff8cdd0e0a326401282370a1a4a64c2683930d1e1a4434980cd0292091c052414983c20de466b40a5990e166466d8cdd193208d4bd88329059a0504052815f0286333408384e1198502964ca818113220294966906b0291058e075805919b65e9c462881f117247b445d87ff0dde337439a8c991322265411b850d25321a3c348869304ba321cbeb931b113a060406680a5259a0b2c11a97b106520b340b18554859707841768cd684bb00941678c5f19ae0b2c9794237804a0d3c30f8bd681d703ac654862d193237f45ee81cd080a43fa075c05919ba1cd464c808b01d607641978cd718e632dc378868906ae0e4458a421186920d42075cc9901162f740e680ea80b30e6402c4033861a2d0c1c0803281d7330c08c83552041016666d86ff00b2330c39188bb11121ffc65b88d719ae03ac38c86f70bf21a7c1088847288651c43ae8235190e0d3c2b4832502270b1c37640eb8c5a07bc075405999b61bfc02c8cd70bea32dc08e81f50f4901660128b1519b62e8c7cf88bb0ffe51342fc869f04225144a38823504d6321c08990ad069e3f046664025864e33641058cdb183a0e6466e870500b251342df802519322e8cbe29333055e07843478f35069e0002012c059289a082c66d85f90a120c9cac2903f18e600946548cd91746083c12e4059ad960c9c66c80251952335c32d85f5183a1a2c1058cdb0732337439a98c11b9100961058cdb0732337439a832719b230745d18025065e5a0c02c8cd731821a2c5a640598416336c012832f1986132438a92690a2e5a0c1cc8cdd0e6a30749f983d514ae32da012c23719322e8c1938cd90416336c1cc8cdd0e0a30746398059004a5f14000868f2f1e52ec35c42379746082c66d832719b2265cac28c732ab2083c00280590bf24fcca2685bf2f8a00040ec8acb046e03a484c8d19266618fc1d088f7162901665d1832719b231cc1078cd73182080432e8058864f3ed41058cdb077a0c4c19343bd8416544c66d432784160c9c66d425d8836198c5538f1a8417082c1de8cd701de3074345825d19b2196437f8847190e1ce415640eb98e62e8c18b80ea877b082c1c4c21116565132105ccdd0e6a097466c86ff183a082c66b86590d160ab2105c20b27e509761de8cd701de0ef466b8c1d174663041c4868b25621fec64c834f1f2a09721c4c3bd31822e8c0098c1d19ae1a2c38f8cdd25fe22ec3f181f9071208d4ba88c98877b265c0c2952d04170f5460e8cdd0e6a1bbc2fc8b15196e51340fa81dd83ba082c0f543bb996e1a2466d80130ed63374ad48b148713336c32184fa86f31a2465b43679a5200121adc02f20a10cbe38a872a864f1a745138a1b0d710c269c2952d1bee10e41e182432b250bf688a913131122f3cc0f835a85af0c5c002425984b20f42153cf8d01de551212cc96f0b52096415381c51afa071cc2580c2854f6104261825912be16a43ee4259817e16a43e4859108c2183a07cd72b2e45028e90983a31c5d022e04980a314fa022c1cc8a80814723cc049818514fe03e4a2682a704b20c7cc10821f01460de434f81d6854f0af40494259812603e41038a8081f30e6404940a3948e03e4536409384b229dc5418a75054e0bec53e809314fe0b5c05182b714e6151429b8a4702fa080452e8acd145a197442742b78b16588cb1f8e8c854f096417e8a8284b32a0c53a8259054e2a04045851514f90a9e53a81d90a864e1c53e82a7097a25ec4eb9311016d0a9e15382b681e31a74078425994e62a0c12c8a7b00a629f4049808b14fe2a0438285f51d1a196c44380a311261014366863b14da083c523425995065c14539825914fa129c2c382f90e4e1a3c1a7800128e10c0e2cc80011e150bf6540808b14fa0bee02982d7ad0629dc53d82d709920bec53e82fd09be21748ff42fd87ba29d217dd1ff10ba03b4ada42b78e0e1d2cc4f8a7b0b0e1a246da42a781162a04934871514da1b943a5989f14fe1bd41a7835706b229c4537834720820cfc523874929c2197410782a722e5096653a85870c121cd417e809394fa29d4344808b15021bc438993850a2e024c53b85410e5629ec539858712b1024e53e808b15021c4c53a80932d36028cac28d2c812729f42c5808b15024e1428b874b0d121bc404940a381460346b4d814f0e65028e0518a7f14fa0e64541873514ea1a243788a7307b2196cc18858f1459028e53e977314e6028caf48a76814729d41ec839915061cd434484c90a36162ca73408b8e3e03440458a8301461dac07740a38e3e03440458a8314ba1a2c30480a3060605f41b240d1856e0344541825907a229ec53a830313e61a2431e8a6e856f09640518a790e6e03445418a751b0a1a2435298c71165034612c80a304b21c7c17d8a6f14e2034439a88f111da0adc97f95bf1f2622ec462848d0302207c98d8a7505120334344843d2b524b0212cc0ef0ed62a0c12c832714f1096607782b50ed62a0c5378739061203bc00986090ed62a0c97f88c3110222ec42e88f3288a0cbc1a7836d06d656fc207859d14e629ec12c817714ed0cbea2284a321660afc1a588f32686069407185cf17be29ec12081c516a50c9e07780130ce629dc53a858b1af1) (q (ReplayFast.packedGroup 6 0x41c456a81b102d24afc09380ce852f5cc409593270ece547c27c428b871e4a4490a808b08b22b7c981835f051610ec16e8b9b270a0a5a16ed387174e4c0c045812104924e1c110908b06be041422386330c62428455790a8851704149c281d91736105497682dd17622e0c1458bb485bb048416e98ad1f51116e22c86f50b2648ea22cc08b05f604649488459172a2b7c0908ffd025604b4993845a85534a44095932705521d9a22dc767002e4d1a22cc08b0a3e2e7a223d0a726064192222cacb035910ee9488b94823f048408f81871e0a438496a8131087308047fe90330242061a1e5c3cb040108c632e823081732b541d680b8855304ac1548017319510a6bd18c8a881b0eec110822306aa00646914409801208042049023206640c4497902d205e283442a4409aa7e06fc107845883db477c0f68e7520810436536810d160d10066078c1106b230921f4c3a9240902e605c8d8a87cb48dc953842e87c7169c621939887c34afc9cf827e87bf09fc0218ebc85bb0484202852905ba4284981905a87b7105420b802d1c090f46292808a879b042404543cba57e010c3264163a5224e1415f8ecb02c64afc6c543c7882a3b047be850b1ed10f1667f923487831bc45d243bf8b362dba1dec59512f661b44ab853f1f86133c9a040b9877656b409980b88777377c74a429d853a29021d5cdcd01150e461c88a2b14be06dc532439195fe30dc57c438b82423ae21c0c5210d950dbe0098722810f178c043419580a656140ca42fb973e042456f42d987b20f6a169c053174901160229718852f2e645d28ba70626196c20282d9172900f601e8380825f0a5c779403d8dea167c01e952d2b261c4c2fb8051025e618c2fd84eb173608dc553836f05a60bec6c086b6825f00f409796a9046d04bea96844316b100f62cf812f0a2e00f41c596832d5247fc42e93f307aa110cada86bf178a294c15583fa8717167c3a5812f0a862e6c56d8aa707165664b9a959925ca50347c088f9052d0e2e01e8543154e2b6c5cd85fb0e2a167c37a83f309d60bec2fc82d30c4d0bee0138d9e85a71bb491782d317b648cc05384c4807b167c3a5812f2ab200f42a18315154e2e6c56d872d12ce1b8431284f12e6a299c096838b25ca5034c0a8b84807b04bc28b968323fe217417d83912b6a0f5401e862487232ecc1ab8bc485f7145c8ff885d0e0e167c93e949711be238425188690d6e1afc34782ab05f656d4435987f07aa2e6c20097450c550bee79a8bc4825f04bc0ec96830a2e0bec1c0c39917550bee0ec95850b3e2e5417d8b9f15f61324347927b11d104beac28237174e15245538381025e561411b8adb2ab22e6c28b86f5080a2f9c1c886bf2b3213b49ff89668723167c251973505f25034347916e87032eac097d585046e2b6c5cd8711025e2e9c202893715be2e540458b9d1bca06c409084a70d5241bc4f8909e86b7540c1ad43798e022c8a1aad5d1152d06a62c581a8806f163c01b429f8d1a30a207dc2591dcd038e07d829e801b038c00643518c062422193c6f111dd010602084be864b1c24719431988362c82186c7370f310c063cb8300806f1a3423b4035806e00d2176c3530631090e167802f0d31011612185fb00890b36c1081da8597004c97f425dabb6055a11bd52d2b2637dc1e18242845b075ca2641db8bf2026cc678e16832b61bc208849529f6299cb9a922926861a7c1d5838c81d7009402c80cf0066032e18d8bba8067033c02c80eb032a033c66d8013004a01644cb81db168600a4c3784112f8212e40198cdd25fe22ec42e93f30a2a0f5406541db804a01640678a7b19b6004c654853d06962a9c7bf85512b0e13b49f94195819e336c0098059004a265c9588cdd25fe22ec42e81952a5a564c1ea81fb00c2032a0cac0cf00b203ae1dd8cd6819f03ac0128059069601540674163aba2477c78641499cea0012067c0eb195201645d180cf19b2198cac290bb18e5033e0758ca9004a01645d1951301164e14208941130de1a9c1898c731bb6033c0908cd70cd23b12075c02500b25614639808b1bb6104409084c101d6190c66c40eb98e62e8c0128059057e18b41079559211a41fc32e822d19ae41d475781fd2431032e66196831a9256d202cc02500b2336434e90b3132e032c0758cd72a5a618c0308d2c81d7265c012805919b2061466e8cb708ba321c39c81f9046a1bc4344814918e603ac800414980b2336438d845f00b2336438d8cb70d121bc44cb80250196061466e845d190e1ce40fc82350bfe326420682c72f6203ae40296cb0e81032e65b802500b233644cb96831986029466b818507ba1a24379802500b2336422e8c870e723ef422b81f9046a32641278cdd17ae22d43a088d110962014431847108ea0ca4bd880cb0daa38942728d8725c5029622e819480b300944cb8059014a004c66d87151746198c32e8ca919ae0b445a18017304249a437a944d0bf24fcc71f844320d2099435f40a580b202940758cda814b5d5402c80a5004a265c5d186630cba32a466b98cf168503ae3308ba2814b33746398c99190e0294b2188df0fee35ba052cc87193231cc66e870d00b21a3c31898710fee2064063405999320094127899100b2337438280eb19b65e9c45d88b9118a1ffc8f687f3103e029463996432bf61a3c3488149190e) (ReplayFast.packedGroup 6 0x22dc0d888030f6e05ca10ac2c5042a269a16ec3cd02e9085648c858900e601c403a808b036205cc3d892e7042a25cc19582c92b0a25b210ac9190e220d1c10a96f7215a25b42cc94f513110b160678a12855b50ec15691dc82471c04091851d28cd0ab60a0845710ed000e2919531118622042cf86111172219c95488d9052a14441bc97b50806000a154c2ad058a0aa458e42ad8dfa1cd434580ef00260ab2162c24f040d0aa617080ef00261a2c1b2858901d50a5e1b58754851750fc48c41ed83da0812142d59d1dd908c60db8bfc84430afc4d58f3a843b1f1c64641f183ea34720f6c02d0c0e09140b441bf857e2db20bed6c5040905a63408f990d09058ec0a808a827300cc0458bdd03622c2a093cbcd15e206dc6004115979a2bc46068c010e6a251206ccf7f14023b1205cc3bb175102de02880430899029e2fa865d0955028e05580ad014e0b0c20794e4812f05f4aa28a3503ee0bea043ce0f0e91003618d8009a70a003400480418296239c35f4009a5220034051809715960024020808b010e4afc1e58ecb15c64b5421c8127016e1974aa240b7a522003400480410116021c95f80a307963b2c57192d50f3a10e2051c0a30019025e004808b010e4a440068ae3012e048485340a3a90a2a9c565939e812f00341e580090116021c00692bf024e4a4476581bf22990036045929100820034a4280192ab2046405140878a4a033a00cc12b1bb650b2006c041024e4a4400683f526e204ac68c83e3003200b41e182210376028c15f817d15ae3c1200cc041001a4dc468c929102560ff400c82210229003602080092522025c05c80b7151e299c111808701b2576c98f808b15aa00341e340d9a52248540048097017202dc76c8a6704460104547812702c60b141d682c3027203640454087a42a010409396470b4e021a05bd291242a002404b80b900824e642289647016e045205cc12b025a00ac9cc9734812f0104093929108aa05a4a54930302564c9c6ed842f0052005c01580b9012e08a41108415081105a622a808b0012049c94886f524d210bc20886e3195631ac65682010876197410782fc827306fcc60817d0a4a04e208ac08b0147049c11892148083022c08a953d00821abc948816909f25cc40514169a5224c0c02086af2a7a028e004929101d644dc29290a502422c1c0d891090552028a08ad53d001201043578115011603ac89b85251ef9047e5b5859f077d02de37a9385016d045622297f8812363040be81b12a7d010600480910b26010206cc11f20f50246af29215252262c40048127167e13dc1af811504925944a16809109ee4e140b48221058a4b54a9e878a81231bd49ff4041a45649a2004c0410b2a002402995e50fc1010600492152522046402092e9295204ac096932715c60a5c01480170056494405580bf0e8e4b2c91a83b300a6376c9878ec9147e54fc1148e9080834e1400492910082252c916841707b64a9c20a8ed9015e006c965808b023210cc0489271021902e608c879d0116024465640418232002494880410f3a022c65685291ffa048463b40918a523a8a020c08b242a002402088e70232049c9488ad5075a0244ae881f08123485408c80090082239c56a83a315660eb40488127252202e4c4c81ed143a0d541424091a42a239c08c812725224d5c06c92cb003208840434041a42a046400481272522010495f828b043a022c1148ad5075a0244206878e85174afc08c97152132088406b81f080830464004929100825c54110808b242a5fe4093823195aa0eb454d4041a42a046400481272522022c0208231144a17c405c83a3075a62640f68a1d06aa2acc142c30f0801010608c81272522601cae8821d008227fc67d851f051508c690a81190116002409392910462087405c8229313257741aa8285182908c62c887470232022c0048127252257fc0358069029601542f780ad0032006c1d9936904465da41b4925b008227fc14287c1184d0026a9e8008808304343ce820f0242422c84390851f4e28348444009801201042c897730462175c9b481ad2432006c9e7844a846312f404c40878172022a020d215001201041d680868083002479697730bae34da004d2f900a60104004808a808348541d692912ee6049c0208249119208840dd4009a42a4a4414b97730dea002405b823102d2106425b85e88463049c90a801b0b4e486c05c40b7844603048364009838e48541d69291052e5dcc0938009257e4e9496587710589002605b80091d965dcc9b383e2801348541d69291052e5dcc0938f75016e080400495410dae04343ce9545041e08c2004c1bf02420b7400484391ff2147c12b8c18887706fc9388e8118290b7651a81f72a89028e04580eb0a4a028c89b8f7c8553485404580eb0a4a049c94883ad0396028c9b3921b226e55bc5614297a64e62c42f541f196760a340f8428b84523a8a0b4c49d119904e60908ec0824f116404581270a522e6c2928937119e033a093c12702d2116422d9291020a2b7c0458b9502ee04845d080eb03625c8c4368138824f05a41a58adf0552116456f808b252210ec0908127051657fc760428b88b2022c56f843b024205a4948812703b22a4c1f78eb50c9905a69488b952522116456f828b052e022c0908b81024e05a43c78fa882d302145ce41279ffa))))) (q (q (q (ReplayFast.packedGroup 6 0xb643e642558e6a549cb3889f6833706640cd8e2e845755341ef42138e96082e1cc8cd4840f1504004417599aa05d41cc8cd2830b014c667417582ea061466781fb8d3e08b20c2cc8503aa1ce465a86890d9d05d64f5820682e7080408e416f84ba5a1a0b6c971029e241a0b4cfd30fb6095488c4035929601ac06d80df236255347ed91a92a6e5fe482691a5226a00d20a2cf8d00260a9a092cf1b1eda18d47c141138b661d8a07cc20f18f102868dc8633234d027e2498d82813b1a241864099848e0d74a3a4075894654aa039c5f90a120cf42088bbb168661bc37b923b069651341378073159608e418d836d024a4d0c00093ad0ce20fa42bc816880e707e4321933280df5124123834f072e20fa017ccbd163602146114007813200bc45d807700ea24ec03a802f11ba22ec04c80a1071e1c7c381872300de0d5cb2195fb0d1e001c316863100e607848ef82d6800f00bc45d809923ca1fd4003809f013a1a5445292eb0426031e28082de80e7026401788bb2ce6253a037c099005e22ec03a806f134259cc4a7807500e651349f982cd0132081c4ad406f80ea01bc0c2895a80eb00bc45d809900ea031c38191e50e46199c33580f91432280c0298515178503e604c80a1005e22ec06387030e4619ac33391e51f3e26842ff807311ba205cb2181450d1e51444b1896506c2145449e40c780ea026401788bb1f3e26844e480f906c220d44de4075813200bc45d8f9f134201bc0c2407380e625cc01788bb0fea0264050807512da1c0cc388ecd0e4608ac15581d312b501ce089807300ea028404c86fd1c561a3c0178817018d044e01780a11362205c089899b123a5b340298c86822700bc45d809925fe199c49f40778e020dba038c5fb02d900be01787e30f660264038807512c201dc029899b0d160b84130407781420264145820a805f01dc01787b301420e3c2f9828b00b1026e1ad8698805f00bc4c140778ffe0284039807512e651e47c38329135a25b41a7853a805f21243f180990dde01dc038807502de26242c5802f013651344b2868d04be11cc44e82ab09461cd4a728a1881371f8c0fa817312c100be017944d133500be08988710ffe02840378075133625b404d91e1005e25ca089c8710ffe0284037807300ea266c04d86f70bf207f40fd824309aa25cca3c89ad06561c64089417380e201d44d1416f909205cc4c440f981320b2c04c8f9f1a5a2682050c935013225e407c80811f3e02844d040f992f222ec07c816f02ea19cc4cd87e300e201d44b0868b2bce09820bac99b131221244c1817380ee01c4344947c82df22ec0ba88bb10e201cc03b825b00b61dac4cd816f187a05cc4e989db0aba321a12dc09901de266a0bac871013505be04c80130696258434589ad02de34d20b4c0530a2a165a07cc0f902d20d6c45d88710dee54ec2bd807300ee57ac4c641698bf21bdca9d807300e201d406297c507a605d40b485671f5905d6be2944d049650b470b93f281f325cc45d80f900a605ce04c88bb0ffe00cc39c87b3117a1bbc039807100ea24642c48173065206941a7934312c2068c4c1409b80e601dc04d40f98ffe01cc03a896d202e25ca04dc989286a263204cc0f912f202644b08935123201cc0388075055e026c0ba825f0e7e05cc3db881d2639026e48c89a7036e033c04d81f700a6266a04dc2af123201c403a825b013605d63f2881b263905be4c685831231026604c898d123201cc03b84cd01f201c42af8979013706bc0454099813226b404d89a701f2096448c897312f2033c1a4943f036e42b43db8989103a514c0b7409b9232026c0ba825901d505d604c89ac81370b140398075287e1ec49738329069e026a0b7d43f0f72221471785990a3260fa04dc099134e26b4a1f87b9110a38bc2cc83d1307d0266162809906ca1cd44d3807300ea05d42c4943f0f621ee48f692e728f2026c17e816f05ba27520b7c09902ea0d6c0b742fd8de228f216ec7350dea516c22e90ad13421c1416e86e9059e5144159868f0e82590c34489be85bb091c16e409b8dea2744123945b08ba2684382809b0dd20b76a3a94490ace0d3ca8486828137514404d868f0aca590cb6189b882eb05d4491835b12521a2404c8355134e1bd403b807128b60bf41ee847510920b720bac17501310d961a482c502de05d648e8365100a2c020b7c07300ea50fc3d887b925ce2214a3c8bf511e9026607c89790e6a269c04c834906b605bc5028a0f0d12249c2c786f100e601dc03888b50e82212c3dc847502ea0f541ee81050176330a0b7c5912769026639a89a702de2474643859100de014c04c89d5139a03c44e88e7d134105be039807528f203e402c88030f6e200444589a700de164404c837901e225fc0b7898286f303e44bc828b13360dae02980ea86cb03e40398075123a51e448f42dd8a3247fa162c0f912f1085642688028133151497c84bd153a02620b7ce8d134103e607c89a7001215044c4891902de1ed442f9519011505be2c6807300e20b7207cc2c502de269c4c6808b00ee561407c896c82df08544d3816f01150bf62c9892482df0bf426c9683019e24640398071036204240b787b510be526217ec2fd068e42b44c4435f841e0bee17d808a85fb033c4b989ad2b0a0bf21aac5890b0e248a17ec07300e224644b6808b2d96) (ReplayFast.packedGroup 6 0x18b46488103003259441a582bf1e1a08aca7081ba803b2e6c0818019012a32ac1c7870503fa2afc06b806f0b3e095402c8747069200740ae8ca281af145c0818019195619742fa838f00de167c02c8541045222a4652406f8206006404a8cab071e1c140fe8abf04a631ac037801d136e47d2037c1030dea516c30f82cf04fa3b1c1bb947501ae508c586806f01d5094e0818019012a32ac1c781fd03ce0b6c107835703b6094c63f82c71d8e0aec108425582061bd42cf85a300b207246534251820600645cd8cab0cba17d455f8103003232ac0fa804f136e37220fec10300322afc0278cab1736029c60a41e78206006477741a78e7e53540d38f3511be089c44a8e3c83b717d41ac82c90e0a083c32e81e704a61fd43fc889f112e141431d41d98b9a040a0ebd585020721bc65781d70206014c03b88bb0dde013c0758b0d1562328a081ccaf03ae01dc462881f002603a40298c1501d632c4586800d192206dc7c28f93020631fa0ebc1d703b203a46358053182a03ac6588b0d038206dc1928c7e83b3075c648800d1829075e65780e90bf21bbca2681f50c4a0f546588b0d04aa328a0e0d82120a2076c9f94195a246052c784416980121bd415f834b121503fe047869f1f7e03e2065c5331589023e3708719011e05a4065819501fe03bc0318053193631d4644851d12ee263a0cac08f00a605cc065c2bd0e221c6438b8195019633820cac711011e32f438b8ce502d21c6415b8195195d032e6728c510195065625e8ce5062e01cc1b34169811e014c3888cc9198a1c64077408f8e3205a4077808f00c61bec0758195193649e446188c51102207c46a8b16832b07041c440ff8dc21b9407f4169811e1c446648169032a33840e0c9f303f506563888ba90e2e33942fa865d05ce32f20b4c71117521c5c6728cbd07123384093c5f50cba0b9a07fd4490eb25142074c69f0712317c0fd408f8e220a3a038cfd302d209447ea40638a56003403140658e6e5852031c3890a5500f60458b0f021232ca00cc1952b0a00f400c944c807b0654ac280ff061255640748071011e076437b80652d4a266401e8119289a50b403181270e5a001437198b310aa000413441278dee4ffa031c0e9032a03fc0ec8065133251349b186f727fe018a070c73528d501960388cf3032a03fc07482c30e8e0704a2694f113f6049c0328c0902a20cfa032c0ff024e07640ca800900e20e240e0944d285a4c7c074936329e2023c02996830a2e0b0c9f997c503ae0f5400085670d1e01941d080e08383065407f80e9058602d405f8b44807b065401e800881ff0654074805301fe00241cf83a10e5a5c94370962d09da1892092c84502490636045818d1735065612f80e900e206540e08fc5130254b4ac983f103fd065612f807103fa2604a9685f7032907f612f871524d2145c0388cf301d25fd402989b507120aac37b944d26c650b4952812906220d3c14d824d0d1e17e49f985bf03fa1bb41ea8d192d06131c15082cb047a325442d84de859762344f38e8e8543327439e835484bf03a403897f507125e2418640e981d2085e00497b881d31afc4c5807101d2085c9f984ed0b7e0fda10bc2170e52097c03880e919e61bdca2693f30b7e07f4a03425f842e0c54b52807107121afc0298a67118e03fa10bc07119e60e2435f86b900a6523c39686e12c5a097c3138a6701fe4744b9a942d2f1e085caa1425f8cf65f1207fc071061903a600d92a50bf65f72038c5f93042003437b86270c4a09bc03880e90e8e09c412f82a100f60b2c18084d501fe15c471f871119da0002165c6bf0596189a150c25f0c4e03a413886250d7e1d1c038826f30420a84165c5b929110a863cb8d5c84bf009c31380e904e21afc312800d2f7503a6313826f0c4a6084029825f05e20a8438a9269059603a42a482d10106244475342d18dee0b4471f42a180e200343139755070a0004191800d0c4a01c412f82f105425e0c22197b6854309bc31380530dee0a84a43925107ee5ebc3888a4f06470c8c35f42f184be014c2cb93b484bf4ed431284ed24d20034bdb40718dee516c10c859300e10866a81832a83fb540c10c40fd892603f20cacae10e264e148688652824f014c0ec859681f31ae43af8b470eb900f6029803d01d5032e18b807300090226093808880e703e45d4400d801a5614a7d8073001a53ec5dd986f08221254c10825f0696014c37b944d03fa17e43a48597142a17ec4e09026801b00340ca80ca801b10445dd93f30886003212fc2bf069653ec12f8edb05e22d0c565833d30de135c2fe836d06c90bc65dd834b04be19cc02983a306ba0c4c178805502323c740454365857a097c97a834b1db60d9433d857886cb06841ad838c84bf0d2c0df9343057a53ec029836516860004208986f09ae0a8c338825f0af10d969a18053247248a4208435d832a0c6a1aac79d02323a3a195c5f9319e091c9e58b2f290d0ca631783ae861b0004be242e18bfe3ef434e9385230222845ac424d849a1ae216ed4bb23a10a060958162811f023c06b94130c5506361428dcd031a10941408e9c85b30c3c5c041239832048c60b42cd80ee22ec00986ef113a34d439b8cd485971bdc3144007800e3502162c00726f50a2e003955284c3001c3c64147800e4aca01ac035028d097e250874c84b7)) (q (ReplayFast.packedGroup 6 0x164c08e92f70099047e00e80ef18ea047c5d2866b09f6018c0778ce325fe22ec42e80150696072402080ef02ee32e468d8cc4823f00540318ce3174a19ac97f88b923da22ec42e87ff133a03ac29c8b1709f60d2c15f816b008219cc3a48cc5197235dc1eb962902be22dc0248c888047191c011411b803a046c32f970a823700747d08ce481b73d247a284271e7d022652c80892e6e2eaa068c015009254ea063c3d507b2086c00e40418116031c0c28040818f031c077801302ea1c0439a8d13023632d2063c0db003a010466980c701a1037600a945a81b70374669853d023e333c06d8013023a344c65a81f5077239ba08fc0530081037602080c71626325c0d7811f0a823304a8c88650f46037208fd5b30a52031c64b8b13035e01046388121023e15043f78053270a333c668865b214d047e66083052d42546206eccc1060a14d409f404181ba084c0208c7119aa047c0758e551625010606e82130126037438a821319aa03ac5898041003a1cac0278cc08083031c0e680dd17422c4c08f80eb036e0064667841b0cd20104779411f818e325a06ec0c7192e03ac6698b13036e0374642811f01b631c40748cd5226e37ba08fc0770026211c4628cd5103e3e4c1cd834f0c3e306c1578ba081bb2c4c66981b701ba036c0098f9d02e9037619081fb19aa3e74192801318e1036e063801101de343a063c0dd018e036c669807700c6335439a88bd1d522c4c60d81a3196903760068ccf01b6334c03180c71a2632d434482cc81b7561406340cf87ba2eb40d440c7818e334c0778ccf1d5231c402980eb001a306c0318cd50e6a2c4c65a81a3117a53da066c0cd0a2a0072066c735094e03b4a9340c78012145c0638541162631c40458cc1060a546409088650f4604ea063c20b0012145c0678b1318e2022c0d88bf5024221fc3cf813c812b07dcbfb4087802a1d22037ce6b16b5019e1bb825c8087047407f8201008627ca008c2db01de326c00880ff023a05cc34f8fbf008627cc07c81d30dc25ff2021c69f04b230f4138826b0d863c52008c01105b603bc671401180ce01bc00882ab0d720b6c077835700ce01bc04380432d9a0044155871f0d3a12cc9ca8dd080870d5c38188152e52010a008c7032f0a0044347804385b60d5c04380ef0e3e0254259968b0085025616d8d2d103222f48f282db01de5a2c5ab408781de2de4696836128722dc2037c06706ae1c0c39183872b7e22e446287f3103e0e4c144848d06ae54840c080cd0d2a204c43c82610516015c16f406786ae0b6c0338087055601bc9438386810f0b6c03383570e061dbc037c62d0e3e12ccb45868f0cbe00741ab870316f63cd2033c70301de01bc330806715d901be07787030e46231440f806f2d9a2c5a037c7030e4622e43f988c1112e0d5cadf8bfd041e495416f86d30a1618ea033c3570cc2019c11889532a42206440a87f723da1d4c31880c680cf08c4b2540439caa3742011d8992df1005608f806f0dee1d1400a8043040250a40f28f76802b005401186f50df23e3200ac6f9023200543a2814504fe008c37b86f5010d008e0ae806f0046036c00a86f70e8a1bd41f084fb063d008e37c80ff0d1e02542cc802300ce58744f3406782ba1bd4009831a8047008c03798070239008e03380dd1c221bdc37c802301ba1d0c3a2847880cf01bc2248066828b4afc0374095831601bc0cb80dd00ce112421f8095028a399c73284ff1cb9051637c86f70dea051204ac7430dee1d1437a86f91c2211e404a86671be9065e0c586f9003a032c0cb8ef11cbe170c075419780de037c24a84c4831701bc3a185ed282217aa0aec06f002a05740c5819708921afa0cbca871c95062e728815d0dea007437c818b1c8a109c0cb418b82ba1bd400e86f90316390c21681978a8e392a0c5c06f0dee1be4978415d8dee1bd437c8067097a007472883f51c861a7418c411f802a1ae206ec6f9023101be03386f50df201bc55e8dec80df1bd437c828f097a2ab2033c0150d7d008e0ea897c802b019c01180150dee1bd40c54067802a28a2011c015003a1bdc37a806f096637c406e827500ce396400d84151cba008c20f94111cc901be00a86db17a65ac2011c01d0dee1be4730841d150900560378023002a1be4bbf92491bc1025625a8dbe80df01bc0eb815c80df1be40ec80ff0dea1d0c3a286dd1696079c037831b002638c408c8479012a065c0cf8e210ae6399c0af8fdd023d025670f8095011501be728801300dd079e05f80bd0db21b7c1d683a505ee0c2c03741d98dea1bdc37c877d0402070c08c8f8d1c19075e16180dd14c1057636d98011309040e1ee84da81af02fc0578b44812b1d0c3a281311be2491c23c406f8e861bdc3a286f50df20464037408783863832037c2a7010d01661a992e2809f0424448401d803a3294081808b009e132428f801919563894651401d803a32b408195e900de0164081801d195a23ac658406f961a01bc4ec80952e0a022c648859f17ea0fec43d82ab23da4a1c76a406f83ae01ba04ac0cf0205016602c89c5020501be081805900de08dc655406f811601bc08181e7196203ac635809505ca31fcb528593161a329c6c48bf4812b01bc075968302060024652808b0a2e2c3411481b104b65a9a037c103007e0166656801d83b209445cd801d03fa) (q (ReplayFast.packedGroup 6 0xd439a86ef15ba056c57240bb817600d4021851515cd02ee00e8035007617043778be715ba25ac57240358e6a00ec37780bb006a033403b40bb8176010c01d87350dde1454683852f28c6033645d9003170102ee021944d03ea00ec2c486fd0e6a1bbcb03951d27e617e4297801d07aa0fb45c481dd17c102665cb8adf0076010c04c86ef173a02ec5d580ed019a2e02076cadf007600345cc8515036e007429c875a817707ec021409995be2e5c0108ba501fe2eac01d85c12d0603fc3eb8b9f0a5e0264a3188c5103e3e145cc800d1861026607686c6808700845d2403b81d60084169403387aa066a010c6ef007603bc03b88bd0066010c26780208087010c077402180420102021c11d00ee22ec444801300761a24021803281035a1c2c98ee1031e05ba021c1f50c420f541ec801d29fa0ee421e80ea807b02ec020403b8066010c01d803d01020d240778c3d0132354c6a788bf0c3d026615a80818066010c01e803b192619cc640804101de01dc45d8871197e2c3c6898656807b00ec0318c92807700ec01e8043197e1b14077403d807603bc03b88c3118a220440f8cbf01d62574587403b83aa4bfc462881f007a00ea033c82f01d500f65878d57011500ee64081d50066010c077861f069e11bc1c3868f216600ec2d1804080770b3c3098665013100ce0778033023a07d46598013077201dc45d86ef0d1207fa019c01300ee22ec444811d03ea03fc0d18cbf00ee22ec01e811d03ea004c44480330346324c45c91ed0ffe019c64082ed0076187425e825a80cf010c3048349059e187ca3a81a900cd00ce00980771176222408e81f5007a02040d18c93023a07d400980771176222404081a301fe32fc08e81f5002601dc45d88890102068c02188c502460b3c019814d161d048e03b88c5103e03ac6408f85161d02060098077117604740fa8122807b0204021834b007a32cc344820903520582104c077117607d4009803d024732cc1dc843d198500f60fa8043002601dc45d812307ba190c65d85f5011600f430d41239112187431085f50d12190c65d41078d1232ca01dc077118a207c98d9693007503de1568b1d2a1a323a021c507008501962b88040809b041c020404381de01dc03288bb00861ce421e804c8087010c0778077118a207c03285c105522bdc617927f069e14ec077807700ca17041548043185e2bdc0db858911862204a3b8c3280df1bbc44e8d35301d019607580ef00ee22ec44488bd002604740fa83b9009a1a2431083dd00ca0b04b5f8c1880cb1a243778208809b03bc009811d03ea0ee403b88bb111218247dc949b182e32ecb5f871b1a261ff41604043809a0aa402180eb0b0e162457e40438c12013407782a900ca03dc344807711862204021806f189e2fd453140f7809a019434482a918950196077801305c501363048043024601942678609023a5b1c026837312ad019602080f701de01dc45d86ef15ea3ee403240f7824603bc009807711761a2c4448609023a07d431083d501ee013468982cc81ef165429f8d0301ee26ea104c3d507b2269400e95e30081048e091868b01de004c08e81f500ee22ec1dc86ef03ff0b0444e41a38d120ed20cdc73503b9058607f9779059900c6373803082af0fac6c7413d87ae0072087c5450011042628d801c81f70424a8c851f2d4501f68d1919f0aae431a016c13d00fa08a4a9e81a30a8a00742a080fb2b324f349e2802d0036043c0ff971880fb04f42d685af2a7a151403e8157053a3ac20abd53d0a8a5534114813d0bba16b40d1801d0a8203ec12c98070412066c0349537002e006c0ab846502c228d43e08afc841354f42a2894a833708ac0cd842b083a3fac8a382572319066e104819b084a3f8c12b9140845708ac1188421230e44fc12b8fe08463463c8a482571fd908ae7f2918b04ae450a087c2010232043caa282fb012e19a4784413d827a1c443b081a32a2a34f4bc1413dad3a1c443b081a32a7a151400e813d04521eacacc4229aa7a15142a0821a827b1c44b76951505d204f20d1c1a32a7a150408c41a38e2254f42ed87610bce5454974822b01163734041953d0bb65a7424a98590e221d842f080fb09864ed40d18229018508aea08953c84530df41a6421b80320fd20cdd13d04ae3f7a0abc2590336055a109ced10aae3d6a105c267010d08268c484252309043e753810f1d4107f612c8040802b00543d74031802a00c20fbc015155507ce00a837e83cf005457741d9802a1a6a0ebc01511b5072600a81f2835300540e441a3802a08220cbc0151c7d062e00a8e2c830b00543e94181802a19220bac0153169044600a811082d70054874415f802a55d20aec0152a75051600a8272827b0054a04411f802a48ba08dc0150dd9036e7c88b088197540ca71408989220f1201ac11f0bf21c7c04480ff003a014c065944d01b601441fb89cf28e24f2c7de868f310e3454952950300a600341958265062e00d206dd3f3023d022608f8089289a00541c480530bf24fccbe2826f00024ccc834859301b662cca9d92af23a1036ebe2800100a65e3c16e4089823e014c38f800d062e17e407493f3289a34b40e08d1518a238741c2822d00021a3c9e5826501b600d6044811b0069036e08f801d0a2e2a9c06d413b929a240a08fc0ef18ea047c008404d899e) (ReplayFast.packedGroup 6 0x5b82019c24703f208c400683171cea00ca01ac00b00aa414400189f30076017c005800d048e07e4118805520a20d2413b82ab2c365a0c1a780510006586cb4181150cba0c9c01a4055801627cc02a4073894e007202ac2470016086402f80030076015202fc735019501560fc8231000607d42fa968304563472028d201034500d66618c95128a00d2019c0730009002e005803306923b6ca1e82b90d7d00ce00582470c9d002e1a481a9008230f40298033001a002c05f8377033a06640d0831700a217bc02a805f00fa4dc468c880b02c5017e115800280ab0d240d4805308ca169c1e4405180a612f40af822907ea4684045814b054e0464568400b80a20d2476d800d00150146029834906fa0144a7f8aa480a3612461e808e8067064c019800d27d9002e1a481a900a6002caed83c880671afc0198193001a073a019c00d0d7e130c9d5400d869601440d48041009200cc00e800d000653ec15f841130de50f425d84c304520fd415180c3038a0ecc10182630cf61a74118865b0ba90146024803306961544b01805503f6046475140498ce601240bb80810ed60104006805f000501261a58c3d057e1afc1198033069653ec00680d11db65cd415e838c806700cc765834b257e01441208643057e18340dd8062806701240288241011a026405f834b29f60afc01984bd22da08bc0b883b3052e0c6a04cc0bf29f60dc434f8d7f02250236a7d862280670144123800d000600cc339804100bf1bc406581bd00de02740a64033801a190c1a580870af607d40288231048e000c04582090bea00cc32e8dc900771a240de4033823a026401d868900650146024834b057e17f2024c0a300a20afc1a5827b011a08840df8277010e53ec006804917be169c0f695db255e181c0c58565101d014605680ab0146091c028838d0465014600682bf0696021ca7d864329c2130435d8679048a02e406a8ecb1192003415f834b010e53ec06984c10c86028c12286bb0cf2538405c80d501ce3b2c3268051034a169c33d868f015e017c33981fb0f8206f202fc05104620104385841900be02dc0cd80ef0a2e19ba06ac34b01aa02341db83b305e60ba408d81971086165a069c0d307bd02e615f86bb0696021c00694fb0b2a08bc0fd811901724afc1ef40b981ce09b405c418f87020072040c15d001a528cb438363047e4d0c0409239031e0c1a11bc5870f41000e0018ce080e7000c039402f800600ba08ac003022902e600180b8843b000c10e4231800633920e1c003038508b600187748457000cbac422980060d02104c0031a7d07fe0018c4c83f7000c7c641dd80065b520eac0031a1106f60018cbc8347000c6a8419b8006369a0b9c00316bd05be0018b7482c3000c582415b8006327a0a6c0031919050e0018c788247000c664411d80063002081c00318b903fe0018c3a81ef000c63240ef800636c2076c0031bb103360018d308197000c67440bb800630aa052c00316fd02660018be880ef000c611406f80062c6a031c003175100ee0018bf2806b000c5b340338b0e14c408140258cb60072010c4cf0081004e12086a31e2900467df89328007008400980030022009458b96c919c601dc46188810066010401a859101ba0084009800300222c5c0128ce30066010403b88c311025b2401a81a90696326c01d8cdf0dfe32241a98336806b0084075859f0e4a50e429194770d1e0d3c2e88f2e806701dc45d88710042160c2d1846f0ab60d3c0a182fe8027000c00680032a060044a26824300a603ac00987250d1e08b2009c0110026009401d8ce70dfe328402980eb163a06dcc26834f0b12000c9f983d500ee22ec438885d01ee010429195b5130e0c0c665402581d2000c031801100ee231440f88c31102008458b8c9b0d8a25740754011804200940198c7519c6018c0084033804a00ec08e95d1000600d4037803301d231ec6738773001a3282037c1c1000500ce01d80350e3e323c214806305ad009601d811d2ba2000c01a871f006601bc0e0802480df01bc02080330076000c01a8099163231dc0de836a80df00cc01d8701000600d41ad806f01322c64029800d045a03ac64e868f1e9502667cf91d9118a2c1c40f8053001a03ac7c28c6880df000c019835b00760474ae880350e3e00962148024806704740658003007600d40108cdf18ea00448ec80d119110096002800d062d000e0b9944d006603a402997a71186220401280a5003a14e40018c25182e167c4034003813200ec052801d006603a402997a71186220445c886711760094b65806f000634d43468cbb0a5a32ca001c053004a029400e80330176000c02040bb80a60094b6393330ba60782037c539197e2c743468c3f16060b340378ccb20123282052c099006603a402997a7117621742fc85150c4a09bcbe282c107aa4ccc00081e1069e1a3c2868d49115d02662fc803b047200cc07480532f4e22ec01280350dde09bcbe29333000207841a7868f070e31ec58e8ce7197e30941078098806700ec01a80210dde198466f8c21163251342fc80e927e607d46738033197502660628ab1010a3802021c57f1f7a0d84916403b80761a74a828ae9023900ee2ff959303f209bc0529332806b00d45d580e9008500d60218099006a0d6c02180352c72026201ac03b017614bca3188bd0b0a)))) (q (q (ReplayFast.packedGroup 6 0xd1c0ae810501850196010806480a3000c118805102ca002c02481fe82cb002c02481c3002208c400185f502ca01e46e440a38506030a02ec0bd2525002e08c800b014607ecb41808f0a960a3c80f8e1300ba08b2051c1a500165a0cb0d8011011e028a091c51f12363b7a005c1232c3606f4008800a814f029c0d181ea81a73d240ba8f42808302e4069804082df02e406e4085810a05ba0b2c7370412030c0ae41319fae43240b29048820b00a416a924f03ca0d0cc5e40b796c263040bf818702f63ca2052cf710aae3de2005c00b0b16023c0cb88b110be22d44468053000602740ad801d038602da051c0cb01d60a3c3e5407f80fe03a204fc49b1259025eb829322811b02e40ae406da09a023482292a7208e05d474b904901be01b2046c151025e412476c9046803b007404680a3003a0bec029954502a6025c100954507ea096c8a0408d821e07ea03ec1311b990076082808b003a01f44dd853f12f6255cc3681c709a64ce40d6829280fb081c00e800d00a6000c0de81c30402023489397f91df50076103808b00a600340ff80030b2a01f425184bb097a06f41e28115011a027c11884b30226195441e801c813f081c045800d00a6041404f869d0ca202942ed831b2822070c10082f51e0e3c2401b907880fb041403e8207001a014c2ca81c304022d64259823113fa044c8a341bf9f02377476e41579dda3bac0ba8ef2826305d414340a58b2a13f42f885eb240e1e1456a409f875230f203ec97b013e0eb435e4071a11e04c48754037806e0b840df406581860192011cfbd03f2574c011956c806f0f540df815703920fbc1f3843700c612f400192070022128c781807d00e207fc10080370e6a37fc07780a5010a03da01bc0790de222d442581bd00ee00dc037407181060124038835113ea075a03ec00b038501c618b807d040a287c985989904f201c403b407d862e073403e41c982ae000c0a9806282af018c02981bf30c6299cac99207039207440ab86510d6a073a0e8c1bf0106078c03095ee839f17dcc128f24839306fcac983f3001a2f2a0e2c06f005e06dc6fd41c1ae0a0be20dfc1bf046207040df823107da014400141c182b2018a0dfc1bf00ab06cc02a8025174d06ce0ac81b2837f110c39580092f6d06ce0a9801919bd05b6103816c81db168c2cd80ec835315f42c0819a8347115c7de82308343167cb82983e833b06f40298003011a08aa0cbc7350e6e07f4065409d810206f404e807700f201bc00880530196000c39a82fd0fce08ec031409d813a1cd40c9c01101950276040807700de03ac0db808f3192205c04e401d886200720c5c435003905de20e801c82eb109400e4171895200720b4c4a50039058e211801c82bf109c00e41598cc600720a9c66900390546215801c825f108400e411d8a6a007208ac5290039044e202801c8217154c0ac40418ae6010207cc575008103a62bb804081cf15e402040d788c2010206ac1510081034e2d5804081a316c402040cf8ac20102063c1530081030e2c980408173164402040b78d12033a051c1690019027e00883bc813702d406b40818022002e040868f0136002c2b5409b8136053404f964f01961cd4006808f00f2232c973815b113a237417688b5111a0d4c001870724fa16640de80a3046233bc00e986d00c608ac0e840a3837a023c0658735013e593c03c88b5111a000c1b0801d1c06018a040c00d02b6027cb2780cb0146020407580b7029a0d4c39a808f00f201bc46587eb043a1b2205bc09f0006032c39a808f0692117406e8c3d046215ec1e4822b0bea07c2051c0a301d6020604081bc8147028c006815b013e593c065808f03520d2403c814d06a61faa040c587014600340ad809f2c9e000c0658735011e10f404040a38e0e032a040c0810fd5027e0e0805301370034075814d0196056c03781b703d1023e04c809b011d027698e80628137056c00880cb037a1a24001805301d6070403781b703d2053201dc03b00050266006808f80ee1a340de408d8022031a040c8dd069e0d4cb21814d0c3e050a03ec02904920a0203cc1bd0b1e01ba03ac715282249a202fc0191935015600c8ba4806b0f6400e4033825e0072008c035002200ca028c65d00c500d601a8ebe80970f9400e4035802627cc01a837d015602f405881d30d6a03e43b186e5013e0d149258078806b00d4bb786e10a1100d60e9894701ca386a019c399037a03a42e582310006593c3448035038600340198063028605340ad87391e4100d600186890b9608c42fa801301d6018c0a685870cba244a019c1dd002700b40de8259005a00cc04798490d3e004c0d994431e2a00341b4817480671a7c12c80410b0200b40298003187a3efc009834b068e233c0e486a5003a1b8411886b70cfe128c6e3401384b201042c0805300061a7c01a86c50706004c01982310dc2023c29f867f187a007422b80752cb900d634f825900a6076401a808f1f4a1d7c0e4875706f60cd412587ad044a07cc118820103860c5c89440358d3e096461e80351f4a1d7c19681c8806b09640ec869f0dc21c5c085867f0462477c906831d032100ce12c869f0366004c370808f021619fc2ca949104165fa2009c25913d61b1459c98490025002e01a8349215a002c01a89f3048e00cc02582cf01360d241ba8377001a) (q (ReplayFast.packedGroup 6 0x3c4022c001065e00042a19215007f002418a402d86ae57ec471881f097a2cca006c009192a00340168cc3007e3954637403f8022332a016c001005a332c0068c6f001232540068357008a1bc45cf803f198e1f640ed8c19190605bc160911b196500fe004803f0001011603f8000801b2e7c0048001001a330c64a8019011606bc0288cc5000200b46658009192a0b0404581af0e6a168c0278c1902de0114641405180020034661977b003200b41608051198a01644f3804501b50166000802d1996002464a808b1906045409f97491aad01460008019198a003466180012ef6054c00c8051314e0804013914e80a3000416780190c3e0374a3a87e906ee576c807400d8012325416081b70b82073402880010b82022c0088019001a332c6628cb3087a47fa028c1190e6a0144705404fad7e5cb2022c0090e6a1bc464a810700b1008ebfc941100d601a48229049015e006c0bb8413208d00760df801d02ea018a00ecf6b1eca155c76940098002008c00e810f01d6022c0048cb3002232fc0278b0e80130044000801d021e03ac01196830012145c00c82b301021a2402280e1199501160008019003a0204ac2808b021e03ac01196830012145c080807910ba47fc58e4041804a235a00ec0010046086c000808d0626008c08c80090a920074016808b008a2e7c5d5808f172a048c0908ffb2ad204b4b988040808b000400480230232152400e804520ae3a6c4a59411209e05d482940458002022c004808d06261ca401181190a9200740488ea7025e054474e8ea11ae607dc0718045010902464a59411012241740a89058812304bc0bb9062811b000401181190012152400e808d208a3a5c4a59411208e05dc824408f8046604a046c001004604640048549003a5fe474b40858046054c65c8cc518ea04f41c540818002022c08780eb0046331458b81b101f6561463a407f8032331203dc1532a2d01e60d8804f01f631ea028c01113cd008e00080090a86081c03d8a670002020402880090a86008c189807900f6243c5de813b2ff200dc39484f109d60514328807f1ad20eaa040c00100f60144189807f025901ee5ac807980f20004004854300464a9c02897f90e520c4c27884eb040e01ec058807f0102021415583ad02ae0064c548091025606540d9818c810b01ec35f807f800200242a182072e6901ee03d80010012008c27696a480f700040288313001204b42a18023254e5fe439484ed09e213ac103890307f201ec0b5807f010206ec0c682d903960442040d42d023e363203fc051074e0004011800909da021a03dc001004600242a197f909e2081c01b8db7075501e60008009004613b4b2840518046014490380371e91014600080230012150cbfc9513254e014203bce1b00c9008e00080090a86008c0a58b6480470004004854300461c4c394806f80a63d22011c0010012150c396802307521d1cac2834700de0224019834b040e0064100809100ee3c22037c06f00b602fc916849d00ca505c02a402380021cb410380090a86349c0008087001213bc03c80012b0a002410385432e6a04b40118053075501e600080090a86016c00080c3040e01e4008818880f3000403c80090a8648d4ac28185079e079c91680c300aa0cec3424079800200242a18baf00b501de77f812f1e0101be0f3805b80b63dec7ae812f1ecd016e02d815102ea3d6202dcf6302ee3db202ac1bf00aa016c031c0a51dad016e0a8821280ab3de40a88f6080a70154000405181a63cfa024d5130001003e00784411e7900ee567859f15b100be2d1859b15a50036292851f1985002e10b800080070064000c0810002056c00180530022032c01d80490016030c01083f900f2000404781bd01d600bc039800d038a1904703404980161454001404380f601fa01dc03b0006002c008851500a603b4024805b0d1a058402181030e0e26040d09705046221fc434805080b70044001805301da066c0b9870703423954b82887f03aa21a44c080510461012600880f70d1a03ba01dc09d0022000c02980ed031206a403b81bd019600bc01d8e092a3e54b201dc0110006014c07681890006014c118800b0a2a2b6c06281131cb63fa40068084800700ec005804903261cd402d80030de201e43a0881f00c625ec0d2839b0556016c005986d0b32064c00186f100f21c1c6d5868f22d9018e0c980030de21cd403c889d10fa064c03780eb17ea022a02dc063010206f40c980eb000607fc378807300b500d6344803480c7020403c80030de2065c03781bd033a01dc0538062809300040ad4043800203dc0b080ff020637bc05d400d80e6063a000c0110092000404c808c800300040068049013e1c6c021409f801a012400081f91f7a08d422b81bd0196053403b814300de06748008215053d0266006800b009216540ae804900020d840da871b019605340a1806f06b2264a02dc079031d012600580010092016c1a380239f7a008c051808680b7012404f80792c9e026408280cc8093016c000800b0092234a066c0ef033607543d080cc820b032c075814d046e050a04fc00100160124c064035806a38ea000c00d00010146089894080030144a78800080a35134028400180a2002c00893f307e617ec029942d1b1a4ccc08297c503c21a84000809f016601340cc8154820b) (ReplayFast.packedGroup 6 0x440c480d309d2031426980e10dd6008c9168185022a004a00dc6e301a6031447386e301a603143d54019815e01aa002c0110009005e2788053006e3732002c045000900560c480ed1f01001e06580f111ce00dc019803101f50016002800f019603c40754005801e170402d800b002a062400280070b36048c882910d02a243da003c57d0a2e170406584a311ce001c0198ef31ae612449e0808903ee020c015801b079e1d1c024839d0c4a4cfc69c89ed0d1e20945d58b8d0051001e2e08122800b003c02d85c12ff2001401b81231de5001600584ed001e5fe427584f100b6005400b85c10312145c16d800713fa0f1405a849f01520014030817d0b4200645d540078b8206242be815701de1c1c2cd801d028255a408597570d0e025cba6805302f20a542438171000e007a00bc5c10312145c22b922d00725fe42dd815701de166c26681170ab2005c2874039a45a00e4011806900d6006c057892c8073115c28b84a32de90056005805b00b2005401c804d00ca55a4916803d804613c403640398042030c2e0803d0b82005402c800b00b6030c0108039004613c424c85bd033e01b6029808a807b03f40b34039893a48b40b340158b8200e403985c11a720194916804d00b20084005805b0b8200f427880f300664d1407b89df002a1ae201ec04d2ad2016401e80370755016e2e080a680a7014c00f828480a7055c03e959c8063054c07b4001801e18b434786b90002014ca70805b00621a02000c06d0d1e1adc00780010c5a36cc092406d8d1e1ae435b80e50946003c04580cb01a6145c038862d02420214047968300da42cc10f806f067203aa042d88f013619fc302841880ff044c8e6407180e2028a03acf6d2a6e4172038c06702260564316868f001637f47b6941102961af2033c0670196000c02280d30182145c04f8127017501be34786b90d6e18b43a5834f0e9e45d42058189006219fc34080cf041501b634786b90e9604cc07f829900ba0ca43a7917480cf027416d800e800b02dc0024015802a001202dc2f50009014e177800480930bac002403f819a001201dc0cb001d00a6a5c86c10cdd008e227805a803f3a9c0ba8e9c802f05d47bc400f807e0012004c075000b01fc033801f00124c9c98180c501b601240088005001e00ec3ce81112029003e0028067003e002499398b101b6012409890ee800b0044033801f01b60024a54973131624dcc09680b10256005c0158029009202f4112800f017e10640c880050142008c9939303018a04e407790148047167c2d1810101ce19ec07a401f8006002409595db002e0124c4a937300221ab45d580850092014c8ce401380aa03e2004c01300ce008c06280a7009201b44a5954d2a6e052c03592b9300e01a4a088059019202b405580af002e01c4c5e940f0022000c11181df0306038c002989b026e015c0b490e7003e0a441138009049e051a036c04900ce008c062806e8047000c0248013014e0464011806d202a04c407d865d209901b6011879d021a03ac107800503de088c4f381390b3e04d2011c119014e0bec07b901480270124036806701b6004c0118875082e040c79e402380ce0264011810d0f3a01b406d828d232e0d7c0a4402380ce026408c80db0046019c04c811900da410c00980e30252024a036c0670132046406d8013027201b2049d815012504e64f3810d06ae02e41e680c0826f46540bb919680ef16642d18076826b0174152919a822b02fcc5e40ed8b3603aa05bc2eb030101d608a80ec8013002405b400180ea0002099c009049904c600483fe825300249d54123801204e2090c32f0001047e0048390822b00240a7411180122d02087c0091ea1041e0048d20820b00241084103801234ea080c009136503fe00494ba81f700247974027804e000207bc00911f103c64b8800081df0024c4640edad360002071c0092f1d0386b78800081b7151400040d3a4d20002066c7290001032e38a8000818b150c00040c18012325205dc009192502e60048b0a814f00240e640a580123272051c0091731027e0048c9a813b002463440998a820002048c00918f9023ebbd8000811b0b84000405f801200040a9805e810b00246758b9881030474bc0818a80f338945ce400d801a2c4200cc01915bd01de05c85e880e3022c7a1807921d601c48d78135026e423c91f904880e3000404080790a8601dc0388119209101de0048077257e01e4875923f2ad204c407581b91615020603c808080ef000403c80770a8a0206a9b806900d6412400b80ab025201c203cc07900ff523c000407980020024988929f2bfe41248478133235e15140e64077800246bc397807720924c0c84781351e864c448754077826e04cc8758f43253e423a039c0bf015e0304249807680cf485400040638012328202cd7f92a6e00f200cc045009e014400480eb2d96006434781c11daa01cc4708c931102068200cc001003201643838001001203acb82859f00325b2c39a8063292e17241a7887d10f615ac8f68067087a39fa033c0091926019c64040638012128c03986bb19260aac0db93d70341016600480eb00b201cc6498b9d197232ec2718c1680b303acb82859f2d961cd42e4887d110a207c02c818f1f7232e45588c1e80b3002437883c119363cbc98e8c1e80a305b4000404f8002))) (q (ReplayFast.packedGroup 5 0x22c08e801310c222340074013800a004466584e71639003e0208cbe801b00140048153011a001c00680131832331c00795de80270034004808b02a602340039781023a004c61085f5002a3ee430c40158116223c43184e715e9004e0a9807b001f1f5404a400d800a00240a9808d001a2d54002808b198e5e0408e87350da21a2465d400d8012003c003873502a6004c006834f06a600d430f8c80801b001400487050bea00040a9800729aa237c44a8637080e18e4106805711c6207c41c801301161cd401a823d072a0ac40dc81ab058a0204006401380021c14003800902a6004c1a981a6802700142bd80dd07610026004808b0076034c28b8005000e03ac0dc968330ce00140068833000a0034a8c8b0e800f0234051800700ce0292003c0070006027a003c0050146017c00380c10c12041cbc082011229001e00880030146027c00a8017000a028c04f808d014a19740608007003221844468012800f00140608dfd000d0056002808d014a018c08780c12f02005406980cb0dca1b84284809d020a076c0484019800a030428b80b90b1a56d200bc09f00c6002c00ac0050182145c06d968301d647fc42e88330175004e46b80ba800f042403f4005809e014400a8045000e004c0a580048027037c2624005800e0114c03954d002a105c00280130262005c08991471fd6463412b811f1b520372009c045002a105c00380130032006c87d815f025e440c95c90f48037004c0a881752ff243ca00cc013220e43fc0b1817722164ae487c4017804a000c07d4015808a0064003c0451bfa007400380110312004cab480150036055c01b910d005e005c06c401d800e00440c48045003a3b6491692a700a9007600380110312011400980150036055c2dd8037221a44042ab90b88037001c00881890006011409880fb01da044c01291ce802b00440018045000e004c00a80330262009407d4007800e001406180430036013403280c701aa623c00e80c508a20fbc22989551495007600d8065311e001402680c70186007400f8021268a00840118047002600cc0028d391dc6021c08f8333061d008e00196d88043001c00284f7007e34e404386b9066219dc08d401f8096006c032988f00260134ab4803c803b006c06b80648037004c00d849d00e60344250801d02ae03bc098811300023dba00ec0c51a6d006e00380c30086001400d8349003a03a4c47801100ba02cc01380c508a22cfc1f380f50cf604ca00ec00501aa00442de401b8186021a009c00b0132029a003c6e301e2029c37180d309d2031407880210022006c009808900060054003800e8027006c01086e301e2) (q (ReplayFast.packedGroup 2 0x1e2000c009000e00445d5808d174e000400580db011e12f45ca80770059002e002800900222eac5cf800d01d5002600580090006023466f400b801218b400780eb0016036c0ac8113000a000c6fe954500e9003e0028009000633140088ce30002003657d808a80130014008808d001200346658ce72f02) (ReplayFast.packedGroup 0 0x28011000600040048b9f174a2eac39a81090992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37561 : (runProg 6 (evenMask 217) (s37561,get4 s37561 0) p37561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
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
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h43 h64 h76 h78 h84 h90 h102 h107 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37561 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7055,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4510,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5176 u84 84),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6051,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3762,(R Z7217 u28 28),Z247⟩,⟨Z1129,(R (R (R Z4797 u26 26) u76 76) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6725 u4 4),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4022 u76 76),(R Z7477 u116 116),(R u65 Z431 65)⟩,⟨Z1384,(R Z4931 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2196 43),Z5448,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6799 u4 4),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4269 u26 26) u90 90) u102 102),(R Z7694 u28 28),(R u7 Z714 7)⟩,⟨Z1598,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1598,Z1598⟩,⟨(R u62 Z2356 62),Z5686,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R (R Z6881 u4 4) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7080 u116 116),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4706,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1821,(R (R Z5203 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2586,(R Z6286 u116 116),Z2586,Z2586⟩⟩,⟨⟨(R u7 Z315 7),Z3800,Z7274,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z4841 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R (R Z5351 u26 26) u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6743 u4 4),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4074 u78 78),Z7518,(R u43 Z503 43)⟩,⟨Z1447,(R Z4953 u78 78),Z1447,Z1447⟩,⟨(R u43 Z2247 43),(R Z5521 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3092 u64 64),(R (R Z6819 u4 4) u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4295 u26 26) u90 90),(R Z7744 u28 28),(R u71 Z751 71)⟩,⟨Z1637,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1637,Z1637⟩,⟨(R u43 Z2408 43),(R Z5716 u102 102),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7124,(R u65 Z63 65)⟩,⟨(R u117 Z1053 117),(R (R Z4749 u76 76) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1853,Z5250,Z1853,Z1853⟩,⟨Z2652,Z6447,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z3862,Z7323,(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z4863 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2075 120),(R (R Z5374 u26 26) u90 90),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2933 57),(R Z6760 u4 4),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z599,(R Z4136 u84 84),(R Z7544 u116 116),Z599⟩,⟨(R Z1497 u125 125),(R Z4986 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2280,(R Z5587 u102 102),Z2280,Z2280⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6842 u4 4) u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z783,Z4350,(R Z7792 u116 116),Z783⟩,⟨(R u1 Z1672 1),(R Z5114 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z5778,Z2454,Z2454⟩,⟨Z3472,Z6938,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,Z7163,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4772 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1911 117),Z5302,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2675,(R Z6682 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z368 71),Z3885,Z7407,(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R Z4908 u78 78) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2159,(R (R Z5406 u26 26) u90 90),Z2159,Z2159⟩,⟨(R u121 Z2955 121),(R Z6780 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,(R (R Z4191 u26 26) u90 90),(R Z7593 u28 28),Z654⟩,⟨Z1579,(R Z5013 u78 78),Z1579,Z1579⟩,⟨Z2323,Z5642,Z2323,Z2323⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6860 u4 4),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z830 1),Z4446,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1735,(R (R Z5138 u84 84) u102 102),Z1735,Z1735⟩,⟨Z2491,(R Z5958 u4 4),Z2491,Z2491⟩,⟨Z3525,Z7011,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,Z7060,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4570,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,(R Z5185 u84 84),Z1788,Z1788⟩,⟨Z2560,Z6089,Z2560,Z2560⟩⟩,⟨⟨Z269,Z3776,Z7222,Z269⟩,⟨(R u7 Z1139 7),(R Z4801 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),(R (R Z6729 u4 4) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z453,(R Z4030 u76 76),Z7483,Z453⟩,⟨Z1389,(R (R (R Z4938 u26 26) u78 78) u90 90),Z1389,Z1389⟩,⟨(R u43 Z2204 43),(R Z5462 u102 102),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u57 Z3031 57),(R (R Z6804 u4 4) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4275 u26 26) u90 90),(R Z7710 u116 116),(R u7 Z722 7)⟩,⟨Z1603,(R Z5063 u84 84),Z1603,Z1603⟩,⟨(R u62 Z2364 62),Z5692,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z6886,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7085 u28 28),(R u65 Z31 65)⟩,⟨Z974,(R (R (R Z4733 u76 76) u78 78) u84 84),Z974,Z974⟩,⟨Z1829,Z5216,Z1829,Z1829⟩,⟨(R Z2611 u118 118),Z6329,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z3823,Z7289,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z4847 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,(R (R Z5356 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u120 Z2859 120),(R Z6748 u4 4),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4099 u78 78),(R Z7524 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R Z4960 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u43 Z2251 43),Z5526,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3107,(R Z6823 u4 4),Z3107,Z3107⟩⟩,⟨⟨Z761,(R (R Z4308 u26 26) u90 90),(R (R Z7752 u28 28) u116 116),Z761⟩,⟨Z1644,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1644,Z1644⟩,⟨Z2430,(R Z5738 u102 102),Z2430,Z2430⟩,⟨Z3445,Z6913,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7132 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R (R Z4753 u76 76) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1862,(R Z5260 u102 102),Z1862,Z1862⟩,⟨Z2658,(R Z6550 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R Z7357 u28 28),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z4881 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5380 u26 26) u90 90),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2941 57),(R Z6764 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R Z4144 u84 84),(R Z7559 u116 116),Z621⟩,⟨(R u126 Z1535 126),(R Z4994 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5592,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R (R Z6846 u4 4) u28 28) u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4367,(R Z7813 u116 116),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1695 65),(R Z5121 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z5821,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3500,Z6948,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3719,Z7179,(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,(R Z4782 u76 76),Z1105,Z1105⟩,⟨Z1928,(R (R Z5314 u26 26) u90 90),Z1928,Z1928⟩,⟨Z2682,(R Z6713 u4 4),Z2682,Z2682⟩⟩,⟨⟨Z387,(R (R Z3978 u76 76) u84 84),(R Z7446 u28 28),Z387⟩,⟨Z1368,(R (R Z4913 u78 78) u84 84),Z1368,Z1368⟩,⟨Z2163,(R (R Z5417 u26 26) u90 90),Z2163,Z2163⟩,⟨(R u121 Z2962 121),(R Z6785 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4248,Z7598,Z663⟩,⟨Z1583,(R Z5020 u78 78),Z1583,Z1583⟩,⟨Z2332,(R Z5661 u102 102),Z2332,Z2332⟩,⟨Z3320,(R Z6865 u4 4),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z847 65),Z4462,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,(R (R Z5146 u84 84) u102 102),Z1741,Z1741⟩,⟨(R Z2501 u128 128),(R Z5993 u4 4),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3545,Z7019,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3612,Z7068,(R u1 Z18 1)⟩,⟨Z938,Z4654,Z938,Z938⟩,⟨(R Z1813 u107 107),(R (R Z5194 u26 26) u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2572,Z6154,Z2572,Z2572⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3783,(R Z7253 u28 28),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1146 7),(R Z4814 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R (R Z5340 u26 26) u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2842,(R Z6734 u4 4),Z2842,Z2842⟩⟩,⟨⟨(R Z465 u26 26),(R Z4048 u76 76),Z7497,(R Z465 u26 26)⟩,⟨Z1393,(R (R (R Z4942 u26 26) u78 78) u90 90),Z1393,Z1393⟩,⟨(R u43 Z2210 43),Z5493,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u121 Z3045 121),(R Z6809 u4 4),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4285 u26 26) u90 90),Z7727,(R u71 Z736 71)⟩,⟨Z1614,(R Z5071 u84 84),Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z5700,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z6890,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7090,Z35⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4737 u76 76) u78 78),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1839,Z5229,Z1839,Z1839⟩,⟨Z2620,(R Z6342 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),Z3833,Z7299,(R u71 Z324 71)⟩,⟨Z1199,(R (R Z4852 u76 76) u102 102),Z1199,Z1199⟩,⟨(R Z2054 u56 56),(R (R Z5362 u26 26) u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2865 117),(R Z6752 u4 4),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z547,(R (R (R Z4125 u26 26) u84 84) u90 90),(R (R Z7529 u28 28) u116 116),Z547⟩,⟨Z1479,(R Z4966 u78 78),Z1479,Z1479⟩,⟨Z2255,(R Z5540 u102 102),Z2255,Z2255⟩,⟨(R Z3121 u116 116),(R Z6830 u4 4),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z771,Z4315,(R (R Z7761 u28 28) u116 116),Z771⟩,⟨(R Z1655 u128 128),(R (R Z5091 u84 84) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2441,(R Z5752 u102 102),Z2441,Z2441⟩,⟨Z3451,Z6923,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7146,(R u65 Z71 65)⟩,⟨Z1077,(R (R (R Z4757 u76 76) u84 84) u102 102),Z1077,Z1077⟩,⟨(R Z1868 u116 116),Z5269,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2662 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3876,Z7367,(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z4887 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R (R Z5392 u26 26) u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z6771 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z641,(R Z4168 u84 84),Z7565,Z641⟩,⟨Z1554,(R Z5000 u78 78),Z1554,Z1554⟩,⟨(R Z2294 u76 76),(R Z5606 u102 102),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3232 u64 64),(R Z6851 u4 4),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4379 u102 102),Z7831,(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5127 u84 84) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z5838,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3506,(R Z6961 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,Z7198,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R (R Z4786 u26 26) u76 76) u90 90),Z1113,Z1113⟩,⟨Z1945,(R (R Z5319 u26 26) u90 90),Z1945,Z1945⟩,⟨Z2690,(R Z6717 u4 4),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3987 u26 26) u76 76) u90 90),(R (R Z7451 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z4919 u78 78) u84 84),Z1373,Z1373⟩,⟨Z2177,Z5425,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6790 u4 4),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4258 u26 26) u90 90),Z7627,(R Z675 u30 30)⟩,⟨Z1588,(R Z5036 u78 78),Z1588,Z1588⟩,⟨(R Z2342 u125 125),Z5666,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R Z6869 u4 4),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),Z4476,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,(R Z5152 u84 84),Z1754,Z1754⟩,⟨(R Z2506 u128 128),(R (R Z6022 u4 4) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3551,Z7037,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7074,(R u65 Z22 65)⟩,⟨Z958,Z4691,Z958,Z958⟩,⟨(R Z1817 u107 107),(R (R Z5198 u26 26) u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2581,(R Z6194 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R u7 Z305 7),Z3793,Z7262,(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z4833 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R (R Z5345 u26 26) u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2850 u56 56),(R Z6739 u4 4),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4059 u26 26) u78 78) u90 90),(R Z7512 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4947 u26 26) u78 78) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u43 Z2243 43),Z5511,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u121 Z3057 121),(R Z6815 u4 4),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4290 u26 26) u90 90),(R Z7737 u28 28),(R u71 Z745 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2401,(R Z5710 u102 102),Z2401,Z2401⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R Z7097 u28 28),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z4743 u76 76) u78 78),Z1044,Z1044⟩,⟨Z1846,Z5241,Z1846,Z1846⟩,⟨Z2635,(R Z6410 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),Z3858,(R Z7305 u116 116),(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R (R Z4858 u76 76) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2062 120),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6756 u4 4),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4130 u84 84),Z7535,(R Z569 u28 28)⟩,⟨Z1487,(R Z4973 u78 78),Z1487,Z1487⟩,⟨Z2259,Z5570,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6836 u4 4),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z777,(R Z4327 u102 102),(R (R Z7766 u28 28) u116 116),Z777⟩,⟨Z1659,(R Z5103 u84 84),Z1659,Z1659⟩,⟨(R Z2450 u107 107),Z5772,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3458,Z6928,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,Z7153,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R (R Z4763 u76 76) u84 84),Z1095,Z1095⟩,⟨Z1873,Z5286,Z1873,Z1873⟩,⟨Z2668,(R Z6622 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z364 71),Z3880,(R Z7401 u28 28),(R u71 Z364 71)⟩,⟨(R Z1282 u90 90),(R Z4897 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R (R Z5398 u26 26) u90 90),Z2136,Z2136⟩,⟨(R u121 Z2949 121),(R Z6775 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4186 u84 84),(R Z7589 u28 28),(R Z649 u78 78)⟩,⟨Z1566,(R (R Z5005 u78 78) u102 102),Z1566,Z1566⟩,⟨Z2316,Z5632,Z2316,Z2316⟩,⟨Z3255,(R Z6856 u4 4),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z817 1),Z4404,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5132 u84 84),Z1724,Z1724⟩,⟨Z2484,Z5852,Z2484,Z2484⟩,⟨Z3515,(R Z6997 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,Z7207,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,(R (R Z5325 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u117 Z2758 117),(R (R Z6721 u4 4) u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4006 u76 76) u102 102),(R Z7466 u116 116),(R u65 Z424 65)⟩,⟨Z1377,(R Z4924 u78 78),Z1377,Z1377⟩,⟨Z2186,(R Z5443 u102 102),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6795 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z705,(R (R Z4263 u26 26) u90 90),(R (R Z7650 u28 28) u116 116),Z705⟩,⟨Z1592,(R Z5042 u78 78),Z1592,Z1592⟩,⟨(R Z2347 u125 125),Z5680,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,(R Z6875 u4 4),Z3373,Z3373⟩⟩,⟨⟨Z887,Z4486,Z887,Z887⟩,⟨(R Z1761 u102 102),(R Z5167 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6031,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3577,Z7042,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7057,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z4511,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u43 Z1767 43),(R Z5178 u84 84),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u121 Z2548 121),(R Z6062 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z261,Z3763,Z7218,Z261⟩,⟨(R u7 Z1132 7),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R (R Z5330 u26 26) u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6726 u4 4),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4024 u76 76),Z7479,Z436⟩,⟨Z1386,(R Z4932 u78 78),Z1386,Z1386⟩,⟨(R u43 Z2198 43),Z5449,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 Z3022 57),(R Z6801 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4271 u26 26) u90 90) u102 102),(R (R Z7695 u28 28) u116 116),(R u7 Z716 7)⟩,⟨Z1600,(R Z5058 u84 84),Z1600,Z1600⟩,⟨(R u62 Z2358 62),Z5687,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R (R Z6883 u4 4) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7082,(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z4708,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1823,(R (R Z5206 u26 26) u90 90),Z1823,Z1823⟩,⟨Z2596,Z6299,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),Z3818,(R Z7276 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z4842 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R (R (R Z5352 u26 26) u90 90) u102 102),Z2030,Z2030⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6744 u4 4),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z514,(R (R Z4079 u78 78) u102 102),(R Z7520 u116 116),Z514⟩,⟨Z1461,(R Z4954 u78 78),Z1461,Z1461⟩,⟨(R u43 Z2248 43),Z5522,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6820 u4 4),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z754,(R (R Z4296 u26 26) u90 90),(R Z7745 u28 28),Z754⟩,⟨Z1638,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1638,Z1638⟩,⟨(R u43 Z2413 43),(R Z5726 u102 102),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3439,(R Z6899 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R Z7128 u28 28),(R u65 Z64 65)⟩,⟨Z1054,(R (R Z4750 u76 76) u78 78),Z1054,Z1054⟩,⟨Z1855,Z5253,Z1855,Z1855⟩,⟨Z2655,(R Z6538 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z3863,Z7328,(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z4866 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2076 120),(R (R Z5375 u26 26) u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2938 57),(R Z6761 u4 4),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z609,(R Z4138 u84 84),Z7547,Z609⟩,⟨(R Z1498 u125 125),(R Z4990 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2282,Z5588,Z2282,Z2282⟩,⟨(R u126 Z3205 126),(R (R Z6843 u4 4) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z784,Z4352,(R Z7806 u116 116),Z784⟩,⟨(R u65 Z1689 65),(R Z5115 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z5782,Z2459,Z2459⟩,⟨Z3473,Z6939,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3713,(R Z7165 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z4773 u76 76) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1914 117),Z5306,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2676,Z6690,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z369 71),Z3886,Z7408,(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R (R Z4909 u78 78) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2160,(R (R Z5407 u26 26) u90 90),Z2160,Z2160⟩,⟨(R u121 Z2956 121),(R Z6782 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z656,Z4207,(R Z7594 u28 28),Z656⟩,⟨Z1580,(R Z5014 u78 78),Z1580,Z1580⟩,⟨Z2325,(R Z5653 u102 102),Z2325,Z2325⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6861 u4 4) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4448,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R (R Z5141 u84 84) u102 102),Z1736,Z1736⟩,⟨Z2493,(R Z5962 u4 4),Z2493,Z2493⟩,⟨Z3528,(R Z7014 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,Z7061,(R u1 Z15 1)⟩,⟨Z919,Z4644,Z919,Z919⟩,⟨Z1792,(R Z5186 u84 84),Z1792,Z1792⟩,⟨Z2561,Z6111,Z2561,Z2561⟩⟩,⟨⟨Z270,Z3778,Z7223,Z270⟩,⟨(R u7 Z1141 7),(R Z4807 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),(R Z6731 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z455,(R Z4032 u76 76),(R Z7484 u116 116),Z455⟩,⟨Z1390,(R (R (R Z4939 u26 26) u78 78) u90 90),Z1390,Z1390⟩,⟨(R u43 Z2207 43),(R Z5463 u102 102),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6806 u4 4),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4276 u26 26) u90 90),Z7713,(R u7 Z723 7)⟩,⟨Z1604,(R Z5066 u84 84),Z1604,Z1604⟩,⟨(R u62 Z2365 62),Z5693,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z6887,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7086,(R u65 Z32 65)⟩,⟨Z977,(R (R Z4734 u76 76) u78 78),Z977,Z977⟩,⟨Z1830,Z5220,Z1830,Z1830⟩,⟨(R (R Z2612 u116 116) u118 118),Z6334,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z3824,Z7293,(R u71 Z320 71)⟩,⟨Z1182,(R Z4848 u76 76),Z1182,Z1182⟩,⟨(R Z2051 u56 56),(R (R Z5357 u26 26) u90 90),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2860 120),(R Z6749 u4 4),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4113 u78 78),(R Z7526 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1472 u30 30),(R Z4961 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u43 Z2252 43),Z5527,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6825 u4 4),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z764,(R (R Z4310 u26 26) u90 90),(R Z7753 u28 28),Z764⟩,⟨Z1646,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1646,Z1646⟩,⟨Z2431,(R Z5741 u102 102),Z2431,Z2431⟩,⟨Z3446,Z6918,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7133 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R (R Z4754 u76 76) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1865 u116 116),(R Z5261 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2659,(R Z6554 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R Z7358 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),(R Z4882 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),(R (R Z5381 u26 26) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),(R Z6766 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z623,(R Z4162 u84 84),Z7561,Z623⟩,⟨(R u126 Z1541 126),(R Z4995 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5593,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3211,(R Z6848 u4 4),Z3211,Z3211⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4372,(R Z7815 u116 116),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),(R Z5122 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2476,Z5823,Z2476,Z2476⟩,⟨Z3501,(R Z6949 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3722,Z7185,(R (R Z192 u76 76) u84 84)⟩,⟨Z1107,(R Z4783 u76 76),Z1107,Z1107⟩,⟨Z1931,(R (R Z5315 u26 26) u90 90),Z1931,Z1931⟩,⟨Z2686,(R Z6714 u4 4),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3980 u76 76) u84 84),(R Z7448 u28 28),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z4914 u78 78) u84 84),Z1369,Z1369⟩,⟨Z2164,Z5419,Z2164,Z2164⟩,⟨(R u121 Z2963 121),(R Z6786 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z667,(R (R Z4254 u26 26) u90 90),(R Z7603 u116 116),Z667⟩,⟨Z1584,(R Z5029 u78 78),Z1584,Z1584⟩,⟨Z2334,(R Z5662 u102 102),Z2334,Z2334⟩,⟨Z3323,(R Z6866 u4 4),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z849 65),Z4466,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R (R Z5147 u84 84) u102 102),Z1746,Z1746⟩,⟨(R Z2503 u128 128),(R Z6002 u4 4),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3546,(R Z7020 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7069,(R u65 Z19 65)⟩,⟨Z940,Z4667,Z940,Z940⟩,⟨Z1814,(R (R Z5195 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2573,Z6155,Z2573,Z2573⟩⟩,⟨⟨(R Z296 u102 102),Z3784,(R Z7254 u28 28),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R Z4825 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2843,(R Z6735 u4 4),Z2843,Z2843⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4052 u78 78) u84 84),Z7498,(R Z466 u26 26)⟩,⟨Z1427,(R (R (R Z4944 u26 26) u78 78) u90 90),Z1427,Z1427⟩,⟨(R u43 Z2212 43),Z5498,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u121 Z3046 121),(R Z6811 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4286 u26 26) u90 90),(R Z7728 u116 116),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5072 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z5701,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,(R Z6891 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7091,(R u1 Z40 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4739 u76 76) u78 78),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1840 u4 4),Z5234,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2623,(R Z6362 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z325 71),Z3835,Z7300,(R u71 Z325 71)⟩,⟨Z1203,(R (R Z4853 u76 76) u102 102),Z1203,Z1203⟩,⟨(R Z2055 u56 56),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2866 117),(R Z6753 u4 4),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z550,(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7530 u28 28),Z550⟩,⟨Z1481,(R Z4967 u78 78),Z1481,Z1481⟩,⟨Z2256,(R Z5541 u102 102),Z2256,Z2256⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6832 u4 4),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z772,Z4316,(R Z7763 u28 28),Z772⟩,⟨(R Z1656 u128 128),(R Z5092 u84 84),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2443,Z5767,Z2443,Z2443⟩,⟨Z3452,Z6924,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7147,Z88⟩,⟨Z1079,(R (R Z4758 u76 76) u84 84),Z1079,Z1079⟩,⟨(R Z1869 u116 116),Z5270,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2663 u116 116),(R (R Z6563 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3877,(R Z7368 u116 116),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z4888 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R (R Z5395 u26 26) u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z6772 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z644,(R Z4172 u84 84),(R Z7568 u28 28),Z644⟩,⟨Z1557,(R Z5001 u78 78),Z1557,Z1557⟩,⟨Z2295,(R Z5607 u102 102),Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z6852 u4 4),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4391,Z7834,(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R Z5128 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2480 u64 64),Z5841,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3508,(R Z6972 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,(R Z7200 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R (R Z4787 u26 26) u76 76) u90 90),Z1114,Z1114⟩,⟨Z1948,(R (R Z5320 u26 26) u90 90),Z1948,Z1948⟩,⟨(R Z2691 u56 56),(R Z6718 u4 4),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3988 u26 26) u76 76) u90 90),Z7461,(R u65 Z418 65)⟩,⟨Z1374,(R (R Z4920 u78 78) u84 84),Z1374,Z1374⟩,⟨Z2180,Z5431,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6791 u4 4) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4259 u26 26) u90 90),(R Z7630 u116 116),(R Z676 u30 30)⟩,⟨Z1589,(R Z5037 u78 78),Z1589,Z1589⟩,⟨(R Z2344 u125 125),Z5667,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,(R Z6871 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),Z4481,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5155 u84 84),Z1758,Z1758⟩,⟨Z2507,(R (R Z6023 u4 4) u116 116),Z2507,Z2507⟩,⟨Z3572,Z7038,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7075,(R u65 Z23 65)⟩,⟨Z961,Z4692,Z961,Z961⟩,⟨Z1818,(R (R Z5200 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2582,(R Z6195 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u7 Z306 7),Z3794,(R Z7263 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z4837 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R (R Z5346 u26 26) u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u53 53),(R Z6740 u4 4),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4060 u26 26) u78 78) u90 90),Z7514,(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2244 43),Z5514,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u121 Z3059 121),(R (R Z6816 u4 4) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4291 u26 26) u90 90),(R Z7738 u28 28),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2402 43),(R Z5711 u102 102),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7107,(R u1 Z44 1)⟩,⟨(R Z1046 u53 53),(R (R Z4744 u76 76) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1848,Z5245,Z1848,Z1848⟩,⟨Z2637,Z6415,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z329 71),Z3859,Z7309,(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R Z4860 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2064 120),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6757 u4 4),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4131 u84 84),Z7536,(R (R Z570 u4 4) u28 28)⟩,⟨Z1490,(R Z4977 u78 78),Z1490,Z1490⟩,⟨Z2261,Z5571,Z2261,Z2261⟩,⟨(R u62 Z3181 62),(R (R Z6837 u4 4) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z779,Z4342,(R (R Z7768 u28 28) u116 116),Z779⟩,⟨(R u1 Z1663 1),(R Z5109 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,Z5773,Z2451,Z2451⟩,⟨Z3469,Z6932,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,Z7154,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4767 u76 76) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,Z5292,Z1893,Z1893⟩,⟨Z2669,Z6641,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z365 71),Z3881,Z7402,(R u71 Z365 71)⟩,⟨Z1341,(R Z4903 u76 76),Z1341,Z1341⟩,⟨Z2145,(R (R Z5401 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u121 Z2951 121),(R Z6776 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4187 u84 84),(R Z7590 u28 28),(R Z650 u78 78)⟩,⟨Z1568,(R (R Z5006 u78 78) u102 102),Z1568,Z1568⟩,⟨Z2318,Z5633,Z2318,Z2318⟩,⟨Z3257,(R Z6857 u4 4),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z823 1),Z4419,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5133 u84 84),Z1726,Z1726⟩,⟨Z2485,Z5855,Z2485,Z2485⟩,⟨Z3519,(R (R Z6999 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3758,Z7211,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5326 u26 26) u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2761 117),(R Z6722 u4 4),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4010 u76 76),Z7469,(R u65 Z427 65)⟩,⟨Z1378,(R Z4925 u78 78),Z1378,Z1378⟩,⟨Z2187,Z5444,Z2187,Z2187⟩,⟨Z3018,(R (R Z6796 u4 4) u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4264 u26 26) u90 90),(R Z7683 u116 116),(R u7 Z707 7)⟩,⟨Z1594,(R Z5049 u78 78),Z1594,Z1594⟩,⟨Z2348,Z5681,Z2348,Z2348⟩,⟨Z3375,(R (R Z6876 u4 4) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z897,Z4494,Z897,Z897⟩,⟨Z1762,(R Z5171 u84 84),Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6041,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7045,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7058 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4527 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u43 Z1773 43),(R Z5181 u84 84),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6067,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z267,Z3764,Z7219,Z267⟩,⟨(R u7 Z1135 7),(R Z4799 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R (R Z5332 u26 26) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6727 u4 4),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,(R Z4026 u76 76),Z7480,Z440⟩,⟨Z1387,(R Z4935 u78 78),Z1387,Z1387⟩,⟨(R u43 Z2200 43),Z5453,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u57 Z3029 57),(R Z6802 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4272 u26 26) u90 90) u102 102),Z7705,(R u7 Z719 7)⟩,⟨Z1601,(R Z5061 u84 84),Z1601,Z1601⟩,⟨(R u62 Z2360 62),Z5688,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z6884,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7083,(R u65 Z29 65)⟩,⟨Z969,Z4730,Z969,Z969⟩,⟨Z1824,(R (R Z5207 u26 26) u90 90),Z1824,Z1824⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6310 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z3821,Z7287,(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z4843 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,(R (R Z5353 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u120 Z2856 120),(R Z6745 u4 4),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z531,(R Z4083 u78 78),(R Z7522 u28 28),Z531⟩,⟨(R Z1469 u30 30),(R Z4956 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2249 43),Z5524,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6821 u4 4),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4306 u26 26) u90 90),(R (R Z7746 u28 28) u116 116),Z758⟩,⟨Z1640,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1640,Z1640⟩,⟨Z2425,(R Z5732 u102 102),Z2425,Z2425⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7129 u28 28),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),(R (R Z4751 u76 76) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1857,Z5257,Z1857,Z1857⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z334,Z3864,Z7349,Z334⟩,⟨(R Z1229 u84 84),(R Z4867 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2078 u102 102),(R (R Z5376 u26 26) u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2939 57),(R (R Z6762 u4 4) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,(R Z4140 u84 84),Z7549,Z615⟩,⟨(R Z1499 u125 125),(R (R Z4991 u78 78) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2285,Z5590,Z2285,Z2285⟩,⟨(R u126 Z3206 126),(R (R Z6844 u4 4) u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z794,Z4362,Z7808,Z794⟩,⟨(R u65 Z1692 65),(R Z5117 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z5788,Z2463,Z2463⟩,⟨Z3475,Z6941,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3715,(R Z7168 u116 116),(R Z189 u76 76)⟩,⟨Z1103,(R Z4777 u76 76),Z1103,Z1103⟩,⟨(R Z1919 u102 102),Z5312,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2680,(R Z6694 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3911 u26 26) u90 90),(R Z7413 u28 28),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z4910 u78 78) u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2161,(R (R Z5410 u26 26) u90 90),Z2161,Z2161⟩,⟨(R u121 Z2957 121),(R (R Z6783 u4 4) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4231,(R (R Z7595 u28 28) u116 116),Z657⟩,⟨Z1581,(R Z5015 u78 78),Z1581,Z1581⟩,⟨Z2326,(R Z5656 u102 102),Z2326,Z2326⟩,⟨Z3317,(R Z6863 u4 4),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),Z4450,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,(R (R Z5142 u84 84) u102 102),Z1738,Z1738⟩,⟨Z2495,(R (R Z5990 u4 4) u28 28),Z2495,Z2495⟩,⟨Z3531,Z7017,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3610,Z7063,(R u1 Z16 1)⟩,⟨Z924,Z4650,Z924,Z924⟩,⟨Z1794,(R Z5192 u84 84),Z1794,Z1794⟩,⟨Z2563,Z6114,Z2563,Z2563⟩⟩,⟨⟨Z285,Z3780,(R Z7225 u116 116),Z285⟩,⟨(R u7 Z1143 7),(R Z4812 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2792 62),(R Z6732 u4 4),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4042 u76 76),(R Z7486 u116 116),(R Z461 u26 26)⟩,⟨Z1391,(R (R (R Z4940 u26 26) u78 78) u90 90),Z1391,Z1391⟩,⟨(R u43 Z2208 43),Z5472,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u57 Z3033 57),(R Z6807 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4283 u26 26) u90 90),(R Z7716 u116 116),(R u7 Z725 7)⟩,⟨Z1605,(R Z5067 u84 84),Z1605,Z1605⟩,⟨(R u62 Z2367 62),Z5696,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7087,(R u65 Z33 65)⟩,⟨Z983,(R (R (R (R Z4735 u26 26) u76 76) u78 78) u90 90),Z983,Z983⟩,⟨Z1832,Z5221,Z1832,Z1832⟩,⟨Z2613,Z6335,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R Z7297 u28 28),(R u71 Z321 71)⟩,⟨Z1187,(R (R Z4849 u76 76) u102 102),Z1187,Z1187⟩,⟨Z2052,(R (R Z5358 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u117 Z2862 117),(R Z6750 u4 4),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4114 u78 78),(R Z7527 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1475,(R Z4964 u78 78),Z1475,Z1475⟩,⟨Z2253,Z5531,Z2253,Z2253⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6826 u4 4),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z768,(R (R Z4311 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),Z768⟩,⟨Z1649,(R Z5088 u84 84),Z1649,Z1649⟩,⟨Z2435,(R Z5742 u102 102),Z2435,Z2435⟩,⟨Z3447,Z6920,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R (R Z7135 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z4755 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1866,(R Z5266 u102 102),Z1866,Z1866⟩,⟨(R Z2660 u116 116),(R Z6558 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3874,(R Z7359 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R Z4883 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5390 u26 26) u90 90),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2943 57),(R (R Z6769 u4 4) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z625,(R Z4164 u84 84),(R Z7562 u116 116),Z625⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z4996 u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5597,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3230,(R Z6849 u4 4),Z3230,Z3230⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4375,(R Z7828 u116 116),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1700 65),(R Z5125 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z5831,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3503,Z6956,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3724,(R Z7192 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,(R (R (R Z4784 u26 26) u76 76) u90 90),Z1108,Z1108⟩,⟨Z1937,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1937,Z1937⟩,⟨(R Z2687 u56 56),(R Z6715 u4 4),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R Z7449 u28 28),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z4915 u78 78) u84 84),Z1370,Z1370⟩,⟨Z2173,Z5421,Z2173,Z2173⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6788 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z670,(R (R Z4255 u26 26) u90 90),Z7608,Z670⟩,⟨Z1585,(R Z5030 u78 78),Z1585,Z1585⟩,⟨Z2336,Z5664,Z2336,Z2336⟩,⟨Z3326,(R (R Z6867 u4 4) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),(R Z4472 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R Z5150 u84 84),Z1752,Z1752⟩,⟨(R Z2504 u128 128),(R Z6014 u4 4),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3547,(R Z7029 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7072 u28 28),(R u65 Z20 65)⟩,⟨Z942,Z4668,Z942,Z942⟩,⟨(R Z1815 u107 107),(R (R Z5196 u26 26) u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2576,(R Z6162 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3787,(R (R Z7255 u28 28) u116 116),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1149 7),(R Z4826 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R Z5342 u26 26) u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6737 u4 4),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4057 u26 26) u78 78) u90 90),(R Z7499 u116 116),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z4945 u26 26) u78 78) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2213 43),Z5502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u121 Z3048 121),(R Z6813 u4 4),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4287 u26 26) u90 90),(R Z7733 u28 28),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z5707,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,Z6892,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7092,(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z4740 u76 76) u78 78) u102 102),Z1023,Z1023⟩,⟨(R Z1844 u4 4),(R Z5236 u102 102),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2632,Z6366,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z3840,Z7302,(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R Z4854 u76 76) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2056 u56 56),(R (R (R Z5365 u26 26) u90 90) u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2914 120),(R (R Z6754 u4 4) u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z553,(R (R (R Z4127 u26 26) u84 84) u90 90),Z7531,Z553⟩,⟨Z1484,(R Z4969 u78 78),Z1484,Z1484⟩,⟨Z2257,Z5550,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6834 u4 4),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z773,Z4318,(R (R Z7764 u28 28) u116 116),Z773⟩,⟨(R Z1657 u128 128),(R Z5097 u84 84),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2448 u107 107),Z5768,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3454,Z6925,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3692,Z7148,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z4761 u76 76) u84 84),Z1082,Z1082⟩,⟨(R Z1870 u116 116),Z5271,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2664 u116 116),(R Z6566 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3878,(R Z7375 u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z4889 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R (R Z5396 u26 26) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z6773 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4182 u84 84),(R Z7578 u28 28),(R Z646 u78 78)⟩,⟨Z1558,(R (R Z5002 u78 78) u102 102),Z1558,Z1558⟩,⟨Z2299,Z5615,Z2299,Z2299⟩,⟨(R Z3234 u64 64),(R Z6853 u4 4),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z811,Z4399,(R Z7844 u116 116),Z811⟩,⟨Z1712,(R Z5130 u84 84),Z1712,Z1712⟩,⟨Z2481,Z5842,Z2481,Z2481⟩,⟨Z3509,(R Z6982 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3750,Z7202,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z1116,Z1116⟩,⟨Z1949,(R (R Z5321 u26 26) u90 90),Z1949,Z1949⟩,⟨(R Z2692 u56 56),(R Z6719 u4 4),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3995 u76 76),Z7463,(R u65 Z421 65)⟩,⟨Z1375,(R (R (R Z4921 u26 26) u78 78) u90 90),Z1375,Z1375⟩,⟨Z2183,Z5433,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6793 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4260 u26 26) u90 90),Z7631,(R Z677 u30 30)⟩,⟨Z1590,(R Z5040 u78 78),Z1590,Z1590⟩,⟨(R Z2345 u125 125),Z5670,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,(R (R Z6872 u4 4) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z864,Z4483,Z864,Z864⟩,⟨(R Z1759 u102 102),(R Z5156 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2509 57),Z6029,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7039,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z7077,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4702,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,(R (R Z5201 u26 26) u90 90),Z1819,Z1819⟩,⟨Z2584,Z6219,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z309 7),Z3795,Z7268,(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R (R Z4838 u76 76) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R (R Z5347 u26 26) u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6741 u4 4),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4067 u78 78),Z7515,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z4951 u26 26) u78 78) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u43 Z2245 43),Z5515,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3069 u107 107),(R Z6817 u4 4),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4292 u26 26) u90 90),(R (R Z7739 u28 28) u116 116),(R u71 Z748 71)⟩,⟨Z1633,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z1633,Z1633⟩,⟨Z2404,(R Z5712 u102 102),Z2404,Z2404⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,Z7114,(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),(R (R Z4745 u76 76) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1849,(R Z5247 u102 102),Z1849,Z1849⟩,⟨Z2638,Z6423,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z330 71),Z3860,Z7316,(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R Z4861 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2073 120),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6758 u4 4),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4132 u84 84),Z7539,(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1495 u125 125),(R Z4978 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2262,Z5572,Z2262,Z2262⟩,⟨(R u62 Z3182 62),(R (R Z6839 u4 4) u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z780,Z4343,Z7772,Z780⟩,⟨(R u1 Z1666 1),(R Z5110 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u107 107),Z5774,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3470,(R Z6936 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R Z7156 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),Z5296,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2670,(R Z6646 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z366 71),Z3882,Z7403,(R u71 Z366 71)⟩,⟨Z1358,(R (R Z4904 u78 78) u84 84),Z1358,Z1358⟩,⟨Z2151,(R (R Z5402 u26 26) u90 90),Z2151,Z2151⟩,⟨(R u121 Z2952 121),(R (R Z6777 u4 4) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z651,(R Z4188 u84 84),(R Z7591 u28 28),Z651⟩,⟨Z1574,(R (R Z5007 u78 78) u102 102),Z1574,Z1574⟩,⟨Z2319,Z5637,Z2319,Z2319⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6858 u4 4),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z825 1),Z4420,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z5136 u84 84),Z1729,Z1729⟩,⟨Z2487,Z5856,Z2487,Z2487⟩,⟨Z3522,Z7002,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,Z7212,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z5327 u26 26) u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2764 117),(R Z6723 u4 4),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4012 u76 76),Z7470,(R u65 Z428 65)⟩,⟨Z1379,(R (R Z4926 u78 78) u102 102),Z1379,Z1379⟩,⟨Z2188,Z5446,Z2188,Z2188⟩,⟨(R u57 Z3019 57),(R Z6797 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4266 u26 26) u90 90),(R Z7692 u28 28),(R u7 Z710 7)⟩,⟨Z1595,(R Z5050 u78 78),Z1595,Z1595⟩,⟨(R u62 Z2351 62),Z5682,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z6878 u4 4),Z3376,Z3376⟩⟩,⟨⟨Z909,Z4506,Z909,Z909⟩,⟨(R Z1763 u102 102),(R Z5172 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2542 121),Z6043,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7049,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3606,Z7059,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z4534 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u43 Z1782 43),(R Z5182 u84 84),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6081,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z268,Z3775,Z7220,Z268⟩,⟨(R u7 Z1137 7),(R Z4800 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6728 u4 4),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z444,(R Z4027 u76 76),(R Z7481 u116 116),Z444⟩,⟨Z1388,(R (R (R Z4937 u26 26) u78 78) u90 90),Z1388,Z1388⟩,⟨(R u43 Z2202 43),(R Z5458 u102 102),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6803 u4 4),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4274 u26 26) u90 90),Z7707,(R u7 Z720 7)⟩,⟨Z1602,(R (R Z5062 u84 84) u102 102),Z1602,Z1602⟩,⟨(R u62 Z2362 62),Z5691,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7084,(R u65 Z30 65)⟩,⟨Z971,Z4732,Z971,Z971⟩,⟨Z1826,(R Z5211 u102 102),Z1826,Z1826⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6311 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z3822,(R Z7288 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z4844 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R (R Z5355 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u120 Z2857 120),(R (R Z6746 u4 4) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4095 u78 78),(R Z7523 u28 28),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),(R Z4959 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2250 43),Z5525,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6822 u4 4),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z759,(R (R Z4307 u26 26) u90 90),(R Z7751 u28 28),Z759⟩,⟨Z1643,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1643,Z1643⟩,⟨Z2429,(R Z5736 u102 102),Z2429,Z2429⟩,⟨Z3443,Z6904,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7130 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1859,(R Z5258 u102 102),Z1859,Z1859⟩,⟨Z2657,(R Z6543 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R Z7354 u28 28),(R u7 Z336 7)⟩,⟨Z1235,(R Z4876 u76 76),Z1235,Z1235⟩,⟨Z2083,(R (R Z5377 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u57 Z2940 57),(R Z6763 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R Z4142 u84 84),(R Z7550 u116 116),Z620⟩,⟨(R u126 Z1530 126),(R Z4992 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2289 u107 107),Z5591,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3209 126),(R (R Z6845 u4 4) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z804,Z4366,(R Z7810 u116 116),Z804⟩,⟨(R u65 Z1694 65),(R Z5120 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z5817,Z2472,Z2472⟩,⟨Z3491,Z6942,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3716,(R Z7178 u28 28),(R Z190 u84 84)⟩,⟨Z1104,(R Z4778 u76 76),Z1104,Z1104⟩,⟨Z1925,(R (R Z5313 u26 26) u90 90),Z1925,Z1925⟩,⟨Z2681,(R Z6702 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z386,(R (R Z3974 u76 76) u78 78),(R Z7434 u28 28),Z386⟩,⟨(R Z1366 u28 28),(R (R Z4911 u78 78) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2162,(R (R Z5411 u26 26) u90 90),Z2162,Z2162⟩,⟨(R u121 Z2961 121),(R Z6784 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z661,Z4232,(R Z7596 u28 28),Z661⟩,⟨Z1582,(R Z5019 u78 78),Z1582,Z1582⟩,⟨Z2330,(R Z5658 u102 102),Z2330,Z2330⟩,⟨Z3318,(R Z6864 u4 4),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z845 65),Z4452,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,(R (R Z5143 u84 84) u102 102),Z1740,Z1740⟩,⟨Z2498,(R (R Z5991 u4 4) u28 28),Z2498,Z2498⟩,⟨Z3534,Z7018,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,Z7064,(R u1 Z17 1)⟩,⟨Z926,Z4651,Z926,Z926⟩,⟨Z1797,(R (R Z5193 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2566,(R Z6130 u28 28),Z2566,Z2566⟩⟩,⟨⟨(R Z294 u78 78),Z3782,(R Z7252 u28 28),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),(R Z4813 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R (R Z5339 u26 26) u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,(R Z6733 u4 4),Z2825,Z2825⟩⟩,⟨⟨Z462,(R Z4046 u76 76),(R Z7491 u28 28),Z462⟩,⟨Z1392,(R (R (R (R Z4941 u26 26) u78 78) u90 90) u102 102),Z1392,Z1392⟩,⟨(R u43 Z2209 43),Z5482,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z6808 u4 4) u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4284 u26 26) u90 90),(R Z7725 u116 116),(R u71 Z733 71)⟩,⟨Z1606,(R Z5068 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2368 62),Z5697,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,Z6889,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7088,(R u65 Z34 65)⟩,⟨(R Z992 u28 28),(R (R Z4736 u76 76) u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1835,Z5222,Z1835,Z1835⟩,⟨Z2619,Z6338,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3830,Z7298,(R u71 Z322 71)⟩,⟨Z1193,(R (R Z4851 u76 76) u102 102),Z1193,Z1193⟩,⟨(R Z2053 u56 56),(R (R Z5361 u26 26) u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2863 117),(R Z6751 u4 4),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4124 u84 84),(R Z7528 u28 28),(R Z545 u107 107)⟩,⟨Z1476,(R Z4965 u78 78),Z1476,Z1476⟩,⟨Z2254,(R Z5536 u102 102),Z2254,Z2254⟩,⟨(R Z3120 u128 128),(R (R Z6829 u4 4) u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z770,(R (R Z4312 u26 26) u90 90),(R Z7759 u28 28),Z770⟩,⟨(R Z1654 u128 128),(R Z5089 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2437,(R Z5746 u102 102),Z2437,Z2437⟩,⟨Z3449,(R Z6922 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7145,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z4756 u76 76) u84 84),Z1076,Z1076⟩,⟨(R Z1867 u116 116),(R Z5267 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2661 u116 116),(R Z6559 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3875,Z7363,(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R Z4884 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R (R Z5391 u26 26) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2944 57),(R Z6770 u4 4),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z638,(R Z4167 u84 84),(R Z7564 u116 116),Z638⟩,⟨Z1553,(R Z4997 u78 78),Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5601 u102 102),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3231,(R Z6850 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R Z808 u78 78),Z4376,(R Z7830 u116 116),(R Z808 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5126 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2478 u64 64),Z5837,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3505,(R Z6957 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3733,Z7195,Z194⟩,⟨Z1110,(R (R (R Z4785 u26 26) u76 76) u90 90),Z1110,Z1110⟩,⟨Z1939,(R (R Z5317 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2689 u56 56),(R Z6716 u4 4),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7450 u28 28),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z4916 u78 78) u84 84),Z1372,Z1372⟩,⟨Z2175,Z5424,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6789 u4 4),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z674,(R (R Z4256 u26 26) u90 90),Z7615,Z674⟩,⟨Z1586,(R Z5035 u78 78),Z1586,Z1586⟩,⟨Z2339,Z5665,Z2339,Z2339⟩,⟨Z3333,(R Z6868 u4 4),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z853 65),Z4473,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,(R Z5151 u84 84),Z1753,Z1753⟩,⟨(R Z2505 u128 128),(R (R Z6021 u4 4) u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3550,(R Z7032 u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7073,(R u65 Z21 65)⟩,⟨Z943,Z4688,Z943,Z943⟩,⟨(R Z1816 u107 107),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2579,Z6175,Z2579,Z2579⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3789,Z7258,(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1158 71),(R Z4828 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R (R Z5344 u26 26) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6738 u4 4) u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4058 u26 26) u78 78) u90 90),(R Z7502 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4946 u26 26) u78 78) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2242,Z5509,Z2242,Z2242⟩,⟨(R u121 Z3055 121),(R Z6814 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4288 u26 26) u90 90),(R Z7734 u28 28),(R u71 Z742 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5709 u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,Z7094,(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4741 u76 76) u78 78),Z1025,Z1025⟩,⟨Z1845,Z5240,Z1845,Z1845⟩,⟨Z2634,Z6390,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z327 71),Z3854,Z7303,(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R (R Z4857 u76 76) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2061,(R (R (R Z5366 u26 26) u90 90) u102 102),Z2061,Z2061⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6755 u4 4),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z559,(R (R (R Z4128 u26 26) u84 84) u90 90),Z7532,Z559⟩,⟨Z1485,(R Z4972 u78 78),Z1485,Z1485⟩,⟨Z2258,Z5566,Z2258,Z2258⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6835 u4 4),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z774,Z4322,(R Z7765 u28 28),Z774⟩,⟨(R Z1658 u128 128),(R Z5102 u84 84),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2449 u107 107),Z5769,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3456,Z6927,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3694,(R Z7150 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4762 u76 76) u84 84),Z1088,Z1088⟩,⟨Z1871,Z5276,Z1871,Z1871⟩,⟨Z2665,Z6615,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z3879,(R Z7393 u116 116),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z4893 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R (R Z5397 u26 26) u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z6774 u4 4),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4184 u84 84),(R Z7588 u28 28),(R Z647 u78 78)⟩,⟨Z1560,(R (R Z5004 u78 78) u102 102),Z1560,Z1560⟩,⟨Z2310,Z5616,Z2310,Z2310⟩,⟨Z3254,(R (R Z6854 u4 4) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z814 1),Z4400,(R Z7852 u116 116),(R u1 Z814 1)⟩,⟨Z1723,(R Z5131 u84 84),Z1723,Z1723⟩,⟨Z2482,Z5846,Z2482,Z2482⟩,⟨Z3512,(R Z6996 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,Z7206,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1950,(R (R Z5322 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u117 Z2757 117),(R Z6720 u4 4),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4002 u76 76),Z7465,(R u65 Z422 65)⟩,⟨Z1376,(R Z4923 u78 78),Z1376,Z1376⟩,⟨Z2185,Z5436,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6794 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4262 u26 26) u90 90),(R Z7633 u28 28),(R Z678 u30 30)⟩,⟨Z1591,(R Z5041 u78 78),Z1591,Z1591⟩,⟨(R Z2346 u125 125),Z5671,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,(R Z6874 u4 4),Z3372,Z3372⟩⟩,⟨⟨Z877,Z4484,Z877,Z877⟩,⟨(R Z1760 u102 102),(R Z5166 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2535 121),Z6030,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7040,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7078,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z4704,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1820,(R (R Z5202 u26 26) u90 90),Z1820,Z1820⟩,⟨Z2585,(R Z6226 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z310 7),Z3799,Z7273,(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z4839 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R (R Z5350 u26 26) u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6742 u4 4),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z493,(R Z4071 u78 78),Z7516,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4952 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2246 43),Z5519,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3071,(R Z6818 u4 4),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4294 u26 26) u90 90),(R Z7742 u28 28),(R u71 Z749 71)⟩,⟨Z1634,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1634,Z1634⟩,⟨(R u43 Z2407 43),(R Z5715 u102 102),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3434,Z6897,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R Z7118 u28 28),(R u65 Z62 65)⟩,⟨Z1051,(R (R Z4746 u76 76) u78 78),Z1051,Z1051⟩,⟨Z1851,Z5248,Z1851,Z1851⟩,⟨Z2651,Z6431,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z3861,(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R Z4862 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2074,(R (R (R Z5372 u26 26) u90 90) u102 102),Z2074,Z2074⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z6759 u4 4),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4135 u84 84),Z7541,(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1496 u125 125),(R Z4979 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2279,Z5586,Z2279,Z2279⟩,⟨(R u62 Z3191 62),(R (R Z6841 u4 4) u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z782,Z4347,(R Z7780 u116 116),Z782⟩,⟨(R u1 Z1669 1),(R Z5113 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2453 u107 107),Z5777,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3471,Z6937,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,Z7158,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4771 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1897 u53 53),Z5301,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2674,Z6674,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z367 71),Z3883,Z7404,(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R (R (R (R Z4905 u26 26) u78 78) u84 84) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2157,(R (R Z5403 u26 26) u90 90),Z2157,Z2157⟩,⟨(R u121 Z2953 121),(R Z6779 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,(R (R Z4190 u26 26) u90 90),(R Z7592 u28 28),Z653⟩,⟨Z1578,(R (R Z5010 u78 78) u102 102),Z1578,Z1578⟩,⟨Z2320,Z5638,Z2320,Z2320⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6859 u4 4),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z827 1),Z4422,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1734,(R Z5137 u84 84),Z1734,Z1734⟩,⟨Z2489,Z5868,Z2489,Z2489⟩,⟨Z3524,Z7009,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,Z7216,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5328 u26 26) u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6724 u4 4),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4021 u76 76),(R Z7472 u116 116),(R u65 Z430 65)⟩,⟨Z1381,(R Z4930 u78 78),Z1381,Z1381⟩,⟨(R u43 Z2194 43),Z5447,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 Z3020 57),(R Z6798 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4267 u26 26) u90 90),(R Z7693 u28 28),(R u7 Z713 7)⟩,⟨Z1597,(R Z5056 u78 78),Z1597,Z1597⟩,⟨(R u62 Z2354 62),Z5685,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R (R Z6879 u4 4) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4508,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),(R Z5173 u84 84),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6047,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,Z7054,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37561 ok37561)
