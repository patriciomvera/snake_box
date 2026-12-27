import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s22640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412490002516081475612) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 128657088397396) (lf 2214830105) (lf 2214830105)) (lf 1679437) (lf 3260681)) (node (node (lf 614411) (lf 109959216431144) (lf 614411) (lf 614411)) (node (lf 12550791331) (lf 7674566185375712411656) (lf 12550791331) (lf 12550791331)) (lf 12544200348022960848916) (lf 3440961)) (node (node (lf 14161191059) (lf 837769590544482358) (lf 14161191059) (lf 14161191059)) (node (lf 169328146415636) (lf 101165002424340) (lf 169328146415636) (lf 169328146415636)) (lf 15772459235) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 112155958018112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 55531042021443) (lf 999903583229689918) (lf 55531042021443) (lf 55531042021443)) (lf 7315693645) (lf 126452897874022))) (node (node (node (lf 1335431) (lf 900805695434719260) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 1053962167626055770) (lf 3422855203) (lf 3422855203)) (lf 13960323212) (lf 3162391)) (node (node (lf 918820095555379332) (lf 704552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11068532859376786243596) (lf 7010555456314998652936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14564360344) (lf 3244363)) (node (node (lf 117108525703317) (lf 112162400469046) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 891795194289618966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 59930162274341) (lf 83571943931928)) (node (node (lf 120409073901723) (lf 15435874368) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007083520195) (lf 122060287705182) (lf 127007083520195) (lf 127007083520195)) (lf 1712305) (lf 900803493189976088))) (node (node (node (lf 4630814725) (lf 85769960734748) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 936830094608564244) (lf 125905692565667) (lf 125905692565667)) (lf 13893198023) (lf 3178785)) (node (node (lf 1695919) (lf 8633895976193365557292) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 936823494653018120) (lf 16040468655) (lf 16040468655)) (lf 120410617757850) (lf 3359067)) (node (node (lf 100615985504407) (lf 128655075131446) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466155454618) (lf 999900283084193824) (lf 104466155454618) (lf 104466155454618)) (lf 131407143297191) (lf 327691)) (node (node (lf 88521223397525) (lf 1053952272021405768) (lf 88521223397525) (lf 88521223397525)) (lf 4899512329) (lf 1859763) (lf 83570937298968))) (node (node (node (lf 1630343) (lf 94566053412904) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 972858892499451912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027432081) (lf 3375413)) (node (node (lf 14026940557) (lf 112161729380396) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 118759604977676) (lf 11879686289) (lf 11879686289)) (lf 122610177917086) (lf 3539307)) (node (node (lf 101715094462601) (lf 8412670162993851039802) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 118759605190694) (lf 175926223028272) (lf 175926223028272)) (lf 6778593321) (lf 981894678989979720)) (node (node (lf 4228112407) (lf 125358016593996) (lf 4228112407) (lf 4228112407)) (lf 99740291179273090748661770) (lf 1007709) (lf 119856968712216)))) (node (node (node (node (lf 548869) (lf 8043600157037493141532) (lf 548869) (lf 548869)) (node (lf 4362346513) (lf 1035953265466703958) (lf 4362346513) (lf 4362346513)) (lf 51132727140421) (lf 3195149)) (node (node (lf 81000833945388945089052676) (lf 1026932871938015272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266259734690) (lf 828752500516749320) (lf 102266259734690) (lf 102266259734690)) (lf 118761551708308) (lf 3178821)) (node (node (lf 14161240211) (lf 100061330014262) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 891794094777991188) (lf 34638307581975) (lf 34638307581975)) (lf 15504007363) (lf 3441021)) (node (node (lf 50031738724379) (lf 981901273039798336) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 114361557975108) (lf 55531042086981) (lf 55531042086981)) (lf 61030076833839) (lf 15704580202))) (node (node (node (lf 1597603) (lf 8412634117704157593628) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1035953266674679908) (lf 15235063971) (lf 15235063971)) (lf 6376005711) (lf 3293463)) (node (node (lf 253969) (lf 125352379449384) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 7674638242969750470664) (lf 97318390243469) (lf 97318390243469)) (lf 51133398212635) (lf 3490125)) (node (node (lf 7822122132367603810436) (lf 981884780365398070) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 855785094605422618) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369781412) (lf 900805696441352220)) (node (node (lf 981886983952629915) (lf 918844283200045128) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1035937878814244998) (lf 118760543928388) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974931) (lf 10200875032))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 14497022075) (lf 125355399856260) (lf 125355399856260)) (lf 16040714439) (lf 3227941)) (node (node (lf 2214731789) (lf 954857684640202796) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 972886380290555912) (lf 12819226791) (lf 12819226791)) (lf 6241869901) (lf 3318163)) (node (node (lf 819738705199775878) (lf 954865381221597242) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356244511) (lf 828753601907441700) (lf 35738356244511) (lf 35738356244511)) (lf 1071983720075411622) (lf 12214919222)) (node (node (lf 720662262378037388) (lf 8486457149184428113996) (lf 720662262378037388) (lf 720662262378037388)) (lf 119310502125705) (lf 8121147495) (lf 7822338305145354944536))) (node (node (node (lf 79791760605864921497911300) (lf 1053942375476805672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 972859992011096072) (lf 26940786663433) (lf 26940786663433)) (lf 5839167571) (lf 3506485)) (node (node (lf 11879587985) (lf 94566053756972) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 828744804740546580) (lf 483379) (lf 483379)) (lf 6376005665) (lf 3359091)) (node (node (lf 101715631349909) (lf 102262635151418) (lf 101715631349909) (lf 101715631349909)) (node (lf 4765294659) (lf 891803990382641190) (lf 4765294659) (lf 4765294659)) (lf 1925227) (lf 1053958870097805396)) (node (node (lf 10805829783) (lf 13691191372) (lf 10805829783) (lf 10805829783)) (lf 129206509478091) (lf 3187075) (lf 10201530392)))) (node (node (node (node (lf 548883) (lf 8412553052910864777244) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 126451891093590) (lf 725166411895472272) (lf 725166411895472272)) (lf 51132458639373) (lf 3162383)) (node (node (lf 95118293082253) (lf 116554004594728) (lf 95118293082253) (lf 95118293082253)) (node (lf 128655344124066) (lf 828753600028393480) (lf 128655344124066) (lf 128655344124066)) (lf 47834326425623) (lf 3162439)) (node (node (lf 1946361877) (lf 100063611715638) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957927) (lf 972865490508840982) (lf 101717107957927) (lf 101717107957927)) (lf 1876069) (lf 3383707)) (node (node (lf 87421711769747) (lf 14227767360) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681115941660810297348) (lf 118760544862278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943791) (lf 983051))) (node (node (node (lf 1409359877) (lf 8043735265026314502172) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 15301804132) (lf 1466531) (lf 1466531)) (lf 7449731147) (lf 3244315)) (node (node (lf 1302673) (lf 128650914381864) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 936849886690279432) (lf 4228259887) (lf 4228259887)) (lf 104576584825608357357961242) (lf 3342673)) (node (node (lf 954848893111279748) (lf 8412697182392592056374) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1515672) (lf 828753601639006240) (lf 1515672) (lf 1515672)) (lf 7449927719) (lf 1053928083772227612)) (node (node (lf 18143888236565) (lf 13422477384) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 8191291226307494019142) (lf 44535120453701) (lf 44535120453701)) (lf 811091) (lf 6863008534118911098904))) (node (node (node (lf 1105927) (lf 1035913684256079900) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 630578719186059272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436465229) (lf 3326247)) (node (node (lf 3288473609) (lf 94566053576748) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 999917873659625480) (lf 35737416622125) (lf 35737416622125)) (lf 761885) (lf 3514795)) (node (node (lf 18143619768341) (lf 12482773050) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911309487) (lf 118759605174308) (lf 105015911309487) (lf 105015911309487)) (lf 8121016421) (lf 109960223064128)) (node (node (lf 87971467526284) (lf 1026932871938097228) (lf 87971467526284) (lf 87971467526284)) (lf 114362699792520) (lf 7986667575) (lf 918817894920978456))) (node (node (node (lf 110511187435657) (lf 5771886632) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670245) (lf 6051252706886319079432) (lf 3288670245) (lf 3288670245)) (lf 14295916739) (lf 3391803)) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 6493974571253223391252) (lf 12282388643) (lf 12282388643)) (lf 193520355377184) (lf 3252619)) (node (node (lf 119309428007061) (lf 1026922977675739194) (lf 119309428007061) (lf 119309428007061)) (node (lf 5033746499) (lf 101166881472560) (lf 5033746499) (lf 5033746499)) (lf 13355992209000642732106) (lf 14227767307)) (node (node (lf 12819095707) (lf 119860995244116) (lf 12819095707) (lf 12819095707)) (lf 120410416439491) (lf 3350935) (lf 918820090991149084)))) (node (node (node (node (lf 1204357) (lf 1026906483658850332) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 983126) (lf 88521290481808) (lf 88521290481808)) (lf 13960323274) (lf 3293455)) (node (node (lf 112710479093893) (lf 14227767336) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416781) (lf 7453232278088559411208) (lf 59926672416781) (lf 59926672416781)) (lf 12618104419007622332438) (lf 3293511)) (node (node (lf 86321931657363) (lf 8043699250522946633782) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841239) (lf 101165136642070) (lf 105015642841239) (lf 105015642841239)) (lf 55531981545509) (lf 116557292929035)) (node (node (lf 120407060603027) (lf 119854821228608) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687899719) (lf 118760813297738) (lf 56630687899719) (lf 56630687899719)) (lf 1076488969238724782) (lf 8486204919017992585240))) (node (node (node (lf 2483134469) (lf 954848890963263516) (lf 2483134469) (lf 2483134469)) (node (lf 3020234789) (lf 720650715424620552) (lf 3020234789) (lf 3020234789)) (lf 14027448523) (lf 3391773)) (node (node (lf 1433735) (lf 7527091331768779194412) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 7674701293364533772296) (lf 7449600047) (lf 7449600047)) (lf 120410684874907) (lf 3490133)) (node (node (lf 84023517438318590189256710) (lf 8634103147273783115830) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414197357163462682) (lf 101165807730720) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 131407143526567) (lf 125353386082344)) (node (node (lf 10478164982626875818004) (lf 1026930674257133640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453641) (lf 999917878491463760) (lf 44535120453641) (lf 44535120453641)) (lf 2023651) (lf 900803493190172696))) (node (node (node (lf 581639) (lf 819749693805658152) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 828743704423596040) (lf 127005875364007) (lf 127005875364007)) (lf 14027448525) (lf 3522861)) (node (node (lf 5436219409) (lf 8043699245025388494892) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 855785093665898508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1826911) (lf 3359083)) (node (node (lf 88520954929301) (lf 8043699252721969889338) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015844126878) (lf 101166210383910) (lf 105015844126878) (lf 105015844126878)) (lf 8121016361) (lf 128651921014848)) (node (node (lf 4228128799) (lf 119860458373196) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 1007723) (lf 1035911484024733720))) (node (node (node (lf 900803497552822404) (lf 8053588008) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772016813) (lf 7010483398720960593928) (lf 15772016813) (lf 15772016813)) (lf 981901281160872082) (lf 3277119)) (node (node (lf 5570224147) (lf 126455380754476) (lf 5570224147) (lf 5570224147)) (node (lf 837769598262853778) (lf 7674566191972782178324) (lf 837769598262853778) (lf 837769598262853778)) (lf 6778806307) (lf 3449251)) (node (node (lf 119309428007049) (lf 12483231802) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161633475) (lf 891817192172601406) (lf 14161633475) (lf 14161633475)) (lf 130857656139978) (lf 14630838362)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 1053955576194228418) (lf 3383707) (lf 10469310492))))) (node (node (node (node (node (lf 90117) (lf 774704905868115996) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 14228062292) (lf 4362346525) (lf 4362346525)) (lf 44535388921925) (lf 3293449)) (node (node (lf 1155085) (lf 13422362664) (lf 1155085) (lf 1155085)) (node (lf 15772016803) (lf 972865489569316872) (lf 15772016803) (lf 15772016803)) (lf 1531274456545656852) (lf 3506497)) (node (node (lf 10403111059) (lf 8412553067204515938358) (lf 10403111059) (lf 10403111059)) (node (lf 20669825044) (lf 936849887495585812) (lf 20669825044) (lf 20669825044)) (lf 15369789635) (lf 3375485)) (node (node (lf 7969822190145161576584) (lf 1026932871938015296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 1071961177267748926) (lf 46734412161093) (lf 46734412161093)) (lf 7315693613) (lf 15436144742))) (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 1695823) (lf 3211543)) (node (node (lf 918828891648401540) (lf 14630469672) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686309) (lf 792708305771692040) (lf 11879686309) (lf 11879686309)) (lf 14564262040) (lf 3342667)) (node (node (lf 117108257235077) (lf 8412670160794827784246) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 999917874599149590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13134568224772871192612) (lf 954846692946640920)) (node (node (lf 120409073868947) (lf 128650914381888) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007486189767) (lf 130856380727406) (lf 127007486189767) (lf 127007486189767)) (lf 15973613744) (lf 981868287690604568))) (node (node (node (lf 9463472261) (lf 8412697168098940895260) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 999880489391865876) (lf 125905692565637) (lf 125905692565637)) (lf 14966972619) (lf 3211553)) (node (node (lf 927837191354318982) (lf 819749698234925100) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433767) (lf 118756383162376) (lf 1433767) (lf 1433767)) (lf 999919527894007962) (lf 3391835)) (node (node (lf 100615985488019) (lf 12214796342) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 891800691847757856) (lf 1564735) (lf 1564735)) (lf 135805189808295) (lf 837769590141796359)) (node (node (lf 88521223397517) (lf 128656283091016) (lf 88521223397517) (lf 88521223397517)) (lf 5436416009) (lf 1728691) (lf 10201071640))) (node (node (node (lf 1122313) (lf 11543085096) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 8191020976244990836744) (lf 26940786663461) (lf 26940786663461)) (lf 14027399313) (lf 3391797)) (node (node (lf 10805715081) (lf 8412670155297269645356) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 999900281742016524) (lf 97318457409680) (lf 97318457409680)) (lf 14967062686) (lf 3285391)) (node (node (lf 119307280507017) (lf 8634031091878768312378) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223028256) (lf 999900283486847014) (lf 175926223028256) (lf 175926223028256)) (lf 8120770601) (lf 109960223457352)) (node (node (lf 6375596055) (lf 126457528238156) (lf 6375596055) (lf 6375596055)) (lf 99740291233317385788735498) (lf 893021) (lf 8486529178191163850776)))) (node (node (node (node (lf 286731) (lf 8412535038512355262492) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 1053967664244621398) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 59928820162629) (lf 3244301)) (node (node (lf 81000834017446539126980612) (lf 1035940071326973992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128654538801314) (lf 7453223270889304653832) (lf 128654538801314) (lf 128654538801314)) (lf 118761551708308) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 981884780365217846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 972886381095862292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007331) (lf 3473789)) (node (node (lf 85231410240267290920763402) (lf 1026937269984591936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021381) (lf 14497022020) (lf 55531042021381) (lf 55531042021381)) (lf 1648378493358686254) (lf 15704342539))) (node (node (node (lf 873787397950718084) (lf 8633995046589074866204) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 7449747535) (lf 3326231)) (node (node (lf 385041) (lf 15301640232) (lf 385041) (lf 385041)) (node (lf 96768634421388) (lf 855785093397463048) (lf 96768634421388) (lf 96768634421388)) (lf 52232909840411) (lf 3178833)) (node (node (lf 954848893111279762) (lf 1026920777310191670) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515702) (lf 118759605092378) (lf 1515702) (lf 1515702)) (lf 1876132) (lf 954848891969896476)) (node (node (lf 981886983818403986) (lf 112163608428616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1035941177416278150) (lf 999907975236206660) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974899) (lf 774702703086764056))) (node (node (node (lf 11074117765) (lf 8634103132980131954716) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 14496522308) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040845519) (lf 3162407)) (node (node (lf 3288473613) (lf 94563771875372) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 8191246156226359771144) (lf 16040452263) (lf 16040452263)) (lf 6241869853) (lf 3408225)) (node (node (lf 819742003801809030) (lf 102260353269818) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35738356211759) (lf 828759099465662500) (lf 35738356211759) (lf 35738356211759)) (lf 1108012517094375590) (lf 954865381221548043)) (node (node (lf 87971467575444) (lf 8634031101774372962380) (lf 87971467575444) (lf 87971467575444)) (lf 119311039013001) (lf 8121147479) (lf 918817892639277080))) (node (node (node (lf 79791760605869319544422404) (lf 12214255656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670247) (lf 8191029983444245594120) (lf 3288670247) (lf 3288670247)) (lf 6107603027) (lf 3522869)) (node (node (lf 14027071633) (lf 11543429164) (lf 14027071633) (lf 14027071633)) (node (lf 417827) (lf 972859992816402452) (lf 417827) (lf 417827)) (lf 6241787937) (lf 3391859)) (node (node (lf 119307817394325) (lf 12482953274) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033730115) (lf 8191246172719034187814) (lf 5033730115) (lf 5033730115)) (lf 61030211084363) (lf 1053958868151468043)) (node (node (lf 12819112095) (lf 1026937269984608340) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 3195139) (lf 774704900767809564)))) (node (node (node (node (lf 548899) (lf 8633913981795782049820) (lf 548899) (lf 548899)) (node (lf 725166411895472272) (lf 15435874390) (lf 725166411895472272) (lf 725166411895472272)) (lf 100344827939109294114947084) (lf 3211535)) (node (node (lf 112710479126669) (lf 981901273039798312) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 7010510420318724866056) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 3211591)) (node (node (lf 5704458261) (lf 8043681236124437119030) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091751) (lf 828752501456273430) (lf 105015777091751) (lf 105015777091751)) (lf 7315693667) (lf 85770966892555)) (node (node (lf 102815008792731) (lf 125351037157440) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681115943860034904068) (lf 999907981276201030) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040911055) (lf 702645107438092312))) (node (node (node (lf 2483101701) (lf 8412670146501176623132) (lf 2483101701) (lf 2483101701)) (node (lf 1859747) (lf 128658296356966) (lf 1859747) (lf 1859747)) (lf 6375989319) (lf 3277083)) (node (node (lf 1433745) (lf 15704342568) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 118759604944904) (lf 7449485359) (lf 7449485359)) (lf 104576584816600607743361050) (lf 3375445)) (node (node (lf 1237015) (lf 8634058111277509328950) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8191102054232423186464) (lf 1531963) (lf 1531963)) (lf 6912794663) (lf 1053928081825431563)) (node (node (lf 18143888236557) (lf 981894677983346760) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 999917877820375110) (lf 4899528773) (lf 4899528773)) (lf 811059) (lf 7527091320773662916632))) (node (node (node (lf 73735) (lf 126454307012636) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 7453115184498247565320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436448841) (lf 3391789)) (node (node (lf 5435957257) (lf 11543248940) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622121) (lf 6051252709085342334988) (lf 35737416622121) (lf 35737416622121)) (lf 6241820749) (lf 3424613)) (node (node (lf 13745439023113) (lf 8412616119798322495546) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309471) (lf 999900283352629284) (lf 105015911309471) (lf 105015911309471)) (lf 6913040457) (lf 116557292929088)) (node (node (lf 1302559) (lf 1035940071327055948) (lf 1302559) (lf 1302559)) (lf 118760746303624) (lf 16577781943) (lf 8486457120597125791768))) (node (node (node (lf 684626317392527492) (lf 119852807749672) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751766537) (lf 6125039683181291503624) (lf 2751766537) (lf 2751766537)) (lf 14295916691) (lf 3440955)) (node (node (lf 1543675923) (lf 8634103141776224976940) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 828750302298767380) (lf 12282388627) (lf 12282388627)) (lf 193520221159456) (lf 3375481)) (node (node (lf 101715631349897) (lf 125356808634426) (lf 101715631349897) (lf 101715631349897)) (node (lf 13624729795) (lf 118759605272624) (lf 13624729795) (lf 13624729795)) (lf 13355992207901063921738) (lf 126452897726550)) (node (node (lf 14966579355) (lf 8486529211176512684116) (lf 14966579355) (lf 14966579355)) (lf 129207314800843) (lf 3416479) (lf 1026906483658653724)))) (node (node (node (node (lf 1335429) (lf 1053928081825726492) (lf 1335429) (lf 1335429)) (node (lf 88521156264080) (lf 1026940569861783642) (lf 88521156264080) (lf 88521156264080)) (lf 114362968260748) (lf 3326223)) (node (node (lf 112711552835717) (lf 125351037157416) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 7674593206973476683784) (lf 59926403915789) (lf 59926403915789)) (lf 119311307448473) (lf 3342663)) (node (node (lf 117108257235091) (lf 8486421108292781178934) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 118759605059606) (lf 100617327796375) (lf 100617327796375)) (lf 7315693637) (lf 9060401163)) (node (node (lf 120409073885339) (lf 14630469696) (lf 120409073885339) (lf 120409073885339)) (node (lf 98530627489893313900199942) (lf 999910180299456586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958097) (lf 702645112806801432))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 6778331173) (lf 720652914447876108) (lf 6778331173) (lf 6778331173)) (lf 14027448519) (lf 3440925)) (node (node (lf 1695879) (lf 819749695953223724) (lf 1695879) (lf 1695879)) (node (lf 1450159) (lf 8191210127429340741640) (lf 1450159) (lf 1450159)) (lf 122060489244874) (lf 3539285)) (node (node (lf 84023517546404981246148614) (lf 125356540198966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325107) (lf 909828290536620064) (lf 12819325107) (lf 12819325107)) (lf 127008828350631) (lf 126452897726504)) (node (node (lf 10478164982626875817996) (lf 125357748158536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 4899528713) (lf 2023635) (lf 83568655597592))) (node (node (node (lf 1122439) (lf 94563771711528) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 666607516205088776) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027448521) (lf 3178801)) (node (node (lf 9731940489) (lf 8412634126500250615852) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 101164465553420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6376087639) (lf 3391851)) (node (node (lf 84122774184073) (lf 8486421110491804434490) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015575691422) (lf 891813892429758502) (lf 105015575691422) (lf 105015575691422)) (lf 6912811049) (lf 1105984)) (node (node (lf 6375612447) (lf 8486529206778466173004) (lf 6375612447) (lf 6375612447)) (lf 58829979623499) (lf 1007707) (lf 83570937479192))) (node (node (node (lf 900803498022609030) (lf 524328) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550774947) (lf 720650711733633032) (lf 12550774947) (lf 12550774947)) (lf 1744981) (lf 3350935)) (node (node (lf 10134659219) (lf 1053936878858616876) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 972865490374623252) (lf 3422855189) (lf 3422855189)) (lf 7181492323) (lf 3506553)) (node (node (lf 6789122479188201341064) (lf 109959216431168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235375299) (lf 909831590682116158) (lf 15235375299) (lf 15235375299)) (lf 7315742821) (lf 1053967666190827620)) (node (node (lf 8191210140627843104918) (lf 1035944470581657684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1053962173398221003) (lf 3178761) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 119854821228630) (lf 2214797329) (lf 2214797329)) (lf 44535388921869) (lf 3326217)) (node (node (lf 42334217805837) (lf 954875276826345512) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772115119) (lf 6125057697579801018376) (lf 15772115119) (lf 15772115119)) (lf 119311307530389) (lf 3522881)) (node (node (lf 12013723795) (lf 900819985864589366) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 118759605043220) (lf 1499191) (lf 1499191)) (lf 15369789603) (lf 3391869)) (node (node (lf 7969822190145161560200) (lf 112158239719488) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55530505183301) (lf 108863999754308) (lf 55530505183301) (lf 55530505183301)) (lf 7315497005) (lf 15435874315))) (node (node (node (lf 1335443) (lf 7822338307344378200092) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 14630715482) (lf 1351843) (lf 1351843)) (lf 5436465227) (lf 3227927)) (node (node (lf 918828892453732493) (lf 1035953265466703912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686285) (lf 7305703361494888349704) (lf 11879686285) (lf 11879686285)) (lf 119311240331416) (lf 3375437)) (node (node (lf 117108525670533) (lf 8634031089679745056822) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 828752501724708890) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876194) (lf 10201653272)) (node (node (lf 837756402579759250) (lf 15704342592) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 927851487757353094) (lf 909835981346619460) (lf 927851487757353094) (lf 927851487757353094)) (lf 1007735) (lf 1026904284635398168))) (node (node (node (lf 10000343173) (lf 8634058096983858167836) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 101165137092630) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 3244321)) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (node (lf 1564847) (lf 999873890375729160) (lf 1564847) (lf 1564847)) (lf 761947) (lf 3440987)) (node (node (lf 6715326495144419672198) (lf 900822184887844922) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 8191246169420499304480) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720846534) (lf 837769590141796363)) (node (node (lf 86322065875085) (lf 13422755912) (lf 86322065875085) (lf 86322065875085)) (lf 119311039013063) (lf 135255098540210) (lf 7822320290746845429784))) (node (node (node (lf 79790579942186610048679940) (lf 837769590141796392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 828744803935240200) (lf 22542605918217) (lf 22542605918217)) (lf 941365585509941392) (lf 3424565)) (node (node (lf 11879456905) (lf 8634031084182186917932) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 891789696731480076) (lf 1466419) (lf 1466419)) (lf 122610177917086) (lf 3309935)) (node (node (lf 119309428007063) (lf 954865383637680186) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926222913568) (lf 1071957877524906022) (lf 175926222913568) (lf 175926222913568)) (lf 1621351947657871400) (lf 13422878792)) (node (node (lf 6375858207) (lf 1053954471044661324) (lf 6375858207) (lf 6375858207)) (lf 113813212455107) (lf 208915397443676) (lf 125354526933016)))) (node (node (node (node (lf 548875) (lf 819740902141902876) (lf 548875) (lf 548875)) (node (lf 88521357631641) (lf 125352379449430) (lf 88521357631641) (lf 88521357631641)) (lf 44535388872717) (lf 3260685)) (node (node (lf 81000834017453136196747268) (lf 112158239719464) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128655344124076) (lf 7674584199774221926408) (lf 128655344124076) (lf 128655344124076)) (lf 14295908500) (lf 3227973)) (node (node (lf 1220629) (lf 1026920777310011446) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 8191246162823429537812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15772442819) (lf 3506557)) (node (node (lf 85232590831888008332066826) (lf 1053958868151468096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 122058139484228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943847) (lf 983047))) (node (node (node (lf 1089541) (lf 918820093944234012) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1053967665184194660) (lf 12013854883) (lf 12013854883)) (lf 5302214727) (lf 3162395)) (node (node (lf 81605370723245044590002182) (lf 126451891093544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 101164197117960) (lf 1433647) (lf 1433647)) (lf 50033349713947) (lf 3211601)) (node (node (lf 954846693886673028) (lf 100063611895862) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416630936) (lf 999900282681540634) (lf 12416630936) (lf 12416630936)) (lf 1892455) (lf 954848888546885643)) (node (node (lf 981886983952621714) (lf 954873080219074632) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1035941177349128326) (lf 1071965570347876420) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1007699) (lf 8412490000317058220056))) (node (node (node (lf 11074183301) (lf 1026906485001322524) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642884) (lf 5903588682303826657288) (lf 125355869642884) (lf 125355869642884)) (lf 8781650092566125297862) (lf 3227943)) (node (node (lf 5435957261) (lf 981879282807078956) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 972891877848776712) (lf 16040583343) (lf 16040583343)) (lf 761941) (lf 3440993)) (node (node (lf 819742003734659206) (lf 1026922976333267002) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148527) (lf 855785095276511268) (lf 34638576148527) (lf 34638576148527)) (lf 1108016365720617126) (lf 12483354682)) (node (node (lf 87971467575436) (lf 954875279242330188) (lf 87971467575436) (lf 87971467575436)) (lf 118761216090310) (lf 8121147447) (lf 8412634115505134338072))) (node (node (node (lf 110510650499205) (lf 1026922976333217832) (lf 110510650499205) (lf 110510650499205)) (node (lf 2751782921) (lf 7453178234893030866952) (lf 2751782921) (lf 2751782921)) (lf 6107619411) (lf 3359031)) (node (node (lf 14027202705) (lf 8634058105779951190060) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 6051252713483388846100) (lf 3959873587) (lf 3959873587)) (lf 193520355475536) (lf 3424627)) (node (node (lf 101715094446217) (lf 8634058113476532584506) (lf 101715094446217) (lf 101715094446217)) (node (lf 5570601027) (lf 8781650069469870669862) (lf 5570601027) (lf 5570601027)) (lf 109412288176133265261609034) (lf 14227767303)) (node (node (lf 14966595743) (lf 14227783764) (lf 14966595743) (lf 14966595743)) (lf 129206375243971) (lf 3227907) (lf 819740897712603164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265050841116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290514584) (lf 128650914381910) (lf 88521290514584) (lf 88521290514584)) (lf 100344827939107644646129676) (lf 3244303)) (node (node (lf 112711552868493) (lf 1053958868151468072) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 747672309497905160) (lf 26941055082509) (lf 26941055082509)) (lf 12618104422856248672326) (lf 3227975)) (node (node (lf 5704491029) (lf 109963377180726) (lf 5704491029) (lf 5704491029)) (node (lf 135802505339063) (lf 828753600967917590) (lf 135802505339063) (lf 135802505339063)) (lf 6778806341) (lf 102263641554955)) (node (node (lf 120407194837147) (lf 704576) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 1071965575314260038) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 7379400274593406222360))) (node (node (node (lf 4630585349) (lf 8486457122796149047324) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 15436021862) (lf 1351717) (lf 1351717)) (lf 7449731143) (lf 3326235)) (node (node (lf 1695889) (lf 983080) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 999900281473581064) (lf 4228243495) (lf 4228243495)) (lf 122610245066907) (lf 3391829)) (node (node (lf 47832447000599) (lf 981884782378696758) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414197357364863026) (lf 828759099197227040) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 65428391780423) (lf 10470088732)) (node (node (lf 15944730714125) (lf 119860189937736) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 8781650087062056714310) (lf 40136939708425) (lf 40136939708425)) (lf 679987) (lf 100065759117336))) (node (node (node (lf 188423) (lf 128653330300956) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 7674476113383164837896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5436448785) (lf 3440941)) (node (node (lf 3288604689) (lf 109962706092076) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 828750301761896460) (lf 35737416605737) (lf 35737416605737)) (lf 6241820701) (lf 3506533)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844192430) (lf 828759099599880230) (lf 105015844192430) (lf 105015844192430)) (lf 6913040425) (lf 116553870213131)) (node (node (lf 2214846491) (lf 13690912844) (lf 2214846491) (lf 2214846491)) (lf 972891882211819656) (lf 16577773750) (lf 954846691940007960))) (node (node (node (lf 7379382255801213173892) (lf 125351036977192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670217) (lf 6493974564656153624584) (lf 3288670217) (lf 3288670217)) (lf 14698569923) (lf 3506491)) (node (node (lf 1812111379) (lf 1026915281094344748) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 7010483405318030360596) (lf 12550824099) (lf 12550824099)) (lf 1859683) (lf 3408249)) (node (node (lf 119307817394313) (lf 126456320278586) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161600707) (lf 999900284157935664) (lf 14161600707) (lf 14161600707)) (lf 16040943819) (lf 1106006)) (node (node (lf 12819095703) (lf 8634103163766457532500) (lf 12819095703) (lf 12819095703)) (lf 129207314768067) (lf 3449251) (lf 1035913683047612444)))) (node (node (node (node (lf 1597573) (lf 85769960554524) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 125358956118106) (lf 1335331) (lf 1335331)) (lf 114362968260748) (lf 3195157)) (node (node (lf 112711552966797) (lf 126450683002920) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351139265060642852) (lf 8191102041038283653128) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 14564360392) (lf 3162443)) (node (node (lf 117108525670547) (lf 8633995060882726027318) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 999900282413105174) (lf 105015642742935) (lf 105015642742935)) (lf 7315693605) (lf 702645113813434392)) (node (node (lf 102815008776339) (lf 1035953265466703936) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217785703672605851654) (lf 118761215950928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958065) (lf 85772107743256))) (node (node (node (lf 2483200005) (lf 1026906483659030556) (lf 2483200005) (lf 2483200005)) (node (lf 6778363941) (lf 101164466003980) (lf 6778363941) (lf 6778363941)) (lf 14966989007) (lf 3490077)) (node (node (lf 1433759) (lf 8043600165833586163756) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 891787497708224520) (lf 11879702695) (lf 11879702695)) (lf 122060489244826) (lf 3359063)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325083) (lf 936849888300892192) (lf 12819325083) (lf 12819325083)) (lf 135805726941383) (lf 9060679720)) (node (node (lf 10478164980977407000588) (lf 1035937873511891016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 5436416069) (lf 2023603) (lf 1026904284635594776))) (node (node (node (lf 1237127) (lf 1026915279751708712) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 7305577260705321746440) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14027432137) (lf 3244337)) (node (node (lf 10805715085) (lf 8633995055385167888428) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 909828289194442764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 6376054815) (lf 3441003)) (node (node (lf 119307280507029) (lf 8633995063081749282874) (lf 119307280507029) (lf 119307280507029)) (node (lf 860289795624386718) (lf 909828290939273254) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121000009) (lf 954873081225707592)) (node (node (lf 2080595991) (lf 8634103159368411021388) (lf 2080595991) (lf 2080595991)) (lf 58829979639883) (lf 1007675) (lf 10201251864))) (node (node (node (lf 106507) (lf 1026930672914726952) (lf 106507) (lf 106507)) (node (lf 15772000419) (lf 7305631303900850290696) (lf 15772000419) (lf 15772000419)) (lf 1531274456545771588) (lf 3375425)) (node (node (lf 10403094675) (lf 128654404042796) (lf 10403094675) (lf 10403094675)) (node (lf 20669939748) (lf 8191075026037589147668) (lf 20669939748) (lf 20669939748)) (lf 6913024035) (lf 3539321)) (node (node (lf 7969714099905612644488) (lf 13422362688) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1017928978064261315) (lf 936853188446388286) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 7315742797) (lf 15301927012)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 1053962173263995074) (lf 3211529) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 286725) (lf 819740899860201500) (lf 286725) (lf 286725)) (node (lf 4362346521) (lf 14630469718) (lf 4362346521) (lf 4362346521)) (lf 42336231399437) (lf 3178765)) (node (node (lf 80999653353768227677749252) (lf 112155958018088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772115107) (lf 6493992579054663139336) (lf 15772115107) (lf 15772115107)) (lf 14497259730) (lf 3547567)) (node (node (lf 14161207443) (lf 918834384642506806) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 999900282278887444) (lf 34638307680279) (lf 34638307680279)) (lf 15772475619) (lf 3416479)) (node (node (lf 1269787) (lf 13690830912) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 111063023042628) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 128651921129578))) (node (node (node (lf 1597587) (lf 8043699236229295472668) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 8634112179761805312100) (lf 12013838499) (lf 12013838499)) (lf 5436465223) (lf 3277079)) (node (node (lf 918828892453707908) (lf 1053967664244621352) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185293) (lf 7453277314084833198088) (lf 11611185293) (lf 11611185293)) (lf 1794139) (lf 3457357)) (node (node (lf 702645114753925252) (lf 116560447045686) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 828753601236353050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369781412) (lf 819740903148535836)) (node (node (lf 981871590655615122) (lf 983104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8486430125394151096454) (lf 936857579513495620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974947) (lf 83570937102360))) (node (node (node (lf 11074084997) (lf 981870488727535644) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642914) (lf 101166210834470) (lf 125355869642914) (lf 125355869642914)) (lf 14966972615) (lf 3277089)) (node (node (lf 1140957193) (lf 918828887084367916) (lf 1140957193) (lf 1140957193)) (node (lf 1958063) (lf 7674737322161552801800) (lf 1958063) (lf 1958063)) (lf 6241869909) (lf 3490139)) (node (node (lf 711652314142883974) (lf 918836583665762362) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356244527) (lf 6494001601647080685604) (lf 35738356244527) (lf 35738356244527)) (lf 1108016365720846502) (lf 100064618348598)) (node (node (lf 88521223348365) (lf 8412670172889455689804) (lf 88521223348365) (lf 88521223348365)) (lf 114912455614601) (lf 2023543) (lf 109961363914776))) (node (node (node (lf 79791760533807327459983364) (lf 1035927976698888232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 675614715459846152) (lf 2751782949) (lf 2751782949)) (lf 1728595) (lf 3473717)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (node (lf 450611) (lf 5903633724897170210836) (lf 450611) (lf 450611)) (lf 14966964382) (lf 3482023)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 8191210143922015158310) (lf 1597507) (lf 1597507)) (lf 1621361843262521384) (lf 1026937272333533268)) (node (node (lf 10805829787) (lf 128656551526476) (lf 10805829787) (lf 10805829787)) (lf 120410416455883) (lf 3162371) (lf 126454038577176)))) (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (node (lf 88521223381137) (lf 15301640278) (lf 88521223381137) (lf 88521223381137)) (lf 59928820162573) (lf 3326221)) (node (node (lf 112709673787525) (lf 13690830888) (lf 112709673787525) (lf 112709673787525)) (node (lf 128655344107682) (lf 6494001586253917896712) (lf 128655344107682) (lf 128655344107682)) (lf 14497259668) (lf 3342661)) (node (node (lf 5704425491) (lf 1053942375476887606) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 828750302432985110) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15772442787) (lf 3539325)) (node (node (lf 85232590957989897410068490) (lf 116556286296128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 130854232637508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943823) (lf 1106040))) (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 128658162139236) (lf 15235080355) (lf 15235080355)) (lf 6375989323) (lf 3195163)) (node (node (lf 1187975) (lf 15435874344) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 891813890416492552) (lf 3288719399) (lf 3288719399)) (lf 104576584825608357357961290) (lf 3244369)) (node (node (lf 954848892909928580) (lf 12214517814) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630936) (lf 828752502127362080) (lf 12416630936) (lf 12416630936)) (lf 7449927751) (lf 1026906486007955484)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 118761215098948) (lf 1646665) (lf 1646665)) (lf 1007667) (lf 94568200896536))) (node (node (node (lf 738671712145571973) (lf 125354795368476) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 56628540153895) (lf 6493884492663606050824) (lf 56628540153895) (lf 56628540153895)) (lf 1712209) (lf 3309863)) (node (node (lf 2214731785) (lf 1026915279751872556) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8191291192222633558024) (lf 1450033) (lf 1450033)) (lf 761933) (lf 3490145)) (node (node (lf 1253401) (lf 1053944574500143162) (lf 1253401) (lf 1253401)) (node (lf 11732412989545260630046) (lf 909828290805055524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9076870067985174806694) (lf 12482723851)) (node (node (lf 86321998758028) (lf 116561923440716) (lf 86321998758028) (lf 86321998758028)) (lf 972891882211819656) (lf 7986798679) (lf 8486421091800106762264))) (node (node (node (lf 110511187370117) (lf 12482723880) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786647049) (lf 7674539163777948139528) (lf 26940786647049) (lf 26940786647049)) (lf 14698586323) (lf 3359035)) (node (node (lf 7674638256168252833928) (lf 981879284820557868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 6125039689778361270292) (lf 12550856883) (lf 12550856883)) (lf 193520355475488) (lf 3506547)) (node (node (lf 119307280490633) (lf 119859250413626) (lf 119307280490633) (lf 119307280490633)) (node (lf 6644342851) (lf 855785096081817648) (lf 6644342851) (lf 6644342851)) (lf 13355992209000642732130) (lf 14228185172)) (node (node (lf 10671579287) (lf 8412697198885266473044) (lf 10671579287) (lf 10671579287)) (lf 129207314784459) (lf 3318163) (lf 85766202261532)))) (node (node (node (node (lf 1106053) (lf 981870486714056732) (lf 1106053) (lf 1106053)) (node (lf 88521290514576) (lf 15704342614) (lf 88521290514576) (lf 88521290514576)) (lf 114912724082829) (lf 3260687)) (node (node (lf 95118293049477) (lf 116556286296104) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416805) (lf 7305658325498614562824) (lf 59926672416805) (lf 59926672416805)) (lf 12618104422856248672278) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 7822338321638029361206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841255) (lf 855785094336987158) (lf 105015642841255) (lf 105015642841255)) (lf 59930162520133) (lf 9060220939)) (node (node (lf 102814874558611) (lf 1026940568519524416) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 936859785516154954) (lf 47834058006599) (lf 47834058006599)) (lf 131407411994831) (lf 8412417942723020161048))) (node (node (node (lf 1409392645) (lf 8634031075386093895708) (lf 1409392645) (lf 1409392645)) (node (lf 3020202019) (lf 15704457322) (lf 3020202019) (lf 3020202019)) (lf 7449862223) (lf 3375389)) (node (node (lf 1302663) (lf 819749694476828716) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 855758700554993672) (lf 7449468967) (lf 7449468967)) (lf 122610245001371) (lf 3424597)) (node (node (lf 84022336846697872777953286) (lf 119858981978166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 855785095008075808) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 131407143526599) (lf 10469212171)) (node (node (lf 18143888187405) (lf 8486529204579442917448) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436416071) (lf 999917878088810570) (lf 5436416071) (lf 5436416071)) (lf 13651140118577370775602) (lf 102264782405656))) (node (node (node (lf 319495) (lf 10469965852) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 5903624711100845686792) (lf 127005875298467) (lf 127005875298467)) (lf 12396576851988690042896) (lf 3457325)) (node (node (lf 5436088337) (lf 7822338316140471222316) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 828753600296828940) (lf 35737416605713) (lf 35737416605713)) (lf 6241755165) (lf 3342697)) (node (node (lf 18143619751945) (lf 7822338323837052616762) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015844192414) (lf 855785095410728998) (lf 105015844192414) (lf 105015844192414)) (lf 8121016393) (lf 125353386082368)) (node (node (lf 2214846487) (lf 8634058123372137234508) (lf 2214846487) (lf 2214846487)) (lf 118761216090248) (lf 25233924214) (lf 1026904284635775000))) (node (node (node (lf 900799099506311300) (lf 126450682822696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791341) (lf 828750301493461000) (lf 12550791341) (lf 12550791341)) (lf 14698569875) (lf 3522875)) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 720657308803399700) (lf 12550824083) (lf 12550824083)) (lf 7181475939) (lf 3424633)) (node (node (lf 119309428072601) (lf 128655343566906) (lf 119309428072601) (lf 119309428072601)) (node (lf 15235342531) (lf 104465953226814) (lf 15235342531) (lf 15235342531)) (lf 15772442827) (lf 704523)) (node (node (lf 14966579351) (lf 1026937271326900308) (lf 14966579351) (lf 14966579351)) (lf 981897982156300482) (lf 3514795) (lf 85769960357916)))) (node (node (node (node (lf 1204359) (lf 10469507100) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 126458467762266) (lf 2617548835) (lf 2617548835)) (lf 13758972044) (lf 3227925)) (node (node (lf 774704907479523460) (lf 8053768232) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351139264859242508) (lf 828759097586614280) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 119311240331416) (lf 3195211)) (node (node (lf 86321931657349) (lf 918834387595395126) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 8191210135125922136086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6778560549) (lf 83571943735320)) (node (node (lf 120407194820755) (lf 15301640256) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768159698950) (lf 999913478834339920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040730801) (lf 83567179005976))) (node (node (node (lf 4630683653) (lf 1053928081825906716) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 720657312494387220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16040730831) (lf 3522845)) (node (node (lf 1695903) (lf 8412535047308448284716) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 909801896486141960) (lf 12819243183) (lf 12819243183)) (lf 122060489179290) (lf 3490135)) (node (node (lf 100615582834835) (lf 1053942376416755766) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824091) (lf 118759605141536) (lf 12550824091) (lf 12550824091)) (lf 135805726941351) (lf 1105960)) (node (node (lf 10478164982626875768844) (lf 126457259802696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 44535120437257) (lf 1859795) (lf 1035911484024553496))) (node (node (node (lf 1368199) (lf 1053936877918584872) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 7674512142180183867400) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 114912724066449) (lf 3309873)) (node (node (lf 11879456909) (lf 918828890037256236) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 936849886958714892) (lf 11879702701) (lf 11879702701)) (lf 14967062734) (lf 3457387)) (node (node (lf 119307817394327) (lf 112162668904506) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356162593) (lf 936849888703545382) (lf 35738356162593) (lf 35738356162593)) (lf 8120999977) (lf 109960223178824)) (node (node (lf 6375596059) (lf 1026932873280389196) (lf 6375596059) (lf 6375596059)) (lf 99739700883462732043010058) (lf 1007725) (lf 981868289704280088))) (node (node (node (lf 221195) (lf 1035937872303685672) (lf 221195) (lf 221195)) (node (lf 15772115117) (lf 7453205256490795139080) (lf 15772115117) (lf 15772115117)) (lf 1531274456545771540) (lf 3408193)) (node (node (lf 12013707411) (lf 11543707692) (lf 12013707411) (lf 12013707411)) (node (lf 20669939732) (lf 828753600833699860) (lf 20669939732) (lf 20669939732)) (lf 15504023779) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 954875276826345536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734143692867) (lf 118760007991358) (lf 46734143692867) (lf 46734143692867)) (lf 7315742765) (lf 15301640203)) (node (node (lf 4362346527) (lf 1053958869091172436) (lf 4362346527) (lf 4362346527)) (lf 1053962173398212802) (lf 3227913) (lf 7822194192156302082076))))))
set_option maxRecDepth 524288 in
private def p22640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcda039c05d00e51b4e37c86ec8da31be4369469d8e0e1c12329c7070ca518e63838638802b1bc400a46498de2192230fc6f10c3d193e37f864e8bcf1bfc2f346878dfe1a72342c6870d0919de34386768cd71a1c33546598d0e196231fc6870c7d1b3e36886ce8d8f1b4436346bf8da21afa35cc6d10d711aa636886a88c7b1b4431e46d98dce1b7a353c6e70d4d1b5e38886d88cf719ec36b46b18cf61ac2347c67b0d1d191e37186468bd71c042f5468b8e021a2a2f2c70f0bc91c2638685e48e0b1c142f246ef8e1617922f6c7090bc916de37785b6802b17b400a45eb8bd600522f3c5e70029311607b8055188932660ea8c98993f036c0218c4298e7176c6394bdb80c22f6a12dc05f04b5097e02f825e84bb017c12e43a780c20e9a0a2c05d0289053602e814c80eb016c03a407b80b601ea0a3c05d028d01de02d8076875301841d443ab80c20eaa5f7c37317dd2f860238be084c3017c1304c5f859a317a64ec14f18cd326e281837c993301fc07a81b10315325e286802a992b199c32bc6e70cad052e02e814a9877010c06d805b18750eb603083ac992707b42734bf797ee139a351c67b0d4501ce02280729923117420c462d8dfe18b2647c0f302a204da646c1e90185322e09f810a99130b1c2cc44ad80b6011c03b44a9895a12a4374461784c6196a056c6170159321e076843b0185056e2368bd880e7056c0394c8586be082a308c6910bf517a605685e90c21095612a80ac8d3f1c0434f4c4b8576030a003c053015a184437f85fb00d2001c1264c3f85c2030a372c0ad189604e2364c0df00be0af40614619805e022a2c5c0ad0c321b24372858a8dd717fc357464f8c2202b2326c35f0956266a126c24d04a518a638386eb0b6d0b762ff865c800b05540678269055e0012128c053006a0f04033400f86be0b72002c053000a1b243278251001e001c61f400580a6180c314800484ab193412a46798dc619e2641c0fb1901052602e8148990301740fb81468d1b1bc4346469b8cf61a6a629cc53015931fe02582a7044a0912309c613015931f6635836498f7037c1714c7982d20cc263bc053018e021c0338c758bfe182a639c4c508da136c2584c1d80be3072638c2bf06b119c6383867098df1ac433d860e98db037c15482e29893037c1548c4898d71bdc3404c698bca1bd43838704989f02c405b8c4e98cf017407d8148984b11ac2638c328bef17dc35c4c1d857a3072366c6cd09dd1b0e38386c28cdf309433746f78df21bda35ac7070d69319617482fe98c70d842fcc5f90cdd318617482fc86bb07c41ae45f38be61792623c0dd188d317e21f80c298bb112c272461b81b6186a62dc0b11869316632285ff8de217fa62bc1b1041504f602a80ad189604f262ac7110cdd2fd6075821897ab01145fa46098e02182232dc65b05b11ba62db85e517aa1ba2624c04b013d1936624864c98a7184437f86068c37010c04f45f18d3602b42f8861a8c2b185405646958de21a52628c0f70cbd00160328005026d313e0228072989b10e4061465f8cbe02b2312c6f10c49312e3128c498de2185232fc6170c4e04da2f7c5ef0cbd311e0e38c348c431bfc3104c3b829e01ca61bc0ad186e17ea319c6e30c65192e61d864a988b077409b4c4380b601ca317c7010c5d1a4637f8690988302c41714c3f826e019461ec62118771bfc2fd461d8e02187261cc5ef0c9d1b6e38386da849b193c05685ef0c31091e123801b0499196e056865b186f1bfc3084c358092027a60ec22304b501e602d80788e071c0c2f24357889e10621aac357017a0d52117cc1d0cdd08b6116822f0b8930ce23f8c318d72175c2fbc5f70df530be0498420985b06240dc4c2b821a05f260ccc190cdd1aae37a86638e0e198a2f4c5e90d56115a614c1f906b20304273467d844e00aa2fcc5f90cf9309e1038362984b17e433e8362984719f4336c7110cd930861018362983f04840e54c1d8e221982332c2ff045317941148664861b04d418646ed8dda16da60dc63b0d6f1be435b46758d8e1b4433a46b38d661b0638886c098331c443794c1781d20b8a60ac5b70d8a1be437646bd8e221af2609c34105ea0a2a608c63b181f1be43324c0d8ba204d424b4c0b858a0a22604c2c30515301e1f78418980b13b4366c6f70df21b32601c46908f930061a0822517ff0b141454bfd80b603940394bdf86e62f7a5fdc44106e60ffa000c00700020abc1298bf985b2192c37f865a97ef02d405f8212874b01841d24bf580b6038c0b380748c4f1b8c3134bf3817600aa5f8c5e50da608a637c8708844f089c11485c497df018422083a497db110c1ff4beb80b603ac0ba83cb00e92fa622580c297cf07b42704be582d6129210dc0af016e085a10ac21b016208525f1c0bd042d2f8602d80e500ed2f7e22083f689c707b410844df89c602fc26f4bdd887a13925edc43b078e0e922fac5e506c21c14383867e8be71c242fa86650e0a17cc37a8bbe97b313242ed83db0afa2f5e25785e50d822f56388870297a708ac1444bd1853a2f3e2f286570dce1c2a5e6c5c30b7607bc0f883229797176c26483db09652f26080810903952f1e2e585d6978b04240d34bc38b9a175a5e0c47108e600aa5dfc5d70b560bf25dec5dd05da0d1419a426184560b0c1304bbb898a176c26d846d095d) (ReplayFast.packedGroup 6 0x376604e84209baf05dc10c4ac587720ec405d80b700b6139c5624dd582e2128a6e9c37107bd374637a866305f9373e11d8c6099630c2432f4b0f816e02bc0a78219161d295e0448cb1022d1c8e26684ee8e3b007c00b812d1a92007c00b812d0e3a1c8c1018a569b9b04340fe817a9b970e3c66ec68b0bf9296e0308a5b07720efc5844a5b80c2016c52e83b114b52c3e02e805b161d329e1738ca685bb0da466e42d985ba0b626e4c0bb016e139a5dac68b07192db602d8ad0961f2ba45878a5900ba016c532c15114c92c3e02e8ae900b629da574cb0f02aa055c5744b0f95e6054c5874a6b80ba016c535830915752dae5da8b6b0a5e2db25dac5330a622ed26e3c19b03951cae15182e28e471cac3914a5780be016c577826d14ad09961348265169515de2ba85770a893716157824c9847308c1b14dc38522370617783409b7f07bc0b1814684a7087c15b8252991f323c3574dbd8086036c03a4dbb8b2e141c2a24db9816a02cc2cc4db781d2085a6dac2b3019618526d9c22d04b536c603f8daf867a29ba0acc159028d36b625b8bde9b57036c03b47238e3a0454391472b8222044c3954da980ba030a5f8c3d317e20f5a6d3c5b3060136362d485ab1b1936960f58d568dab13fc29246a98d521b526d1c3e9083936865488b59076a2d6a6cfc5ed181e0bf2325c64b00d136762688c689b37356427745b78b6e1ae423e4d998242073a6cbc2ff1b2b19ac37e85d69b270b9c17f44318862162a69ecd3d0bc9364611c822984523182186c5d10619363e1ed85729b1b11fc6c5c2ff1b1319ac35d4d878db215ba682cd050add36162ee869c866b177419a4d8385d219926c0cd3708f935fe161822b04b930f61288c3d026d35f615e8d768537198c34e829b06050cd62bf870318aa0cd26bdc231046617126bccbbb09b61b0c36584ee9aef088c12e4d75810210bc3274a4d819603545264d73809235c606f82a5014535be0f8833d034935b60748d6b83d6030a6b4c0e91acf07b40614d6588920eaa6b1c2bb05460894144468186c619fc34086630dee2efa6b0c4f70a45357e25583de9abb01340964d5b8c661834044418b83ba03dc0c546eb8dd6115a63acc75010d356636787089aaf0b1406146e580aa1b926aac0e302ea01d26a9c5090ba617126a8c4350a5e0e720a6c1ef020605321d3c441074d353e19e8c0a9a9b037c0514d4b981e1a026a4c09d03a1351e234847e826303f40d2412b826200640954d458c721b2a6a1cd29090d3506162835a9a7f11bc24343a786e60e9a69ec63f03791a9635284149a7703840514d3985ce19ac17e4d378d721c2269ac4c509dd34ce23784889a6302740cd81ce9a5f11bc2464d2d8afe15c638186d70ae134ae37786d90ae534a62df85249a4f066c692c3ef0981348e1f784ba9a4318f438446a58dae1a9268fc6cb09d934760cd84bc9a371bec2eb4d198d6e11fa68bc2c506b1345610384f29a2706640154d11824a1232687c5050a0600aa678c4d119e1343623f810d03a210840fe844f09e5342e23784ba987f0b7c61f44b3898e12ca635cc6b06c5342609084889a0f04540de4d058db21bba681c34306c5340619c8cff98aa18da67ec63b0c7e1bdc67dc5e50b4a175a67cc70305d2315419c4cf785d20ce267ac225051533ce37b86dc98d331a42eb4ced99da18ea678c07f00fa06ee10181ba99df31cc362cced0d8919ce19c867319db1bdc2eb4c3989ee15ca259c46b09650d76162833d06b91a6602b86990d2a30e430a800b04a533ae04084310c9d33a606e80c299cf00641224ce58c121a4a671c1b7010d338601a80d104ea0f040344cdf8a0e15e266ec035076a0e74308806699b7010c0504bc583de040c0d244b5896a2f1266cc1e1061204da0e0c0fd03ce07040d24cd7819a00ec206808a99ab06940d481090975334e0e3821499a30f2c03d4c9783ea051a287c50f192d333e25384e0999b10f42734ccb804e03fc08083ad199314dc29e85c486ef0ddc1ba85c48c97192c1294cc7879201d2662c4290c9d330e02e81f50185330601783bf081a019c65fcc75011132f60fb8144997700646214cb98a02149265bc4c50bd9323602e8c8c97d307e45f44cb586d20e6a659c58f0185317e0fa805d18bd2fa61668be89963187c3054caf85d20cd2656c40d011132ae0148248995310ec1d24ca785fa198c33f8360994b10ec2324bf997f2094a651c29301453286113824a991f17fc0344c87808e310a63bc36907392fc621d83ac8e232fc4291470f892a1afc2db470d8bca1c2e34283628e0f077c32747058856115a380c04518851bfe38486cf09d91be607584648de303ec0a346ed82aa3112193c3af09450c7e18f85bd064d093602b824c84ab015c12a400f8562003a373c07d18ed1b8e0eb8c8e8dbf0184643400583ae001230cc07d0c3101a6029806880cb014c032406b80a601aa033c05300cd15c62ec85708ae717642b9456f8bb215ba2b6c5d90ad912be2ed84ae831701fc0c5408b80fa022a046c07d0119063603f818c831f01fc0c7439d80b20e72043c07d010d0f8604083e0873701641cd439f80b20e7a129c05704a504e602a81388277015409d413780aa04da1efc08107bd022603e808887c702041f143358bba0cd2259c5db096512c62ed84b08673177419c43378bba)) (q (ReplayFast.packedGroup 6 0x2bb42908af6958f17643818ac518aa1b5c2b985b309ee0ce44084ac5822a34f22b8c5d90ae12b0610182b4957f079c10b4abd80fa36d255cc4491995296e2e58a5a811700e40454ab787762ea2558c0cd19592abe15f8d6c95530334660400f81aa003a373c02f0dcd1c5e21287168c8307cc320473d806e1cf20acc1e902b12a9e2bd8d609547040c6df4aa1899a351a371c0550dc518660638618953b010c6d544b583e612d254dc2c317a52a065408a9701452a661fd83f900520de468e828e952f006c00e8a95851603041fc4a93833612fa545ca8b0146029c05a8a7507f52a3603f8cf6951700740248d2f07f92a0605980b5051600a41fc4a7f88960b1c0614a7b98220bfa53cc23d053d29d60cd8a4e94e70bbc1904a71804a00641244a6f8446097a536c5d3064a29ae2e0854a94cf140429340a581c2029216dc6af0566185422b81ff0802328c16d4a5f809a04ba52dc4690931295e5748ab294ab174c27f854494a70a8c6004065805e0192528c163079636f206dc0db19b5293e23784bc949b132c61647738a1600aa38bc36b08060f7a324c22b181101960638c7500c9010602083bd0a3e0e3a320c4431bb5187628683ed0af10e5e0748218864f00741d2400d864e0eec006832700b601741d98a66847f182c324823e8613131c235847c801b2a5c0068330856b356427942558b1a1522006caaf1bca2a5c0bb814f001a03cc19383af017602bc02f805b00a2296c30e864104aa0ad40eb84650802105c1d98a951546294415780d5036e1dcc3048396856b016c1d98a7a84ab0c9c6f28aaf0c3a190452d8a9702ee053c00680f300be016c02882550e2e10b41b882b5152a29ec5518ab7055e075c06a8cb0856b03cc02f805b00a200fc15a8a7314ea29e415781e119b20c2432f8623149a17ac10f8c7f14e10ad601f80f300be016c02881d714a62a845478cd906120ad4311865f0bd6032410f8a4f18fe2a1a529c0f3021a0ebc05d80b700be016c5298a93056229542498a9d093a34bc2704a5381aa075c07980bb016e0144157865f14aa124c2738a6a8e2f016c38b4255864e3794557861d0c82296c54b8177029e003407980b900be016c028802104aa29fc54c8abf154e075c1b4803f01aa0abc1cb862f0c1217ac10f8a8b14a6353c1448a6d066606c40c54a5385260a9c6718a5294ab075c06a86e48f0309142944255864e2a5c6f28aaf0c3a190452d8177085a02e405b805f00b60ecc54a8a7b154614cc0eb80d504d60abc6ca82548c831904040805b1502105c38bc3b3157d190603e805b0766294230ec327155e2a6c02d8a5b15520abc6f28a9702ee297c06a81d7029e0034079805114ae2b041b4803f0c3a1c5c3208397041617ac0d781b7043e29543c08a8c8c3b2a6c15780d5017202dc02d835f157218746d883588c3b016c560803f06d2075c54d80f300a20e5c304861d0bd6087c5378a8d022e0e0c39e8c7f14a90e5e31183970c25295e5578de5152e05dc52b8a5e94df016c00f81af036235bc53746418c8a1904312864f072f0e5c09c4a5b955e168452d4a9b80be016c54d8a94955f0eec1934aa58b76170c1944a97864e016c6ef8de695030ebc05d80af08c929760f1849302710c9e03083271756297419380611bae2ea252ec32714ba01841e08b4294bb295c52e832700c20f045d34a7d88d21afe2e584950d7e346a52eca5d03ae0c9c02e806107822c8252ec327001a0ebc05d80af08ca29f452e840102ae033c0188061078209b403285fd0c121cf45724a5d817602bc1d78465082e055c067803100c201442cd8a5d056e0f041368ba519d6019253ec32700c2017c1e08b6894bb0f045d64a5789d22b1239ec1b70e791e060578017054e027a3b9c0370e7b032404446998c3e18c22a6c0370192295a193c3270a9a1a6239dc5250e7316fc24646998e7a15742ab87390daa1cea2a6c06100b6017c54b85630ab609ac3c08aa50b3e1522193c05b00c22b1c5578327159205dc53e84e91bb90c9e02d8061075e128c564400d875e018402d854d1bca2c241938a81001a375452e400d80c2017c02e805b08660ecc54a8a671bae078c249853314f60034551859f0a921dca006c53304d60abc06a8699073e00340098dc495032c24030805b1bce2aba193cb0900c2016c1938aaf155a0ec4558432796120c9a52fc06100b629ec54083b114f9296e030805b14be2af41de8ac6864f296c1938de495370ec454d4a5594aa0ec45284aa995460ec45544a5f876e378a52dc05b14b6297a584c3c11611022e14a808a961301841dd8b851bca2c24193c171064d37ae26d87749bd319ac1814de59bd23792355c6ab05fd37a61dd806117513796030805b1b932b241d98ac297530f045d44d95860a0d6a568cd9518c9298e37a86631b25153602d854d15a237245314ad18a9a018402d8ad1155e37945644ad19bd20cc46f4854d00b605c46e48ad09bd3016c2a68de787662ab26f2c1710661378e1d98ac099d733ac2fd454d8a9a377c1d783bb1baa02ec05b806109ce2eca2a6c3bb0a992c3633183028a9b02ec05b8061161915262a685b90a91375e05b80af1bad377e0308bab87820eec5c24b0d89ce2c32562cac51bbe0efc0308dc91755295e0db8a569bc30fbc2bc4ddf958a377602d80611b922b2a6edc4b709c9) (q (ReplayFast.packedGroup 6 0x1aae3558c32835b00940d64675821a0bfa011c0231751067e0cf8675174e30b46358721194531f663e85d68e430f64390809d07b21aae23586170d56175c2e58a0e99470f6463a4c398af630e263ac617146131ae5d383d91867185c50e4c2d833e19d45d38c09946e28bc5e9c55f11652eb610680c29757083c0964ba981760ffa5d3cdd9164310e45904ba586f60ffa355c6f50df61ad43678d0c8ceb067c3558674968717746c1467587b22d0c5d2861713f22d0c5d283d90c2e287442783d90c2e19d44b94ba59402288c42a83d912ee19d60c484b30cea33da5b4c445058e2c2a5a1ca6305220304590c3ff161b0dec2924a638466298a585c29100520ffa584c1ef0206069a409c5d70dea198c35a8812960f16cc1808b03846a14a2359cbbb0d662a8257bcced0eb11aee57b846b0d7516c63ab85ed0b62346257ec34318412be62ec86170d3a1d5c42686f50b4e175a57bc11514421f544994af59a6e1202579c7030d822eec50b4af186a60c8a577c4fb0ead1aae57386aa95db2c3437a4ae7888a2afe22c8a7b8b460a9421046ab95ca1aaa51fcd4b06c927be30b899e8d57067c1ff837b0a4a09ec0cf83ff003a092435549718c2e2b9c4f78d79157d206e5008a7b147d1aae1ec819f07fe008c013801d025e25c4155841704ee025406182ab012a020c13d8277103607f46d283411b860b943558a01157e185c6bc89ee8d571aac573c61714f6210c6bc883c94f7045453d81be947f21146bc883e90371cc40fd834310351cc613d827703ea370c195872f0d561cc430b8a3f109d1cc630b8819022a1cc24b8c97115cb0a94564c5a1084125c60cf83ff06f609ec4b882ab0a4a2b1a4a7c469129d2b1e1ff801d049125c60cf83ff067e061c1bd837907b2020c15384170a5225c42e285c70d8b185c4fc8ac71a0e210c42686c509652b1e31d86370dee1b0425985d7143525c650085a31912354c355419f845e067a436c02101720a423bdc04d055508be1f383eb045e1c7c04e81cf039a12f4080886d00361dec08f829112a702f410c486d948604b41068ac4845f0fac1f3871f013a0f640c38199032a2b141488a4305760aac11a82431bb211745638617045e25c4436856312a52b1e4bb822f99ee08bc6304ac58042089461f82aa8e3f027413b819b1a62073425e810102b216ec2e1871f068236940f5821900be25861ad81690649067e0cf84bd0b7e11dc4a6896107d60f645008ac50e412afe30b89ea92c3067c4a684bd08ee16fc233896107d62afc562c7b914c6290a55fc3d90c2e283c518894f109d298e112852892c3067c25e846712c1295e338867f1841258642a811512c1290e14880b90055253e08a894e929b12f423b85c30b7e25341a04961942e28dc4a7c5cb1865253613d894c921f117c21046bb822a11fc35d86850cd630846c9890e929b0f9c1f5871f06860f643e2802b1aae1ee440dc3531036185c4cf8a3112761efc427481b8d5628023eaca6317851aae51b894110aa0b9c08a86ab17851f16006806100b61e543b247bf84061eee6358bc28f73090c294479588ba0f423b3cc0f05fd1c7e04a877a8da70b9c36986dc874f079c061419f833e0f9c210871d178a25844b18a411036253c38f83a708ba168455f82ab0a4a17042dc84ff095a0ca424e832b02fa295c3e287d50aae1f4a1d3c71f0e3a258c4a783e712c2206c52083a708411d5e2ec8d2a874f2f14227818708ba168455f82ab0a4a17042dc84ff095a0ca41d3849d0656295c0be87570f321e542ab879a8eaf04545218b0b0f721eec1cc87be8e3f1c74210844f030e0f642d082ab046a1c7c397ca010e43185c4fc471f87b21c7c30b884f022a290c4a682e9067208bc180471f90aa290c4d2471d88420f9c1f5833f067a1cbc38f845d002e253c057805f00ba016c55f85250b720ca424e832b02fa2c3c38e471f84f6068c290802b01da090c155471d8e421c7438f472f88420f9c1ec872f0ece2b12397c421089e061c1f383d908c214843978a430ead2b1623085208f7b08043de473196062bcc2748b068e5f1cbc30b87308ebb00343ae47678ed2185c3b34759840606e23abc7570c2e1d62521c115040613cc6a281b8948308ac1618290947f04541018af2931b0f142a449638036006414880bd0349258605980b1052200940d2494f81fa04ba3bdc4610841067e1f383eb082e026c04a819e8a4309dc0d080c2833f0a9c041819f0ef614ac0c383d912c61764290883312c2253c4c5496392c620dc4c6894f85d234040dd481b858a35bc0f8801f01851dee1ec81a304f600ac3b486170a561d9a30bc5d90a4315ec30b419f854e14ac15282a70106061c1ec8521034603f40cf82170ef6206c42a857b109d206e08a8d070c76303c35b881388fe1df62da82fe8a4304bc290477b8ef61df440988110bb2185a3bec5dd19f11dee08a8ac5148629042748a3e8c2f13dc69545219ade12e40c383d9052614840d28bc5016e074c0f3802b045635ec2e38617158e1df230bc77d0af61dec30b8811109a19ce17486728ef725343bd88188efb1df442a8617822a080c57c8afd15ce2bc45778aed15ea10a402a82b101b2185a3bec81b129e1dee08a82e91a0206f2290c18704ee068406182170efa14843c485d9158a1cd2290c57b0eb21dec39881150406) (ReplayFast.packedGroup 6 0x1e063c086a9146d1e0619f84d507b21aa430b81150bb2135447a857f0bda1adc5508a0c8d53135438f452383fa0d9220ac4150d52148a38dc8530dc3172463446dd847a16c617382fc8ae337a42f244118e5e15242d18a5518390fc62338187097908c62bd85b082b300a400e8780825b0cfc1ec88130f1615c40ac84d1025a08c441b412d90262a5c5408649025908c62f187ff104a20cc11e8c390dba1b843688659154e104414f4159899a15c2096ca990336073406080bf07e22fcc25e81cf182608c42dd812d02b225822b8c571067e204c3c58a010c921aec1ec85d90c2e271c471871b1a5a27cc2c385488d8b34e42f246378c6e160c2c088dc8c6f23cc2c289dc8b6315fc2be88da8ae30cfc409878b0c921aec1ec85b10c6e28dc3a786170eae15c442684f509f6161c0cd881b145118de2d8833f10261e2c54083d910561b1431b884a9057066c0e7810d0ed11b161ec86170d89206e2a785bb097916c619f871f10261e2c51b83d90c2e16c2409c025004e2a523c5ca970f1600a43c0c37b0f011e2e1fc8a6317e51c7e08a87688e331334409433f867e0f9c38c871f0f16204e268883a8f17133438c47898096028219fc33f0e321e1e26684d1099e20923bec2030e191dae10183648ed3363440947558afa20ba3a7c57d0af6277a39bc0e101411cce2be857b10511cc624e8b608e3304bc13d87190e620cfc38e86d50e661da439b473387b21ccc4e6871b13f51cce2ec83d9139e15f438d87570b4e367441a47318e3209ec39887330f0e1c7439b474b822a36345764733825e1c64398833f0e66215239bc5250a560dec121802a8e6709ec36a8733030e269408a8a330b922bda399c71d097a16fc1bc87890f7200aa398c719025e0cfc1ec86d50e6215f4399871b10a51cce08a8b068e631b5419f89e9105e278c2e481150bae1bd435a8aa113a91cbe27f85268e5b080c63e471d88ee068c25e466988720fe2240c6690cd61ae42f285ad09011c661ec87190e5d1c6e2be8aee8b63176408a89e10afa16c238cc12f067e0f6438c86378c2e215408a8a371b1a175c37a86630efa18da38cc12f067e0f6438c8a2d1416253c42547198d8a045451885d91b1a31a42eb857d0dea274423486368d8b20a42be8af88d770dcc22083f88d57170c1a046378d6a11fc23e81150c6e212c1c4882a8c6f1b6c2ec8c390d3a15f4414433f833612f423b837904f60fe405a80bf17e6025c0e781cd023e0862117c2e708da1ba20dec32b02f5067e1738dd0825f04bc0de8ba7037a04bc04e819f07b21dc43c586ab0f2106f6117812f833e04bc0de87550e961cb45468cff19e106f639b807f00fa341c31b8c55151a1d3a097c1bd025e2c8409781bd15ce0ffc1bd8cc0825f06f40978439082e2b9438c412f825e0254210412f867e06f40118277033e01fc03e83d915ce0ffc061837906f604bc1a1833b06a617142e386c50e661aec3b5412f87fe009c00e812f004609dc06183d90e361cc40fd471b86820b9403e83d903fa25c440d471984f62b1c155433f837a0cfc0cf807f00fa0f6457383ff06f20dec2e285c70d8a1e2a0dec27b033e01fc03e83eb129a068c38e809b00561c64389871b022a06f460d8aa08e3b1c744a647c58872121c238846f07fd08ce68687c51616345c68c8abf19d630cc1198b6914822fec2518d1b08720ffc0148379091a05740b8831f05f217142a485d4846708cc1bd8a42914b158c2ab88a49a3734343e28b6914f534663e28d0d16d2117453d4abf8f8a34345b4848708e22afc1ff4d0d8f8a1dec0118ceb04f633646ec8bc11a031234090845d09452bb657685d699f316cc2b94cd99782121a658c11d00551dee3e2883f0ef52b163ab84f50a4924c62e6892e907f09ec0118ceb17821234243883f0946046c658483f88ba1084153852a8ef709ec3e2802319d62f043e28ac519d620fc24380230ef6009c57383fe8ef70f6430b827b04ee1dec01584a306f60f94246810d02d605740b78cf903f60d4c19d85c50b8e31d42eb86f50cc61b0c17f82e712622eec49547bd8f7a206241fc7c5158a121c51b883f042a05ac246483f84ee09ec675802319b2288c4d284a3107e0ffc01580bf05ee046c1a0810b027e0d6a41fc27707b20dec1f2848d02ba05bc67c81fb06860cec2e285c70bae1bd437e86c30d0a2eec610883e99f3030c61f809508c203ba675c01d0136338e1ff84590841336e05f835a99b3117421082a501361dec01383ff195b11142d14ac584f61f140118ac5178232b2660c529054e1082656c7c5158a008c6608cad07b2185c42789ef93de332e1018a0f1af22872660c27b091a03f4658cb0d005532b61ec89a510aa080c5118d79142d2b1600c801d034e02fc1ff47c588de0fac1f384bd0f8a19cc04e8199032a34445628a4292c7258c3bd467388de12f4339896381fa1232339c46f097a1f144b1818707d60f645218233044a35ec29485c70ce6185c6568c748ce728dc3398976995b19cc4b947bb868a1eea3e2c3e707d61f142904ca3801a1d923b1c00d0ec51d4600687508ef7121c246849b024d14860d1827b08de1484015809508421234076877a98d7172c6344b078bb217b43ab8c0f09ea2c1a619c025004e0a4406083fe961702f405f8b0a985b07c41ac4ba98d86347a390c18719ed)))) (q (q (ReplayFast.packedGroup 6 0x284a40bc4c5102d1fc63f88803174e131450e482187b2376421c83ff06f21b6a401c4c51091153e28585d30a9d1fc6262875514391b6e2f1848d021a175c36d86f48a9f095c2a747638ec613443bdc3d90c2d1d8e0dc8bfb025a1d8c1fd83fd09a20dec1bc877b07b227ba3bdc4d1088a10e41ec84110a5208d4246810d158a15f42098aec8ec706bc096876309a21dea3b1c4d107b21d543b147698d9a175a3b1cccb133d1d560ac83ff01821da2394cc0f11ba0c0220ac10d1b2506e6096846f097a061c53a81b9082a27cc42b89a70bb223cc31f856d0bc9148604281ba882b04b42378a75097a258c1f383eb037210543b18520882b105453a89a710ae11bc246810d097a061c2ec87590c7e17942bf88fe8da3134440e441594ea134442b41b9837204b423784bd14ea10543aa83eb07ce1ca4237848d021a1b5453a84d10fe21bd436885d68fe3198c18188050ecf08e43fc4755825a29d44b844158bb21054096846f0e3b1234086871b98d217b4339c5ab0ecd1056096846f14ea12f420a896303721b54339857f0db323542ab88f88ce704b453a8672882b06e420a812d14ea1d542ec871a8da317244294415825a11bc25e81b9030e176420a86d10daa17642f686f7134217242eb46d18e1218f423788f2882b15f44c3857d025a1b54209846f097a061c67688f2882717244f141b9825a1b640dc8a7510ad06e626881b8856b2fbc2a441b9825a29d423784bd0db21fc415a8963037220842b087f68373269c23784bd030e15ec0dc42b58fe213dc2bd812d14ea253423786d90bb20f6420a882d103a200c11e85ed0dde1b442098aa7070a1034243882109360ad4103879a882b04b42378a750e3a1fc427b857b129a1b641ec89dd130a2344042823d082a0e145458487091a25ec24d82150f82049c1008a1493bb04b436c89dc942b236c56949dd88de12f40c389dc8fe31b6451841b98bb21c24101863d11ba06e236cc6d9025a29d450a846f097a1fc44b18a430aba208a521ca75109d285626886d88fe313443f888289417237418147f1899e1fc236cc94d07b21b624fdc57f11ed27b65df823d1009258e4b1845d091a0124210494d929a04b423784bd14ea27b41f383eb0e5311bc2688521002e00344b1872893db2534119812c929b04b423784bd030e29d44a689f313da269a4f9c4d1099e20b24f6c46f10ae27763a785d90e1218f43ac810d0222122456089e90fd2114c24d89c4929b253409649d189361222414c4cf09a220a24cacbc3127525364a6887b933e157c43d494d88de12f40c38a7512991fc62af87f0929b25344b8c4cf09a220ba4b0c4cf13c125361ec86170b4e1764384863d109e23ce3ac88dd821a123246dc46f05f70134246412d85f604b450048d393e213244e748318afa15ec4e3476994c60a2a117c4c509a220c2097c4c5045d04b60968769164204b417d876911a6280c2ec82fb025a2fec4f884c5025e056447383ff0afe111420886e113f9234e5fd83fb087211142088a030bb227c44e789fd098a15f4370476985f604b43b489f107b213142bd85d910971c243638bbb13d91da617d89f88a470b3c29146b38b061a72353ca1517762882340c25b0a9d0cfe0898aec85f70bec353812d0d022fec359815907fa0ffc22c84450822030426683d9144628dc42a8a33134a17243b485d7021a1bd437e86c30d0a12cc0c381cb067e304a28ac5150dd11ace51785f3899a288c47e8a370bb6160c2f94681825a1334340812f10751a0617d8c088b4f15f42bd89e085f71a9c09686b3109605641ff8bfb088a0ff422c841101820f6426682fb11fe28d42bf8aee85f713341ec88db05f617642d342fb88d617641ec857f11f2234c40284fb0b921da42eb810d0dea1b0c31484b305f6061c60981cb068607f434048db8bb223c450f857f0dc1212e42586b2909b11ac6c0484b899a04bc096883b961a0ff240dc55f11451ace35983d9099a31d426686d98c2e176447b857f0b4f31a42d387568be708f42f946d388ba3762359c12d0d66133409746b387b2206c50e89e108d62f6426d8a0e8d4f1aa409683d9022a28943598a188adb15f44f444138cae1a9c36c82a1082615b4167844f0ae7161c2d144839b16120a1f8c23b10c50cfe0fe8d02825b0cfc1f88573025a20dc41d412d87e228041ec833f07e215cc096871d07ce20ec0cd84bd08ce170c1a082c50516006c010809301860d4c36946db8cc61b6c67c82fe8da717644fc8a0313da249c27b8c390b961b4a2b9c3f1067e0f642b9478189a21a722b9ca0111ce280c2ec857f09a21bbc6ce86d90b4e15ca397c55f11310fc619f8781106e0fc4402885710aa13342ec857f0e3717942f6871b0cd61bdc3978235177d20de0cd84bd0b7e170c419cc010a51204e2e9832487e30cfc08a83f109aa269446985d90afe1c2435c8aa113290fc619f86a911fe080c08a8a3709aa17642bf85e50e1218fc35c81b907e211fa3ffc5c10a49084607482e3017a08423c0c781146e1e0451883d910351e063c0812d07ce0cfc409871d0ffe2152415c23d033f067c5e14825847a0b9c6e885d690271e04096833f07ce0f64409881b899a185a409c71d109e1ffe0cd84bd0b860d04162828b003600840498da50396043426687688f1730e46798bc28127024c0e68bab039d) (q (ReplayFast.packedGroup 6 0x84266809311fa23745ff409396260084266819b0bb215ec2f686170d6e0f642608a9308ce1364410402183361b6c00d834106862b1c4c8877111ce1db45008bab0f16249c1a982d1099e273c049802107ce116420c42d18bb2185c381870d0bea154436b820903fe0b44218856e8f1728040cd83051066258c25f83d90f152c4e5898c1389ca28c2589c8ff1406303441b84cd0bca19644d38c0d162622d23b1c5c30ec530362c1857b11f5302619e83288e3b13344eb851f0e39301606c84569803160c5ffc23d13ad2f2e1f08af98d0e181a1abc4cd06ae2be25dfc4630b452eae2c1857b11c92ea63248a72958f00945634ba7813207421f8c23d07e127c626684c513e12da60c381ca829b05340a4802505ee1b6a589c23d05aa0a72581c3db0c2d15be27b856e8ec7066c3b18d1c95a70e1c18448ed8bb617644764a998dde13dc6c34637847a367a118c2310c6d2a5e1bb83ac942b0b2c6d949d58b9633ba48ec0bf08c923e621c83fa91b31b0425848d3840e366a460c46d09b63032410c47f1042366a425caf3098120ce6a0834089cb2b4c41984e4906f176451b4833833620dc41985c30982056427ac44307f1139656984f509ca2892332c2e70cc9139627288b91532285447c44f595a613d427288b911b220ec2f68c0f109616ac2e48a1f09fe2302425c83b18d113d6569884b09ca22e427a48c196060bf227ac5db118213d4384875511a61b1c4a083db177624ba27ac5db09e9234e2ed87551241230646089e705de11ac2ed87090d8e20cc0c38c731796285a460c9e705de176c38486c71066061c63989d49097230427288d70bb622e450083db1095230627289ce9173133446944f59172173427a48b9917216142be88c089eb11ac17385d70dea198c31482fd09ea2c0a45cc91d0afe22e24e5cc050bad235e46b85850afa239246bc9cb0afe235a419cb131065028e0e581cf01ba028a41dc5d91075275e54b866b05fa16bc2d58c6891b3275c2be857f11b12c86282824486170b9c2e6830a9627170428286da95a72b4c41b819b12c62c362738281887a0f9c20c402180420a040614ad389ca137c569812d19212c2e2e685c912792b4e26f8ad2960f051c18f4ad389ca04b420f80990a4a14142818ca315a52be663984db17512bde4ee848695e7110c2734aef954e0d04573c1eb03952b96562834095a72b140158ac7832e1b6a562c2f505ee00aa560c5d7157f17342e58908954f072c0e780dd04312a662ed85d914412a5e37e8cfa952b133c26289189517338c20f4a8185760a2a272c4e5134b11bc53a819b0ec71304221896309cd139627289a50ec6279e4f3857d14ab15fc47049e791fa16144f349a5934a29542298a250bb623e64f48a370e060f6c36088f894ab13943b14a4389b62ea45dd49a589ca1d8c22989a4943701546284a15942a15f42bf88de942b23ec2c289e4941b04844f7c49b091d275e476858513ad27b623385b50ce91d8e20f85250a5616fc2e087631801269669485a489cb08cc221864109ca258e05e884d83f2304a422c10d1b2d19d633a848c844f089c122483b8bb6288a410c10d03fa072a3aac5cd18d11c762ed884c8e3719fc1b246a7852a0c0a339c5cd12811696246810d06f31c6c2d285af1b2d08ce3398233004620841bc875507b228b451089e50b02176c3534379904208cc01186731446008c339875507fa0de409685db13ce28bc2c0871c904319cc119883a8eab133c26289d6846704b433987551042008c4228232904304b43398755141a27b23aac755004619cc410484589a21314422482187b2288c46e85db098a2bca353c7030d821a9a3aac67310421d5246ec8fd0b0628ba339c023025a28dc23784bd14ea21544d2818708de2374268875915ee19cc31d463f8c7618fc60785e50b5e0bfa401c243048200aa3acc4d10eb115b62c1897a882311b425741b9826a2c4a011c1b910060ff41bc801d00520fec21c80b500462fec096841119b212340908962882306e420883d9107e31d420881b910060ff441f837b06f204b41ec8529046a1234086856d0bb217b43ab8c0f1b4d258e2518c4307a1200e09681b91006258c4f78a0d88e20ffc22c8dd893df200c4b189ed9bb204b468087c493bb123409084a292c710440dc896292f708f4362496387b21d545188617098a28924a6c5d30a161712401c4110372200c41f877a91f32eec50c48f3847a08ec43048478092037c04f48038372104441f812d1a1a200a41fc4c509a2211a410c83f0259200e20881b90bb20f643aa8a1b11ea13142bf87030d822eec50647f1813210823b1c1c509191b6e5ff83408ca7030466d45a785ce365a208c1b90ca60ff41bc812d082215ec2ec871d08a7131426789d8882306e432984110259104e22984ec88230ff41bc848d021a0dec1fd844508722fec2ec84110e3a15f42d384130daa27822d3caed046a14a42d3441186f20dec1ec86db0b8e17242e685c512c20bbc208893c8ca71fc409681b90ec6200c3bd8653098a23cc41046538af61314478865311e7172c5034653847a15744da845d0842020c2eb86f50ca60a7a401c12d11e6200c68648f3900617642bd85ed0dee303c4f647f183721d8c3f8812d1a1a06e43b187f10bb20f643aa8a1d11ee15fc38186c11776283a468c5c90b96) (ReplayFast.packedGroup 6 0x174c2a544a5958a1d7a0acc4cf18d50196651815916ea1294401824100ca090c57b44a580ca056425282ef0eba14ac29282430a06328c3afcbc1134a00aa3aec5050482149a252c15916ea328c295852504860904281886304ee2962134ca4100f2151a07fca630521019636a806480f316342ca829080cb05645ba806500f209a40ac8b750a561294151875f08c208640c981eb039e0d0407f8d5c80f301940ac8b7500f209a64018241094a32e414880b312a501e6032815916ea09fc2958243048201e41518d7f04d2066c0e78d5d004e2812134c33104d112960e881cd01fa3572134c4a504d11b66151852a825b282c4d34065829e05641498b750db204b4401824304821d746bf841f084210e424e80650a4a140c2808ba510da344a3afc8e50b4630742ba8c888ebb1b645ba8ac886af11646d1412d829e05641498b7504fe12742958243048204b46bf80650e520d5a032c1af039e07345ff8bd5160e01921abc1870336065c26f802b04661d74006875f06ae1d82096c293035e168453288e5025a19045ff46d982b22dd436c8803048232e46b182910166030416384650b451b660a7815905262dd40d7827f093a14ac12186d914ca2dcc6bf8b6104d6019403b8db901ce168a532cbe11afa2acc032826d16c11b660ac8b7506562ffc17781971afe0cf429285b90a060ca402e86d894b30d741ad81eb0399218e015819715c9200e155852905be141428082908db3200c177852904f635fc2df85b90db200ac0cb811919151b66177811f009e05cc0b08c09039117265748a7714ca29621ccc3991431056636a86d916ea32e40ac802112ee279c2e48c4111fd17264f388630b9211bc24685250a5604945904c41916a27a44bc8239099e08a24bbc5dd0bb225da2e4c83b08a631a42e488af0472275a521c4c5148530e6630895e93bb176c2ee896e92bb11c424649598b0a15fc4ae47c5898a133c4ac4159883e10840ac87c5151611bc4ee46d98db232e40108837146e23fc50188b512f215fc2668d90835b06b41444c339b72168a612c1f90681218e431856311a9307622c8cac9837133444c4c13999a12fa5ffc1cd18f2073a5f9c4cd09e52c4626684cf12fd2bee1fc87298a061492370c5a108391b6665c86d50db21b842abc5630aae22ba0ccc1990e510b8e06082e2923b02c448e4aeb83de051a558c0bd18810b8e05a82e291f700ec558428f844a0a3a134cab316c22dcc13488fa828b07bc081814494d300946734a6194d22bec530815515d52a0e079813894d32a0c534815716212a0e0a8815315052eb6162829097570c9464b832096eb31fc2954af797822bda589c46f15ed2c1e5598b7304d22d82563c32102ca0ca254fc2c904b928861668598941725e41a28942940f0fac20c4a0588ee066450284f50981281625d84bd07f206645f949fb832a12f24d2c489023a065c08581cb02be2bba4bdc19306a608340a081fa92c7174c41085c48dc326bc4e189bf099a17642bf86e1138909964df85591105098e1318a8904ca2d224a0c23918c124d61928107820e1712499c0b301620d6236cc6d911fd24a65858c6890430bc4494426384c62082494c2f30055249e21e846485970b2c12e48b38ab222ca492cb63156a2dd458e8005168109be26684cf139d098e13782631521244e6f5877891f722d444c88af11461ea408985c9184912265e0802b023a1222477c14102f923b610681fa91d331844b348e5813a1072032cab300ca2b8246ec5c3064123665bf8b7306be2cfa412c3450f6d1f863f084db0fb920865aa8265153d1f7e05a80bf04311e2e1078bac8ee707ac1ac46738ce62d541368a9e8ee31e3c39f85590f051db61cc8b928ec7017405b8359063d1ca623b84bc8e3b0cc458346d7868a329a339c26b04ea2a4232ccd1d152611d41fc45f388d6131c0dc456f83361302272c5bb090d0bd6198831e85a3174c2a3412f871204ba0dcc8d90e0504be1c389a8804313940108a2f0042139409784c50372269450e41b9899a008427289f8825f04bc2ec802109ca27ec6358a0e829b13344fc412f98260086010812f029a06e417782e50b86123408686731b2d06e60a6812f0042170c60688fb106e1b5c51084c50add053601082ef162604bc339814d0dae23f441d858312f625020a6c4cd124a2094472412f825e008417786d709be053426282d111e1053636b812f0af6008417782e50be619642bd85d90c6d04be27b857b0bb20084177814d118623a42e88763025e23ba0a6cb130af6176401082ef05ea0b942e184e5047a1ca42f684c50dae281449a8d110496123409087df029a0cb40dc46d78ec60082218c5090ee5008636b80210e3a10c2397c5830add1c762628c0111f91b5e01084310af613142ed86d70af62ffa36bcc6b11d519662ed8c6b0eaa22ea049c0d70bd100862728021134a024c218883b1446137c50385cb0aba31a44da865908a50b4660082d10aba20ac54a89130cb3008c64842d185a2209449945f385a230044768c688adf08f42f68c0f141510c621884c50bb62c4c606856f030e13142ed8c0d0e061b046398a188adf0d044d388ff068617943428659184e29e43f480831b3110c658989a514490b462e585cd1251024e2bd88dc80432c4c01089f10e5e17cc2bd871d180223c2010cb1309ca))) (q (ReplayFast.packedGroup 6 0x25b62ed85dd12d928460698c8f05a515061b48d5085971124165854100520eb2169c40305a5227622483ac906b28442af889c8fdf31bc22b439b8ec608ca0ffc58d03fd0046008839a8f3f1e7c136826715111e7e5a4827315211e663cc811310691e4e3c9820704021fba3c9c79f04061e4a50dca8d14362a145468a1b150d2a3e0738074951b09c41398267151d2a161358a8494d717744aa4a65959e0eec5d84a61978630645de4a5982220de251fc331064519ee2de85c10a89159e01785670e9219ec302477d89a21df251ccb3702aa2c5a50dc26d04ea09cc5a34a0b8b7a29aa17cc029004e0be24f2c467091927462ec857d09ae1a72424c4d11091205e2688816924b09ec489c02b03462b920c0cc8d0301237625b8be6827703cc09d42fd8b660bf2308c61100c11e76308806a8f1f1a44344478383c22a0a3bcc0d3147d1dd611984ba8ee3174c194476f86420c940fa8935028d1da62258a588ecb0fbc549476383e630923b0c417009234ea080c0fd020212f23adc58d19bd1d4e5bc853316ad1d462dd88dc8e9b00d41b584071b961d2606380688e8f0b1c148473f88760eaa39acbbd068a318a393c72704e2099c5aa4727969609ac5a447259952007403b423f847608e445f4227808e089a01cc039052a08fc04547139566055458d413981ee04e2347c0f7031919e66bd82888ca307c419e8cd48417075c0aa820a873b0dc4216839c8c7300bc033433785da0cda307c68f0c1d17de0738cd08bd3011c2928248858707a410c425b84560b0c12d4565954e07a40e544f182062baa207c0e304310f3e22083730759094e29882530ca219ec2b2430f861e1f0c100881e861f081c101879c80af015402b830e86f7034416c8068869f136c69a432d980617dc5e34315898a067c28e875485a7109422b421b89a2366a104c5bf097a13041bd84f483ff141c2a341bb87ea12ea02ec05d15ca040c015417d89562c9a05dca2d0b02279205cc28504ee008205bc1e701d63132057c03101ea06c4067818d0ec2019a056c2c30185018621683710735007e07a81d50319005e0708439082e028400e83f6801b31946c48aa0800b018400280170f1e1dd400f8bc70dfa1a1400685cb00be017405680af029e05c40bb87490eca1cfc3c1849b0eb61dbc266871f0e6a02dc1778dc70652244c3bc834304121da41b081ff05a613c205bc0b9016e0d6457b40af800a1e3c3ba8331003d02b6296877080c30c14002878f0eea0cac00f40518d1a0e3a00fc01f0e922f1c37a86630b96017c02e805b05ce1d6c2d88d97046a0434587872502f607f463e82cf04c61cfa00fc0b900be01743b182ef0649005e00b805d00b6007c0be81fd0f1e00343b2877500c2016c2e58bc70df61b3c05689131a6601443b740ad89de1da4262876f1a661de200fc0b7015e017402d87250432298200bc005003e005c08680ad03761c94093878f0eea02ec05b84e700ba172c5688bc70e9a1bec53a86cf12261de45b68b23098a055427741bb8eea043402f805d02421cd43c785cb1b2e2f1c17282e70dfa1d24342832915fa1d6a056c775021a1dbc55086b90df61dd45e3878e800b1e3c002875a80a313341e784f2800b0014489800500a2080c0564051800a01442688005015b171c2eb86f50ce21364393873480a3171c2eb86fd0d0a0d9437d86cf09e6036402883630562079421485bb09b21bd431c8671062a193c2fd84bd030e003402d85e9015a086c39a81bb0eb2044401b840f00ce28e463440ad8b76136468e85c70bae1bf4342836306ca0ac40f2842901b2014437a86390ce20c540568679065a0d143a6432d8562079467b834e862b33c438941bd899e1a72002c32d017602dc3ba81bd09ce1d6c18285c70bae1bf4342805f00ba016c3a3836306c207f41678925062a2d9c55d8005163d1d1e2e385d70df61b3c505873504120c1437986bd0dea19c40a787270ef211b44ea849703ba31142788623068e2992393c5bb1a3a1d3439084bc89e3175c37d86cf0de61af437a86c3098a11b44ea8bbb09da125c03f8425143506f63a481bd0b8e175c37d86cf1416003419685bb00ba016c17387651b2e1c9c08689d10edd082637e86850df61b3c10484f101b20d92393c05d00b6126c684821b0e4e05f41738844837b1dd419685c70b76017402d87470ea20b9c0de87530936342410d8c2b1b2d06f62eb86f50d6a017402d8aa10ed204340de49d18e4606f60fe81bc865b02bc05b82190176018402f832d0ba61e0c3ad84e70e4a081c599853316890cb605780b7043202ec196875b09ce1c941038b408e2b04844e847138e262a3468e871481f303e4079847e96eb0b9c531420b819e082c62c8066879f113c1e74769899a1da2583c49b1a7d2bde030805f00ba174c3af85c106512ba62ce82aa859715041654ac9898a35e255bc151156d197604e841e845f1334117408b8196022a16dc65d05b5197e02a865e956f075c5414a3f877e00d403346a7808e19f214cc2990d4d0a6e51f8c648533177c14c829b0e351a9e34e85ed0cfe303c3538364899313242f64075808a01d2532c62f031529365268c1118c9298e0888d9694b30b046b44a0b8406134427749a5960a2acc0a98b1a92a72adc6e4486d8b2a168a401c5c10b720c8a3b0c62f0bf914fe29f85c48ebf) (q (ReplayFast.packedGroup 6 0x2e1c2068adc95bf2b7c5cb840717110bb61a2820718460bb2573c8210649148e6a48523115905160a2856494ff07c45734005800a29fa1d3c005074d332e0028cea88ef001423b4cb3800a332a647c00519d919f6002867c98f300146594c4d800a3352625c00519b927d600289f4979f00145e74c3f800a323a5d8c005176110c600284308b2300142c84be9800a3132319c0050c652d9e0028b66924b00144924963800a258a489c00512252f5e0028d0e816f001405b4769800a1da2431c00510c51e2e002878a894b00142524489800a1222410c00510412b160028ac495cb00145724bc1800a312a557c005155d2bd60028c3e94d700146744a4b800a2fa2061c005018500ae002802a938700145e049b989b61b322dbc4bf08ea19a228ac1150019144e28a85130a3616da2d4cd810b5231a24d6c55f0aa221fa2f0c083039116962ec89c31972176c4da89ad08de27142f085df0b4926b600285d91386176c4da8a6b135a0fbc57a85bf0b863784143858f08ee26e40d08a4b0b2126e62ed89b50bb2270c1f784bf157626e257ac5d91386176c4da89ad14d612060028d250342301c142848094971184047841c93730d0453549ad893a26b2053c0a7009212324d6c9bb135e26ac1c48a4a825f26b409789b88377001423b81bb005528a62e2850f800a143a50ac5db17ad0b4612b82d0820b04140a349bd86d20e32264c5db099122b604e82aa910302a403345158a2a36022adcde10b7e348a2a9c5530ab628a42b089bc8ab7156c2aa89b88aa7220445485531159152e2e085bd0b86152c50a867a8903116423080c285ff120417f85af0b6a2bd2111c5050446149a5dccbb3076e2ee2511ca230dc51e3e206803b07620da458b878f071d288e63c862a85b710ac16d49318b9624c22f4c2230bd235fa50bca17146e27545114ced9966122a675c5c508ef11dc23a802a999716fc6654ce78bba25e2542c0b50162139a383c07f0e0d000615780d100020dea16cc0d104ea0b64670426d84da0f0c5424ce389b626c20fdc4db08da31cc1a78497030e07f409981fa90a308cc68547f590a21fdc2a887f490a315542af885099bb0d54562883299b716fc2bc479d876a1e72663c48105fd1e7665a80350f391d663ac84d11a4130362de85c10a8d28b660688f50afe28b2645c2f3191519be1018189068a19bc6634cd984e2318266ac5251a1e3346121852a999f205408a89669997042c2184cc7868a0cda662c2030435273e1038201103120be41786a9139d0b2619882c8860336241804cc18d52213a134c5c10b7a170c6bd82689967046c091802a979f03ac5e740af83aa02ba544c1f9151132c62bf829c995b07b410c4c0588563012502c0251409328e2168dd298230f14651430d89360c32575c42715d518360b7860c95ef07a457b472b83d21caa31cc0c70c711d260178748815b0afc3b9401f8362007a02fc05f01592f860e38c108d4f0f2c5f042db81aa0b6a02dc05b0d4d24d617989348e9713543a54a058032281253cc58314f12536178894c804715a401148a58aba2292487c08f121d329e1ba848c994710ec37c467d809a19f209cc1dd0271325e25b8bec8b170b1c2ba8cf48a830ecc2a041e583ca162a4fac125023a10c244ac8950abe27d2647c7290a4a16fc282848d1a2232c2366c6cd178d03be038809101dd2fde0f68bf698f31a6c58b4c7788de1c52186c12309150bb6176830c8997132c0c481b8979f10fc3194a3994722aaa150c08509ae2f3c15043778a0e142c14842f985f20dda164c323064a0b241164c7586aa2dfa637cb31162a055454846298bba0bb43144457884e115a307c03b071a183c04445f180b217c2631c6350a8d316611282488827133c20940af82ae02ba0d5c1a5035607cc25d47d386ee0e923ccc799022a04443e94c51868a25f21c8c2730a3e01ac66e8390988b10e41fb4c41885e357a615c1cd0092072a612c04d0096073a60cc5810afa28ba39bc0490e6d304606e8c09809202825ffc8830abe26ea5fac30f042a2cfa2f8c541086a17c25f3c03b019206cc6ad818c97c305bc5474bdb8bba31a254cc57b153115de3ad8bdf0aed2bc60a082ef15e116462c88cb297ab11742104bbb804e00740934bb18886359a5d2c0cf18792de627883228e271c4c59f4b6d85de15ba579c4690712134c23e456f9a3a15bc3b18af296cf2f0424646a38832107c070809e8be7176c2f946358b8216e41904633859a35aa306c045198d002621480cd080a12ac0c686350c661a8c30683df001202225a5c0d719892d1e36a824696670fa466f4b23867a0d6258fc43d19251cae0af814684bb0aec395422d845a097258bc427076231da1ddc3bb1aa123760ed8d748eef110c46e413d8eee04f2587c5750e8d001e22584e68007000c0034afd897a0ffa2a1c53b0a86171229fc5390a7d2bde0af8bf495d70ec465a43279af60a4203bc0bf01620f2419380768bd3011c12484ff0bd12b3e1e28bee820f10941b583e0820b04140834abb83f2139a553c53b0b89039602d80e501852a360ec82b10c9d2a2621f84e6950f0ddc5ed464b86e62f6a1cbcccf0e2d002e0f583968007000c005864a950b0204212800692db17644b649a18b0616044704825934225d41a2893c8f8724ec4cf834512e51ed63da88250f85) (ReplayFast.packedGroup 6 0x113c17a81fb064e1e1c67685d70dea1bec35a86cf114221ec1178d4708d213cc1018ccf0a26213a193c19511d907ee2bb896d117233b42eb86f50de61bec36186bd0d9e228463481fb1832276217ac56308b6037c12c84630186117422780030ba60bbc4bd82f503420d0217acced0bae1bec36787870aee0d0441d818710f608bc50b8c690e662fca0f0c3a108f2150a06fcced0ba607fc06f89770bae1bd437e86630d6a1a140f08343114208bc17a8469099a31ac23e851b115633644b94311868633b4134c5d70dfa1a1418841e18006158c2e981e100de09a40b0c32102c20ca20f0c32703c2167460641e18ac6000c0f085d3158e0f5a193cced0bae1bcc35e85d303fe037c0f085a30b2a2284482832684d3282c1d0882081f330644f040df8ac6000c5b481e10ba607fc676830505de08cc134834300be0d44062807101be0ddc450887b178e1bd437986fd0d6a1af43428363045e0f440a783951992119c24a849901f2106413740f983c60ccc6018d4701f230f437186230c5e32642748dae86ef07fc2a385bf172d037e2b1800316d2017c03880df07a108be44c855f13f1037e06f84190ac60e842e981ff1076000c5b4805f00e20d4c1778ced117208bc57a8bcc845f33b4664847914e2286c2eb86f51142226444788ab0d6a2bca06fc5d303fe20ec2b18b6900be0d4c67685a315ea037c628822f18d2106c11842698ba60bbc2b1800316d207846768a7306522b1c0b081410bae0f5413486f30d7a332448288a084d307fc2a385a30a162bd454041e18ac6000c5b485d303fe118c0f0805f06ee165431980c30c6a09a43af463592ee117467683c7078a23bc08685d70dea1bdc450826f0d6a351c41885ec86ef174c2b18b6908c6078402f82690a8d0c4616782f586c221ea134c2c506ed07862b1846316d2000c2e981e10a92282c2ca87bf065107862e981ff04d2158c22e85d303fe1aec1ca846300062da419481330282030c2ca85470b7e33b42eb86f30d7a12ec41d88b91142296c4188c688007158c2e9800308b6164c1d18b690a8a128431a40038006158c2e9830505ea128435f85c106360c4418b8b1b09ce07b40f98b2b00fe03dc38e8b9d079a0c4459f80d7062e2dfc18d8b1b03c20c141d082cb10422e8c21582b90cbe1c4c0a8804516091c765bf8b1b03c21c742a2859f11b221ea38ecb3f16360f1c5598713174a2e2a35fc4a105ea000c2b186bf0c6a2aec2e98bfe8d7f0bd412c80030ac6174c2318abb018607dc51f4679872a150c23386be89872bd432442f580062aec27381f705e9000e2b185d30942000c22d859307462da431a85448007000c67684a10ac6174c29683310bae1bcc37e86bd0d0a130c2c681ff0b462e8c12c871d0b860bbc18d83170cf22c6c5bf82a500aa0ae4570807d1125130e67685d70de61af425083310006158c261871d04d30bbc134489396fe2e845ce84290b462e8c16781e510f6035c1b2471d8e3a1dce16583cc8e3b174c31a85c508ce2e745d085450b460e5467b8aaf09d22cfa31ac53b0799130e250833100062e745d085d30986151c49a85950ede0bbc2748b3f0ee60c7c0f4871c89872d845d085d30b7e17042848635064a13c40fa8b2b15fa051c5cc84c314e203ec25587e116a22c14089826711252f361188c6880bf0d4467a40038ac6118c22e8ced0942174c19885d70de61af400185070b1a1d6c0ff857700be15143258b8b19e62f342e189fb17e92f3655985d30a8a0e540e98259060a17142338bcd165633dc18e877316362cfc3898cf981ee2e9267bcced0ba60c8c0998499114133ce17781a106a60d02001c4a106622e842b1846319e633dc520846308ba0ebc2e9852d0a8e1d7c5b085950b3e0f1c35d80c316e62acc3398b9903a60344157842f000533de2e08a410ba60c8419281f51a2d33ce2e98cf304b2225467ac353018533ce1778321064a0d446614cf1993e0f4235fc6bf114133be438855f132533b62e588a1941e157c4504ceb88e233a663c848e99ab142c66a4cdf89be139c66ec1f3098133562df8509191d2ffe198832303ee04125bcc41d0976023c23b489585de2de41a0473384061cca2b1cbff0ac62252659c78b023e05ea628c35315ea0082616c1f1196522562ae88aa906320c444a4aa78ba60c6c5534c2384621a725f1c67d09192e5e25d84bd046630b25b4c59307461522517c4d1145d1f4e21d87d294b307e406149b9898a26e2517c11114b2147457645138bba144a4e3c5dd0d65144e1748512935f170c688882093570ac432d497d823a19f2150c5850541255661683590ee607e40c184bd00de11da4a7c4d5129d24162e984670b7e170c3af8329072a04cc24c42bf8ba60afc1608c62891304942444823823a00aa3e3c4cf099a271a23fc5d9145d0c062348115060211fa3dfc14101850c2e336830a866f0cdc482891510461efc4be4337920a24544d5895512fa2f0c3dd86f503fa081c33887c7066e04845b449ab922a24142e685a512aa26ec4d7897d17861eec26686f503fa31a433886b30b020cdc46a89ab030e2c2604e81cc928b13640c38a4e856b096c15a4905961224145848c5112892e1e2cb8dbb0882337a584c955068a245256fcb090651086e26d821a936f15644db4add81662f8a56dcadf15ba10142018ada95bb))))) (q (q (q (ReplayFast.packedGroup 6 0x158c00180450936013c072877301ca158c001804500ee013c2ca8593093604cc17a83d50ebe282c2188071027e046c61680c28267158c0018045026605041d080e50936174c1eb806f10420c940b6848e826703942b18045000601dc186804e81cb158c001804500ee013c2c685950b26126c22e8463179e34fc1fd8cc301ca095c29c82cb06260bd40bf89c306fa31e2072c5630006011424d80e505ea1d7c218811b062103962b18003008a01dc027859308c6017c2ca849b1a7e037c5e7845d19da0f1c18d88ee809f126c2e9804f028207ac0728cd5064e0b4409940e58936174c07283170626060c0bf8a8700de046c218854481cb126c134404f89360c3c06f85a301ca013c1e640e589360c3c06f85a316d203941eb430f8ba60964134ccd50a8d01de2b18003008a126c03b859b061e050413483cc861f158c001804500ee166c186c5930b2a126c061807107ad0bd624d806f07a509a61d082cb0ee2170c1868820826715141d0837680ef01142b180030936174c0998563008a000c03b825709360e84674413399aa1512027c25704b20e841d1853b18f22bd436480e506ee091c02740778ba6151c60685bf06520c3409f8430808b01142c9813309ce07e403b41fb989e0f42099c5630006011467685950b26174c03b8343026607ec17a82570a720c5c18781eb03e214fc1e683d1090a327c2eb81c904d10c3e06185c5138601b41e842f583f6000c022859500ee0d0c67683310ebe29b4285850903ea051c1ac8019094a0bd20fdc5d30ac6000c02285930b2a01dc1a18ced06620e84165853703f624cc6618325135e0bd62eb82698dfa21ec187870a83f70bbc3b7413380ee158c001804519da16542c983310ba60c14227845d08c62f3c06f8cc303a607c452781fb14da14e418b85c502660f2c24285c908a61f844e5413387a6313c2474079993e108203bc5d3008a01dc12b8331112a01e2084c81b143901de0018ced0662174c190831f141604cc1ca85d711421bd437986630d7a27b424c40458662158c00185d3008a01dc2d1810903f209a42a285bf09b207e455d8c7109be22842218b6d19220c3c4b886cc84d30e8c2734109866201142e981090cf6151419185bf09e207dc42584de82130cc4084800319da01142e9853b17fe170c1728845091901de2e9845b1576137c273846f03ee200c2a283c5090d01162b183310006174c02280c1017e116c1d18b8705ea19ec2a7823306b20c8c0a3801901f62d9a022cced008a0d0c03b82690b450c762e487e080ef01142b18003066201dc18e825919da174c182845d08c6037c02f81d303d607c452781fb0a8a16fc246831b821a27745768ad10f8a31a428e8972862316fc245425d8b7e27d424641fb878e0f1438987e1163a2ad45c68b2d19f22d0203bc5d303fe151c60685bf0a160c9427881f5028e03ec03b85a318e22bd436d4077931a122a022c563000633b419885d30212095c0fd85a300ee19ec2a283230b7e141c28484f1112a25dc57e85d719221bd412e897118462bd40a1802b07a20114246425d93ea159203bc5d30ac6000c198810903f6168c167825719da0e8429d831101622ac41bb832700ee0974152804f0636043419182e51b2d0c6e67685d70de61af41ca8003026613c418d8aa7149e19e423387e1093233bc1038c7c86ef270c4b1432787ae011424743118ba6158c198810903f60e8429d82590b4633b40728af50d920414123832305ca2084422804e83f70cc4084825704b2158c0018ced0ba6113c22e80df03f619ec2a283230b7e14242788143149e00ac68885d70df61b3c187845309e507ee2b183310212095c00183a1078a2fd40f0c489091d04262e98c628007000c26c852d060a33b42eb88a102121bd437986fb045e1ad435e86cf0e4611a42668aa11806125c51184ec837733b4227845d04de272a084c8a114fa08ba06fc45b08c6030a001c109064e000c2c683108007158c19381bb0a2608cc17a8563000633b42eb86fd0d0a1bd435a80df02120c74189834300be01c4450887b045e0d8c6e68aa08377037c084831d06260c5c12b82590ac6000c2e981fb0a0e2e1c2c685450f16150c5e481e1037601bc65941fb864e042406f82590ac607ec05f82f504660d620fdc3270ac6000c06f8109062609642e981fb14810c4618885a2864f000c2b180df02120c74189825704b2174c22e845b08c6017c52085070b1a15dc4aa83c50a8907ee57883768213000c0fd80df04ae096467685d30bae1bd435a8109097212542838b870b1a378414485a3059e2bd41938787114208bc23c8d470bba333a289c977098733b42eb86f50d6a228411784cd18d6300c28d8cc088f333b42eb86f50d6a228443d8479180631a4101851b109d0c9e0a08326897304240fd80df04ae09642e984950b1a15dc53d8288892b042452080de88f331f443d410983f6037c12c85630006174c177810908f2141c2c6875b0a8a150c25c834088f308cc1a082f50342030c038847905960f4223cc4c30b45042617781fb01be158c2e98479092a141c2c6854503c2150c0848340892b08cc20c447985de33b42eb86f50d861ad41a08187114208bc63989d915e628721bbc0ef00410bd62c983a3089903be3c580c315ea03ba0fdc56308ba000c22d80df04b2118c06181410ba6) (q (ReplayFast.packedGroup 6 0x12e424c811980062c2c2eb86fd0d0a0b3c295823502321dac1ac43d580ee12e4626801901420aac11a878707a912e613282f50006060c24cc25b16d103e6634851b01f1125660c851d13c106860d08495097e170c3b144958342130217ac003126201dc24a8c4d092e0bd42eb86fd0d0a0d8c1a18119184212621b1c02700322b9413b819d01850bd600189310bae1bf4342811905ea126410183630f7620942ac886e8933134438f8990892f1b5424ac325098512265d18b7317162acc15982d888f308cc25f443184b630341a043fb8ec620ca19fc35516c22dfc5d1853110490b46001847f18e90b261e2837c84d331ac48442578aa21f5a099c13304d205640bf41338266095a11fc4cd131501e611882d104061fca03bc079047e30fc16489e704de00844bb8077000624a217ac003127a156443542c9847e01e4132845d0a561fc45908524847f01dc0c1423185ea05b62a8855f10ed01e603b826503060464268807908ba08c203cc11913ce000c585892900f222cc0b64231884214ac0b0c04b02c101de03b80210daa0b241188977047e25842af84cf111d0b2603b802100ee0b24132845d084230bc3f88c91141a1b540018c4307a22fec697835508fe0cbc6338c471472091c03887a885931b54164419581be06542db89fa866b133c266891685930b24266822e862f000c19f42c980ee008436a847f05920c5c21883fb066a16ac23c42c98b9a25dc6348bc30dea0b24359857b11f9079621b81e488ff000c3e1855f10f611f41a2886a88fb21bc2af897288f30c9418b84310afe31a21fdc00310ca157c48140778daa01dc1fd84790abe1344400447989a21faa1fdc3fb0abe11e400184d110150fee1fd882b09a21fca1fdc00309a21fb203bc26507f611f421885cd00ee157c40085a70e3e2dd408688e313de1eb203bc07710b911f62bf8583062e229c23cc239033d10c600188bf0abe21621fdc325047d059622e8c911a7e059211fc00318d2173411f886a875b0b9c08a8389198d08fe001823f13ad0cfe435855f12750c962ec8bd308fd0c5e00189390abe21a2132c31704c90c862c2875480f3175c03c86f48637135408a8482862f1b542b1430f8832281c26f823285c70b8c2d4430d833e21aa171c5ad08f90b264cf822794c225ca0e8c04b009a0742111c78b03a106a605e810482db1764519416597f60f3209fc4a107ad04663fc855910a5042e00c852b0e5214942df85b917c501e62ec869d13a2295202dc11d0919000e001805b02da01e429287290b7e16e44be848c80f3000c65c830f021605b411a805b035e000c18b807909420cc408c8021189a1d74121802701e228140cb88630646137c59582c506a62e645d08c7f03be037c57080091739046646885d70dea198c2508331149205942188c4d004e281426f8ba111d20cfc3f0410b80b60c5c5068003197205b411a805b061e000c18b80790ffe06a46268027140a04fc08c810b032e31fc0e7410b91a2175c37a8663107605946348d290216061c50b857d187106a64688165004211e20b2c30d099a133c2ac888480b70c3c001805b02ca14942df85b903520c9424641a98ffe0b220b2c05b061e128418d405b862e000c02d806f89360c8202dc30f00060c5c02d816d00de03046bb80bf0ffe14942df85b90a0605940d48c4d027e042c59183288353116c17182270b4605c644e83d080df0c3c001831700b605b422d85250a060fec037824307a20b8c44e85a282db14ac001405b862e000c02d8c4d027e009c18780790ffe149465c85bf0b72088c1fc8165021635fc1948a2103e205b457a8bbf00bd05b60f881a9185212ea0b2c17102da2fc202dc003062e0c3c24484950ffe149429585bf0b72140c534805b17e20eb40b283d108c6017c6bf8328892b000c18b80790f0e0c3c65c852b12ee08d446885d718d21bd446b86630e9631844ac87fc891717744b34489861e000c18b87ff11a201e42928cb90a5616fc2dc850314d22a5c02d83d108c6122402f8ba889131e1c23cc9770863279c63443fb844604fc5eb43d5905e275c2be8a010d5221521acc9910e96207a0b0c09f189230ca03cc1610a4a16e42df845d0daa1ffc1648359094201e41eb43598e7630fc19241618a4a16e42df8cb908ba14ac36a87ff06b20f5c1e685e902c2089c21082a90b46112451043598a4a117429586d506b2088c0bc83d38f2a0e8e1e7841886b31494282850308ba1b5409f816300561e5402583cf08350c9607d8127009a14aa191c4f504650c8639485250b7e141464742238b8216e4111431b866208540958b05167e1e642ac879284470c941118322862f0c3c13243138e521cec292850518f10c462308459018509962ab82648447088c54f430f8daa000a186c4cd099e27220dec5810379000e001818284b3050c2eb86fb0d9e0c3412c89cf09e50c3616884f285eb26742ac887485a315442af87f5040621da165c5510abe160444541838282060a139c26904ae20a463542698aa2157c0998159111509663d285590fc5095e44d85591411060e4558559145505fe4ed85591111050e41485510abe133c44541418aa2157c45741338aa220d2072c8a5135a22944db887c80ef15ec42f4071955609cc5a6404f8ba60c841918259028636a2022c7a9115628bc3fc400380ee) (ReplayFast.packedGroup 6 0x1614269838305c506562bf8780832313144134185857a0afa072c0e50aa506060758cac804f009c50241718bba132a0a2c5d91a09050e2ed8314806700cc1c8413f8bb22a62099c0d51519042e0ed8b4a81ff177411440f989a2148203ccc67028901de03b82030f7901de40c82070f2d01c6262884880df1314268884280db13342678884808b0aa46a6402d821a34ba004c5cb0b9a24aa000c265001200b461f8001064a01b4038804480db00041328009005a30fc22e806d064a04ca016c00100120994016806f00e30594648849b08420f3c678406f800201dc016800904ca01c4626806f0a56006415187290b4636e4621817080e30c94000804580da04ca016c5a100e2099422e846300060cac0228789000229bc004807705260ebc117807900de090c10a879318862cd456a8a7716622ce401d802c80f325dc0a1806d046211fc03c870c80e301dc0018045000208d4585800904f601c40858b67021a2bb2038c26508ba0004036832504e501162d0800300022c2c132846308ba113c004807705563024295848f09360962016c2af06f5000603b80010daa14b4001832b00e200b423f835501f100b603880770daa0114001802d0002096c2ce8c590fe20cac00e8097008e0c8c3398adb111d01c60228077000201c2022c009005a01dc00080030656099436a852d008a11fc1aa80f9000601dc0008265001200b4022835506561b5423f8b4d075e2e0c0ca8b5704ce094c28f8b76808b01142c9859515d2025c048827b018612944e183a1091a1c540fd40458b46096c5b481bb15e900b603b800100060cac36a852d005a11fc1aa804500e203e62ce8b7d05262dbc12d874701b22d5c10e82af030901c615185a2808b01140018077000200b41aa86d508fe0cac5a68b7d0a5a16741498b6f04b61d1c06c827116ae08740c04045800601dc000802d06aa002413286d508fe0cac5a685a305c2011407c816509362ddc621851f00e222aa07cc00300ee000401683550656099436a847f16fa2e0c21585a305c214b424c819501422bd45ab8ad903a60adc133821f00fa0334126404585be03fa016c077027e0a8c09f859d00ee04fc16f800104ca000c0bf802d19220c3c07c402d800201dc0018009027e0b8419582650daa06542a486bb126209ec01689c30232310c3cf8044805b0ebc016832709360f2410a879f0f262cec59e8a7714222ce209fc0010012099436a800304b604fc62c800306560c9c023849b0ce6064209fc00300ee00042d1825b00120cac13286d505561c9c13d81d1027e270c17b8cc9023233c20e8c003064e126c0c8c931008905fe2e185bd1b663032000c2650012000c000825d0b36096c4c684e50a8d00062d0800081ff006c1484001800603fc03b835504ca1b5423f832b0a5a0ebc000817e830b09ac5fc400196de0a4c62c825b008e19cc000417f800603fc03b835504ca1b5423f832b16de117429683af169a09c40bf4181855e2fe20bfcb6f05260aac12d80db000300045ab40ff84ca116c231800900ee1b540bf81d10b36168412e82ab04ee09ec04b80ff01bd05fe03b82650012000c19585a108b6118c36a825b04ee09ec0c08a710492011c02688db0ce605fa0c0c46308ba096c22d82ab0e4e1cdc05080db1a5e00640bfc4df02fe1e4c10a8149063a2d020bfc49b0302061209fc9c30232049c5b341198936121a07fc4a513860e841be867b07350026004826502321b4c03b40f98466325c1fd406d859605fc2be88a70ab2289a004c077027e046462680270006002406080bf06b61d7400c886301fd00260018077023203e4036813f189a08340138a0507fa03c419581af06aa09b416f8af503a60644168823518da07340f68009104a1564186400996fa2dec5c08b2900122b62168c52b027d09b664485a2845f000c1aa8559104a2d5c1358b6e841b009c00c819705ee2b9405c85991066168c0f582a5039904fe0c1806d8daa01b42ce820c80db08342ca859300ee03e408c826500da08bc077c31710f6298423e406d81de030c04882ab18b201b409f422f8006064c49885d70dea1ad411783410a960e845628097184a0aaa117ca7f021a08bc55088a0841b000c07c832b0232099424c80770b4614b4132800315ea074c0ca85490d7606ec23f835505a22df45bd8b5717060f2415b8aab01a609b20ddc193054a10c455781cc832b000c12d40f98b3601dc07c86d900ee03e43ae800304ca0464626845b0daa097c231852b046a0654001832b04ca0cfc1e5867306190656013801906c6065c62581eb054e073207cc1830b4201dc132811906b2165407c819509b206ea07cc26508c6116c03b811906b2165406188b905ea0834001835508fe0c94195831716ee173407c420d80060cac0c98225037609241538047009a072410681e9094226943f042f580060cac03b825b0e4e09941ac852d05260ebc17a847f06aa0b445b78b57079600060008aaa85eb23e4132846308b616540618003065604640c981bb05ea2d3c59284ab11450d66001832b06b1074662c8c2503a202e41d343598526000c12d898d0a920f1c24442f5917220ec0018931092a31a208cc07704ca046423182e1016a02cc2d184970b31046617a83d504ca0d6425c811908b6307420c43d580060bd424c826486b3000c13282f507aa))) (q (ReplayFast.packedGroup 6 0x315417488ad059e0ce414d818703fa2c220d6c4cd12c901b638c8003000201b41328b1100ca02741f78007047e06b420e406d8002000c181833506fa1f1c1cc827f046a08342d886d700da0d14330826b06150df6181855f00d90c0e001871900ca05040a642438482090c1be420d899a083214cc177042906fe14c81bf0c7618f431f8c0f0d060c0c14b836489730cc425c45638bba155e2f28677195d154e09681410f85153e1b5840718822be4044454b887a29622a2c4a709bd150e09289c2840323cc454823911e904460888201149914fe16a8239196232544a0453b8486090401545398406215a1dcc3b90a4a140c280866907a10ee665c86ba82ab05543bc438380b20204216861480b7000400185070eb616341c181ff0a8a08ac1b9805b028215da02dc46f1a22016c01543838006157c2dd85bd0b8e14e408683830ade0ee46cb43838002000c0a083828a7316ec246453780420a32299c5770ba60e0a148c291141d0a3e1238cb900420a3a297c23501fd0a8e151824688af0ec422b44338d0e1c5a008c6210d22124c219801114b914b612987d312a514865298c70897316ec25c451d96b610cc5b145138b7e1ee44e1409f813e012c295450b879e1cfc20c430184720c0210dc5db04351426023816315cd13b618884208577174c15d44e7899a27fa272c4cd112d135e1ec8a1489a702f40a344cb977625721eacbf707a9130e2668a02897316fc2e1876e874313c41d0827285e7344425241e185e6078224cc4cd131d125e5f7841e82db11c40b6445f80be0d8a18bc317146909ce2378272866f133c4f4419189a20642193c4cd11cd0aee40980fb175509962668326849b001c010416d8c3a0fb412641418002050413f851102da06b622e855d066d05b607c8dd902830004288814108ba09940724141800203e40d681410b1a02e430e85a30fe22ac41ad816c835b000407c81410a0e16342d18de115620aec63d8c17035a07321fdc7f102da0eb61f68418864f13144c440079a4e16fc00342b788be30ba14ec125174d09a64e18a2883130a1c015400787de37843b281a1000d05b61438862828704946974119893633ac08c40f982da000407c81890b1a141c13f8de1092e11742d18931059e09a415b8071053a050c1fd429d8ada1b7411e86670cae0a7215bc3ad056a0adc23e88bd064e22ea23ec583047a2f4215bc47d0b061fea134c001031216340b6827f01f2141c6f0881704d2126415b856c8933050c4664269856a22dc2c18268892f000407c85071bc215742d2891511aa01c42b641898abe154400080f9031212644338143143d06262a8855d137d05b60c4855d0a220cdc00080f908ba05b42c685070b46378416784970e6a050c4b744978286266a0b6c0f90aba144419b8001092e06242a8816d093225d43378a1e89330fbc6484497831215742888337000203e42a8845d10a616342d182cf103e1cd440a418981f215442ae8511066e203c000845d092e0fbc0c4893d0b1a168c49882cf0e590626480890b0312275448444978abe1544000875b10cd125613f8000875b13441d6448987de11bc6858d2503e62c321d6c4c5101103e6016823501f2067c49040f9805a08d42c084cf13ad00b61cc83ad13c20eb41cc8495005a03e41bcc5db143903e62448158805b12541cc83ad005a0004244815906f2253c4fc83ad073220a4244826d04fe080c47b86cd19fa251407c437987320eb4427402d87320eb441484891032264c0ac86a90bb60de44c5802d132d12260018488892b0eb41cc8a0e89131254000839909120e641d68009092e175c37e86850f86308224bc80b14c2204224ac399075a267a244c27f061d0eb600183ac88ff141c4b143ad8abe223c000855d0ff20e6443585cd05ce0eb444c818311060e0c531846f02321ea21fdc8f111d620141fd894f160e239a23ecc6b100d0eb626b858107590646267819085e711c4243404f85e6013a0f2c2b903c910c61d985f0860313541804033878200ca1fec1d517cd0fee462880516ea1eba1eac1e7149d0ee617382e910c90ede3b184e6876b0fcc11941c188de34bc0e08272874307dc527439b95be0d021ccca6700010e463cf8bfd0e4d0e0e2c6875b04b62f7c2a4437d97ae332a1acc0bf07f10a762ef829c867f26144d183db13310116025804481771d3c05d4327840626e210dc20304350c9665c8000863b0c442d1431787322712157c01b013d04be157812e861f26841874315895e104423589ea85ef081c17b430f93c2161447b42f78f82080440e42f5817a0a2a171c9c113520f6c4d942a985521e6a170cccd08310b4623b84bc8597066c23a83f509810afe2dd85b906f90af653283c3076e2b2a15bc5db13350ad62ed8936855f0abc4fb8383070e277a157c385070e2732154c2030f810a4626d8a1c84e3137c1384273909612f2138c267174109b62ee897284cf289426d8a1884a7094c1de83c1159909962c682b50eb5096612c8a9084bb09742988533172909765ad852f16c909665ad83b916bd094e5d783c3158509366b2837c848b338c4da422984522e2a118c20110ad08be5ca853316c908a655983b5172108260cd8208843f2a74548406580ca149422e852b0a0a1fc46ec8244841b133c4ab41fb84f631e20cac5d9032907465f682328377) (q (ReplayFast.packedGroup 6 0x2a42028c0510016126c3ee405196b200cc5af847b0016021c1d7814716b60da40a78151152200d4028877882a3126c0628700829f2d640a38b5b09360314204840d0806102c56b8be10092302459881af038a2c9c0a78c431521053e0ea800b0ef217ec31684e916c6320c58a8491142a1a3a0a3c49b075e2d64242847b001603141e48a9101a600d43bc85fb0bfa1814316868b0d62051c206840315ae2d745f0804918122f7c1b986bb079e2cc40d781c5023a129c23f8b27149e32f40ea8302828f002c3e883930e0a00042a88b650b1a1f3a043cb5900662d7c23d800b018a021c5ad860d17de2a445ae83bf006a1de4201836b00a1021e5ac803316be11ec06283b106d2128c090815d02d605bc6048b1516622a4456b803502aa1034028cbb50bf900ce06280510066021c652892716c6342c5b086a71b420912043c08716c1041e5ad83c71521021e01984850936051c0838d0a80672d64028847b0016031421c846516c21a9c24d83c515220ee45ad836900662d240a78c450cd20954043804d090a002c06283a1162a124c5b18abb16ae0c7c2ea867d19420d8c3da414f96c21a9c548800b08f62d6402880c5087211941e28b5b06d200cc5a4804d077232aa0a3c00b09be1f845b1410799ba3332071c139164d01a6308863880a310040288b6102d601a459840878fb2095c3ed406988f61a9c5488b590782033c03480350016019c2fe868b137a0e345ad8367195101a601a800b075e0f140338b5b0bfa1a2c4de405188ba2a3c548800b16b2168433983c10f41002e0058b608027167c5aa400b80d22cc40a7821501c62a4400583c116b1002e04381af00d22cc40098b5f00a2041c00584971821002e5b2805115ae038c54880c700a601f40098b5f00d22cc40a7854904ba21fc339800b16ae07940c08b62820f014456b80e3152200bc063801316be01a4598859f087e2d5437c8275080232fa043c05115ae038c548802f00262d7c0348b31018a0ebc1e2845b010e167c3198b550ce62d5c158837b0526041614a828f1691021e5ac8b5b075e06bc0288ad701c62a4401780c716ca1504349869b0c121814043874905260a3c3cf40e380262d7c0a785f716c101460348b3100a2071c57f80e31522054c58a8b6100262bdc5af40e380262d7c0a78dbd01170f2c5b0405180d22cc40a780c5042630ec54880691662053c0f48b1502a6334c57f401380d22cc40a78215002601a4598814f018a071c57f80511522054c1618b1480a330ec009c01316b1011e2788b14807303343f780888027053c0628013075e0efc03d8a9080272b5c00980691662041420680cd00720a4c3f78cd6807301a45988105081a033401c81af0fde23ea01cc14f00d20844598401380262a445aa8ad7007200ee206860b0d421abc30c808b180a0a4c5a48b65044a162c163828b16ba15a4083403996aa2a442ff827480272b5c206803b028e00640238b490a3e038c0a88b550e4e022c01c860b002601420a8c15116b60f245b040e3829e038a0a8c40d007601a4598839506d21e3c1c78b6104ba1a243b4869116c62bac24981498e562c520a3c14f028d0416215842916ca1da45b14069829e03140348a91020a2c540a8870115fd051e0628c42820b01a4548814f018a04145b0412b818a041665d8c8116c6038c1e5834481c7031403d406983fa053c031815718de2bfc5b080fb01c62d8c08280690292051c15d80bf07560f141a24069820a018c0fe8b6101c62d8c0ab8aff18de03ec067814f16b606a459381ad00d204ac23d8a4f16b2368401a8369024e2eec0248ad70366153c307840d16ba10046228b5e80d307d41a080fb00c62d646d081490ea227ec2508b2716c607f40e6847b03ea02f45ad806306be00d40fa80bf019e018c11282d10bfa01a413182a515610b460148b570d1626f420083f71ae62d743268b54835b018c0fe81ac8353018c0fe830b18dd041603181fd01c62d8c63780cf029e16f42e0810515ae00bc168831905de0bc45ac837d0a3a06a4193802f16c6076c06781b30a9e2d745ab802f00a601f41448b0f05262d9404382b918a50df62788b270366153c5ae83cf161e151a168c06303fa055c57f8c9d18dd041603181fd01c6055c57f8c6f029e041463381ef03ea02f40248b6305de0bc4168835f96ae0a2415282a716aa098c1af887309b621c2082c5c10b7a04121a2c4e916bd0cd62748b628607063407b8b14829b02bc5934105829e041463740ed99262cc2071cb31029a2a42062ca8501da2d7c05a80b101662d8c21484e91662038c53580e915222b5c5aa8335060603b45af80c50dd609d219ac0b1016602d40768b5f16c613a45988a6b066a2b5a19cc4db07bd0cd62068b5884eb09d43a4432789e22c9a185c14f09e10c0e0768b5f077a2d6214dc1d503ae2c9c5518b1484df058c58a426b885e0f82076c0ed04cb166c5b241d983b607645b18a8916ad05360a78c6f02ae320c57f40ed829a03ac59881db01c22b5c0738a91086e03b45aa8b5900a62af42ff8ce0835b053c63781570de22bfa0a6ca8516c501b60d6814d000201b41328498835b1c640368293029a008400081ac829b09ac65c814c84d727c413783ef0eb609ac2aa8c1a84d713344fe426589ce14fc272423f8e42073a036c32700da130a106cc650cc2) (ReplayFast.packedGroup 6 0x1c1c15c834d16ca15d40c784a707fd03de5af80f116b611041e780bd018a2f04436406982be07a40a58069191903c60058b59018e2a443bc86050d6217fc069805300822b5c5b080f1162a1cac07b81e900322c9c03f810703be2d8c2218c92820f109c5ac80c50c2a0ab4061844516ca0acc22b8b55080235c2078c42716c203340058b59018e2a443bc85fb0c4217fc0698053018a29745b1864117622c9c156807f03ba1852066c00f15fe03c40798148818f010456b8b6102ea327a020c00f16c22bfc0208b27036a0354063807d82ea17da020cb5916c2003c57f800b01ee2c54079877716c6010403e8b5b0a3a2974249862b0d360ecc65a407d959e2d82020cb6101ee2c543bb8b6303c6003c57f80f300aa01f45ac803f001603145af80d5019a06bc083842916b611045f783a7075e0f241568c370081041e1d88427020b297424981038c561a6c65a40f782061caa076c00f15fe07a40f7814d166103565b080d516be03340078aff006e020c0768b5b07922fbc5ae84050112181c34380f681f70cd459840f787922fbc5ae8b5f00162d6420d8717094e137c5b184e909b62cc40ba87ca81db2d7c0078aff006e109c5ac840d076200e206acb5f00162a445548b58818f003c57f8b27036a2a440058b5915522d7c5b08acf16b636841b486390bf61a441dd8264814b031410c4047801e2bfc0db803700162c5407980470c3e045c23d8b6107961272023c00f15fe182c02340a1801e2bfc55b86230c12011e39e840716b100ce20083d9082e03dc5ac8ad70c16182403e80c90c4a011c593864b0065011e0078aff089e002c07a83fd148604e458a81630bed00ce01981f3096e2f72019cb5b00b2003c57f800b018a2d8c28e81db008e184c54182ad162a07bc5f440178872031400b80fb1521005e0768b5b0872003c57f800b018a018c08285fb0c021a443238033035e06dc56b80a1002e029400e84b71b420fe45b18011162a09fc5e24033801603145ac854116ca167c0ec80d516aa2fa40638032820b033c0078aff0062018c005810681db003c57f800b020a2a4401880cf01da19142ff81079b42019a076cb5b020a2a44067800f15fe00c459381b10872113c1ec800b018a11941d78067015e2d642fd8a430d2218840768139196a2c540fb851c820b10e406280fb8796119207bc00f15fe100420b873d15ad03b6062843901da2f045aa40ed83aa03145f4800b018e0b145ab40d580160b041668b5516ae031e06a8c84808f124c023807b892609bc5b04073879205d403d4069830a000c33987a68077111c6ed403383e22d5a009c639018e32fa007c00f00262b5c01981af16b2051c1d7800b006a2d6c1b48b610d4e2a4431c86e70bf60a4c3488d5116ca167c0828b54806b0f145b040138066003c0098b59028e1d840e381c505262cc42d08b2703aa166c5aa807f16ca035415982d90862041a019c013001e03140198417181100ce007803315221a9c5b04033828e003c5ac8033007600d40a38063001e004c22e83b914e100ee0a38063001e004c339879f08ba0ee4151403380c600cc01d8a5f0f3d00ee0078b59028e00cc52f8035875e2b5c5a4851f08ba00b42b3401396b2051c1d78033018a2d7400980fb00e62a445b0815d006a04a4024804d00762b5a01acb59018a004c0398a91006a2d740a383af001606bc0348ad70c72031c2038cbe80d3004c5b080fb02ba32045b18b5d001e051c1e28b5b085a03140398a9116b2002c0e381c516622c9c25f80cf09560b743d1825d0b3e19ca009cb1516ba004c5b0403b96921e7c28f874c80272d640078147075e002c35383c515222d6c216801300d201843ce8ad70d2e19cc3cf862700763122009c00f028e0f145ad842d0d4e2a4402a808116b20ebc2498b63087a004c0d780ed01c710f401a8b5b00aa002c06280cf03ae082c12882dd0bf60974316864f15120ab45ab80c3068e07cc0c58b268027003c0a383c516b610b45ac86a7152200d404083af018a01042fd8691073a09745448b5701c62cc4099801281c705ac27140419522002c03586390ce61e7c6248ad680770714071400f96c22d7c0a383af001603140a7816b02de05745988a91162a014c0a98b5b16b21de42fd86030bfe1a1c2f784e916c603dc593807f00822d54339803b001e2b5c5ab804905b6292c5b240f7888e19040f9839716b9010600587790bfa1a2c2fd8621006a2d6c0eb805301ae0314523807f01ee04e437685d102aa042c3278b63085610945b28b5d14962ae41b98b57060e055c2f5821d0056013408f8b4902a201020abc36d06de1c3a0aac00b0ef217ec31086ed006a0314156815516ae13a45b1844714b10556062834b041606bc0d98ad7054a30d20a9c14f02de0e541e8814682a30314200840d18122b5a0a7c033094101d60b78074828f1cc4019c03316c1021e22485a280a31f343e885510f9d00ce0198b5f08f603142428b59010e126c0288401028e1c045484147828e002c06980350ef217f4302868b0d6226f41c6839316b60d9c1b58b5d079e1c1428f8b6516922ae429e867c810f053c2008086829f00cc5af8b59028e11ec005815102de053a0a8c03316be2d640a3847b0016031403a814f952200d43bc85fd0d1626f41c68b5b06d62fbc5ae4147818a0ec41df8b5b0c1a)))) (q (q (ReplayFast.packedGroup 6 0x69c00c8d5516c100160208011166207b4062800480832d6c0098b5d06e210b458a8017006a0e7c01886230d3e0f8427d8ca300c20ebc00f800f15fe03cc02c8081018a291c5b285350ad612b45a4803d0bd6088402084a9164d010602c801316ba02040078aff01e60dc401e85eb00222cc40f680c5042e003c57f803d0c12004459881af03862b5c11b808c807f0cf45d64031962a003c57f800b006100d60078aff00161a5c3138031827604e43c18305164e0d745ab401f962a2d6c0098b5d001e2bfc0058a910062007c6d0803500c1007e5488017162a2d6c0088b3109262d8c0f6801f199a096200fc00f15fe00c40098b5d16b610b4005801f16be034c375806680771de40698040803f004458f8b30802f003c57f8b1501e6004c5ae8b5b085a0044598800b002e2d7c5ac840715ae007c6d08105163e2d8a01ac6970d36189c30288811505007e0088b3100862fac5b0401780262d742018b588023005c1a2801703b6004c5ae800f15fe002c5ac803f00222d8400f83af07960f145488b5b019e019c2ff8382803f007c23d8730803f003c57f8b59007e005c0098b5d001600d459380f5036212ac00f8116806b2d640098b5d001e2bfc005803503de247458a80f300762b5c022800f15fe03cc02a84010022004c5ae8b5906d6005c21781db0102002c37286130d3e0ce2022c0cf043d00d600b8013001e011401a8d2f091a16fc2cd85790002099a022cb5915220f04022403596c22d640098b5d001600d422c8a9d15ae101c02381630f9100d600980c508ca2a7420f401f8d32007a008c0c500a60044548808b006a1c945ad4035802e124c03d806b16c10046055800f15fe2d6401f801316ba005c217800b00c60ebc03385fb006a00445ad406396b20f040318b61055a003c5ac801703fa03140348b5b087632a4061807f02f6257424f40698016003c57f803f0156019c2fd801316ba10bc1ca801185ba004458a806916aa167c12e407f80262d740f7817d01d9014e0558b5900a62a4403f83c1136101fe0078aff16b200fc0098b5d002e10bc00583af00ce17ec3488cb5006a2d6a029c053162a01a45aa82ad16b2004c5ae800f15fe167c5b282b916ae07d436f8b5b16c2294456b84070e7a33942a04069818a0ac41598b5718be2d92029c01316ba2d640078aff002e2adc0298a9101422b5c54e800f15fe03cc0098b5d085e002c1d783c7020a2d6a029c6270c0202ac5ac800b04a101160098b5d002e10bc0078aff001603140298031019e019c2fd86910d0e237415680c3087e10ec5b28b5b06e201841ce84db0b120f8a01dc4070a99005e5b0803b16c6005c5ad83b316b100ee5b1803b008a0324067821f15ad0116034843d00262d7400b8b5b085a0dc401d8b59008a190c31185fd001e2bfc01f80590102002c062806715220a6c30982ad00fe2c5407981370186152c0f98b57164e0d2c62b407f83ee36a2034c01316ba005c5ad842d06e200ec5ac80450d5a2d7c06b82d2808b1a7c0098b5d018a01145af843d08ca10042a283de808b1a7c2a2871680770ebc0098b5d002e2d6c21680590102003c57f800b018a2d6401d843d07962a4406782dd04a209742fd81d90c9e0ab406181f303ee2c9c58a81b101c500ee00b8b5900262d745af840301ae0ebc5ad803b164e07cc22b86af0d5a1a5434f8b170e2e09742538c5c8077004c5ae8b5f01ae003c57f8a47007606c40ea80f5080600fc1b8805901021abc35686950d1a00543178061162e0e3c17584f9031a11b42e7851b09d61ba201dc01316ba100c22b401780262d74007800b16b2005c5af80d700760ebc1e48a910ef2010630286b105a500ee22383a506ea003c019c48d0939005e22383c5074a329c24e4013801e2bfc5b08041166200ec56b81b701aa2b3c01d8ad700822cc40078aff036e03545ac803f16c2002c00b840100662a446d080128077011420b8b5f00822cc419a806916b601045988b61001e2bfc5f7803b075e0f245938a910a8a02ba01dc1f3007501a60208b31008a105c5af840116b202dc593807f03aa024c06380a900d2031415680c303f22d5c15c82b116ca2d542ba82a5055e0a2a063c00f008202dc0e540938762109c02c8092816f01a405481f31bb502a6022841716be010407d4069808a105c5af80411662110c19a4045815201145af804116622d840078aff00d202dc5ad8bdf17de36b425383c9164e02bc54840b7816e2a4406d80a90082003c32081ca816f01145af842716b20da402c80a909b2010459880d7001e2bfc01f83d90016291c3bc82dd0bf61a443168aeb0b9e13ac3208b2700fe03d40ea81b1031a32642f3841108da0ba427e8c14815301045988045066a2d7a035c12b162901a65ac83af07622fbc5ad404580822cc45b08acf002d01060078aff16b200fc5b0800b00822b5c0348439082e304437c8b5b075e0f2c02c8a91016e0ab42cd8b65131a09742a084350f0a0b740548a9100161a5434d86150c0a03440358b55008a1e7a05bcb6100d210e40208ad7082e1be41d78c1116b62d640078aff001603145d880b7191a2d8c28e8b27162a124c07a810314b901a65ac8b61001603145af80c71522014c06987790bf618b406680f116b611041b983cf00d22c5407b80c317620e9c0e981eb16c62c9c61e8b570852) (q (ReplayFast.packedGroup 6 0x429582a709da0162019c5c1002209dc27f85030b7216fc11680010eba334451a83a900ba24941948267065600cc3b689c480c71704008808d068100460398653016a16fc11984bb00c610fc22480110006099c4e282bd1772127403a848c8023194c2958449087e02d406084ff0a0616e46bb83d10022321c0bc850880c716fc11984bb00e6194c05f83430b82018c21d8419189a168c167852b0a42065c00181911076269c04585f480c716fc25d8653016a1d74226845b08b200fc29584ad00c501ce2e084ff0b7216fc119875d19122a5c25d809315ea168c03c835100be0c7406f80e101ce0aac01f806380c6254c039409399120d4c03cc00104c201e2045c9e90afa28da031c241093a128c289808b03f6018a00dc00f003608cc1f2876309c1023e2ed8cb6811b065c6264033865600ca045c4711935018e645853a802b018c00a408180c6196a019c033146900c601885f90a4501fe512807d80fa04240008065114615642998a1e80fb000c07c8325143900ce4968033113d01ee65c802080f3099c5b58a3480e7091426f8bb700020b8a031c74100c61e442af8cb90efd019e2e182e50ce9018e000879080b701442af855d11050146028806700da016c55f814100c62b0437a8079118e01cc46440798282000403c897f120e11a4196827f128e18a428c851701fd01e6000858100e6361413f894880cf01440a0898700a22b0437986bd01f2016c028800100c6019c0348495116e23344ea89b91182061c0fe8c1f0f55019e2c0805b00a205642ee895080b7014455f81410002018c46589810b02133c13f8bdb12950146000806300a2016c033827f1175019e02d814101f20004033805100d22a5407c8141141a01e448c87b3040e26e203cc581056a31aa02dc00100a209fc02d8bc70dea198c07c800100ce0144034814100c601e40c389d511e101e603c8415014501e60928d110b862834577405b80b6018c475405b892a014602d896b00b624bc2ee80510b02133c2f286771779016e028858100b617740ac405b80a2019c07c8063099e2f1c37d86fd0d9e1a1402d87450e8628343d882071a2a1b3422884550abe309c1b284dd1355016e02884cf0b0203e40338a0d065e1edc03c8135148a31aa028c55100ce050407c8511141a01ec02d895b12360bb4028407b80b6274a033c1410abe019c443814100c62384000827f178e1bd435a81410abe01b403d869d0a36300c442407b8bba257a033c55f00da1604033807b00e62f1c37a848b0d3901ee44880670b0201b41c485a90bba25aa033c00100c6019c039827f10b501ce2e58c3115e5019e000806304fe239a031c06300060502031c06300ce160c149855100e6278c267807b0dea1bdc4e38975004213240348a1e80f72f1c509407380b6019a035c0b9062101a623782cb0ade3444562406780da3002031c00301f1018641682031309002e1aa800a80b30cac51a8adb111a00cc48f405585ee0aa2029c5e50e2219ac17e401b80360c8a025c443076901062cb8b32807715f46c7401f81be168a00ec49b0fd20c9424d801d0fca154402d87e6803b0c94001849b01f21f9200dc00f03a1006608a82fe80270bbc1cd400f801e007402a801300360bbc36d8019003a015400d800f00260bbc17a8059049a106420f845d0b42186c0258649143600ec170801e807716ec24e852d110500761f7805303420b82009c00f049a015403180130342107c10b809f00960102009c05500c6007400d8001001e09341f3823309b2325c36d85c10026091c0308add0075018e05980b1011e13b2030c84d0185004e36a80130a51016623784871a5e0164024812317aa128a02cc46f09020156007824d0d4608cc1f783e707d6325c55d8ae480a70fbc2ad81a1050e166c5bc8590803f348c3ba4013800229bc00f832b146a014c127801280a70004488893f1186203416a8203032a1c6a00fc0011162218443c85d90afe007a022c3f1115608e447b4041800200ee1958201008e2cba00cc4b70465003e007803b0082011404e809b003212d466f40478a72269a022c28100810066260827b08ed003e1f38041096e0fbc00c859d05be2bd40fc87631b8205fc195825b00020f3c002800f1469006600c83eb008212dc02282250a7600ac04d842104ee117423083110b36152c3b18dc102fe0392022c2ab0136010e13d802a803301041f583e7004a006455d8912808309fc11984bb08ea00ec04d8a93097e1944492403b8342107413b8310806f061c1a18dc0806b012407e81c5024d00ce12780048063027411f401f998a1fda00bca35025a1d4a008c449087e0f32007c531045d002e0968b36800b2d8400783af00222a44002801316ba002c1e28b5f00762d62007c005002e0e941ba800f00662d8200bcb5900222a44002801316ba002c21d844716be2d8c1df8779136217ec26d843280232d84002801116620314039400580222cc400281e916c2057c00880a5166100165ad80111662031458a801f000a124c5b18b6102ea138c0d78c9f00222cc456b807d01a9001600f8017001e2bfc58a80f300262d745ad8371085a01640088b31010200d403080310c461a7c3048ca307c2129c2b4800516c612ac5938041035e070c56b80370112032c04685eb16aa0a4c10e8a808083004459881e7075e) (ReplayFast.packedGroup 6 0x16616281eb01d6085c02480a1179e037c188854b01860d6c211830500b209fc018405981d6329403580af16e22e145c78b8d04522ab41598af717ca034458c8b0101e60162024c1eb1a2d00fe2b080488027004c01e85d9000215ec0188079018e00fc05a806a818f136442880aa807f00f400980010af600c403c85d912e2031c69f803e818f234c00e403f8156015c03f803f007902d64b887090d9e366c209806080f3004c01e80010af600c400780710156137c1198419089e00f42ec86fe806301e4018809b801e137c119865c806301e4009803d0002019c02d80050af600c411a80ff098a2c4c03f4079807a004c000857b00f2031c04d805b016a158a063c05f01922c4c06380568193019c0098001007a15ec02b84cf007a17640638a7518ee136446980be818f00f403f80ab02b501e601e8013000215ec03c85d9009e02d46cf80c5847601ba03cc03d00ae0bbc03c807f015600fe2368bd900bd004e01f8c3f0025030610181be80030004518404f8002013a05fc0010fd101860008060808f000402340bd800228d205dc001062d02de0008270816b000419b40b3800202ea058c001067d02be000812e8157000413340a980021b42052c00119cd026e000812c812b000441b408f80021e32046c00112d101f600088de80ef00044c2406f800222d2034c00111fd019e00089a680bf00044f4405b800225e202bc00114310156000894280a30004501404b8002215a024c001111900f60008a36805b000443c401f80022102005c0011071001e0cc807e800711bc03f4001864a060c02586d5003e000c0038001007a002c024802d065614cc12d814318ee0e42024c049168d002e02486d5048e1b5400f80490096000c000802d0b1a14cc12d81ff181a16ec2b7826d015e002a025c6d5003e000c0038001000a265437a86c30eb601b41ec83ef00fe0a4418a4049800209fc36a80ee807f001403a403d803e22ac0018399046a0c3201acd5308fd007e001805a802b0fa42c784590899002e036890d13060c844674009807e0722002c005064a005400280510012012c005806f003e01fc02485d7006a1bd2002c01f0fd2012c002800b00fe32441ec803d04622b22027c2e912f1012e61f800b000a005450684df00920d5402540498092099a025c32f0aa62e02024c05105210016005800500962574027804916cd013e15b8a0d01322e9c0e781930431012e002800b023a049402581e10a8600ac5ea809d00420fb41d6850f0591012e014804980920a1c5454049813a0a1c01040058016137c03f85db002a012441f8267000a012c24d89ef02460464243827b08ce1a8c1ec84af0d8e1c241438a2c80970cbc02a82151681001600a80050119012600a8051001601fc64883d900020a1c65c811900fa01dc564892a806b1b0c4e5844f08320f6425784110b6a20f453187d6801712245838015006a003c00583d5038100d63698d2f09122c1c5ea803504e602f429b400b80020cbc005401588ba005201ec841022225a200ac421003e327c1e98015007a108404d84191bb2007c26580490a0e09f41bb4049993e012200ac03d0842025404d84191bb2007c697846f140e0f9c4a6802b08be0cc400a804e807b00f46978bd5003e003c603803504e602f4146404997f60f4201ec01f007a327c5ea403d807a0f445fd8c90807b00f424684730b7610641f4801f00922d9c487805700960cc444a404b8512134c025405780be302a024c22b097100f620c842107da007c64f804900ae121c23f803d07a1015e210801f193e12141eb401f893628344f7811b090e048c2dd85c300ae09a422e842108320a0c2ba827d18b6211c00f40578936059201ec3c5074500562378c290152293c08081a4800f267c0038015127623dc03e8001132a067c37a86fd0dee198c3428a6112e601a403f808f061e0a5c03380a506c1005649d800104fe089a003c06b000e01f440586a91245001e4cf8001015602bc4ca86f50de619b449d86c30d6a0ccc2b485cd05ce1f540cf8057007a27e447b810f037608dc4f0800700fe0de42358309098e0dfc34e8015052e18c43508c7d193212cc13584b0815f089c49d40ab892a1f0c4ca86f50ce232bc4b940a9957607c425e40a586860172050c27f002100c6018820c813f160c31b4093870e01aa046c52b08ba149436a850102c2108203ec30501f2267c18280f900fa1564455407d860a03e4000808d109e024c3ad83ef00fa080c4dc8a0e81270c1407c884f0002024c182827f0f8625cc52b8bbc812700b411a830501f2213c4f088f7061e024c32a8c0f0b61024e042829e811b0c1407c8a2a8117036410284f280f311bc2b74031821a00c203acd4300e70c4c251406b80d600044e2406b997226ec4e2855f1105018e090822280bb0d041fd819300d5006626a8018800b32e4002405983c6124c09e404b98162a6c55240338bb606e200bca3b053228f2009c001011627cc008897901fe08d429540058eba001436a825e800b004419580010daa0d5400b85d505f2001451a8355025a005c44e85311705002e02a800a8023004426f800f1a52004c02584c1034600cc2e085b9048614aa019c1a30a4e1ca429d40139a522bec66f40118a4a08cc2df85c10b7213fc008834104ee018c0198c4d03460674116801301be))) (q (ReplayFast.packedGroup 6 0x6c02f8581099e155a00bc0190001003e00d800f002e000402f8581018a03fa00bc0250036012c034805f010a01140338047002e0a8416a806e802f00342ed8003014e005c243401b800200340028019809201ba008c02b005e004200ac0030029003600c801b00a201b400685dd0e121ae4601805680330064005805a8033006c00680510032012a00dc06700a2006c005800d004601b4013805f07120004295852f00b5009e03286d300c1008e00d800d001602942668023009e367a011c2350a56011200dc00d001e008c02880690036009c2b880c10ecd009e2d7805700de0c04025402380a20024052800f001a17b435b8023199e2a840464023801a003c00d8b42801b003402f85810afa000465c803c801b009c0148023001a00042bd803d0bc60ba402880930636120c025810d0226027413c80bf06ae088a014c00d0002160c0128068804f0034000858300d1008e00680010b0601a4004802300b50096004805a8047015c02885150da6012a006c0650046015c028804b022a003402d4023997200f42bf800900d1008602685451765005600a80108027283405f4011807613d4021400984fe019c009801100120284000827f007a15ec04a800f00410046033800900960284000827f007a15ec04a80108043006c010401180360042010c66500a9006e02c8050802b03f40d583590261002e004807b000f00e400080150046006c003800b0b0604944f2804d0bb61c243678033030e30ac0fe84ee8017002400385db002a008c01c80010b06008400585db0b66027a010c051002a00041c4803700ed006e0048021004a006c01385bd05de2b14283875b0b1a02e41b98680804f002401c80010b06008400a8023004a001c00d824b0a8a0134022875b16a60f641958a1508ce00d2012c0bd00021554037401b804a00a40c44015800e013400a805108d601b40048021007200042c1801b09ae1d6a00dc0bd002a014400080390aaa00c40164015800a001c00480210a8a009c285801500120084143800500120084013801b03c20bcc25284a30b86026402e82c500c5009e002800900420104142875b050e0fb40f084a509461e2c14e402380da002401084c5000634440138023050e208c0514039801201a201bc0090a220c3c00385db098e00c403e8389008a014a018c007098e00e401b83430062015201cc23d0b061b142ed8006806f08f42c180070bb6131c36280550b06001c2ed84c70dde195c11e80310e1a15c40fe810d067a178453c403185de001c26385db001206bc1a08187006200042c1823d00a611f438186ef0be60e241c5838105ae1b0432b84b314f2008421780890ad22f2a018c00900f5001e0138009004202e40038039007e00ec2258cda800f00240108023050e00c46158006806300c4649803e806300c407480eb006d001e562802b076e001a01bc009004215d42d1403181862ec40f586ab0085008e0118037007500260358031004e028400084cf00120d0413f85c3007a1dec01d4031806209fc01e4031806201ae035805e806315a4018805108d601345ec403f804e00fa035c27f01350186049800080b30454025404d89b6015a024c56100d5010e25e807e807f12fc03f403b898201fa01cc3f300fd00de1fa807e805f068c03f4027833601fa011c47500fd006e286816c80231d6401b877c801f1344025400b808a1c42004c00b00120a9413f833b00361b82005c009054a0cf401181cd04fe00440598009059e00f41a185d912e20122004c27f007a0cf400580110002002403f800f12e204fc30b858707b2168c0d08c12801f002403f800b067a008c01381cc801309fc005801101660004017806b007a09ec0118343094e114c0078001007a00241558083007200fa007c4a708a61764581803a801700bc035827f067a008c1a18b09001e01fc038803d0bb2004403c80010af617b435b800115a626443be800a804f09fc19d827b067a0b1410480270122025c23c8043199607e40618443088e0afa01dc0610e1a01da01cc4f70af60f6c01d83850d4900be13f833b005e117400d8418805f09fc01e8011000213dc2bd833d058a00bc4b8803d0bb20d0c0a287570b0e168c231854b08f201fc05883db00c21c32017c27f007a004400084f70af609ec1628023001200c4036802f06a6037c01c402f84b60cac05b4009854e09240268008804707ac011802f059e0d0c6db827f0142000401e8095006215ec03680498bea019a017c0ad0047012401183310046016419e802f02d2073a02cc05906a2008c01781eb012229ac10c817302ee021c1eb825300d5021e06f843b12a601aa02cc32b004500be0f5821701d600ba011c1eb1a2e0164011802f84fe00f4008800109ee15ec01780398ae60512017c0a9002601b2011c2c500b207ac043802304321f7c06e827f0676028401880b5150a00f40d782330cb201fc05783af01562e6c5cf8ab515c60f741ed802f0071008e13f8059041e1e2c32982ef016a00f401180c7152601fc0558b9b07b6017a057c06b015e2e241e18aac818f292c2d140239762008a043c05903d6103c3c5865305de021c05ac27f00362392043c1eb081e1e2c050817502ce016424780b5010e0f3205bc72700dd02d60578b8a80b307ac0758219042e012402c8175058a152c5f48a93016d) (q (ReplayFast.packedGroup 3 0x444001400b800201d4006400780ce001c005800f0007003400180010a4a32e429585050a061ce417d80110029003e0068c3f0001002e0038001001a000c243800500e5001e003800b0002003400286d5187e151402680470a1602ec5a28b9305320082005c0690b0a017a003c0070bb60134005800f198a007a007c0070016086c02540078002003402d8057009a30fc2368171009500060078067000e016c052800d0002006c02f858100ae023c26781bd0bca19fc365866b00320d241a3802306ca004c68a808b069e11440018dcf0e5e0202009c00d0026005a011c067001a005c10380128033001c052800100b6) (ReplayFast.packedGroup 0 0x800d187e001c000800d001600143ae80090096144c02d8487003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22640 : (runProg 6 (evenMask 217) (s22640,get4 s22640 0) p22640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h48 h52 h63 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s22640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4931,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z771 48),(R (R Z5785 u63 63) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,Z1924,Z3355⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5136 u84 84) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1060 85),Z6788,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z2161 u58 58),Z3616⟩,⟨⟨(R u65 Z422 65),(R Z5418 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z7129 u28 28) u98 98),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u121 Z2538 121),Z3868⟩,⟨⟨Z596,(R (R Z5599 u96 96) u107 107),Z596,Z596⟩,⟨Z1720,(R Z7738 u28 28),Z1720,Z1720⟩,(R u62 Z2789 62),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5000 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z5833 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3422⟩,⟨⟨(R Z295 u69 69),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1102 u30 30),Z6830,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R (R Z2291 u107 107) u112 112) u124 124),Z3665⟩,⟨⟨Z479,(R (R Z5463 u63 63) u127 127),Z479,Z479⟩,⟨Z1389,(R Z7265 u98 98),Z1389,Z1389⟩,Z2579,(R Z3998 u96 96)⟩,⟨⟨Z641,(R (R (R Z5646 u63 63) u96 96) u127 127),Z641,Z641⟩,⟨Z1794,(R (R Z7763 u28 28) u44 44),Z1794,Z1794⟩,(R u128 (R u120 Z2924 120) 128),(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5027 u107 107) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,Z6151,Z897,Z897⟩,(R u71 Z2016 71),Z3469⟩,⟨⟨(R u71 Z332 71),Z5218,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z6858 u98 98),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2346 u110 110) u125 125),Z3733⟩,⟨⟨Z525,(R (R Z5505 u63 63) u127 127),Z525,Z525⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7450 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2658,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z679,(R Z5703 u124 124),Z679,Z679⟩,(R u52 Z1834 52),(R u121 Z2962 121),(R (R Z4836 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5071 u84 84) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z6744 u44 44),Z969,Z969⟩,(R u120 Z2072 120),Z3563⟩,⟨⟨(R u71 Z364 71),(R (R Z5267 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R (R Z6997 u28 28) u44 44),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2449 u107 107) u112 112),Z3809⟩,⟨⟨Z580,Z5545,Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7593 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u52 Z2682 52),Z4482⟩,⟨⟨(R u7 Z722 7),(R (R Z5742 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1894,(R u62 Z3182 62),(R (R Z4882 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4958,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z778 48),(R Z5802 u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,Z1935,Z3373⟩,⟨⟨Z269,(R Z5142 u84 84),Z269,Z269⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z6796 u28 28),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,(R (R Z2185 u110 110) u122 122),Z3632⟩,⟨⟨(R u65 Z431 65),(R (R Z5434 u96 96) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z7145 u98 98),Z1358,Z1358⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨Z609,(R Z5609 u96 96),Z609,Z609⟩,⟨Z1729,(R (R Z7743 u28 28) u98 98),Z1729,Z1729⟩,Z2838,(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5006,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5855 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1986 7),Z3428⟩,⟨⟨(R u7 Z304 7),(R (R Z5181 u84 84) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z6834,Z1114,Z1114⟩,Z2304,Z3677⟩,⟨⟨Z488,(R Z5473 u107 107),Z488,Z488⟩,⟨Z1393,(R Z7353 u28 28),Z1393,Z1393⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z4074⟩,⟨⟨(R Z649 u69 69),(R Z5661 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1815 u107 107),(R (R Z7799 u44 44) u98 98),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2940 57),(R (R (R Z4767 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5035 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z6555 u28 28) u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2022 71),Z3491⟩,⟨⟨(R u7 Z336 7),(R Z5237 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z6865 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2356 62),Z3756⟩,⟨⟨(R Z543 u107 107),(R Z5511 u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1556,(R Z7491 u28 28),Z1556,Z1556⟩,(R Z2662 u116 116),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z700 u110 110),Z5712,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1853,(R u57 Z3020 57),Z4849⟩⟩,⟨⟨⟨Z164,(R Z5098 u84 84),Z164,Z164⟩,⟨Z976,(R Z6760 u44 44),Z976,Z976⟩,(R u57 Z2086 57),Z3569⟩,⟨⟨(R u71 Z368 71),(R (R Z5283 u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7043 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u48 Z2463 48),Z3833⟩,⟨⟨Z584,(R (R Z5557 u107 107) u124 124),Z584,Z584⟩,⟨(R u1 Z1663 1),(R Z7605 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2719,Z4574⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1900,Z3318,(R (R (R Z4903 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4973,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z805 u96 96),(R (R Z5809 u107 107) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,Z1942,Z3382⟩,⟨⟨Z287,(R (R Z5148 u84 84) u107 107),Z287,Z287⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z6808 u28 28),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z2204,Z3642⟩,⟨⟨(R u26 Z452 26),(R (R Z5441 u96 96) u124 124),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1369,(R Z7198 u44 44),Z1369,Z1369⟩,Z2560,Z3881⟩,⟨⟨Z626,(R (R (R Z5616 u63 63) u96 96) u127 127),Z626,Z626⟩,⟨Z1736,(R (R Z7750 u28 28) u44 44),Z1736,Z1736⟩,(R u120 Z2855 120),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5013,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,(R u7 Z1993 7),Z3445⟩,⟨⟨(R u71 Z320 71),(R (R Z5188 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z6843 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2318,Z3696⟩,⟨⟨(R Z492 u90 90),Z5482,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z7413 u28 28),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,(R u52 Z2620 52),Z4106⟩,⟨⟨Z653,(R (R (R Z5679 u63 63) u107 107) u127 127),Z653,Z653⟩,⟨Z1819,Z7824,Z1819,Z1819⟩,(R u57 Z2945 57),Z4799⟩⟩,⟨⟨⟨Z88,(R Z5049 u124 124),Z88,Z88⟩,⟨Z938,(R Z6723 u98 98),Z938,Z938⟩,(R u48 Z2032 48),Z3506⟩,⟨⟨(R u7 Z340 7),(R (R Z5245 u96 96) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z6878 u44 44),Z1184,Z1184⟩,(R u62 (R u48 Z2364 48) 62),Z3763⟩,⟨⟨Z547,(R (R (R Z5520 u63 63) u96 96) u127 127),Z547,Z547⟩,⟨Z1590,(R (R Z7527 u28 28) u44 44),Z1590,Z1590⟩,(R u52 Z2668 52),(R Z4422 u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5719 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1867 u98 98) u116 116),(R u57 Z3034 57),(R Z4857 u124 124)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5118 u84 84) u96 96) u107 107),Z185,Z185⟩,⟨(R u52 Z983 52),Z6779,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u121 Z2117 121),Z3591⟩,⟨⟨Z387,(R (R Z5291 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1276 121),Z7071,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R u48 (R Z2479 u44 44) 48) u64 64),Z3854⟩,⟨⟨Z588,(R Z5575 u124 124),Z588,Z588⟩,⟨(R u1 Z1672 1),(R (R Z7689 u28 28) u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2743 u21 21),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z5767 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1908,Z3328,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4985 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3388⟩,⟨⟨Z291,(R (R (R Z5156 u63 63) u84 84) u127 127),Z291,Z291⟩,⟨Z1092,Z6812,Z1092,Z1092⟩,(R Z2213 u44 44),Z3649⟩,⟨⟨Z467,Z5456,Z467,Z467⟩,⟨Z1379,(R (R Z7249 u28 28) u98 98),Z1379,Z1379⟩,Z2570,Z3935⟩,⟨⟨Z632,(R (R Z5630 u96 96) u124 124),Z632,Z632⟩,⟨Z1773,(R (R Z7755 u28 28) u44 44),Z1773,Z1773⟩,(R Z2877 u127 127),Z4746⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5019 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z875 26),Z5971,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u71 Z2007 71),Z3452⟩,⟨⟨(R u71 Z328 71),Z5211,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z6851,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2339,Z3713⟩,⟨⟨Z515,Z5495,Z515,Z515⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z7445 u28 28) u98 98),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,Z2652,(R Z4166 u84 84)⟩,⟨⟨(R Z675 u30 30),(R Z5696 u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1825,(R Z7843 u44 44),Z1825,Z1825⟩,(R u121 Z2955 121),(R Z4826 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R Z6738 u28 28),Z961,Z961⟩,(R u120 Z2059 120),Z3534⟩,⟨⟨(R u7 Z344 7),Z5260,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R Z6992 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2401,Z3801⟩,⟨⟨Z573,Z5534,Z573,Z573⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z7589 u28 28) u98 98),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u52 Z2675 52),(R Z4454 u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R Z5731 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,(R u62 (R u57 Z3129 57) 62),(R Z4871 u107 107)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u85 Z1053 85),Z6784,(R u85 Z1053 85),(R u85 Z1053 85)⟩,(R Z2131 u107 107),Z3610⟩,⟨⟨(R u1 Z402 1),(R (R Z5306 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1282 u90 90),Z7077,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u57 Z2516 57),Z3861⟩,⟨⟨Z592,(R (R (R Z5586 u63 63) u124 124) u127 127),Z592,Z592⟩,⟨(R u65 Z1703 65),(R Z7734 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5778 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1920 u69 69),Z3341,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4935 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z774 48),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u48 Z774 48),(R u48 Z774 48)⟩,Z1925,Z3357⟩,⟨⟨Z247,(R (R (R Z5137 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨(R u85 Z1062 85),(R Z6789 u44 44),(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R (R Z2162 u44 44) u58 58),Z3618⟩,⟨⟨(R u65 Z424 65),Z5425,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7132 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨Z597,(R Z5602 u96 96),Z597,Z597⟩,⟨Z1723,(R Z7740 u28 28),Z1723,Z1723⟩,(R u62 Z2790 62),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5001 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5834 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1977,Z3424⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5171 u63 63) u84 84) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1103 85),(R Z6831 u98 98),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3670⟩,⟨⟨Z481,Z5467,Z481,Z481⟩,⟨Z1390,(R Z7287 u44 44),Z1390,Z1390⟩,(R Z2585 u58 58),Z4010⟩,⟨⟨Z644,(R (R Z5648 u96 96) u124 124),Z644,Z644⟩,⟨Z1797,(R (R Z7765 u28 28) u44 44),Z1797,Z1797⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z6159,Z909,Z909⟩,(R u71 Z2018 71),Z3470⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5220 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z6859 u44 44) u98 98),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,(R Z2347 u125 125),Z3735⟩,⟨⟨Z531,(R (R (R Z5508 u63 63) u124 124) u127 127),Z531,Z531⟩,⟨Z1553,(R Z7461 u98 98),Z1553,Z1553⟩,Z2659,Z4313⟩,⟨⟨Z680,(R (R Z5704 u63 63) u127 127),Z680,Z680⟩,(R u52 Z1837 52),(R u121 Z2963 121),(R (R (R Z4837 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5072 u63 63) u84 84) u127 127),Z141,Z141⟩,⟨Z971,Z6745,Z971,Z971⟩,(R u120 Z2075 120),Z3564⟩,⟨⟨(R u71 Z365 71),Z5271,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6998 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3823⟩,⟨⟨Z581,Z5547,Z581,Z581⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7594 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u52 Z2686 52),(R Z4506 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5746 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1897,(R u62 Z3191 62),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4960,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,(R Z5803 u107 107),Z779,Z779⟩,Z1936,Z3375⟩,⟨⟨Z270,(R Z5143 u84 84),Z270,Z270⟩,⟨(R u85 (R Z1072 u69 69) 85),Z6800,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,(R (R Z2186 u98 98) u122 122),Z3633⟩,⟨⟨Z436,(R Z5435 u96 96),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z7154 u44 44),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨Z620,(R Z5611 u96 96),Z620,Z620⟩,⟨Z1732,(R (R (R Z7744 u28 28) u44 44) u98 98),Z1732,Z1732⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z5856 u63 63) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,(R u7 Z1987 7),Z3430⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6839 u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2310,Z3689⟩,⟨⟨(R Z489 u90 90),(R Z5475 u107 107),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z7358 u28 28) u44 44),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z4082⟩,⟨⟨(R Z650 u69 69),(R (R Z5662 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1816 u107 107),(R Z7800 u98 98),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2941 57),(R Z4771 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z6615 u44 44) u98 98),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2023 71),Z3498⟩,⟨⟨(R u7 Z337 7),(R (R Z5238 u96 96) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z6866,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2358 62),Z3759⟩,⟨⟨(R Z544 u107 107),(R (R Z5512 u96 96) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1558,(R Z7512 u28 28),Z1558,Z1558⟩,(R Z2663 u116 116),Z4383⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5713,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1862,(R u57 Z3021 57),(R Z4850 u107 107)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5101 u63 63) u84 84) u127 127),Z165,Z165⟩,⟨(R u52 Z977 52),Z6761,(R u52 Z977 52),(R u52 Z977 52)⟩,(R u57 Z2089 57),Z3570⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7049 u44 44),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R u48 Z2469 48),Z3835⟩,⟨⟨Z585,(R (R (R Z5558 u63 63) u107 107) u127 127),Z585,Z585⟩,⟨(R u1 Z1666 1),Z7615,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2722,Z4575⟩,⟨⟨(R u71 Z739 71),(R Z5755 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1902,Z3319,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4975,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u112 112),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,Z1948,Z3384⟩,⟨⟨Z288,(R Z5149 u84 84),Z288,Z288⟩,⟨Z1076,Z6809,Z1076,Z1076⟩,Z2207,Z3644⟩,⟨⟨(R u26 Z456 26),Z5446,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1372,(R Z7205 u28 28),Z1372,Z1372⟩,(R u52 Z2561 52),Z3899⟩,⟨⟨Z628,(R (R Z5619 u96 96) u107 107),Z628,Z628⟩,⟨Z1738,(R Z7751 u28 28),Z1738,Z1738⟩,(R u120 Z2857 120),(R Z4733 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5015,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5865 u63 63) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,(R u7 Z1995 7),Z3446⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z6844 u28 28) u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2320,Z3707⟩,⟨⟨Z493,Z5484,Z493,Z493⟩,⟨Z1447,Z7420,Z1447,Z1447⟩,(R u52 Z2623 52),Z4107⟩,⟨⟨Z654,(R Z5685 u124 124),Z654,Z654⟩,⟨(R u52 Z1821 52),(R Z7827 u44 44),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2946 57),Z4802⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5050 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z6725,Z940,Z940⟩,(R u48 Z2041 48),Z3528⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1187,Z6932,Z1187,Z1187⟩,(R u62 Z2365 62),Z3778⟩,⟨⟨Z548,Z5526,Z548,Z548⟩,⟨Z1591,(R Z7528 u28 28),Z1591,Z1591⟩,(R u52 Z2669 52),(R Z4430 u96 96)⟩,⟨⟨Z705,(R Z5720 u107 107),Z705,Z705⟩,(R (R Z1868 u98 98) u116 116),(R u121 Z3059 121),Z4863⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5119 u84 84) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u52 Z986 52),Z6780,(R u52 Z986 52),(R u52 Z986 52)⟩,(R u121 Z2119 121),Z3593⟩,⟨⟨(R u1 Z389 1),Z5299,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z7072 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u48 (R Z2480 u44 44) 48) u64 64),Z3858⟩,⟨⟨Z589,(R (R Z5576 u63 63) u127 127),Z589,Z589⟩,⟨(R u65 Z1698 65),(R (R Z7693 u28 28) u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2744 u21 21),(R Z4602 u107 107)⟩,⟨⟨(R u71 Z746 71),Z5774,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1911,Z3331,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4987 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5826 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R (R Z1973 u98 98) u118 118),Z3390⟩,⟨⟨Z292,(R (R Z5159 u84 84) u107 107),Z292,Z292⟩,⟨Z1095,Z6813,Z1095,Z1095⟩,Z2283,Z3651⟩,⟨⟨Z470,Z5459,Z470,Z470⟩,⟨Z1381,(R (R Z7253 u28 28) u44 44),Z1381,Z1381⟩,(R u52 Z2572 52),(R Z3939 u107 107)⟩,⟨⟨Z635,(R (R (R Z5631 u63 63) u96 96) u127 127),Z635,Z635⟩,⟨Z1787,(R Z7756 u28 28),Z1787,Z1787⟩,(R u128 (R u120 Z2912 120) 128),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5020 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z879 26),Z6043,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u71 Z2010 71),Z3454⟩,⟨⟨(R u71 Z329 71),(R Z5213 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6853,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,(R (R Z2342 u110 110) u125 125),Z3715⟩,⟨⟨Z517,(R (R Z5498 u63 63) u127 127),Z517,Z517⟩,⟨(R u85 Z1484 85),(R Z7447 u28 28),(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2655,(R Z4170 u84 84)⟩,⟨⟨(R Z676 u30 30),(R (R Z5697 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u52 Z1828 52),(R u121 Z2956 121),(R (R Z4829 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5064 u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z6740 u98 98),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u120 Z2062 120),Z3545⟩,⟨⟨(R u71 Z361 71),Z5262,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R (R Z6993 u28 28) u98 98),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u48 Z2402 48),Z3803⟩,⟨⟨Z574,Z5537,Z574,Z574⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7590 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u52 Z2676 52),(R (R (R Z4466 u63 63) u96 96) u127 127)⟩,⟨⟨(R u7 Z714 7),Z5738,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1879,(R u62 (R u57 Z3130 57) 62),(R (R Z4874 u107 107) u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u85 Z1054 85),(R Z6785 u98 98),(R u85 Z1054 85),(R u85 Z1054 85)⟩,Z2136,Z3613⟩,⟨⟨(R u65 Z415 65),(R Z5308 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u26 Z1296 26),(R Z7078 u44 44),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u57 Z2518 57),Z3863⟩,⟨⟨Z593,(R (R Z5596 u96 96) u124 124),Z593,Z593⟩,⟨(R u65 Z1704 65),(R Z7735 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2777 62),Z4678⟩,⟨⟨Z754,(R Z5781 u124 124),Z754,Z754⟩,(R Z1921 u69 69),Z3351,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4936 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 Z776 48),(R (R Z5794 u107 107) u124 124),(R u48 Z776 48),(R u48 Z776 48)⟩,Z1928,Z3359⟩,⟨⟨Z267,(R Z5138 u84 84),Z267,Z267⟩,⟨(R u85 Z1064 85),Z6793,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z2166,Z3619⟩,⟨⟨(R u65 Z427 65),(R Z5431 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z7133 u28 28) u44 44),Z1341,Z1341⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨Z598,(R (R Z5606 u96 96) u124 124),Z598,Z598⟩,⟨Z1724,(R (R Z7741 u28 28) u98 98),Z1724,Z1724⟩,(R u62 Z2792 62),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,(R u7 Z1981 7),Z3425⟩,⟨⟨(R Z297 u69 69),(R Z5178 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1105 85),Z6832,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R (R Z2294 u112 112) u124 124),Z3671⟩,⟨⟨Z484,Z5469,Z484,Z484⟩,⟨Z1391,(R Z7310 u28 28),Z1391,Z1391⟩,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5649 u63 63) u96 96) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1813 u107 107),(R Z7797 u98 98),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2938 57),(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6195 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2019 71),Z3471⟩,⟨⟨Z334,(R (R Z5221 u63 63) u127 127),Z334,Z334⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z6860 u98 98),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,(R u62 (R u48 Z2351 48) 62),Z3737⟩,⟨⟨Z540,(R Z5509 u96 96),Z540,Z540⟩,⟨Z1554,Z7471,Z1554,Z1554⟩,(R Z2660 u116 116),Z4315⟩,⟨⟨Z683,(R (R (R Z5707 u63 63) u124 124) u127 127),Z683,Z683⟩,Z1849,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4839⟩⟩,⟨⟨⟨Z162,(R Z5088 u84 84),Z162,Z162⟩,⟨Z973,(R Z6754 u28 28),Z973,Z973⟩,(R Z2078 u112 112),Z3566⟩,⟨⟨(R u71 Z366 71),Z5273,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z7009 u98 98),Z1235,Z1235⟩,(R (R Z2451 u112 112) u127 127),Z3824⟩,⟨⟨Z582,(R Z5549 u124 124),Z582,Z582⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7596 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u52 Z2689 52) u56 56),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5748 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1898,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4893 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4964 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z785,(R (R Z5805 u107 107) u124 124),Z785,Z785⟩,Z1937,Z3376⟩,⟨⟨Z272,(R (R Z5146 u84 84) u124 124),Z272,Z272⟩,⟨(R u85 (R Z1073 u69 69) 85),Z6801,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3635⟩,⟨⟨Z440,(R Z5437 u96 96),Z440,Z440⟩,⟨(R Z1364 u28 28),Z7155,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2550 121),Z3878⟩,⟨⟨Z621,(R Z5613 u96 96),Z621,Z621⟩,⟨Z1734,(R (R Z7745 u28 28) u98 98),Z1734,Z1734⟩,(R u120 Z2852 120),(R (R (R Z4729 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5010 u124 124),Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5858 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1990 7),Z3441⟩,⟨⟨(R u7 Z317 7),(R (R Z5185 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z6840 u28 28) u98 98),Z1129,Z1129⟩,Z2313,Z3690⟩,⟨⟨(R Z490 u90 90),(R (R Z5479 u107 107) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z7359 u28 28),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,Z2613,Z4083⟩,⟨⟨(R Z651 u69 69),(R Z5670 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1817 u107 107),(R Z7802 u98 98),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2943 57),Z4778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5045 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z6716,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2024,Z3501⟩,⟨⟨(R u7 Z338 7),(R Z5239 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z6874 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 (R u48 Z2360 48) 62),Z3760⟩,⟨⟨(R Z545 u107 107),(R Z5515 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1564,(R Z7522 u28 28),Z1564,Z1564⟩,(R Z2664 u116 116),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5715 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R Z1865 u98 98) u116 116),(R u57 Z3022 57),Z4853⟩⟩,⟨⟨⟨Z180,(R Z5109 u84 84),Z180,Z180⟩,⟨(R u52 Z980 52),Z6773,(R u52 Z980 52),(R u52 Z980 52)⟩,(R u57 Z2095 57),Z3572⟩,⟨⟨(R u71 Z370 71),Z5288,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z7068,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u48 (R Z2475 u44 44) 48) u64 64),Z3837⟩,⟨⟨Z586,Z5562,Z586,Z586⟩,⟨(R u1 Z1668 1),Z7631,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2740,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1903,Z3321,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4978 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5812 u107 107) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1949,Z3385⟩,⟨⟨Z289,(R Z5153 u84 84),Z289,Z289⟩,⟨Z1088,(R Z6810 u98 98),Z1088,Z1088⟩,(R Z2210 u44 44),Z3645⟩,⟨⟨(R u26 Z459 26),(R (R Z5453 u63 63) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1374,(R Z7217 u28 28),Z1374,Z1374⟩,(R u52 Z2563 52),Z3919⟩,⟨⟨Z629,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z629,Z629⟩,⟨Z1765,(R Z7753 u28 28),Z1765,Z1765⟩,(R u120 Z2858 120),Z4739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5016,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R (R Z5868 u63 63) u124 124) u127 127),Z864,Z864⟩,(R u7 Z1996 7),Z3449⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z6845 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2334,Z3708⟩,⟨⟨Z503,(R Z5486 u124 124),Z503,Z503⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7434 u28 28),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2630,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z657,(R (R Z5686 u63 63) u127 127),Z657,Z657⟩,⟨Z1822,Z7831,Z1822,Z1822⟩,(R u57 Z2947 57),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5053 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z6726,Z942,Z942⟩,(R u48 Z2045 48),Z3530⟩,⟨⟨(R u7 Z342 7),(R (R Z5257 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z6936 u28 28),Z1193,Z1193⟩,(R u62 Z2367 62),Z3782⟩,⟨⟨Z551,(R (R Z5531 u63 63) u127 127),Z551,Z551⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7578 u28 28),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u52 Z2670 52),(R Z4431 u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1869 u116 116),(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4866 u124 124)⟩⟩,⟨⟨⟨Z189,(R (R Z5121 u84 84) u96 96),Z189,Z189⟩,⟨(R u52 Z989 52),Z6782,(R u52 Z989 52),(R u52 Z989 52)⟩,(R u121 Z2126 121),Z3595⟩,⟨⟨(R u1 Z392 1),(R Z5301 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z7073,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2507,Z3859⟩,⟨⟨Z590,(R (R Z5580 u63 63) u127 127),Z590,Z590⟩,⟨(R u65 Z1700 65),(R Z7694 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u85 Z2761 85),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u71 Z748 71),Z5775,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1914,Z3333,(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4989 u96 96) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5827 u63 63) u127 127),Z811,Z811⟩,(R (R Z1974 u110 110) u118 118),Z3413⟩,⟨⟨Z293,(R (R Z5160 u84 84) u107 107),Z293,Z293⟩,⟨(R (R Z1098 u21 21) u30 30),Z6815,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3661⟩,⟨⟨Z473,Z5460,Z473,Z473⟩,⟨Z1384,(R Z7254 u28 28),Z1384,Z1384⟩,(R u52 Z2573 52),Z3974⟩,⟨⟨Z637,(R Z5638 u96 96),Z637,Z637⟩,⟨Z1788,(R (R Z7759 u28 28) u44 44),Z1788,Z1788⟩,(R u128 (R u120 Z2913 120) 128),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5023 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z882 26),(R Z6063 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2012 71),Z3456⟩,⟨⟨(R u71 Z330 71),Z5214,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z6856 u98 98),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2344 u110 110) u125 125),Z3716⟩,⟨⟨Z519,(R (R Z5502 u63 63) u127 127),Z519,Z519⟩,⟨(R u85 Z1487 85),(R Z7448 u28 28),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2656,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R Z677 u30 30),(R Z5700 u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u52 Z1830 52),(R u121 Z2957 121),(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z6741,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u120 Z2068 120),Z3547⟩,⟨⟨(R u71 Z362 71),Z5264,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z6995 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u48 Z2408 48),Z3805⟩,⟨⟨Z576,Z5538,Z576,Z576⟩,⟨(R Z1605 u127 127),(R Z7591 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u52 Z2680 52),Z4474⟩,⟨⟨(R u7 Z716 7),Z5739,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1885,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4875 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5132 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1056 85),Z6786,(R u85 Z1056 85),(R u85 Z1056 85)⟩,(R (R Z2157 u44 44) u58 58),Z3614⟩,⟨⟨(R u65 Z418 65),(R (R Z5309 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7079,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u57 Z2522 57),Z3864⟩,⟨⟨Z594,(R (R (R Z5597 u63 63) u96 96) u127 127),Z594,Z594⟩,⟨(R Z1706 u98 98),(R Z7736 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R u62 Z2780 62),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z758,(R (R Z5782 u63 63) u127 127),Z758,Z758⟩,(R Z1922 u69 69),Z3352,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4957 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z777 48),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u48 Z777 48),(R u48 Z777 48)⟩,Z1931,Z3372⟩,⟨⟨Z268,(R (R Z5139 u84 84) u107 107),Z268,Z268⟩,⟨(R u85 Z1067 85),Z6795,(R u85 Z1067 85),(R u85 Z1067 85)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3620⟩,⟨⟨(R u65 Z428 65),(R Z5432 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R Z7134 u28 28),Z1353,Z1353⟩,(R u121 Z2544 121),Z3875⟩,⟨⟨Z599,(R (R (R Z5607 u63 63) u96 96) u127 127),Z599,Z599⟩,⟨Z1726,(R (R Z7742 u28 28) u98 98),Z1726,Z1726⟩,Z2825,(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z5853,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1984 7),Z3427⟩,⟨⟨(R Z298 u69 69),(R Z5179 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1108 85),Z6833,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2295,Z3675⟩,⟨⟨(R Z487 u90 90),(R (R Z5472 u63 63) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1392,(R Z7322 u28 28),Z1392,Z1392⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4062⟩,⟨⟨(R Z647 u69 69),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1814,(R Z7798 u98 98),Z1814,Z1814⟩,(R u57 Z2939 57),(R (R Z4766 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5034 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6411 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3472⟩,⟨⟨(R u7 Z335 7),(R Z5236 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6864,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,(R u62 Z2354 62),Z3739⟩,⟨⟨(R Z541 u107 107),(R Z5510 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1555,Z7490,Z1555,Z1555⟩,(R Z2661 u116 116),(R Z4318 u96 96)⟩,⟨⟨Z689,Z5711,Z689,Z689⟩,Z1851,Z3018,(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5097 u84 84),Z163,Z163⟩,⟨(R u52 Z974 52),(R Z6756 u98 98),(R u52 Z974 52),(R u52 Z974 52)⟩,Z2083,Z3568⟩,⟨⟨(R u71 Z367 71),(R (R Z5276 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z7038,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3830⟩,⟨⟨Z583,(R (R Z5550 u63 63) u127 127),Z583,Z583⟩,⟨Z1659,Z7602,Z1659,Z1659⟩,(R (R u52 Z2692 52) u56 56),Z4566⟩,⟨⟨(R u71 Z733 71),(R (R Z5749 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1899,Z3317,(R (R Z4897 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4965 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z795,(R (R (R Z5806 u63 63) u107 107) u127 127),Z795,Z795⟩,Z1940,Z3380⟩,⟨⟨Z286,(R (R (R Z5147 u63 63) u84 84) u127 127),Z286,Z286⟩,⟨(R u85 (R Z1074 u69 69) 85),Z6807,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),Z3641⟩,⟨⟨(R u26 Z450 26),(R Z5439 u96 96),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1365 u28 28),(R Z7192 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2551 121),Z3879⟩,⟨⟨Z625,(R (R Z5615 u96 96) u124 124),Z625,Z625⟩,⟨Z1735,(R (R Z7747 u28 28) u98 98),Z1735,Z1735⟩,(R u120 Z2854 120),(R (R (R Z4730 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5011 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R Z5859 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1992 7),Z3443⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z6841 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2316,Z3691⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z7401 u28 28),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,(R u52 Z2619 52),Z4098⟩,⟨⟨Z652,(R (R Z5671 u63 63) u127 127),Z652,Z652⟩,⟨Z1818,(R (R Z7808 u44 44) u98 98),Z1818,Z1818⟩,(R u57 Z2944 57),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5046 u63 63) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z926,Z6720,Z926,Z926⟩,Z2030,Z3505⟩,⟨⟨(R u7 Z339 7),(R Z5241 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z6875,Z1182,Z1182⟩,(R u62 (R u48 Z2362 48) 62),Z3762⟩,⟨⟨Z546,(R Z5517 u96 96),Z546,Z546⟩,⟨(R Z1579 u63 63),(R Z7525 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2665,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5716 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z1866 u98 98),(R u57 Z3032 57),Z4854⟩⟩,⟨⟨⟨Z182,(R (R (R Z5114 u63 63) u84 84) u127 127),Z182,Z182⟩,⟨Z982,Z6774,Z982,Z982⟩,(R u121 Z2115 121),Z3589⟩,⟨⟨Z386,(R Z5290 u124 124),Z386,Z386⟩,⟨(R u121 Z1274 121),Z7069,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u48 (R Z2477 u44 44) 48) u64 64),Z3840⟩,⟨⟨Z587,(R (R Z5565 u63 63) u127 127),Z587,Z587⟩,⟨(R u1 Z1669 1),(R Z7688 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2741 u21 21),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z5762,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1905,Z3326,(R (R Z4908 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4983 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5813 u63 63) u107 107) u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1954,Z3386⟩,⟨⟨Z290,(R (R Z5155 u84 84) u124 124),Z290,Z290⟩,⟨Z1089,Z6811,Z1089,Z1089⟩,(R Z2212 u44 44),Z3647⟩,⟨⟨Z462,Z5454,Z462,Z462⟩,⟨Z1378,(R Z7248 u28 28),Z1378,Z1378⟩,Z2566,(R Z3923 u96 96)⟩,⟨⟨Z631,(R Z5626 u96 96),Z631,Z631⟩,⟨Z1770,(R Z7754 u28 28),Z1770,Z1770⟩,Z2863,Z4745⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5017,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z869 26),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u7 Z1997 7),Z3451⟩,⟨⟨(R u71 Z327 71),(R Z5209 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z6848 u98 98),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2336,Z3710⟩,⟨⟨Z514,(R (R Z5487 u63 63) u127 127),Z514,Z514⟩,⟨(R Z1470 u30 30),(R Z7444 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2651,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z663,Z5693,Z663,Z663⟩,⟨(R u52 Z1824 52),(R Z7837 u44 44),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z6733,Z958,Z958⟩,(R Z2053 u56 56),Z3531⟩,⟨⟨(R u7 Z343 7),Z5258,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z6961 u28 28),Z1196,Z1196⟩,(R u62 Z2368 62),Z3800⟩,⟨⟨Z557,Z5532,Z557,Z557⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7588 u28 28),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u52 Z2674 52),(R Z4446 u96 96)⟩,⟨⟨(R u7 Z710 7),Z5728,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1870 u98 98) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4870 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5122 u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u85 Z1051 85),(R Z6783 u28 28),(R u85 Z1051 85),(R u85 Z1051 85)⟩,(R u121 Z2128 121),Z3596⟩,⟨⟨(R u1 Z398 1),(R (R Z5302 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z7074 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2512 57),Z3860⟩,⟨⟨Z591,(R (R Z5583 u63 63) u127 127),Z591,Z591⟩,⟨(R u65 Z1701 65),(R (R Z7733 u28 28) u98 98),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u85 Z2764 85),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z5777 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1919 u69 69),Z3337,(R (R Z4919 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5831 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3415⟩,⟨⟨(R Z294 u69 69),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z6829 u28 28),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,(R (R Z2290 u107 107) u112 112),Z3663⟩,⟨⟨Z477,(R Z5462 u124 124),Z477,Z477⟩,⟨Z1388,Z7262,Z1388,Z1388⟩,(R u52 Z2576 52),(R Z3978 u84 84)⟩,⟨⟨Z638,(R (R (R Z5642 u63 63) u96 96) u127 127),Z638,Z638⟩,⟨Z1791,(R Z7760 u28 28),Z1791,Z1791⟩,(R u120 Z2914 120),(R (R Z4755 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5025 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z887,Z6111,Z887,Z887⟩,(R u71 Z2013 71),Z3458⟩,⟨⟨(R u71 Z331 71),Z5216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z6857 u98 98),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2345 u110 110) u125 125),Z3722⟩,⟨⟨Z522,(R Z5504 u124 124),Z522,Z522⟩,⟨(R u85 Z1490 85),(R (R Z7449 u28 28) u44 44),(R u85 Z1490 85),(R u85 Z1490 85)⟩,Z2657,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z678 u30 30),(R (R Z5701 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1831,(R u121 Z2961 121),(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5069 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z6743,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2069,Z3550⟩,⟨⟨(R u71 Z363 71),(R Z5266 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R Z6996 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3806⟩,⟨⟨Z579,(R (R Z5541 u63 63) u127 127),Z579,Z579⟩,⟨Z1614,(R Z7592 u28 28),Z1614,Z1614⟩,(R u52 Z2681 52),(R Z4478 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5741 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1893,(R u62 Z3181 62),(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5133 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1058 85),Z6787,(R u85 Z1058 85),(R u85 Z1058 85)⟩,(R (R Z2159 u44 44) u58 58),Z3615⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7097 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨Z595,(R Z5598 u96 96),Z595,Z595⟩,⟨Z1714,(R (R Z7737 u28 28) u44 44),Z1714,Z1714⟩,(R u62 Z2781 62),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u48 Z768 48),(R Z5784 u124 124),(R u48 Z768 48),(R u48 Z768 48)⟩,(R Z1923 u69 69),Z3353,Z4927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22640 ok22640)
