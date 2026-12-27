import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s27755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411463179) (lf 57349) (lf 57349)) (node (lf 1333122667527872550) (lf 139646433067036) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 62128917192781) (lf 1080990362460094566) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735783)) (node (node (lf 1155085) (lf 128651921014836) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 116553870311464) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568620961942) (lf 882795696045457444) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 1008900880973791256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1053947873035026484) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315920) (lf 5903624713299868942348) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326247)) (node (node (lf 14966579351) (lf 131948911853596) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 9372026953419035902006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 7674755343157132083220) (lf 135805726941383) (lf 135805726941383)) (lf 3514795))) (node (node (node (lf 1597575) (lf 139646432673803) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 123153356161052) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 972854494453497868) (lf 6107603027) (lf 6107603027)) (lf 9372022478413690945710)) (node (node (lf 1187975) (lf 131950724382792) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1144046255204073512) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 972870987127914538) (lf 1794139) (lf 1794139)) (lf 140204243271902)) (node (node (lf 30238650343447) (lf 100063611633688) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 126450682921012) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714698912) (lf 6272586616372495335436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162431)) (node (node (lf 123708011454623) (lf 100059182432284) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098593321030) (lf 8855473088855513284672) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 57731273269289) (lf 1044936279357980704) (lf 57731273269289) (lf 57731273269289)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 131948911853579) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 1080958476085461032) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 1044916486538067988) (lf 119311307530437) (lf 119311307530437)) (lf 132507057856721)) (node (node (lf 3288473613) (lf 123154362990688) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8855301941074556616748) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 882809989696618558) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 139646433034264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624206496) (lf 1144034160575987764) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906660549) (lf 7969786150348663422988) (lf 15906660549) (lf 15906660549)) (lf 3244363)) (node (node (lf 11476983971) (lf 981884780365135900) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1080990361923141704) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245291) (lf 7674737338654227218470) (lf 131407546245291) (lf 131407546245291)) (lf 3416479))) (node (node (node (lf 1630343) (lf 105562444922932) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 100060658843688) (lf 16040583343) (lf 16040583343)) (node (lf 16577716441) (lf 891797397742075930) (lf 16577716441) (lf 16577716441)) (lf 2023635)) (node (node (lf 1204243) (lf 126450682527768) (lf 1204243) (lf 1204243)) (node (lf 12819259563) (lf 100060390408244) (lf 12819259563) (lf 12819259563)) (node (lf 15101321435) (lf 1071965572093034566) (lf 15101321435) (lf 15101321435)) (lf 3490073)) (node (node (lf 4228128799) (lf 123153356161048) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 864791192066850870) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 8781370836397368541204) (lf 56631493189671) (lf 56631493189671)) (lf 3539285)) (node (node (lf 88858040197222780681601030) (lf 5100863516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 131949449314380) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 936859785516154954) (lf 1957999) (lf 1957999)) (lf 9060319256)))) (node (node (node (node (lf 548875) (lf 9328721948) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1053958868151468060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 1144046255204139120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773485287)) (node (node (lf 81000834017446539126980612) (lf 9060679732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 8053686312) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1044925282631090212) (lf 66526963769429) (lf 66526963769429)) (lf 206716307161192)) (node (node (lf 46732801155093) (lf 105557411659800) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732696719620923834398) (lf 5100863540) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212121) (lf 6493920523659648335884) (lf 123710025212121) (lf 123710025212121)) (lf 3326251)) (node (node (lf 53328528793629) (lf 819749693805658140) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035941177349128326) (lf 105561169920064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 828753600967917590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383))) (node (node (node (lf 1335443) (lf 9328558120) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 126451891093532) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 720657313366802452) (lf 14295916691) (lf 14295916691)) (lf 62129856716849)) (node (node (lf 1302667) (lf 131950455947340) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 94563100688428) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 936845488643768368) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1148553160883421374)) (node (node (lf 10256632915856606773254) (lf 1053947873035026456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833759) (lf 139646433067060) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 123158188531870) (lf 116553870114844) (lf 123158188531870) (lf 123158188531870)) (node (lf 99739700883462732043010058) (lf 116553870311496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 1044936279626416164) (lf 66527500509225) (lf 66527500509225)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 139646432772107) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 105557411659816) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 747680010642702358) (lf 121510599237781) (lf 121510599237781)) (lf 1085498367919587536)) (node (node (lf 5436219409) (lf 126452897874022) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 981879282807144492) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 891820487486259268) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 18143888236565) (lf 139646433067032) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 123153356161076) (lf 5033730115) (lf 5033730115)) (node (lf 15637979301) (lf 936849886958714892) (lf 15637979301) (lf 15637979301)) (lf 3490125)) (node (node (lf 15235113123) (lf 1080963973643681820) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 131949449314376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 129207851638955) (lf 7969786166841337839658) (lf 129207851638955) (lf 129207851638955)) (lf 3441023))) (node (node (node (lf 9195012228) (lf 9060319284) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446959) (lf 105557948629032) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577667223) (lf 792721504474628128) (lf 16577667223) (lf 16577667223)) (lf 1728691)) (node (node (lf 5570207763) (lf 139646432673816) (lf 5570207763) (lf 5570207763)) (node (lf 12752142506) (lf 1008906378532012084) (lf 12752142506) (lf 12752142506)) (node (lf 15101321375) (lf 1044946173352017994) (lf 15101321375) (lf 15101321375)) (lf 3326235)) (node (node (lf 6375596059) (lf 139646433427480) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1008906378532159542) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 7231871355800711905300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987)) (node (node (lf 127005875298467) (lf 126450682888220) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 8855473099850629562452) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929839) (lf 999917876880851032) (lf 62129856929839) (lf 62129856929839)) (lf 123154362794008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807454731) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1035947767908483100) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 738667313829806092) (lf 132506252353743) (lf 132506252353743)) (lf 140203773485231)) (node (node (lf 79174300680324) (lf 981884780365135883) (lf 79174300680324) (lf 79174300680324)) (node (lf 1080969475564880044) (lf 116556286296104) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426865689) (lf 882796795557085222) (lf 66526426865689) (lf 66526426865689)) (lf 1933532)) (node (node (lf 10000416900) (lf 119852807651352) (lf 10000416900) (lf 10000416900)) (node (lf 12953575599) (lf 126450682888244) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179297) (lf 7305577262904345001996) (lf 123710025179297) (lf 123710025179297)) (lf 3309873)) (node (node (lf 53328528777233) (lf 954857684640038940) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 828750302701420570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387))) (node (node (node (lf 1089541) (lf 9328721960) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1144042956669141020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 101165002981396) (lf 14698569923) (lf 14698569923)) (lf 13577312605488242360368)) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1035922479140732972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 107764488667204) (lf 122610379350219) (lf 122610379350219)) (lf 3350935)) (node (node (lf 18143619768341) (lf 5100863512) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1080980466318344244) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 7453223273088327909388) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 1335331) (lf 128649974415388) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 1035944469373550664) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 882806693175001126) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 954857684640038923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 119852807651368) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 891795198718820374) (lf 990910679573217428) (lf 990910679573217428)) (lf 1085497268139327664)) (node (node (lf 14026940557) (lf 139647305891960) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 94566053642284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160135155924) (lf 999906878543347780) (lf 123160135155924) (lf 123160135155924)) (lf 3178773)) (node (node (lf 1946378253) (lf 1080980466318344216) (lf 1946378253) (lf 1946378253)) (node (lf 13356277955) (lf 126451891093556) (lf 13356277955) (lf 13356277955)) (node (lf 127558517031076) (lf 6125012668180596998164) (lf 127558517031076) (lf 127558517031076)) (lf 3260753)) (node (node (lf 88253503491431971867082756) (lf 954868679756480540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465223) (lf 1144030862041055308) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 972881985465417790) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9059926027))) (node (node (node (lf 106507) (lf 116557561364532) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1144019866924613672) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716423) (lf 909815094786474016) (lf 16577716423) (lf 16577716423)) (lf 8121147495)) (node (node (lf 10134659219) (lf 123151745089560) (lf 10134659219) (lf 10134659219)) (node (lf 104465551409306) (lf 100063611633716) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114587355) (lf 1071971069651173456) (lf 17114587355) (lf 17114587355)) (lf 3277089)) (node (node (lf 10805829787) (lf 105557411561500) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 1144014369366573110) (lf 14295801989) (lf 14295801989)) (node (lf 135805726957799) (lf 891813891221798932) (lf 135805726957799) (lf 135805726957799)) (lf 3244383)) (node (node (lf 1035927981061849222) (lf 139646433034268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1080980466855444564) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 8781560015069509140550) (lf 61030076833839) (lf 61030076833839)) (lf 9060679704)))) (node (node (node (node (lf 1335429) (lf 131948911755275) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1144034160575987740) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 882782501905924108) (lf 131955422773392) (lf 131955422773392)) (lf 9372026984762366017710)) (node (node (lf 647199) (lf 5100863495) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 123153356161064) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1044926382142717990) (lf 66526426767385) (lf 66526426767385)) (lf 1720444884563640382)) (node (node (lf 116558232961156) (lf 131948911951896) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 139646433034292) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890896033) (lf 8191020978444014092300) (lf 123709890896033) (lf 123709890896033)) (lf 3473717)) (node (node (lf 53330676293657) (lf 1053936877918584860) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 981890279936835648) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 882806692772347936) (lf 62129454243913) (lf 62129454243913)) (lf 3342703))) (node (node (node (lf 4630683653) (lf 123151745089547) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 94561490010152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 909808497716707348) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 132507192107185)) (node (node (lf 1695919) (lf 119856096542810) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 1144008871808237612) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 118759604944984) (lf 121510733373595) (lf 121510733373595)) (lf 3383707)) (node (node (lf 1261056275853262868) (lf 126450682888216) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691323553) (lf 1035947767908483124) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 7674593209172499939340) (lf 15772442819) (lf 15772442819)) (lf 3457353)) (node (node (lf 11208532131) (lf 864791188308672540) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173196812426) (lf 1144030862041055304) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1630363545428901930) (lf 972878685722574886) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506553))) (node (node (node (lf 581639) (lf 1053936877918584843) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 131948911951912) (lf 12819226795) (lf 12819226795)) (node (lf 14967054547) (lf 1044917586049695766) (lf 14967054547) (lf 14967054547)) (lf 811059)) (node (node (lf 11879587985) (lf 105557411463192) (lf 11879587985) (lf 11879587985)) (node (lf 12886417590) (lf 9371900847131911159852) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701855) (lf 936857583271673926) (lf 69825498701855) (lf 69825498701855)) (lf 3277079)) (node (node (lf 1946329101) (lf 119854821228568) (lf 1946329101) (lf 1946329101)) (node (lf 13624729795) (lf 1144042956669141044) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 8781343814799604269076) (lf 61029942616135) (lf 61029942616135)) (lf 3391829)) (node (node (lf 1368103) (lf 1053947873035026460) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1144037459110920268) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 909835988728627270) (lf 15906726061) (lf 15906726061)) (lf 9328361496))) (node (node (node (lf 1155211) (lf 123151745187851) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 126450682888232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621060294) (lf 747687707224096804) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 7986798647)) (node (node (lf 10403111059) (lf 94561490010136) (lf 10403111059) (lf 10403111059)) (node (lf 434221) (lf 954868679756480564) (lf 434221) (lf 434221)) (node (lf 9371954918371161129118) (lf 1044957168468295774) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211559)) (node (node (lf 10671579287) (lf 119852807553052) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 8855446061760190873654) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1071957876316946452) (lf 128108608413863) (lf 128108608413863)) (lf 3408225)) (node (node (lf 57727112241189) (lf 126450682920988) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 1035951067651424352) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090855) (lf 8781695125257353756746) (lf 132507192090855) (lf 132507192090855)) (lf 94567328481308))))) (node (node (node (node (node (lf 548869) (lf 105562444922908) (lf 548869) (lf 548869)) (node (lf 1333122667527872548) (lf 981901273039798300) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 62128917192777) (lf 1144040757646000230) (lf 62128917192777) (lf 62128917192777)) (lf 132507192058031)) (node (node (lf 42334217805837) (lf 128652189450292) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 123151745384488) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568218308758) (lf 891802895300214820) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16577781943)) (node (node (lf 1220629) (lf 94566053412888) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 1080969471201902644) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 6051198665889813790732) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457321)) (node (node (lf 14966841503) (lf 8053391388) (lf 14966841503) (lf 14966841503)) (node (lf 127007486173379) (lf 954868679756546112) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 7969930269934786052116) (lf 135805726941351) (lf 135805726941351)) (lf 3359079))) (node (node (node (lf 1204363) (lf 3489988615) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 1144037459110920220) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1745107) (lf 1044912088491556876) (lf 1745107) (lf 1745107)) (lf 1974385)) (node (node (lf 1302673) (lf 139646433034251) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 819749693805723692) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 101166882029616) (lf 52232909840411) (lf 52232909840411)) (lf 140204243271870)) (node (node (lf 84022336846697872777953286) (lf 105557948629016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325167) (lf 128649974612020) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976446263456) (lf 828747003226963980) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277119)) (node (node (lf 123708011454609) (lf 105557411659804) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535098593321028) (lf 8855491103254022799424) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642313) (lf 828753601907441700) (lf 66528037642313) (lf 66528037642313)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 131950724382760) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 94566053412904) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1071938084302340116) (lf 119311307530389) (lf 119311307530389)) (lf 132507057856689)) (node (node (lf 5435957261) (lf 1144037459715145824) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 864785694508711980) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 891817188951375934) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326221)) (node (node (lf 14698143899) (lf 116553870311448) (lf 14698143899) (lf 14698143899)) (node (lf 106115221553312) (lf 1035951066443415604) (lf 106115221553312) (lf 106115221553312)) (node (lf 15235326117) (lf 882806691430170636) (lf 15235326117) (lf 15235326117)) (lf 3375437)) (node (node (lf 12013854883) (lf 1008906378532012060) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 126451891093576) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 8560226090190170095654) (lf 131407411962059) (lf 131407411962059)) (lf 3359103))) (node (node (node (lf 79174032212100) (lf 9060286516) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 1035927976698888232) (lf 1450033) (lf 1450033)) (node (lf 14967054487) (lf 936833394015862810) (lf 14967054487) (lf 14967054487)) (lf 2023603)) (node (node (lf 1543675923) (lf 128649974218776) (lf 1543675923) (lf 1543675923)) (node (lf 12819259547) (lf 100060658843700) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862875) (lf 936859782294929482) (lf 140202833862875) (lf 140202833862875)) (lf 3522841)) (node (node (lf 6375612447) (lf 1144037459110920216) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 9371810780636921724982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 6272631656766815633428) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)) (node (node (lf 88859811084653856798556166) (lf 116553870278684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 139646433427532) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 972891881070067792) (lf 62129856929895) (lf 62129856929895)) (lf 116557292929048)))) (node (node (node (node (lf 286739) (lf 5100503051) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 1080980466318344220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901283135817486237712) (lf 666609719791747084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 131407411994831)) (node (node (lf 81000834017453136398098442) (lf 8053489675) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030833297) (lf 1035944469373550632) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332377) (lf 1071946880395362340) (lf 53332287332377) (lf 53332287332377)) (lf 206716307161176)) (node (node (lf 46732801187861) (lf 4832264216) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251527134608588390430) (lf 116553870278708) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212113) (lf 828743704692031500) (lf 123710025212113) (lf 123710025212113)) (lf 3391789)) (node (node (lf 53328528793625) (lf 864785690750451740) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120453701) (lf 1035933474257207360) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 936849887629803542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083))) (node (node (node (lf 1597587) (lf 100059182333959) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1144040757645852700) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 738671711876317204) (lf 1794259) (lf 1794259)) (lf 62129454063665)) (node (node (lf 1433739) (lf 8053686279) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 954857684640104492) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 972874285662797872) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195139)) (node (node (lf 12282159251) (lf 1080969471201902616) (lf 12282159251) (lf 12282159251)) (node (lf 9371810785588483047582) (lf 1008922871206674484) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892579) (lf 6125039685380314759180) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 1008911880453079184) (lf 119852807651356) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291179273090748661770) (lf 126450682921032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 828755801064947750) (lf 16175145191) (lf 16175145191)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 94567328546860) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 4832264232) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 792716006916489238) (lf 119311307415701) (lf 119311307415701)) (lf 1085498367919587504)) (node (node (lf 9731940489) (lf 126453166309478) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1008900880974020652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 909834885995774020) (lf 15101305051) (lf 15101305051)) (lf 3260687)) (node (node (lf 18143888236557) (lf 1008922871206674456) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1144037459110920244) (lf 5033746499) (lf 5033746499)) (node (lf 15906414757) (lf 1044936278015803404) (lf 15906414757) (lf 15906414757)) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 100063611633692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920055308) (lf 1144046255204073544) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458690250) (lf 8560199070791429079082) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473791))) (node (node (node (lf 9664798854) (lf 5100699659) (lf 9664798854) (lf 9664798854)) (node (lf 35737416605737) (lf 1035933474257109032) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 101165808287776) (lf 14967005383) (lf 14967005383)) (lf 135255098540210)) (node (node (lf 1812127763) (lf 3489988632) (lf 1812127763) (lf 1812127763)) (node (lf 12752142490) (lf 1035927976698888244) (lf 12752142490) (lf 12752142490)) (node (lf 140202833862863) (lf 972891877848842320) (lf 140202833862863) (lf 140202833862863)) (lf 3178785)) (node (node (lf 4228112407) (lf 94560953106460) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692805) (lf 1080963973643829302) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407277777123) (lf 6494019607249497178132) (lf 131407277777123) (lf 131407277777123)) (lf 3473755)) (node (node (lf 127005875364007) (lf 128649974579228) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1035944470581657684) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 1044953873154637912) (lf 69826572574823) (lf 69826572574823)) (lf 123154631229464)))) (node (node (node (node (lf 1106053) (lf 119856096296988) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1053962166686400540) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 765688911594078220) (lf 132506252353681) (lf 132506252353681)) (lf 140203773452495)) (node (node (lf 94567664820362) (lf 1053942375476805643) (lf 94567664820362) (lf 94567664820362)) (node (lf 1080961229026328720) (lf 1144030862041055272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769417) (lf 891803994811842598) (lf 66526963769417) (lf 66526963769417)) (lf 2089087)) (node (node (lf 116558232961156) (lf 123151745187864) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575583) (lf 128649974579252) (lf 12953575583) (lf 12953575583)) (node (lf 123710025113761) (lf 7453151215494289850380) (lf 123710025113761) (lf 123710025113761)) (lf 3326257)) (node (node (lf 53330676293661) (lf 981879282806915100) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874311) (lf 8855392024062220468288) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 7453205266386399789082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 5100601351) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907620) (lf 131949449314332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 855765302188163092) (lf 14698569875) (lf 14698569875)) (lf 1657386792259289136)) (node (node (lf 1695879) (lf 116557293224020) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 1053936877918650412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 108864000294982) (lf 122610379350171) (lf 122610379350171)) (lf 3482023)) (node (node (lf 48929945346069) (lf 116553870278680) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362477601) (lf 116556286296116) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 7969732107153134878732) (lf 15772475619) (lf 15772475619)) (lf 3293511)) (node (node (lf 2617548835) (lf 131948911951900) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 1053958868151468104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 891813892429758502) (lf 58830516477995) (lf 58830516477995)) (lf 3424633))) (node (node (node (lf 1105927) (lf 981879282806915083) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 123151745187880) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 909809597228335126) (lf 972894631594852500) (lf 972894631594852500)) (lf 974947)) (node (node (lf 10805715081) (lf 2684583960) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1144008871808401452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1044942874817134660) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 18143888187405) (lf 116556286296088) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1144040757645852724) (lf 13624713411) (lf 13624713411)) (node (lf 129757540286628) (lf 828747003763834900) (lf 129757540286628) (lf 129757540286628)) (lf 3293521)) (node (node (lf 11611185315) (lf 981890277923356700) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 119854821228620) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 909834889216999492) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 100064618266635))) (node (node (node (lf 221195) (lf 119852807651339) (lf 221195) (lf 221195)) (node (lf 62125695672337) (lf 5100863528) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966907031) (lf 936836692550746144) (lf 14966907031) (lf 14966907031)) (lf 8121147447)) (node (node (lf 10403094675) (lf 126450682626072) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 1144014369366392884) (lf 532533) (lf 532533)) (node (lf 14967070879) (lf 999917873659625560) (lf 14967070879) (lf 14967070879)) (lf 3326241)) (node (node (lf 10805829783) (lf 4832165916) (lf 10805829783) (lf 10805829783)) (node (lf 116561454579844) (lf 8265096208204882935862) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777095) (lf 972878684514615316) (lf 131407277777095) (lf 131407277777095)) (lf 3277151)) (node (node (lf 1035927981531652230) (lf 116553870311452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 9372026969911710318676) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 8560226107782356140102) (lf 69826438324303) (lf 69826438324303)) (lf 139646432641035)))) (node (node (node (node (lf 1597573) (lf 131950724382748) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1035951066443415580) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 891789701160681484) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8855513644349823500462)) (node (node (lf 647215) (lf 9328754760) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1080990361923141672) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210304249880) (lf 792727002032767018) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1720444884563509310)) (node (node (lf 14228299908) (lf 8053489688) (lf 14228299908) (lf 14228299908)) (node (lf 140200686117023) (lf 116553870311476) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 8559955859918876213260) (lf 123709622460577) (lf 123709622460577)) (lf 3359031)) (node (node (lf 87045020344130017658339344) (lf 1080958476085461020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745221) (lf 8634085138372831739968) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243881) (lf 891813892027105312) (lf 62129454243881) (lf 62129454243881)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 126452897726504) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 864785690750451752) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 936830095480979476) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 132507192074449)) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 819749695013699628) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 122058139828318) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 1261056276323049494) (lf 128649974579224) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 106115288670369) (lf 1053962166686400564) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 8560036924712169029644) (lf 15772442787) (lf 15772442787)) (lf 3490121)) (node (node (lf 11476967587) (lf 100060390408220) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 119854821228616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 999900283486847014) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539321))) (node (node (node (lf 1122439) (lf 94567329103916) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8053489704) (lf 16040452267) (lf 16040452267)) (node (lf 14564352199) (lf 720660611901685786) (lf 14564352199) (lf 14564352199)) (lf 679987)) (node (node (lf 14027071633) (lf 4832067608) (lf 14027071633) (lf 14027071633)) (node (lf 1515702) (lf 9371981911925203976236) (lf 1515702) (lf 1515702)) (node (lf 12913153249393756454942) (lf 972886380290703430) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293463)) (node (node (lf 1302559) (lf 1035951066443415576) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 131949449314356) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 6125039689778361270292) (lf 61029942616103) (lf 61029942616103)) (lf 3424597)) (node (node (lf 56627600613411) (lf 1080969471201902620) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731147) (lf 126451891093580) (lf 7449731147) (lf 7449731147)) (node (lf 1974509) (lf 936857586492899398) (lf 1974509) (lf 1974509)) (lf 9060024344))) (node (node (node (lf 1269899) (lf 123154631229492) (lf 1269899) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 131948912115752) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917878626533526) (lf 765702105733611556) (lf 999917878626533526) (lf 999917878626533526)) (lf 17114783975)) (node (node (lf 12013723795) (lf 864785690750451736) (lf 12013723795) (lf 12013723795)) (node (lf 434205) (lf 981890277923356724) (lf 434205) (lf 434205)) (node (lf 1843297) (lf 1071984263790706792) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 12819095707) (lf 123151745089564) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 1008906380142968886) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526599) (lf 7453367392674450538516) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)) (node (node (lf 57727649128487) (lf 128649974611996) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434569) (lf 9371981940512506298464) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 8781695128555888640080) (lf 140203907735787) (lf 140203907735787)) (lf 9060122652))))) (node (node (node (node (node (lf 155659) (lf 9060286492) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1008922871206674460) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1080992561483350122) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 80999653353768227677749252) (lf 131948911951883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607919) (lf 128649974612008) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 936838891574001700) (lf 1777753) (lf 1777753)) (lf 2023607)) (node (node (lf 29139004497941) (lf 1144008871808172056) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216672799) (lf 105561169854516) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738332016672) (lf 6124985642184786214924) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195179)) (node (node (lf 1318945) (lf 139646432772124) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 1008911876090298432) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 8560262109091584475156) (lf 131407143297191) (lf 131407143297191)) (lf 3408231))) (node (node (node (lf 1335435) (lf 9060122664) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1053968763756265500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 675621317093015572) (lf 14698586323) (lf 14698586323)) (lf 62129856913489)) (node (node (lf 1433745) (lf 139647305891912) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 864785690750517292) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275530) (lf 882802293115224112) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 140204243140798)) (node (node (lf 10256524826167014998022) (lf 954868679756480536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325151) (lf 131948912148532) (lf 17114325151) (lf 17114325151)) (node (lf 1013430876934635680) (lf 7305604284502109274124) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3350935)) (node (node (lf 105563922088080) (lf 4832264220) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663051) (lf 1053947873974894656) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7969759141945038684196) (lf 66528037642281) (lf 66528037642281)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 9060679720) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1144008871808172072) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 720658412878430230) (lf 117112149942421) (lf 117112149942421)) (lf 132507057660081)) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 9371810775139363586092) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867162) (lf 936853185225162814) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162383)) (node (node (lf 14698111123) (lf 123151745384472) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 1053965465221333044) (lf 1597507) (lf 1597507)) (node (lf 15906709701) (lf 891813890684928012) (lf 15906709701) (lf 15906709701)) (lf 3391821)) (node (node (lf 15235080355) (lf 1035927976698888220) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 1144040757645852744) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962027) (lf 8781587019075087368230) (lf 131407411962027) (lf 131407411962027)) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 4832264203) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622125) (lf 1080963973643681832) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577667271) (lf 738678308946083872) (lf 16577667271) (lf 16577667271)) (lf 1859795)) (node (node (lf 1812111379) (lf 131948911755288) (lf 1812111379) (lf 1812111379)) (node (lf 12819194011) (lf 954863182198259764) (lf 12819194011) (lf 12819194011)) (node (lf 15101321423) (lf 972888579313958986) (lf 15101321423) (lf 15101321423)) (lf 3162395)) (node (node (lf 2080595991) (lf 1144040757645852696) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 100060658991158) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 6493992585651732906004) (lf 65427854647335) (lf 65427854647335)) (lf 3359067)) (node (node (lf 88859811120685952419553286) (lf 119852807815196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 981901275053113428) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574827) (lf 1044949475108126800) (lf 69826572574827) (lf 69826572574827)) (lf 116557561364504)))) (node (node (node (node (lf 548883) (lf 116557292929052) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 116556286296092) (lf 11745468587) (lf 11745468587)) (node (lf 101553901350691461298487312) (lf 693631317556019212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 131407411994799)) (node (node (lf 95117487743109) (lf 9329115188) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607889) (lf 1053958868151468072) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865737) (lf 792724803009511462) (lf 66526426865737) (lf 66526426865737)) (lf 206716307046488)) (node (node (lf 46732801122309) (lf 5100699672) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732696719070564040734) (lf 119852807815220) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025212065) (lf 7010429357724455305228) (lf 123710025212065) (lf 123710025212065)) (lf 3178801)) (node (node (lf 35736342732825) (lf 94562832187420) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 105561169952832) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 1044936278686892054) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851))) (node (node (node (lf 1597603) (lf 100059182333963) (lf 1597603) (lf 1597603)) (node (lf 130303739125925) (lf 1080992560946429980) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 747678911131074580) (lf 1728707) (lf 1728707)) (lf 1657386792662138960)) (node (node (lf 1695883) (lf 9329115212) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 981879282806980652) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 1044931879700856880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227907)) (node (node (lf 12282224791) (lf 105561169854488) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1035944469373550644) (lf 1581121) (lf 1581121)) (node (lf 1925347) (lf 828750301761896460) (lf 1925347) (lf 1925347)) (lf 3211591)) (node (node (lf 1008911880453079184) (lf 123151745187868) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385788735498) (lf 8053686344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108036326) (lf 828759099599880230) (lf 16108036326) (lf 16108036326)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 94567060308012) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 5100699688) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 101165137199126) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367919390896)) (node (node (lf 10805715085) (lf 128652189565034) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1035922479140896812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 936856483760046148) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 15944730714125) (lf 1035944469373550616) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1053968763756265524) (lf 5570617411) (lf 5570617411)) (node (lf 129757943185604) (lf 7969930265536739541004) (lf 129757943185604) (lf 129757943185604)) (lf 3211601)) (node (node (lf 1351717) (lf 105557948629020) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 139646433427528) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 972878686393663536) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506559))) (node (node (node (lf 9664798852) (lf 9328754740) (lf 9664798852) (lf 9664798852)) (node (lf 26941055115281) (lf 1080969471201902632) (lf 26941055115281) (lf 26941055115281)) (node (lf 14967005335) (lf 882793497022201888) (lf 14967005335) (lf 14967005335)) (lf 2023543)) (node (node (lf 3422740499) (lf 4832165912) (lf 3422740499) (lf 3422740499)) (node (lf 12752076954) (lf 1053942375476805684) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862815) (lf 999913475613114448) (lf 140202833862815) (lf 140202833862815)) (lf 3211553)) (node (node (lf 6375596055) (lf 3489988636) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 100063611781174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7674638249566820237332) (lf 128108608643271) (lf 128108608643271)) (lf 3490139)) (node (node (lf 819750800901554310) (lf 131948912115740) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 8855491114249139077204) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574799) (lf 1071975470918910040) (lf 69826572574799) (lf 69826572574799)) (lf 126452897726488)))) (node (node (node (node (lf 1138821) (lf 126450682527755) (lf 1138821) (lf 1138821)) (node (lf 15771984035) (lf 1080983764853276700) (lf 15771984035) (lf 15771984035)) (node (lf 131956429430990) (lf 792710509358350348) (lf 131956429430990) (lf 131956429430990)) (lf 140203773452463)) (node (node (lf 94567463469188) (lf 1080963973643681803) (lf 94567463469188) (lf 94567463469188)) (node (lf 1080969475564880016) (lf 1035951066443415592) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287234073) (lf 936839991085629478) (lf 53332287234073) (lf 53332287234073)) (lf 69826438225983)) (node (node (lf 14228299922) (lf 126450682724376) (lf 14228299922) (lf 14228299922)) (node (lf 17114341567) (lf 131948912115764) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 7674512144379207122956) (lf 123709890961617) (lf 123709890961617)) (lf 3375413)) (node (node (lf 35736342700049) (lf 1008900880973791260) (lf 35736342700049) (lf 35736342700049)) (node (lf 57730333745223) (lf 954868682172563520) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 828753601236353050) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 116557292929064) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 1144046255204073500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 882786899952435220) (lf 1744981) (lf 1744981)) (lf 132507192107241)) (node (node (lf 1433759) (lf 116557561659476) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 1080958476085526572) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733439179) (lf 111063023550538) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 48930482233367) (lf 119852807815192) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 1144030862041055284) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 2885984291) (lf 8053489692) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576127045770) (lf 1080980466318344264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630363545429098570) (lf 909828290939273254) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251))) (node (node (node (lf 188423) (lf 1008900883591462956) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 126450682724392) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 936831194992607254) (lf 990909030104334484) (lf 990909030104334484)) (lf 974931)) (node (node (lf 11879456905) (lf 94560953008152) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 94566053675052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1071964472581406788) (lf 69825498701915) (lf 69825498701915)) (lf 3211543)) (node (node (lf 2214830101) (lf 1144030862041055256) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 1080992560946430004) (lf 14161584323) (lf 14161584323)) (node (lf 129757942939812) (lf 7453178241490100633620) (lf 129757942939812) (lf 129757942939812)) (lf 3342673)) (node (node (lf 11611185285) (lf 1008911876090232860) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 1035951066443415628) (lf 7449747535) (lf 7449747535)) (node (lf 16175177963) (lf 936856486981271620) (lf 16175177963) (lf 16175177963)) (lf 123154362793995))) (node (node (node (lf 352267) (lf 119856096297012) (lf 352267) (lf 352267)) (node (lf 62126769446953) (lf 116553870278696) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577716375) (lf 972865489569775648) (lf 16577716375) (lf 16577716375)) (lf 8523800679)) (node (node (lf 12013707411) (lf 131948911853592) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 105557948629044) (lf 532525) (lf 532525)) (node (lf 17114587343) (lf 1044953869933412440) (lf 17114587343) (lf 17114587343)) (lf 3195173)) (node (node (lf 12819112095) (lf 5100601372) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 954863184614424630) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 999900282278887444) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 119852807847964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1144030862041350228) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 8781587036667273412678) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 2684583943)))) (node (node (node (node (lf 1204359) (lf 8053293067) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1053965465221333020) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430928) (lf 909804099670196236) (lf 131956429430928) (lf 131956429430928)) (lf 9372026984762365821102)) (node (node (lf 81605370723245044590002182) (lf 123151745351687) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 1144040757645852712) (lf 1499315) (lf 1499315)) (node (lf 15101272277) (lf 882798994580340778) (lf 15101272277) (lf 15101272277)) (lf 140204310388959)) (node (node (lf 1237015) (lf 139646432870424) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 119852807847988) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 8781316788803793485836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424567)) (node (node (lf 87046200935750735069642768) (lf 94566053412892) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333810761) (lf 1008911877701107776) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 936849888300892192) (lf 66527500755017) (lf 66527500755017)) (lf 3408241))) (node (node (node (lf 9463472261) (lf 128649974317063) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 94562832187432) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 972858892500008980) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 132507192074417)) (node (node (lf 1187857) (lf 1080987064931844192) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 7822239236948668891180) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 127555697967208) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 1261056276323049492) (lf 131948912115736) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115624272048) (lf 1080983764853276724) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638225093) (lf 7453250294686092181516) (lf 15638225093) (lf 15638225093)) (lf 3162443)) (node (node (lf 12013838499) (lf 100060658843676) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 1035951066443415624) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 1044936279760633894) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3187075))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 139646432870440) (lf 12819226791) (lf 12819226791)) (node (lf 14564352151) (lf 101165405634586) (lf 14564352151) (lf 14564352151)) (lf 1666396739890462770)) (node (node (lf 14027202705) (lf 5100503064) (lf 14027202705) (lf 14027202705)) (node (lf 12886417590) (lf 9372026947921477763116) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424664121374) (lf 999907978054975558) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326231)) (node (node (lf 2214846491) (lf 1053965465221333016) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1144046255204073524) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 828750302298767380) (lf 57731273252903) (lf 57731273252903)) (lf 3473749)) (node (node (lf 56628003282983) (lf 105561169854492) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 1144040757645852748) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 1044943977549987910) (lf 16175177901) (lf 16175177901)) (lf 9060122648))) (node (node (node (lf 1400971) (lf 126452897726516) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 8053653544) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568621060246) (lf 792723703497883684) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2089207)) (node (node (lf 12013756563) (lf 94562832187416) (lf 12013756563) (lf 12013756563)) (node (lf 368669) (lf 1008911876090232884) (lf 368669) (lf 368669)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3260711)) (node (node (lf 14966579355) (lf 126450682626076) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 7674728321559367811092) (lf 131407143526567) (lf 131407143526567)) (lf 3473761)) (node (node (lf 57727649128485) (lf 131948912148508) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395977) (lf 1080987063925211232) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090831) (lf 3489890315))))) (node (node (node (node (node (lf 286731) (lf 4832067595) (lf 286731) (lf 286731)) (node (lf 10994466657705893576714) (lf 1035944469373550620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192721) (lf 1144042956669255786) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735727)) (node (node (lf 81000833945388945089052676) (lf 131950724382772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 131948912148520) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 972867688593031204) (lf 53332287332425) (lf 53332287332425)) (lf 1693419988264484952)) (node (node (lf 46731190542357) (lf 100059182432280) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732417495893667069982) (lf 1144019866924613684) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401054597152) (lf 6272559594774731063308) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309867)) (node (node (lf 35736342749213) (lf 94561490010140) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503843527) (lf 1080969471201968192) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 8781695095570539806740) (lf 135805189808295) (lf 135805189808295)) (lf 3424615))) (node (node (node (lf 1597579) (lf 3489988619) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1080990361923141660) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 693635715602530324) (lf 14295916739) (lf 14295916739)) (lf 62129856913457)) (node (node (lf 1695889) (lf 123154362794060) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 94562832252972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 891809492369981488) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 140203706269886)) (node (node (lf 10256632915856673923078) (lf 1008911876090232856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833775) (lf 8053686324) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 7453178237092054122508) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 123156108132496) (lf 5100699676) (lf 123156108132496) (lf 123156108132496)) (node (lf 58829979623499) (lf 9372026958916594040896) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129453998121) (lf 7969786163542802956324) (lf 62129453998121) (lf 62129453998121)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 9329115176) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 100059182432296) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 738672811387944982) (lf 121510599237829) (lf 121510599237829)) (lf 132506789224625)) (node (node (lf 5436088337) (lf 1080990363466727526) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 954857684640268332) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 972881982244192318) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 981871590588432522) (lf 8053686296) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1080987063388209204) (lf 4765294659) (lf 4765294659)) (node (lf 15906709669) (lf 909828289194442764) (lf 15906709669) (lf 15906709669)) (lf 3457357)) (node (node (lf 12013887651) (lf 1053942375476805660) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 128650914381896) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411765419) (lf 8560262118987189125158) (lf 131407411765419) (lf 131407411765419)) (lf 3408255))) (node (node (node (lf 79174032212100) (lf 9328721972) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688745) (lf 1144014369366392872) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564253847) (lf 747685508200841248) (lf 14564253847) (lf 14564253847)) (lf 1859763)) (node (node (lf 3422724115) (lf 8053293080) (lf 3422724115) (lf 3422724115)) (node (lf 12013887643) (lf 981884780365135924) (lf 12013887643) (lf 12013887643)) (node (lf 17114603743) (lf 999910177078231114) (lf 17114603743) (lf 17114603743)) (lf 3277083)) (node (node (lf 4228112411) (lf 128650914381848) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 954863182198407222) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798918) (lf 828753600833699860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 123151745351708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1008922872817385556) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929871) (lf 1071971072872398928) (lf 62129856929871) (lf 62129856929871)) (lf 119855827861528)))) (node (node (node (node (lf 548899) (lf 116557561364508) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 1144030862041055260) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461298454544) (lf 720652915320291340) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203773485263)) (node (node (lf 774698310208405636) (lf 139646432870411) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 1080980466318344232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 101166210940966) (lf 48933972287513) (lf 48933972287513)) (lf 1941725)) (node (node (lf 83418980732527781374738436) (lf 116553870114840) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575607) (lf 123151745351732) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 7231790286609372577804) (lf 123710025179345) (lf 123710025179345)) (lf 3244337)) (node (node (lf 53328528777241) (lf 94563100622876) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 1144019866924712000) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 6125039693076896153626) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003))) (node (node (node (lf 7158066364012550996100) (lf 4832165899) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 128650914381852) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 792714907404861460) (lf 1728659) (lf 1728659)) (lf 1657386792662138928)) (node (node (lf 1302663) (lf 1008922873824018516) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 1008900880973856812) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350227) (lf 1071953477465129008) (lf 122610379350227) (lf 122610379350227)) (lf 3318163)) (node (node (lf 819742003734659206) (lf 1144019866924613656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592305) (lf 1053958868151468084) (lf 4362592305) (lf 4362592305)) (node (lf 1859779) (lf 7453205258689818394636) (lf 1859779) (lf 1859779)) (lf 3227975)) (node (node (lf 123158188531856) (lf 126450682724380) (lf 123158188531856) (lf 123158188531856)) (node (lf 129207314800843) (lf 1008922871206674504) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 855785095410728998) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 94563100622859) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 116553870114856) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 882787999464062998) (lf 990910679573217476) (lf 990910679573217476)) (lf 1085498367650955440)) (node (node (lf 11879456909) (lf 1144046255204073483) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1080958476085690412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 972885280779075652) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 1946378261) (lf 1053958868151468056) (lf 1946378261) (lf 1946378261)) (node (lf 6644359235) (lf 1080990361923141684) (lf 6644359235) (lf 6644359235)) (node (lf 129757943185572) (lf 7305586274501646270484) (lf 129757943185572) (lf 129757943185572)) (lf 3244369)) (node (node (lf 29140078370853) (lf 105558217064476) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465227) (lf 116556286296140) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 1044936280431722544) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9059893259))) (node (node (node (lf 1138699) (lf 116557292929076) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 105561169854504) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161600663) (lf 891800696276959264) (lf 14161600663) (lf 14161600663)) (lf 8523817079)) (node (node (lf 5570224147) (lf 116553870016536) (lf 5570224147) (lf 5570224147)) (node (lf 11946770586) (lf 1080963973643681844) (lf 11946770586) (lf 11946770586)) (node (lf 14967070927) (lf 1044949471886901328) (lf 14967070927) (lf 14967070927)) (lf 3244321)) (node (node (lf 6375858207) (lf 100059182333980) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 100063611813942) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643239) (lf 855785094202769428) (lf 128108608643239) (lf 128108608643239)) (lf 3162463)) (node (node (lf 1035923583015338118) (lf 8053653532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1053958869091172436) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324327) (lf 1071984267011932264) (lf 69826438324327) (lf 69826438324327)) (lf 131950455947288)))) (node (node (node (node (lf 1204357) (lf 128649974218763) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 119854821228572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329751184) (lf 101164466110476) (lf 123159329751184) (lf 123159329751184)) (lf 9372026984762366017742)) (node (node (lf 647179) (lf 1144014369366392843) (lf 647179) (lf 647179)) (node (lf 1080969475564863632) (lf 1080987063388209192) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769369) (lf 972868788104658982) (lf 66526963769369) (lf 66526963769369)) (lf 1720444884563640414)) (node (node (lf 116558232961156) (lf 128649974415384) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 8053653556) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961569) (lf 7969660049559096819724) (lf 123709890961569) (lf 123709890961569)) (lf 3391797)) (node (node (lf 53328528744465) (lf 1035922479140667420) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852101) (lf 9371900858127027437632) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642343) (lf 828753601639006240) (lf 66528037642343) (lf 66528037642343)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 123154362794024) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 139646433427484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 891794099207192596) (lf 48933972254741) (lf 48933972254741)) (lf 132507192107217)) (node (node (lf 1695903) (lf 1144030862041055243) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 94566053478444) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 114361558433872) (lf 121510733439131) (lf 121510733439131)) (lf 3547567)) (node (node (lf 48930482233365) (lf 123151745351704) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389089) (lf 1008926169741606964) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (lf 3424585)) (node (node (lf 2886000675) (lf 139646432870428) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398212746) (lf 116556286296136) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1630363545429098538) (lf 936849888703545382) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473785))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 128649974415400) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 972859992011636758) (lf 990910679573102740) (lf 990910679573102740)) (lf 811091)) (node (node (lf 14026940553) (lf 3489890328) (lf 14026940553) (lf 14026940553)) (node (lf 12886417590) (lf 954857687056285740) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701903) (lf 909835985507401798) (lf 69825498701903) (lf 69825498701903)) (lf 3227927)) (node (node (lf 2214830093) (lf 1008926169741606936) (lf 2214830093) (lf 2214830093)) (node (lf 15235326147) (lf 128650914381876) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7969687075554907602964) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 94569074278532) (lf 1035933474257109020) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 123153356161100) (lf 5302214727) (lf 5302214727)) (node (lf 1941739) (lf 1044942878038360132) (lf 1941739) (lf 1941739)) (lf 9059926040))) (node (node (node (lf 614411) (lf 123151745187847) (lf 614411) (lf 614411)) (node (lf 62125695639569) (lf 123151745351720) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577519767) (lf 1044923083607834656) (lf 16577519767) (lf 16577519767)) (lf 8523800631)) (node (node (lf 14161191059) (lf 8053391384) (lf 14161191059) (lf 14161191059)) (node (lf 532509) (lf 105558217064500) (lf 532509) (lf 532509)) (node (lf 17114587295) (lf 1071975467697684568) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 14966595743) (lf 116553870016540) (lf 14966595743) (lf 14966595743)) (node (lf 56629748359235) (lf 9371900852629469298742) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805324288199) (lf 1044936278552674324) (lf 135805324288199) (lf 135805324288199)) (lf 3342687)) (node (node (lf 26940786663461) (lf 123151745384476) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 1144034160576233562) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332299202606) (lf 8560262136579375169606) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 2684583947)))) (node (node (node (node (lf 1335431) (lf 9329115164) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1080987063388209180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 936825697434468364) (lf 1728595) (lf 1728595)) (lf 9372026984762097385646)) (node (node (lf 1187979) (lf 123154362794056) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 128650914381864) (lf 12282388643) (lf 12282388643)) (node (lf 15034163412) (lf 891806193835098154) (lf 15034163412) (lf 15034163412)) (lf 140203773386943)) (node (node (lf 30238247673875) (lf 1008906378532012056) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292319) (lf 123151745384500) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764448) (lf 6125012663782550487052) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522871)) (node (node (lf 87046201075363972919820304) (lf 1144008871808172060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99135754527527676485877828) (lf 9371954901322555981888) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 972878685319921696) (lf 66527500754985) (lf 66527500754985)) (lf 3441009))) (node (node (node (lf 10000343173) (lf 131948911853575) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 1008900880973791272) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 999880490264281108) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 132507191877809)) (node (node (lf 2214731789) (lf 1080987063388209163) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 864785691287486508) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 130854232850542) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 1269787) (lf 8053653528) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 119854821228596) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638225061) (lf 7969759128750899150860) (lf 15638225061) (lf 15638225061)) (lf 3195211)) (node (node (lf 15235063971) (lf 954863182198259740) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 123153356161096) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245347) (lf 1071957877524906022) (lf 131407546245347) (lf 131407546245347)) (lf 3219847))) (node (node (node (lf 1368199) (lf 105557411659787) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 100060390408232) (lf 16040452263) (lf 16040452263)) (node (lf 14967054535) (lf 882790198487318554) (lf 14967054535) (lf 14967054535)) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 116553869918232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1573049) (lf 864791188308672564) (lf 1573049) (lf 1573049)) (node (lf 12913288357932668928030) (lf 1044943974328762438) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424537)) (node (node (lf 2214846487) (lf 1080987063388209176) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 139646433427508) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 7453205263087864905748) (lf 61029808365639) (lf 61029808365639)) (lf 3490133)) (node (node (lf 56628540153895) (lf 1144019866924613660) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 128650914381900) (lf 7449731143) (lf 7449731143)) (node (lf 1941677) (lf 1071965575314260038) (lf 1941677) (lf 1941677)) (lf 9328558104))) (node (node (node (lf 1663115) (lf 126450682724363) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 139646433034280) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108004269683425430) (lf 101166076723236) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17114783927)) (node (node (lf 14161240211) (lf 954857684640038936) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1035933474257109044) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 5682263784414951669772) (lf 53332287299617) (lf 53332287299617)) (lf 3309863)) (node (node (lf 12819095703) (lf 128649974317084) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 1053942376416755766) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 127008828350631) (lf 7969876226739257507860) (lf 127008828350631) (lf 127008828350631)) (lf 3490145)) (node (node (lf 1333122667058085924) (lf 8053686300) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 62127843418185) (lf 1053968764695822438) (lf 62127843418185) (lf 62127843418185)) (lf 132507192090799) (lf 9328558108))))))
set_option maxRecDepth 524288 in
private def p27755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e038808a841701d410543ad80ee0eb23c0c7b50f551d8e3da87868e6f1ed439b471d8f6a1c7236fc7b50dbd1d163e087448e171f0438540118f5a004239ec7ad0ec51b163de86c48e4f1ef439e46e38e4e1b8a3bfc7810efd1db63c0876c8ebf1e043af47498f021d2239dc7810e751e2e3d187908f131e8c3c447478f461d1a39cc7a30e7119763e2865c8f071f143c547778f8a1e0a392c7250f311dd639287768eab1c943aa47298e4a1ca23b9c7750f2d1bd63ca87728de31e5437846ab8f7e1aaa356c7bf0de919763d3865c80231ab400846ab8d560042746c0571d19398603e8e609cbf01f472f4f1f8096391a1d9c07f0765025603c809483db017c0f643b580fe0ed21dcc07f077107c602f81f083df017c0f741f380be07ca10bc07d042d0e260308388825f0174097408f80f2023a049c0790125380603d8e00828f01ec0a3476f80861dba0fac05f03e93c761308ebe9e3705cc74ac05d1d293c6629c802e9e2f17543284d5f819a024603c80909a5f34bc0a581491a2534be697814d1abd09e612080c5066209e278ac1770a22069a789c4f90856131a788c5d904693c3e2fd86a68dcb1ef4372412381c604c40914f0d81e600ba785c173017539ee12d86208d970104032409d8d96027201ec03d00b639ea784c0410edd38b60208e2c80d7028c057806a9e0f03741f280ba9e0b0374781c3e70175018e00f801900c53c0675780889dff035477ec05b00d501b6021806c9df718a42054ef98f521e1277bc33b03593a361228e8c8e5b1cb439fc7bf0e7d3bd603e824f01750ede03f83b69de70a2c05d4ea1813a3a840924ef1893a0dca1ddc07f07753bbe02f82510175059e0b380731ddd07460e882f304f13bbe07582ad1d6d3bb63a5840a8d9f1b3c04e4eeb8d2a0c32774c44b093d3b9e27e8e248d8b1b1404e4e8f9d1e078a3d4c7c10f521972772c64705293b8e198827e9dc313f420747238f2a1c8a74dc011013a3a6c35547078eea1c1a76fc2550c413b7631e8e289db70d0416f47358e4a1cd276cc3350c7a0a52757ceaf01393b5e023822b1dab06ec0eb46c78d8e0272769c33b05bd389604e840f1c4a1b12768c2550c913b3e19a82d49d3b06e474e4ecd81e201740bf812e8f43017c3d04ecb884210e2103c075040d3b2614481d69d8f1d5439286c28d631ac43aa47038f461c0a73bc421092239da35ac6b50ebd1e8612887a09d8b19bc34447678f821d9a761c41d0d151ece3da87b28d9b1b3404e47598f821d62760c0151c953afe1f480ba9d7b0fd427c4ead81963ab2748c05d02fe3a4275dc0411c953ae602d80d700d51bee3d686fa80d3016c01f80689d6f015404e8ea102513ad601f876e8d7b1efc35e4eb39d1209ea753c07500ae06dc75382090df21c163df87049d63015c7534eaf8d8a1ef435d4ead80f200f40474eab8bca28aa754c7350d63027435886ce8d931b2404e472f8f5a1cba753c1b703c53a960208e2a9d4701fc1f180ba8e231c4404e46d78f5a1b5a750c6d70f5a1b22388c6cb0aee048a357c6af0e213a7e2f78ab08da71ef43694e9d84ba017c15d81ec8dcf1e54373472b8f7a1caa74dc7bf0d8d3a66375819c9d0f03140cd809d1d0e1baa74bc0a3051d3a56078812e8db31b643ca86fc8dff1abc37f4e938f8e1e363e0878c9d230af40974e8f8dfe027435786cc9d1b06dc0f04e8b84f23a2604e870d1d0f1ef436247a1837207b2359c6b30f413a1633786991d0738143434e81803639fe01681d69cfb010c0324e7b8196019a704c66f1c11396e30086a28e3f124c20185a31cb51ade35b871e9cf3070c0e2866a9cef10ec3e1c75f0d161ad635a87b88d731ae43e14e758ce216743434e738cde1a6a38bc7c10e2d1ae635c87af0d1539c606d81aa9cdf19bc3454e6d9c6e00ba38dc7c50e3539ae210843a8f571eac32e475b8f6a1d6a370c6b50dc11d963e287649cd303641474e6785d60bb415182169ccb0a3414280ba9cc718d43484e618392096c10b4e5f84ae085a72ec6970c5a1f0c3e2879a9cb71a1c72cc501083b1ecc3da877a882b1054053841c9caf169451e4e55802e00ac1b94e53837a06ec1774e5185d60bbc727c07d0376096410b4e4d862a0baa724c4cf1c91392e02d80689c9306a40d381750679391e07a81109c430d647104e4580fe0fac1ac83ba9c8703c40884e419c8233ac1c98cda9c8338f4677839519b11bde37b87bd0e191c86120827d06121c343de87209c7f029c05b81a69c7b0e741c88cde9c77018434083888aef1e5436c456d871215b42bb866a9c7302b4059802e9c6f06f40df866a88f71a0423d806107d60e2271ac6490ca20954719c3f5017538c632f866508f938be0b981a68edf034c71541af8f7a1dba0d4c1af014606a2716c05b01aa019a715c05b00cd38a606c833b0529389e3958e258f7a1d2a711c2550c3d388603f83eb07651206240866108f5387e28c86909c3b142c3484e1b82ee069c28686909c3311f423d86811c2d384603f83531c21385e1f28e1580c20d441c44e1380b60f941c4406580b6035c0324e1187c60eca707c3a70b7138361d384aa9c1719bc2c785930b2a1784704c6891c0f1a64702c7af1c071f143e14e0181fe051a6ffc5a909261a326fec6730d15109e2138429005d07d60e0825703e92f5e1ff840317ad) (q (ReplayFast.packedGroup 6 0x1540b686cc861310b41b0866a84ef09140f342738d261a7c6628331061109b60b58128841301dc2d881b704121e9c0f187910e0209cc39285f4841309b410487090e0a1c9436382770be909b6137826d207a17d2825c3710096154a2e1c3ef0b860d841da503189ce1f147aa849d208240c4825851d1e360b142118479089e385c2bd866a90df1e2c2da480d8f161daa3eec7d70fc6042c3ee47fb90de1fec084880c90df041c082886ea0d71804834c67b0d41419e3388686a0cb108c831c6850cd5418633f83170d49417e21584c31f9e120a14bc4d5052e195c32a85b51d261a5a14bc4d5052e416282ec66f0d0d3f262a7854d009e3f2282dc68508f1416626a84a4a0af178c29485b4a0ab012404a4f3d80fe01f479e50538e2e0a9a72dc67b1cb541461ff862ca09f18ec20d504d87fa0da46ea504b8846139c33e847ca093380c34c47bb8baa1eea2e9c5d10ba6175430f50478bf2192a6a9cd5d1aa6052c685504580f201f42ef8234a06701e403e82892065410e34782349a63020c1d38d30a083133c24e8fb6a07f17dc81ec7730d9940ee26581a6a07316943444871874e16d2407c48b1cd51f9603f807b099a40e23ecc7d9101e1f7c08587e4901f041c08288708fb31f643ff8109101d40e621284c6a06f005401281d68ad715ac33550358d6618b2819c5dd04693d3621584f109911eee03f807d1e991ade34586b70f7540c6273851ea05f1354253502d8156027c149502b8bf61932814c257038207ba813c25120414096024808e838f071c0e4866aa04701d411e86cca04306e40f7501f87ae0d2c1c0872d0759407606c833b051d0f6e1ed834b2037158c1c0501981d63a8280bc6750d3140560ba80baa0270364808c1770175401602e9004a01f0efc1de8d0ea01b3e4c2db500b8c5e402635987b6a00f1d6c3c7500580c21202801c3f30d41400610d82069fff128c1d44ffd8096045a7fdc6e70d82021a7fcc07d04b202ea7fbc0e301d633fa750c0551d413fd60db82069fe7013c0174ff18a6a3fbe341866a9fdb029c052869f0c393fae11e81b5043608227f4c3df0ab20df27f3c0b9014e018c0f74fe58c5209fa7e7c3eb1f9d3f8e2db8fe185fe081417442978eda1f343b5878b0bca16d4329869685230a5c05282909fbf0c3c14e82e89fbb380c34b4fdb83be36ba7ecc4cf0d213f5e267844e823710ac26241158236005c08a4fd58bca1a627e9c25906553f462ea86909f9f0d641c44fcd8bbe1a427e5c5db0ca13f261a983729f8f176c3484fc589aa140a7e1c4cd084a11427e0c42508a93efe249868a9f7b1a142414fbb8846114a7dcc6650a9e1534027835506e53ede21184509f6b132c3484fb384220bba2dcc5e50b713ec629685ca8f0714bc2a647438f061d0a7d7c4d509513eb63d8868a8ef31de43bd87590f6610ec32a868a9f5714c4297802e9f5310942614fa780ee01d42dc4ef385063bca7d2c60701753e8e2eb86909f4319f43524f9f85120d027cec2110b9921fe10882e8902b205417d887e9f370a243264f9984b63e5e0dd82169f2b01dc0388f909f271ecc3c74f9188020f1a7c7c7690f661a2a7c6c3150d453e2e21084aa9f13015c399872f0dfe1b2400381e29f0f01dc1ed86c49f0b01e406680ba9df3005c0eb46ed9df215a20cdc19b0dda02127c1c04901213c0e0bb80db1e053e061208331060d3dfe29985ca9efb31c405f8c1c9dcb094c19a8ee49ef7132c0a3801701213de62778f778856130a25ec4bd1c013dd631285590be93dce33e86a29ee303540364f6f82f204ba7b6c42b099613842614f6b818600dc1e180889e63175c7984f69852602e420c4f678a2a1a4278cc53b1e3116062bd85810cd53d9631f82949ec70ae4160835b86ba0d6c3354f6186ae0dca7afc3e507113d7630286a09eb710842524f598df60782117c0cf045d3b9606e8ee49eaf0f4c3624f558cfa139c3524f538096390a117c22f008e023a74cc181025d1b4e3698e989ea314b42a64f4f8baa3d362fd85ce9e9709541474f0b80ba3c2a7a4c6450d213d1e05c84169e8b0cac7a1c29d05dd3d0618980ba9e0b094c0c18f049c67060c7194f3f8c3e187479ec5330ba13cee27f84089e730d1c1bd4f378bfa02ea79ac04f06e53c760bf805d1e391bb635e86ec9e67078c007837c9c6709847194f318a5a1742797c6d903c93cb61e180869e5713fc0ce4f2987ca105a793c6410d213c962a386909e470d441b9400380060dea368c1250da61b42790c6c51d313bb63628eec9e0f394c0eb4f0187e63852771c34706f93b8633e86a0837f075c0df85d09d4f1d2c2044e8f8d3e09841954e4181a2023a6afc0db034d0d5e1ab83550cd51f1633e84e70d411f0601f8e2a8f7f1dfc28047bd81b6105a3dac42106d210e23d6c0451abd0b4e34282cc85970b2c33182d28f5701c478047a780ae3a3a2b6c0610ad911ee23d847c8f470f4c770479984823b8a0b3c24902cd1e5e2ca8e408247057c091406780c2019a3cac0611e0d1e461228ea68f0f012c0eb41e180ae0782044c0710111082603a8208828301cc0a0437d80b20df2042c07101090eae03b83aa86f701641bd438180b20e021bfc05906fd079e02b81e683c7015c0f141e580ae0792094c0550251049602a8124824f015409343a980ee0ea2043c071010d) (ReplayFast.packedGroup 6 0x1ad4616ccd30716421467748a9997a0e3c65844599152047c460805b185a20d445d859d08b233d2616c8a90ad6047c02f805b0b2a116464b8c2d106a22ea453c8a7117930b646085650ac61a1c86087af1fba230a454c56b023e230405980a100be016c457848d192e30ac667838b071e33ac67a88a9083530ae010801306e522a682785ab212e22ea2b5c11f1182018402d856b115e123424f8cda90771a14843456b855615ac08f806100b602cc050883b083622f466c88a787fe229a41dc4491f8d1ad62ce85a3117622a445e456b80c2016c66d8459823e1162155c2ab00c2016c61b44618166028479384188557016c61f811f00b60aac1c68c35069e11663f4849911810d3e0108013055f41041b942ab80b630f422c84610556142428786b48557016c02f8c2d00ba309461880530faa23048428c3b214642c41e88393069e15ac1558c43055e155c36f8c2f00b6017c616883703ee152461546df8c7a16b2157c7d5055e22ea2b5c0af0142016c06380c918523bdc617434f80ba016c61280af014205ac0af8c3318be30a2157c05b18620d3c02f8c2d00ba309402982ab055e310c14c856a869f016c02f8c2d016202841258249047e310c6198ed9185d0abe364872f070200341a7834d1d6e0abc36f42ab8ac6092c364872f070200341a7834d1d6e0abc15586df8d0e19743d746b59876428c81f90b08b231ad4343411f80b613ec0b3811f210a30ea1fcc7310e5e15dc36480050249047e27d816700c2016c08f908519b1047e1fc811f02ce398c41d86df0ac6164241dc5e100c2017c2ca85590b1a23242d4883a9cc702cc050805b003a398c20d8c8519d63ff47748449199a0e3c7928cee9cc7016c73190cf1dd2421467790d1871e3332867c0b30142016c20b8cea9cc7016c7318ceb209e33da731c05b093e11247938e6319e11b7e05980a100be016c64b8c951932127c224909c8b23059c08f86df0bc2059c030805f0b1a1642866c72f07011b7e02d801d210a32146758ffd08923c92282c7f10d1639d4346866d0fda1654841411f82ce047c1fc85050ef61ecc36f813d0fb637fc3f850cb8a56153a861c05f00b6325c7748c90a117199432f847ea0ff422c64c411fa10a047a631c68d07461cee39d87b8823f059c05980b100c2017c02d8c95023e1e5c6758cef0926121c861838d11662324666844d2182158c6788e630c3d047e02d816719da12147748ccd093e0d1c01d838f089233bc08f8273195215862b086908fa316b429585528ac302c405086430bbe0a4a139c05d00b631540af805f192a06cc0fb80c504e603b208fc7cf031e1f42076c23f00a61b1c366907f0d561bfc2b2856101da03bc0f0865d023e1ebc34387f084e7017c02d8c95047e017462a815f016602bc029809707be0de41eb8cf103c6338c37c86fd0d561c8c0758c63097e09cc27c50c98166028484e50c7853a4192861c493090e22cc41ac6811069164686188c88b1b164432f858ca18b02bc0d6c0a10359430e72c868ca16f057c67e509d9e4e106a81fc5450d2122a62d588698d02420a202c66f0d2d059e0b383f9892612543f8416780c2059c02d80af01420fe40d38c6e87f301840b3805b19b6017462883fd07f2337c1cc8cc91dd230dc09887e087f3016c0b3806100ba31440af8cdb093e017c64983f907fa10144548869186e038c09890b7049608fc670863d194d21a6030805b19b6112443486910bba0be442648a987fa100c4544ea99d520e020b3c40302ce0ff44544c5f866e06b20b3c3930722016c0b38cf5093e016c1c9839119ea0e2c66984c7888e3f1a0b3c38b07f20ff42028403016602bc02d801d213a334486184c709f2059c0a38c5e82cf1a4c02d805d189e017c648805300e605940b38cc10d3e33541258563207d131e02d8cd1084a133486284c70d2242e6059802121714316250805b00be324425f8ccb06960ea43a0872f07b6398c66a50c380b60e2c1c8849f199d42fe1a583a8a033059480c509d8042004c1b98545072242ec84e90bf218319f441a50bf816602bc27c90bd899a1a4285dc54518b7111c3484c0f981a30a4605814b184d30366068c0f029a316a606c1530292303285cc5d5076942de3e78ea0a16b092c11f8cbf0c7a328a859c06100b632cc1c98cbca163018402d8c41072630da857c06100ba016c62c839318a142b6030805b18ee0e4c63750ab8bb61532854c2890685429e3f483fd0fc1429602d8cb0a147018402d8c37071630d2848c05b2121047e090811f1d354286084843ea13f042461e509d80b633ca84dc391192542660fb8caaa12f018402d8cf70ac6336a41ac06100ba108c23f4825904a042441a5095997204d46265091a12230c402e805b212704c4626509180b631aa847c1e70db204a2846cc55026230ea3e6c01d0026045a3dfc5d707691a6e34d87bf0f99422e0fb8cac9ecb02c40508f64a113089414747fb862a0d023eec7fb0fb9421e14e82d4a10b02cc0508416a107018402f90818a56163a827c0b30142413a2e4c5c70b9216227c0c1611f0141fe11f87a6a0fb0a74175507b868e0e341bd50798366092c0f150778086392a83ac01b0042009c016842708a541ce71c8388a0e30fcc1c4506f86a60eca836c67f0d4540f673c81ec9dd705bc1268eea8f23059407581288e13))) (q (q (ReplayFast.packedGroup 6 0x3d9c20b4643a10a144c80246378042004c7088fc306e5110e08180b30142008400982af855e105a042c2210109091617a827a8413146c20b416789f6059a0cec02100263902087c06100b6007c02e8cb318a2038c0878cdb088631bc098815f024a1b5c37782450c6e336428a819d017e08220cec51509f6016c030805d18a2057c098819d02a6082231bc4fb00b6018402e8c5102be038c09881250dae1bbc0508013018e06740a980911835091602d806100ba314400f8cb3088631bc0af80e30262049436b86ef210a33640638167033a054c1228c1a82cf13f40b34245818e016c030805d18a2057c0718131024a1b6c357857700be324c05080530026023c10c8245193e18dc113840307f6329c3ea823f0139091602d806100ba31440af80e30262049436a870500be324c1228ff48c6f0284009808f0432017c030805b192618dc1138c83194e07dc11f80c504f511860a984608c6f0284009822b011d170603a81b70d55118605f80868887018402d810f19b6017462880e300be018402d8c9300ba314405780a11e2a06940d38cdd06760cdc28d816d194e330c66c823f01920ab41e98eb710761f4a21bc68505a9043e02d80610042004c0878435086e0dcc664410f80b6018402e8c510266040c221810f183602840098090821f016c030805d18a2038c2308c6102ca1b440874461815e00740a34443890a018402e8fc30902138445784931165043e019814d021d00ee0108013099e0dca00fc01f210a3c94030805b007609ce6598cb1071632da076c06100b631b4639838b18dd00ee01d84d300ba3c9461d8c5f003e018424f84431dd1007e7928c5f007602c4030805d00b6014c00f84fb213a03b431b90d104e633246378c51186e146c348816d19b21eb41e983991836337c038803701860f0c3218ca7047e1ac43d58629043208746708c9f0b82085a139d0d100ba016c2308c35189e31b40b6851b0d22428c66687ad19a630640618273006a151c640446180b6191428d838f18ee43442304645871e0d1c1c583dd21a213ec05980b100b6014c61d90cf18e633bc0b686910f5a307c3218ca90c8a1cd43ba838109be155c2b1869319e218d430f46438c8638a2322c071047e0304367463781da3c9462f806100b632cc6588c6b0716146c65b411f80b6018465983dd016602c439a87750702137c2ab85630d2642c465f40eda13a3c9462f803b00c2016c868811f199203b466f818508c3134c230852084131b7c60d40ed80b601841cc8cd902c61a44058806100b6014c00f80ed0c8a17542ee86372172329c10b8ce119ae08fc64f83e10ab6082208fcc5f093a047a36fc0b301421b7c20c411f8076134c0c28c5f1e4a4344348805b0f9a30d41c7811f1881434e030805f0d02163a868c01d0026145426781131875433e02e805b189e43261c58c54a1470e4c8684c3b80b6428c61d411f8d1e047c29050c3a01218b2858c63b0c3d42767928c5f00c2017c02d8c9319220e2c1c78c951932145423040898442022284bc51b21093f762ca859d0b461fb43f785db0a561532793c12509b61dd436e4f2598be3c9402d802100260dcc22580b3014242c461d8ef1082d3c9662f8ef7802600842a28c5b06e53ba6241868505b51ac6358840c9db31b3c3ba84da861718f41854eb18bd6159a731c06100ba199432f84828ad714542b5473b8e760e7a720c44706e533e63348cf38cc6120a66accb3193b0e3465847798ef2064c2834c5f8076134c8024c2f872a0e6c6644c2d80c2016c3cb8c2d072233ba616c06100b61e5c67a48c3836e1e9a460c2451d6122ee7e687868ad71a44155c0b30142176c20c40ed8166028420c403b81da0aac030805b00761e5c45d8cdb19b2337c1cb856b199122ee030805b0f2e22ec6758cf5071615ac66748bb80c2016c3cb8391071a33bc666856b8ad640fa22cc06100b632cc65c8391196d00ee01d82ab01da22ec22c48bd99be0e3466948bb814202cc20c88a78a163f1a36fc0131c821ad62ee86908c8308fc0d982210f5602241bc86bf0df6078a318c6090d451166030805b19e633741c68cd108b215ae0108013089a0dca22cc05b00c23374679839519f20e442308cec861702c4050829484e70f4402d805304e6327403a82450d8a1aec2eb80b30142016c01080130bbe151c04783b519023064665821f077e0222139c0b1003e177c2eb82168273338c1e08c1e823f02cc0508641083103b6155803b093a1f3201dc11f0ad618c445d88c10b3a1164155805b00763ba4616403b823e230431888bb0b3a116424286710d0e1ee4370856b0faa0aac05980a100be016c774849f0fd2112409c813d06160e2c01d909d192900ee1c5837906ee016c2b18e63007603b4827827319d903b60d9815f0166028402d8cf10836191c65780c503ee03b2139c05b209e1b7c1398ca88617057c46088bb0b3a19c434387af1c061edc39c83790faa016c02990c319a20e8c2b180c719aa1b7c652823f013a1c8c185869711850c2e11f815f0d261a7c66082ad06620c2a318c45905563ba408f82ab0ad6116435a805b093e112431890c9199a16ac453463188b20aac0308681023e15ac35a8595090a230405980a100be016c1c585ab083622f464a868d0f6e1acc29588370b26178473181f70c611ad6460805b1dd2) (ReplayFast.packedGroup 6 0x19ec7c646d5862e41b2368c25103e51ae615b81f08c8b06e40f8464387663cc2320cf930d1518de29685d70a9d186632d84388c2f18cc804868c8b8303440494279843609e22b5c3ef04b6171c30d456587ea060c34f84f884ef06dc13b456189e2046a288c2fb05fa2ada282c8df11b612344734459899e11421d4c6830a5616221a7c34f0b2e169453c434f94fa166c5e142ab85de089472841ad99de38f467a419d8db2049a0b3c1b304920782094c4250989048e29b802e824319bc7418696823f0d241de83a8821f15cc83841038b8e0ed2076c1c11cbd02ce0698efc815f0fb425f84f8814340ec0a3408581b20692030c17f0655017630b80b90c31014e1088232807717ac34c87c90e3a1d8c15886590ad1007e32f86651cf209440f7401d848203243158e2480270074009810f003e017402d810318ae0e441c68c55189e0aac0d68e1d2009007602e805b0026043c00e803b188a425c8678c550aca42ba01dc05b0026017400e810f210a433c62a819d215e059c2b08c4b215e016c02e805f1892152462381f7106d00e60a98084803b15ac009805d00b63154857810f219e00742a48c46803b0174009805b18aa043c867803b215e007c2b08c4b00be312408181f70fb641044124013803e014c0098131003a040c82087dc803b02cc05780a1034e105c076401380a600e400f8061093e040c05780a100b60074009842308aa13340d387d7028e024460640618fe2014c7ee8039090a007c071810f020641043f1868d0f621d64030838b07a23b2c27d805b0fce1384668816d1e4d018601c848500a63f7434687b70e720e8c00f81032082048c3f140538072121400f836500a604842ca80610262047a030c03900a60184094411f98c61fc2058c1032081018608f81210072152484b834f0b2a014c1b284850162018402f805b0746325464287390f6e159428886811cc6164c76e868d195207dc422434f80720484282834f08b2159685d849e88b3007c08190410072121402983650242165400f83a30e721edc02f909700b6325408786370aca1a1c459810911110d3e01c81210b2a014c242801f02061fc43f686710d0e1ee43bf834f08b1141601c80530251116624285070fd104a605980a100b61914639412180a600e408f810f003e040c05980a100b6170409085050c8204a422c8c732082105a22cc44700be016c84b8c950aba23242d18fc7118d04a632080e30206016c2ab8643055611646398ce307ae0d2c820805f00b63254862833707023314398816b055a15dc094464398b61906434805f00b6141431b855d192a425c63346379162042443e450580b633bc84b8c76824317040298039090a04843f48505041308243dc45c18b82007c0988039090a14143dc877f0f6e1ce43f8805306ca14042698e6321a61fb42ce83a28b83007c09887e9024300e401080131de1023e35c869680a7007c029813102ce1fa401d87e107fe3f1c3f74053821e0e4c01c80530142016c010801306e6111c34885450bbe023c6114053821e00e400f811f020600cc61586372082111c2e090c506761a4485380c30726017c02d80530a8a152c64c8ce9195a32241df81208b83111c85685450b8118de22c803918b630aa2e0c08100b642b42a4856118ca08e4634822110aa0ff44264459816600843df4121836608fc0fb80890c821afc0908f5888af12fc0a3444383ae154a103c2070e0e408a0cdc0bf03350c2e03880771a6d08263bf8506835b02cc057806100ba0084009848106e63f0c86084f88073007c01c8133020608248208c2b035908263f484930fe106b60818fbb0fc612343f84039803e043c081805b041200e41e8837907ae33ac3f68ce5106a18dc3f18ccf02470da43f040398412016c00f81ad0f9e31d402f8c97023e043c01c82ad198e0c2c0918cf5071e1b7c667430b80b631d40878ceb0716059c66787e900761492091c15f00be016c64b80e31dca32ac11f80c51d4100e63e7815f00b6017c64b80e30162028402981230daa0c2c38880c7017e03146758c2119561b7c667834700720e3c2e08cf51942191c11382928617017c02d8c97047e09241258cab198e33dc19a8f65061630b20d6c05b021e190c675838b199e06b401d801f02063edc61541ad815e016c00f811f01c60824087864319d60f440d6805f00b6325c029833b066e32ac663823f01920ab40b587cf0e21082602d810f003e04c463a8209199e0e2c6758103210a146422b87dc8413016c00f813118ea02bc05081a70076043c02d801f026231d4368903f1859047e00f805b023e082422181331971110e02e805b18990826104805b003e040c08f9091021e42941c59097196d082602d811f003e040c8489097041232da08fc05b023e116465b810f071632c4104cef72165047e02d805d189a017c647810f088632744548cb119720d1c10486dd0aee1cd43778c6b0f9e057c3e684fb0a1e047c65d47cd80b60174626815f021e22a402f8c8f01660284029841b209e42d43238cbf19460f7c062809c8ddf043c02d8cb1068e327465c88a900be323c28d904f197e0f7c80d420980b6043c2218c9d197202cc050820900b6007c02e8c4d01c631ac0af81248887110c00f46df855602cc050841700761a42368c0b30142082432146ab82be038c09246458556)) (q (ReplayFast.packedGroup 6 0x3ed41048fe5111220ec6ba906b1f6208141d285bd0c8212d2336c2f311b112d64d089ad096a26ba2dec2fb1f6241ac10283a505ee398457e8adf096b14a4244883484133ed41048691096a16f44588b2e8b7b16f430ccb3305f628322dec20f115e08141d288890512311c7e183b5109a16541b0841701b60d04170866b0cda1a243d8878d0b7614a459682fb140d082610785bd0c3208245ef8a2f02161a4445784b917fe0bcc5d2828919e2311c5bf81f5076a00ac00d8353153e2f1c08c81df06d235a2104c5bd0c323ed41078691115e12e417d8a31143a2894337848910760a246788fc30412271c2ca8185053641744bf83410f5e077c17f871b056118667da820f16ae2d144d88b59164612243378691115e12e45a682f716020a246788fc304122bb42ca818520ba295c58983410f621ebc0ef836905fe1d6438d8619056108266238fc3109a16541fb820920b916f67da820f040a0e942de8691096a12e43bc82fb115e22a41448c471f860ed4426859506c20fdc20b80db06820bfc170866b0cda2e2c3d887c70d1228dc4598a2897171d143c683c50b760da429489e891530bec4548d6e915f30ac802802b044a311c1da48a9874a081417d88a9044a401432048a9874a0bec6238641076a00ac6154779841e1de41448c47076a2134015836106a630ac2a68595082e036c1a082ff05f627fc5008c6913f11de610283a50ef2089480282fb115227fa3bcc205074a311c1da884d0056006c1b0835307ee30ac08c85531cf608ac20b80db0ef222bc4ff477982162f643bc8be30bde2f6a3bcc10b171e17bc5ea877917152f666ac8d61029634725c7c10b17b22e3c3bcc4890ef119063208d3785e6275a320c5290ce2190450248af940227dc4fc8975115e2782615c52b0b56153c2a681d506a638e41da48a9940227dc7fa89f88b7b3ed410283a51de216f41448691188e12d41da884d06c20d4c1fb854d0b2a16ac20b80db06820bfc170866b0cda22a43d887c70d122d7c5a888b38bde1a62454c7450f1a0f142dd83690a522c422dec3a5040a3ed44548c2b1a6e08942de89ad091222cc73090058a5616ac2a745bd840a16f27fac48911653bc67da8205074a2ca45938b1f0cde12247f88289188e0ed41b083530a9a16542d586871de22c827f8c9a705ee2bda454c205074a311c1da836106a615342d58c2b1a6e3984454848d1165311e1f18c468b7b30ac69b82f715fa12242de8ff11cc116f61d285bd0f1e1ecc833859f14913fc629585ab1f913f9618a86910d4a12e4726c6631c993f761f183b49f271d143ac8f929f87194432583e31cf53ec61908fa18cfe1a927c9c43f02b20f227c7c6810b113dd614e8ff09edf0d641f583b49e8b051c7a247bf8f7e1a927b2cf6502f605fc67982ee9ecb0ba4176866302f2120a7acc29d063e0ba2796c2ef113f0ba40bd81468027004c44f4f2780e601c440a90290ac6347a792c67d0cd535d66ba8d369e2b064c4714f0d80fe113c22883531e193bde3e885549de31ec43c685bc915f22bc2de4eed85e624ba774c78f0f6640e2320c4890c813b9620185a70c593b760848eb185360a9a747c42d005d39de0848e76972f0bcc5cb46418c8216ea741c67706021a622c9c67b0a56164a731c36106a61532640c66f09123e3c6404e61935e0bdc57f4af395e61f2272fc59720cd3906332865f08f138f62d186869c530b3c712c17901f2051a6bcc65b0875216618a88589aeb0bec6b7c2f313b934de4da82f71609276e4ed8c2c99ef0bec5054cf1861e41f2674c2fb145d1c4633787110f1d3396803843a994332846154cdf85fe04fc1754cdd827e0bfc3c0829905d5334617d8a1890fb100c589483b907621f2656c2fb1959276e17d82f313b532b617989d299430bec17989de993f077c1594c9d821604244744c998bca17bc5a74c8188424162637c02f054a31b6217866a8f2f127c23c41ad8f2e06b2634c5ef1c11319e217812b1f7931962f78e8498c7042c08488d898c30bec4dc4c5f81923bb262ac2f71359312e0838e76989305c41a04c4787de19323e1c7c3087d16f629485ef0b7930ee0dd8552986b17947424c2d93660bdc5814835906a37f2615c9b705ee2c1a611c1d50aa530366b78d790d2a35d2579c7b31d8929e60b880ba940b0bec17989d491930bec50248c78aba0482459c66f0bde14a432085bc90c7004c43148b185f62822457cf931bfd22a64d282f715e9222644482fb05e62742444c9a905ee2be243ec9b105ee2c02434c19911ad216635386a50cf615aa42ac0f302312136326865104b621162d5862090770bcc17d89d8900b004c17d8804906f19bc3398af2906b3e4c2dd48258912122c48d410387de040a01cc0c500711fc633a8eb08fdf03247f247ed87be3dd23f4c66705d502860b880a080a717640294089806a022214bc5e5052d1f9e0618f2c8f47031c3d14799818a1e6235cc1c30d71047e1e7811e815f05f405747e382fa115a230c03308c11f8633e90308fbb060c74747db81f23dba033c0d500cd15be2eb8fb0803f15bc00f44bd82fa12f23ebc5c51cc11f5600c801b0fa7085c05c83b48f9f0fd412d80ba8f9b100428047bf8cc60ba239ac5df0bae216238ec5970d111c463d986888e0f0c547d046ef837207b236fc29d05991b763a487a48db3) (ReplayFast.packedGroup 6 0x441e2f2862ca20b006401683729fdf14ac7f74c81874e3202817c421205d2a2e545859d0b3e29d2806d105127d2ec6244848d092224da582d00d0d112b0e5618b0495172ec42d48a8aa20b122c2478bbea20709bc85d403b8cee00ea87fcb7b090e2db278dc29b0ce60ac270ccf1b1c312e4687f8b90a203167c5884825904a2c5c5a4848716652096880882509262c2a880cb0f091a2caa87fc49317052dce5b9848d16d124fe4b0893f090e254a87ed0e305d143ee740855296fb19bc339867116f943e61f690d4a1ef10042018b08a1cf04fc87350f58a52178c2db50c387fe430a879ca4905ea28e2878cab505ea2c0a877d0ef0b46169452550ef94b216a458a50ed8b4a167c5a750eb96aa168c58950e985d60bb403e90e2a1cf134c72650e580f601f417650e385460a9401750dd85da0bac03e866321b9438605c80a70525393672690d6a1bf093c10b50dd862a399c17690db84b61a8a86cc2e90fae19aa86bc3150d4943561a983b4a1a7179420250d1854614c433550cf874e0a5a862c5a30d19405e861905c9fc714a42f78fe3202d379e02e8de6a18314c42959072a177402c76250b98bd6165c31650b59c6e075a859c29d06420baa858c29d06420ba21b0c3610a991d867ef830f0ec131a61a983b890b3216463450af84863a2a7d6cfad0f2d42b62f0864a8f2f1e5c4d850a784a2192a582cedf1609428e34185370cd53f9617d8a28804300841db8fe5004235848514bdb97b62ac2852cab905fa26da851c021076e0ee401590a3016e02e46ac83b906a60d841db83ef07c617742a982250c99428e01084430771427607682e884b30bbc1758259042d425e1fe8500957f0be455f5091816e051a842c66705d1413e28889b4953f0bec54f4021804241362668fc6a07f1674388c711109940ee2ed852b0b5615325eec66f0ce22f72818c6810cd5408e2ee90bca0371e3c3b185689ce71334212804f0096115266fccdf1ce5110e2ed84429d2717bc4268e93202d30ee61d82169ac3176c6b04f9b8bba3e6a7fac29d05e13d9615282e8931717843e248b1828e0bba3bcc98b0ef222c24c5c2f305f6262a010cf6500420edc7f2c67d1eb93f0e17d89969f5b0be47c9c2fb13313d962ed8f64987714c461d4f6580423d947c783b7077202e405b83ef188e00ac1b083531f36356411285529f1f0f8c1db4ac385e62b0a7b7c99d05ea27727b2c44307713d1617c89929de30a6c3d48fac95870be45614edf85ea2ada768cc47076d3a7e01482169adf041c48e4d6987de19226b0c3b707720f8c1f78f9b088535660a38f4505d926a655582fd135100862ed8020993f04bc2414c69862a1efa632c2051fbd30ae17e89a097b70bf44d747778eee1eba32ec29b0cf219725ecced10ca12f5676f8650971f199c7284b8b8d060b425bfc42b20b51306260866a960f042446d49b985ea2a9a3b0c0ed0dbd1b8e3b086e3027922ce12d82e88c833a7c55c41c98b2a192a010c021039219044dc8fe51165262e17c898a93733f94458c98705ea268a320c02103920bec7f28778839300840e48641115320d44d446418392008432047d3808e0252320c2fb0c81072601088a911621f4c01081c9115222c47b78443076a0f8c1f788af13722a7e17c899c93730fbc1f186910c9212e42ca82ed05fe0be44cf8c69132d22ce17c82f3131522c67b7807f074a26dc4d88443076a02e41f183ef115e26bc2f7884d0f161f2c80b82ff1cce12e434848a9804222a417d8796915f16ac802858d0c9e0ea43d048a985f60724010851105fa110c1da83ef07c62ae434884cb0972192455782ed0b2a16ac24482ff18ca2ac2221c02d0036110a426c5290bde16d2422c2fd15511de617b8778906b0be44c8464185fa2aaa0e4c0210c8207223e9c2f913311e5e17e8ab28ef30bf45524641805200ac3e945bd8e920f220e4c7d5039200b4221c36106a6110a0e4c3b51c7207240dd84b586e6154a104c0470121008601082091fca2222104c021041221144444021896a3f9441d84b51f6a3f9483583a50b7a00844ee89d513ae122429486710d161ec43c685b50bc23b82010c209109a12d43df83251f6a16f47f28fb100fe1a4416b84b905de198c7ae83b500420d4c77980bb046a034417989ad134e41344d245bd896a08247f28fb120d6213417b869103e612e417786631eba0ed41a982fb05ae2bdc57f8adf14922bd40ef83691b6112d625a8209108a16f47da87788b7b3ed417b84b50412211432044b58412211441d8209108a13ec42688351ede16f43cb89df13ba268c4b8866f09121a2c3d78e030e3612d44dc829b1eca0cac174866305460a942418c2b023a327c4eb484d814a02e414183b5046a006c04848458512311c1198235008e024405280d11f36211432848358cd2130417744b593ba19bc14e82ef05d2130417f86990bde12d44eb47978f2e0bcc4da479789120bcc4db866f0d161ebc701879713423a0c2f085ef135e14ac2d58f8e8f2f0a7417782e909820bfc34c85ef096a26ba2dec2091ede0bdc2de82fb09120e945838af714921e5c56f8dfd0f623e4c1b48af48f2f122414e879705de1f2426087b3096a41742cf8e608f2f19bc14e82ef05d2130417f84b50d3217bc57f477993aa0bcc4d6464185f62bf22dec2fb160912d634187968413)))) (q (q (ReplayFast.packedGroup 6 0x177411944d78bda135c34b520184be07ca8ffc2630c6515862668560a3fb0f3c20551fb8a6a0e142c751f98fb6120a371c6e3087d47de33e86a109e247d61f683b2a28f19a4331847ca17738248a390baa3b33f548a3c2ff23b1440e62385fd0b951cee1e9816f228d159e39d8686840f179433785291d8a382457991030f621edc0b7878d0f121acc2b38059040d47ce06483d31d1546ae2f291ab0682098c85d51f1809e35028f7c5630ab6377277dc0c91df541ee1ee907aa3db0f4483d51eb80fa095c05d51e987ae0d2c1bd51798a1e45e28f3c52d0b9947962fd864aa3c717ec2e64129899a04a28f0c5331f39477e1d285ca81df03bc071843a918f158c46344a789aa129a804d0090d1131de0988c76a3bb17ec2b751db8bba0a2432551d984c60cf285ccf9d04224212103c5eb0ce2415c29485b7217242ec1ec8569036e081a881c5a522053e762ec8f9c840f03241034039806600e23f7c2430fdd1aae09886aa9b9317546e44089818202228d3c4cb234d46e62ef91b88fc3133c3f043f980aa0fe280cc07320310a0614382810175475e72a91668c2b19ec30a86a29cb741ac3008e5b0b563c1432551d5809a0dca8e9c0db1d7d4746351825b21b60bb407e81469f4b18147d251cf84aa404a18dc31b063202ea8e6c1a306812f565ea8648a3973f7c18782250681472605280a70c39471e05a80b70c390e3e667838f19e94716095847f1bda11f28e1c12b05a1461e8bd9186a38314bc1b7854ca37f15542a7852f06e546f62c1866aa377108421e4b918d06163a5b3cb67172146e629881d30a9d46de2988da4a36b10b41b1512b8d0a44aa8d3c4e10235468e525849314a5424e6359093186137262fc85cc98db1a046364da780f601f41774da58bb6468a6a0c07f234d34fe0c182ea9a6734cc6e48d41043e369a699cd330436088469f4d339a6608746d251b3a2f6418a54ec5a90b3a2a72831c42b20c50a3e05c828ea363093c12a85cc8ed7028c3b551afa2fe192a8d6d17f22e546ae17f8e08a30b14b42a79185226f013c2a650478bb616ac8234bbd951612242468a77977a167c53b4e97816a3a5a7a5d17f1e950a3e053828e8fcf00dc3f341bd8cce06f489b50538536414a77cc0291df146a614490a906820c3c16d41c98bc207228d3c353005d46961dc852f06a6154a8d1c019005a12d28ced19d1879468609280050d89467e1448238a33b315c63ac13118e9466e16d90a896e70d7c1d94b6796e6124c5b3519987fa0da41e5519784ba07ba8cac2610c4137b61f883889bd3033c8c5438f871e336a6e8cdd11bd21a546f650838cc6420c8714b6796ce2da42448b6ca327127c82d5173a2e619428c8c49f1d31463e341917b0cd529fe5e2859f14fd4636071815f1d4145c68b88c7ea31745fc3265189872632ca8b1c2df22c5461e3428c6ca30b14b42e88ed50a9d45ee14f917aa3070ae4335518188d21174335517f814a029c310517d976624fa8b8d171194545ee150802ea2f30f9c20b51778c42193a8bac25f03dd2ebe8ba8933092e2eba8bac491091224da8b9c41707d2192a703c66f1c0d023e337808ea01b0664774c3fd0a0d2f9e16f8cb8927f403449f8ee917cd45c60fb8c8ea2df0ff41d1516d8d0a10bc150866aa2d71674525516989a62bca5c2cb8505e6209287fc6850cd20b325c8d0ff16e92e165c28b89172a121c5ce4b85972212342448b84a2cf013408b516581ea03dc335516385420b328add15b1945458616f82cc97f32a640ef8bf8a2bf0ffc1e3515d89d204b4241515b83f6323a8acd0350e31455e59283fd1629414e829869895e72bcc2024eed9dda24727a0c3111e8139762f28e5ca2ab243c24c8b0a97672ecc246849111f92ece563849911fd253e4a7848d092224ea4a7cbb30932253a4b4c969091e2f328a9c6810b153a6623f8e9908f12e0633786731701454616f82caa29f0294051832a96070c847aa4ac196062b028a6c5e5201641728a5c3151ea91036763840c94830be452050db8646436c17451499cca0d0a66fc62b1d65048e340866b0a6a048a51dc2f305f228ea253c4210f621ebc3b38e0319be129a8a3c24101923a2a3c0c29b0cee1e028a2cec70811450e27a86a0840f08f41035141819218a41218eb29de319cc7785049a0921e6a84ec29d213a1b7a878c655094d2c0e17990f095832b045814c99993244fe2f18b5295830be45604abf8a5219e42f1880d83be15a22dacf8b101a16d24dcc9b9157d44f61d383c4957f2afc57a49b985e626e2050c0a1068144ee1ff83c4a273097c81e51378a9a44d602781d69c0f381c3454ee9892a2eda3b5c0b7082d1da63388ee920ad194e3b4876b0f661e2c34486530b6d44ce2d282750c2d44c62168f24a25f0fb41db512d86ca1f42895c42d0cd544a61378616a24f179485d5125827e3832891c78d1c063f8a890d07719dd447e0278e7f9cfe0dca88ec2bb05d13f4e1778fd305d5414e82987c6a237179433b8696a1bb0c5486e511987da0ed272fd0b92012397a88bc5e10d41203e084880ea22b097c0f651138376437a888c52b0aa140162ed9004a21f176c2aa510d849e0d02873c4a521ce12aa3a3c7470871442e21083a7090e0da41fe910a8337058c0cd510b88720f143a3c7470eb9396672c868a9c1b108470651098802) (q (ReplayFast.packedGroup 6 0x28fa042c1750109369677f8d089b270324315840e9b03096c1f785c70ad60ed41db802d09721ad410b4d7d843607dc13d4d6f8576342a461c075118535762318cfc9aab07dc6818d539d76302a2fac0c502c61b3220cc3e700b6035c71981171a3618ec20c45b185ca341c46087010e4a17d42d785b11a2612fc72246cd8c4e156c0fd86cd00ea01cc3d3cd0705ca33fa366c23f00ae1e9c3668eb3036206dc3b982191a0e17d417285af05c209623f6c5f50b5e0ed2122c47319f9007612180c907a201641c98d53048a1fbc0fd81fd1816342c6828d031e123a746808d0d02c235547f4834500120d2c367801d1a261c9427e87ed1a3216bc88c4d559aa609143f781fd1a06302c6858f091a0207ec6828e9d1a1a058431480c9048609f410c83d100b21ccc39787730d921fb403a85af01da341a122c24503f607f46058d0b1a0a340c7848e9d1a020cc468642459aa6090c31480c90489354e2ac839307a21c3c1bfc72f06fd34be00d80648f2b045c31286271a2a34241298794993b158c1a383df070106d60da90008fa3177c3e84bb1999e0e2c675493f927e2ebe5d7894b97621264249894a8d5b1ab46a94c8d9aa21d5a644c46508b619aa238c46b08e239e2555c84312a92646096868508f923fe47f8aab132204244c34aab820a041c55548ff91fe235408588f898ff403c6be4c7d98fa36041e08d1498fb0f0c1de8d1298f307146d24c1587a213fc1c8840e91c3006c1c448a1877a47f2205cec70815221e8149027046d003675083f9001a0dea43accbd191e07e463f42ef85de05ec174486d8a321ef2430c8e1140e04244d7484ba2b632f2421cc9d1ade26da418cc89108620c44218c7c8f83035c3e04843991207f40fc8c8c906307ec63c481b9036013c31b481b9cfe18da401c42320611ffe3ff82fb10851ffe40d87fe8ff310042834117982a1fe408b88868fb31084083843a822f20c43fc88030fca1ffc3ec811710c240cc40dc2fd1095045e08b87df065a06346ae8c9b05b1200e3fc883100460054916811110ea1ffc4368883074e200a3fcc2fb0ff1200e03f807900f634bc4508d9302a6349a3fcc81b05e60be440190330ff1228603f807900f634bc6aa484385f21fe240dcc151036168c17d880890370bec40d4831982a48cc41888a10b52210a418cc150b4a168c4184887910e169441452338152027c0d385950bb648cc87283391c3e1942919c0a9013e069208bc7e50046005408b4d65a08a075a10fc21f043a359279ec5d91e793cfe33186670b1134ae79f85ce982b207c17d888c982705346954c11982648cc608821b182948ce10e821f18f93d0e03e807b06423fd264dc07d00f63d0a2e9c0ad015601fc03e85d298f71cbc1be4c13982631ec1108c9aa46310ac264522f8a5a00ac10882a51f3a3cc417783ef028a0eca916c07d00fe3cc2611c5df06e2308a915c21100a648a611b9227819e0242899c4f11dc144863478648a07b12344854f5d84223f7a744c23f03c52c167d287c492bf13d47ae4957941a04244da494581923a2249bc68305a9247e29985cc901b19e44064901a4021b4432548f18a52178c2cb8b048fd70b9c25e90d887770d7c25d83ba8b270c5419e42c5858a04ba252c5df1d01004e4a280130fd6396c4af893707fe129429588f10b4e258431986171762247c4a544a580261fac72d895f094a23c42d38936894b129449b45458bbe08e2252c52b00261fac72d895f094a25141ff841511e209bc48085df22421532257c5df0a9d129600987eb1cb6257c295867b0b2a24dc47889610a8a489c34687b10f6e1d9c3598593083e251434883ff0c5a178435084d3095e255c25283a5074e3dfc4ae492787fe18ca2c9c9450a5619ec4b088f100261fac72d895f0b2a489c34687b70d661ce449b83ff226618b449385e10daa1a8c18c903d0b260dd41d05227926e2ec44a5894507fe247c31686330bc209d449383151ee5247e3cf87b31b22431c48f4545926e165434785df0a8a24044a2826f07fe185c2428bb1244e113c4a55187a30e00ba72dc6010b56176c72d8648a39f0fd48e75227891a108c4a552258cfa13dc3524d3f82fa34fa83fc42b16e5322683f8c88a44703140648c72a44313f40cf521f89aa101290ec4cb028d390e227804d1c85486e82084cf093a43c6026844e9b9317942db44c189820bba6c8c673207103f62ec821105da0ba433380fd0fc61742691c5331b911ab68788d911a45074637c86fb0d5a1c3c0e852198bf23dfa878c1531a45347e0a981491a3d079612481e49ab7017430d83f50d49354626a8e030eca43c434b4d2d9a0a35440a58d5a9a4734b40a48d229b2305346c85009a01218ca85ac0412169485e130861ca42b3be4088521380520442908c0eb0249483e2a58690a41b0fb4837520b838215d40f752098942051a903c0a3016e106286ac3e321a9481603a80731a413a261218e890fdd480e03a823d04363a2a394c7290d853e2602081d71e57177c2a64b9f943623840cc89d6944727c44f384d513c9277e0638f2a92c7270c4bd81df1435095e0e0825703d9003e7c4837d0012003c3d3492f92c62e7c497818f13bd258e9018a23031a258a901c199032623a200fc01f204e154a79dc3911e7514061f083d50a01479e2eb91e68567015402b82b28bdb) (ReplayFast.packedGroup 6 0x15746c9874f0e5e1bec7994005800a02cc680815f047e015c0068d1b0c56384c1ce81b50b0e3462002c0771a2601cc67f80751a0e025c11f8e13000900360e38d1d001a3444087801b1c9500360e38d1d1dfe342451f8eb91a2a32740598d01038a33f40af805507a2003468b90771d76343c681838b00ca1b2439788990e6634140fb809a80cb01d44178d0703ee34142ba9028801b0f440af813507220194004800c838f3bfc68481c71a223ae468a83ad1a0a355415d4065826a0e4403241c79d7234541ea8eff1a1228fc64e81c519fa342c13b8d05038e01d403b80731a0e344c67f80059f9e155c00282e51a19071e0e28cfd038e34642c38f2e838f3ae468a8c9d07aa071467e80551dfe342451f80b31a02057c36787750c5213f435886b91a26071c71046b99d72322468a42778af23fa435c827706ba44ac0f841c5838a002a1bdc3ef04aa3b1a0e2cda50c6a01ac0e28d111a163bf40978e4b014e11bc15c801b0ad907161bd81c48e6302cc68084fd09fe3a8468c437b868e0e2c1e88d0b0166340431a806b025e3a441548d0d06f61cc43918f8080cb057c032473387a20e2c77143ad816634041d68d1307a23bfc77e8e4b1132342405280a70032006c39982430c5207bc3b985570fd90aee68882bb1a0a354c2b18d0320f21bec38787ef065a0b7c68542bb85761c3c397889987a23bf483b8e4b014a343c00c838b068e07bc2ab837c857718a40598d010fde1e641968d0d1a160aec16c4471816634041e883ef07ea344c68c83ad08e213f46c98d1a8757029c1d547a79d22342a3a0c52d0aa51176097845d08d2460a384c351021d1bfe31a806b025e11cc1548eeb1a3105ae06e816a803b346c77f801d1a111b6e1f684bf07651a7612e8d6f03d918d660580171c95161e0598007026a34022bfc4a107710eee03581fb0776342220cc57f0b0e19aa1fcc57d23790eee7638c0a85931a8432f85ca84ef00b400c8389014e0b22125c163036907e612a8fa501760a541fa906080cf0fcc03582551d8e005403341e5847e03140af81b303c61bf437f86f508be34641e9870909fa230c03b8d071a26171c72281c78942136a04dcc9d00ae02cc68085570aba346c83b85ad1a1e188c04d838b1a3220bc0da416b84aa3afa04dc0b31a020eb468983ed00fe01ac04d8d0901aa3bbc31e8d050ac6347204dc55701363aec68181f71a0a3bf472580a502d5026e0598d010e82049451f82630c46155c0598d01075a344c1e88c9d00b2016c0e681e50136341c0e38d1d0ac640a468241c7814a0fb431a85c722fe0eec34e81c70472085a0f2c3ed00fe0f4464e805900d602ec0f28d050ac63474719825b1a1a341c198920283cb01ac8f5825f1a0e347403a821b2281026e03a821b1d6501961fc837a800f001c00d809b1a36019400d80671a1228fc0598d01018a0d64689807706a2343c68a8c7d079e117c68b84ff072e102444c874b0d8a057c12241259d76340a04dc00706b20d44687809b1a2a31f41cc8930813734bc003c3f1016634046f6845f08e6345c67e80071a0a16142bc8d1d1a36045c0ce809b024a345204dc3d501350676035823b04860672092c0d71cfa3a94888409b82be015464e84ff0c4a0e747f6840e800f0fc42398cfd08d637b42ab81251a2a001c64e809b1a3615cc2b68d1d049640640028cff05c6343204dc007024a34541f880b31a0201ac08b8127013608ec11f819d9d8e342204dcded0aae11cc67e815f033a343464e88c320321e9a003c1251a2a02cc680847319fa057c6f6855701360f5468e810f1a36049c00382a905b6342a0cec2ad033a0792093c1f903f6340c7168d08824b02cc68083f108e633f40af8ded0aae016c03580d7024a347408784191a36343408b82ad0176049c12d86db1a0e1bfc13b41258166340467e815f1fe60492797c45f1a2d32760638c9c9dcf0e2c79c4eb7a1c619aa709c0c5193b34040598c0a98bf15e40f7457783fa0e02035c06b18150f7e83d84df0dea1cc21d5cefd18150d261ef83e11a22117c68c41e7879e0d241d5416b803207ba005ceb91a29001e7978126800b05ac02a82ad000a1b2475b86fb0016079a002c005000e423a1edc62918bd0b267158c0a855f057c0b08cfd059234320dac3d31dcd049612580d7055e34441f2812507b6155c0bdcd2f1c25049602d86f90dfa1c142bb8127024a0ab47fb8d0d00f63a940bd8ff91a0602ec6838253036a34221edd07907033a9468142af81ae092c2b183df20020f6c64e83811a26343c1a283e300860aba800c7310e6615dc37f81250016078a7f9c0d71c56010468181f71b493fb63a7874b0dae46827f4c5791fce0e22763c05b01aa02ea74ec16104821b121abc3571fe53576064838b00b20f3c03b874f0d92228451f862b1a350eb623883ac8e83057c6ae43ad818e0d2c02c83cf00ee016c77f8d09147e3a743a0874f0d9205840b1815f02ba343468c8cfd19fe0eb460a8ea188c6345a1d6c07b079e188c3148d1d1c663fb42d783ad0942389274ec72f23d1322683b900e947f08ec11e823f0486341c682920b1a3911c61c581c5a0ee343a0e1c409038301b480740638372340c0318175838a070c64481c1039a029c06980d701aa342411881c11a0e086c68b8d151a0213fc016838908e215e42918d1b03fa))) (q (q (ReplayFast.packedGroup 6 0x40d20e2c6550875070e18b8f54838303b449b41b58056006c08841b18362041c08489b28363282c0828b30833b01fc1f69010832b015402c8d4e82f732e46268133186105d68ba85cc82d72134294901a82c30a2419e405f9762336a007c05f001d049e84a8c6a824b177c2a9409b84ae454a04bc2ff1c0d01ae2ec82110ba1019e333865f059901961309014803b031400e4063818e3d5a02dc05d0c3e0fbc2e84057800a033c1138092801f06e41ab400d89fa137a005c4b3028d00160028c0a8013093c84440079cf207ba002c0570aae002400280631a110016005800900ae155c0028d11000e34740068d1b022e016c03583d1072618ac04b825f01760fbc2388d130e9e0d2c63d400980ae155c0028d11000e34740068d1b022e02cc680805b0c6a029406a80d71a1234541e88393001e34142c1800903fa340c68580410dde06e415b82af005e0fe41ab834506be343c1be8d130e5e3572004c057001a346c06a8d0901ae34540028d1107260f442ab800919fa1cc40324009801a346c06a8d0901ae34540028d1107260f4402b8557001201966c9837f0e9d002602b80071a3a003c682857d01ae345406a8d09017a155c0028d11001a346c0598d0109f613f468c8009047a09046838d0d04ae159416190628013057c1c983d100b2019439586c500120df2032c62b0e1a0ccc13f400f800a34440068d1b01ae34541c983d101aa342405e80a7014a015c2ab8117016634041dd823f001e019202bc0051a22003468d81170166340402b8d050aba019c05280a7017a035406b83bb1a123454032823f07a20e4c007c731216e003a033c0051a22003468d80571a0a15740038d1d022e02cc680805b00d6019c04b8d0902d609541bd8d150176344c1e8839307ea0d2c68c837d1c4e1e8a04bcd05001a346c08b805b00d6025c1d580ba812f003468d81fb000a34442ae80071a3a02cc680825b04c2341c68688c10dee1e62033c0051a22003468d80571a0a15740318d090c56002a031c0051a22001c68e800d1a36045c0598d0100b601ac0b5825506f6345405d8d13193a0f441c983f5069634641be84fd0e5e1d3c0e14057800e34740598d0104be4804814917520420abc68380191a0638ac03a80051a2201640068d1b017a035406b8d091a2a08f410d81fd07a2337a002c0071a3a015c0028ebb1a06018c682817522e9018e0068d1b000e34740338d0900ae035c68a862b1d76340c0fe80b31a02018c3a986af0f3234343a786fb000a384c1f9823f036635f413f827b03c2341c196821905521f5c8a7838905c244c2031c005001a346c0038d1d00ce342402b80d71a2a18ac70983f300c60e22002c00d1a36001c68e80671a12015c06b8d150c56384c08b805b0c6a155c2c28d05047e07ec002870f0e261bec3aa81e3036206cc6818041005e018e1a883591a1e344c1cc88a0800b018c68380071a3a019c684800d1a36161468281fb047e155c02b80d71a2a18ac70980b31a02025c13d8cfd0432026c68181e5000a345a04dc0411da9018e0038d1d00ce34240068d1b0b0a34140fd823f0aae015c06b8d150c56384c46086fb0e1e35f40924057800e34740338d0907e6003468d81170166340402d806b017608ec12f825b04c234146838d0d03f606dc02b855703c61bec38782790701015e0598d01000e34741308d0d02c2096c683807500ce34240068d1b04be34140fd80570476384c0bd8d150c561e64387870d0df61b1474683d3055a091468c4007801a346c00385570ab615646828d110136340c81080a500c5026e0068d1b000e1564688855b1a0a155c04d80a502ea07ba04dc00d1a36001c2ab85591a22156c68280639c563f9c470401d84861b22003c00b000e3444006801c800f003400380a700c6342404d85e1000e003468d83e51a2a18940318d09032a049c7f38d04832b02cc68083f11a320f9468a84fd001a065454d8a95224214820cac0a7001a026e716806d2221018e00383eb1a2601dc0598d0107e234640b183e51a2a13f40068d1b0c4a32741e680a70bc2098c121864f00c620fc0e086b080c7029c00685771a35001e0068d1b022e016c31a800700c634240fd81fd1a0a340c02081b9005e0d441ae8f8880c7001c0068d1b022e01ac06a8eef024e3412003c00d1a36045c03580071a0a018c68480d51ddd018e0038d0500c602cc680869d1a1a05841988eb91a2a0f540068d1b0c4e098c2f08d150c9e210441f8944800f003468d8117033a02cc68080071a32058c0ca8d0d036a3424709862701361e620dac0071a3206546868695016634040b183e1001a346c08b819d00b601ac06a8ef51a0e230446186fd0e02327437a87251a2a17dc311841b09f6137a0cac3e1001a346c08b80b31a0201ac2fa8d0904a63b1a003c00d1a36045c0ce80b31a0201ac003809902c205746868cff0f2a16c2003c00d1a36045c0ce80b31a02001c6848e130c4e026c3cc80971a1a33f436683490b0e345a04dc057001a346c08b805b0c6a1c3c38686fb1f0e078c83c8d130362340c1ac8041005d001e0068d1b022e067402d806b01aa3bd47638d0704a6230468686fd0e46001c15686ff19f9001e46086fd0e460c1c18688c10df21c140db80b31a02082c2f988c3032a001a04bc0b31a0218d43cc87a71a19019611f83d10726) (ReplayFast.packedGroup 6 0x2c8e1d3903e962714c40dc854e86530ca491243bb87760c6c7b94b05864208ea53cc07b14f12c066a581531b412bb6069834295bb020c00244bb80e201dc69343ed89760fb45b94acb95ba09ac5d34abf80ea01c403b8d3c956744ac8c344338cd610c62198431005d2aae5c982f316612a561e883d5079e37c252bcffd22ce154a0e2c759038923c633888f0947f01ac1f78f9c9417014c130843b019e3e0a4e7cf9d110201aa4d8ce2109051e5e7f882f30f2d257e05b83b292bb104c326495784223c423e7c07d0f9d25366fe8e051d051ed63da8e30928b12342448aca925f37bc8f78dbc91cb06c4472810b12310f6e1ea83da843f087c00245f582fe05cc19f8e9683a317d40e8472d87ae1cb48f449298422479a48bc5ad0c6d238612185011d151dd633e83510eea0e22461c4010c6523062448e6a915f18247bf487d90fa2c442d48a54914319c42cf8688913327a42cf89728f4f030c3d348838a522032440c3ef076521f62cf916a90c31bec11c484389d22642420c4910932278a41fc135184920be507848d13e11fbe4218aab141e041459a47ed8056006c08c4101825604023dacded21151e9e1df87a68f57108c7eb47a7879e1eaa3ccc79912ae041c0828b328f33254c473810b123508c614a82308f2f0bec4e742478492091c6d5479585be001a281c503173628740c6895c8efb0b5c425477b8bf644ca3bac4f520051dce17981c88acf168c2b34753a1ca399a312c0db0c4915a633a856881f30a8407c4741818e3052399c3d51df51cc62ea910287af0f5c85f41e7877a079a395c3d11dcd078e34081e28bdb0a242f647298d0247ea392c5d523c51c8e2ee919e8e2713347d4470d8bae3d42380c67d12bd1bfe03892048dfb108c90d46fb81a23e0a191c32323a112d62ed84b4826704cc63a46f98d0a457237bc52f21811bd614f90a28d9f176c4574639819a3e0a31ac04b1cd9189e128901282cb0594908400b82fa03cc005425d84b6171c7cb405f80be2ec41c8838d1999017e02f8cc9072e33620f9c25d03e5140e281818f03322762281cf151251072641d863913621b3c5ac867d03922d1431a8b551102220c3cb831521ae3dcc91284d309ea17841408341030a140c3be86b31646189c12246cf8c6a2d5c37a86ce8c4f18d431346f58ef61ecc875905c8d9f07245a28917031e18d45aa887d0a0d180630086d48d37418416d4635962607245a286cf165e2c8c1fe879720462cec31a869b1f3e1bd48ed820b07d21ef237acb130c6a07245a286cf165e2c8c3cb902316760ff434d8f9f030a3ba43bd87b30b2a1a345ab469b83922d1417f830f062a2bb45ac867709aa1a6a367cb570c6a220444186cf0f6239d45a68e5b16b2295c2d4905c8d9f18d459187590e8a07245a283fd06d20f2c21f8159136116262cf81df0401161e29590810b12097c2c341e983161eaa0e5c1e903951b3677f83428d93389417546b98cfe42cc14e83211c51187680586888b0f0fd430e41c98b0e2d645ab8917136219bc0e48b5505fa2acc2ef8a570d2240e426784cb0f622cbc59d875909221f62313cb550c4e2c4a357d1ff06851a7624687b48c4f169c52b462587d20192301c48f1afd16467aa80650f89161e4d882f722962c02202c5871fad072641d8b570392189c58941c9839226c417e84051565072630181c916462c4c8358b4d0b3a19c426784cb165e2cec24683690b223b2a301c8831102180c0e4888111061484208841306363d52301c1a303422c12202c5dd080a3f645974405839200842028289107510162ee840516b2180c82e87b10eb22c8c3128ecb1eda2cea301c88111061654328864b1626104c208859d0176180c5a64405880a2cbc26781c90d3a147e24e851e8d3b068441d4405880a2c8c312c369162510165ac866f13621a2c3d88759087e041c48b41c989d207242708b3a8393220c312841111021e5c7798b231626184c59783690c722d5c2ed84d31d961d5c3af8e030f72139c5ac84050392417231ccb130c6b2d5c313c499122d189627284e90bb6189432688811106189a312c3f50bc2176c440888309d218942ca86510c4f399441d462589ce2d648b48b568c27133c7e345f7821610fa2fac5f5180217bc60245f58bca17ac5ff41d1980630242f18c06818307dc0d98221018200d40e845f38d0211fa2b4c5290bde15a22e4c5d10b96096c30f45b1a09218b22c3c51d1c32147a2c1c52b206115de23f80f11d3113ae2cd8abe800f0b3c168825d000d137e2ed854e88e339e48ba4393862a0e4c86b443b8bae1d0220dc4f121ad0fae3cf876310190db601b836d0e52021a1e6c6390d210eee18d92251f490eb62ba9200875719ec27586130d410e4e19f833d239e1a8a1c0cccd077e332a1bfc86106fe041c085891486ff25340828b2c86fb0334049437b8cf61a921afc3e307650d261ec8ffe81ef03dc7474345842248bc79643339cf64654174430d831e3ba2183c0f3028d0aee14e8fee855f0bec58c427f925e06a46cf427b8bf63dca13cc037017e052c7fd814084ef3eac2a842618bb2084411b4245880218b211dc5fb0d4503e66788fdf061e03e481482d4844f175490c8d231c42172210dc5f923c1082e2ee82890ca107ee2ff8f3683cb10b41c2847e83c714d41c2858883c314ac86341c787fe)) (q (ReplayFast.packedGroup 6 0x192c78e87e885a73cbc2ed85950a9a14bc7af8f671c3a3902129c28504a60b7c169447f849e176c2ca8f2f14fe11fc32886490a1e3c043c1859510351e0e23f85db17aa13945b9450f8d0a176c2a6870d221e3bcc3da8ef51e961214703447f8d0a176c2088fb908fe143c7de83891c2e1e0a797d0051d0216542958a769e5b14b48b64175a05205d2782c5fd20dd2b6e56d82f916a53c0e0f79175214d3bee29881ef00cd3bae128823288ff176c7dc87b508fe42ac1a88a769ce31a148e24a778bb642ac79a854e94d7125c24c8a7692fb4464010424f9dd6093c53542cf8ed639c2160c5a90b3a295417d897c857b082411a424f9dd6176c2ca82cf05823bec7828f2d057a3e7c1278f029e5b1ed42ca85db022e47048558f1986e23c5668a90649df73bac1608a9d0b2a3bec781c5db0a9e06f483242c1859e16542ed89391dd623cc53f8fb9127e3c0c70381151e0a46747cf82c1057219ac127c5310a5a093c7ef4bb18bb62ec2127c217049e02948b94f05867638fc3de8fca9e072a747829105226a3c1488285951dd6176c2a786670cbe3c0a782c5951dd6176c2a68efb8cce197c78242cf8b2a176c7758a7f090a127c8e08685059e3c547038efb1ea6316c5c98e2519e13bee08b85951dea42ac0278d151df60b5277ac5db0cce3bd2703c2ff066a42b47034f158bb6316c2aa42cf8d0a176c2ca8a9d059e04ac62d85db0b2a3c3454e81bd0a9a3c162988f03861e3c0a167c2cf037a3c12779c6671de53c3608b85950aaa153c1b88d4e9e0b15542a784410cce197c0034eef8cce3bba49ccebb20ee1552479c8f30b3e16a449c48f391da16744794f03859a07bc142833c9df7176c589917523b6075a77ac53105aa45d4813864a9de7197c1674eef837a153a54ed0a9022e1654312d1db041618940b042cf85a23bbc16747b58a5e1ed2535ccdf0b521674535897c94ff2a7453f4eef9626465a775d03b200a013c29585db022e16540f1857da382108c6a941e38d060dcc7dc849f0e52078c1c2857d08f13b9e21884c894d70bdc5354ee38846120a763c6250685070614e830f19e23f7c71281c09d7f261417d8a5c9d7b2cec7284425884a19aa75bc4271aa53ace21c8888830306048a8431d863a0c7c05d4d0d88a23432751c68f0a1619222c2c2f705e6337c2d4896c8afb16142be85f3025a0b1c8318ebc88a343c42284ea1892240f274cc66f09aa396274bc68f0c953a3e31a84549d1b0e943894e79a0c20fd436a4e6d83763f7a714c29d061e38a4678433f861e0cfa364c6c905a92b2668a8ab2958f34543354123885a048a47ec66f154e23f45638e771591399e51e82fd12e5399617d81c8880b108c26784049cb712743d54405a0821274202460d8c16183405d4e4592e60bec5254e3d853a05f41754e35853a177417482eb217a40a45d5ce2505a92d961ad856c94e72d945d581df14e538ce18a867f20c21b543f58fde9c6319f427886a49c4f33644e64de185f6242a6eac2fb1629374e6ad86a29a93029c05b81a489eb13d405d4d479a92350e6a383bf077a350a6a3cdd30786351a1c0c381027304e41de83c3183935266a48de10782375270cc2fb1375384e17d89e6960f33f45834e0585f625ca6fec9e305f62c2a6f8c5dd1f3e387c10543bb8e020eea288c51113dd369617d89e09b03360417d82fd154d36064d282f9131935f625e8147054a4362330c4e30cc120160678092888b201422247cf900a1f3a53cc80514f110ce4028432886320142184393900a0e4a559c805156535be4028eb68c6b201431a4627900a189a2c8c8050b211896402862484ef201413b419d900a067207bc80501ed048e402812283f720140fd43bb900a0eea6aec8051d450d5e40283569aab20148f841f9900a07e2032c80500c9354e402918e9a9f20147d54c6f900a31ba6a0c8051cb534be40290fc85032014140431b900a0c6a693c80523a534764028fa49a3720146a04d19900a46ca68bc8051e813456402917a9a2720148a44d11900a438a687c80521d134364028f0c9a1720147794d09900a3e12683c8051e0534164028e649a07201471a40bb900a02ea017c805005d109e4028426859317ec10882c89a0327bc17d8b168f0b1e343c242c985921a8267fcfb116d933f608581071215337e66c89cd05f62bd266cc2f305ee269260acb8905ee27ba164cf4f182a1c9211dc8050baa17ec3248c0b0f760b242e58f050cbe08ea665c4d320d118c633d8630993b042c52b80049913199c14e87dd0b990256108908500d5011e04a9055008e10ea63dc66b18eb201478c4c258c12478260cc4e30d41305629c91f4981717548f24661a1ae198418a837b0d4e1efc72684cb1b02130a08dc67d02361f6c82f4c098c1241a2042c33901091f2671e85a321850e061c08c188f031e043e44c05a3e618b2431c4cb1f8d2016402886298071f3412284d3222d00ee0ef859b007530062ec85cc97ff0c5c16a4bb189a21a425cdc4cb1fa12e4e2668fc096e73ee47de4b558b2e2d525acc4a107652d5e2ef8e1e96ab19c42f1861c86030c047ed4b4d899e14725a2c5e30c592cee2128e009337266c17d8ab487270c54872839294c719c43398a628b1f199c33186690b1e44e479f43fb8bce0fec3164b2f8f122032222d165088a18d2596c1df1e35) (ReplayFast.packedGroup 6 0x25b44cdc2fd1471226674b833d1d8e194240dc2f91855161615e823285830b042c2881a85831614160487d8b2e2f6a40dc87d05f622622c2c1170b0a206c2ef85950a564704611899a94bf033411a42c3858645ca52ac2db0725290686985b909a63a3240dc81b1b011eae29586810846127437e87ab06de35ba4cdcd1110051ade35b8f1a932319ec18a90dd0cc2435c351817d1af9206e40d89718b4616a41a790ee91fb13a420248f5a31232da476c0d10411206e2c2903b06e216542ed91c10a56045c84188028b0b14ac2c288fd21de23d44b8852b0b0a23f42ca90ef11ea12bc0e680091322169452f8673103623b24c8c52b095e07345b58673103624f247ac5a90b462a3c2ca84af039a00245328673103623d24b8cbb50b4a29d247ec58511fa25c417c90ee92e3395c56748fd8b0a16a42d18a4121dd078e4cd81e305fa26ca3cac10b000916163ca85850b52337a2c2c58511e7292417d89708f2b3cbc54e800905b51a968f38f310c1e0eca287d0290a1d181e8b2811288ff0a048e6446d842e42c21abc29d1ec10b0e06882348013002433f8357075211fc23680090cfe0d5c21181170b2a176c8e086071c6e0b0c1b8854315910b0e00483570c0e19fc1d487e111e629ac19082c28c0f16542ed867f0752108c26f8f0d0cce14c409586068753108c08b852b0dea45b41d44587805e353c895446da1da161a1abc009064200243ca867f1eaa1a945de88fd0586150c8b68357053e06e471b846d05a90b0e00482c30cfe1a9438085db08fe16542a6852f1dea0e2475d8463071e440452548fd80121e5416183270e020ca423f8595221e137c77d907705be0024161859509be41b42989175022e341441882c114951e5623f8009022e350487746078cfe1e5430391750da91be627884cd20bd12962178e7088ff11fc00481170b2a0b0c2ed84a50846470437c83711a2a41942988d4f1e0604ac30346f988fe0b0c2ed8595094a470421180090cfe045c88790ab1c6e199c7818607025618d40178fbb03aa118c83087788c0f19fc5ff8794894b0024581847f0586129454585db0b2a2ef48828e5506ae46fc0268043093e427c4794357801219fc08b8356894b0024581847f0586176c0048595221e42ac2978665151619fc08b8bbd1272127c4798e71021218d461e4327864e181c836447f801219fc08b852b22da11fc21186f507530ea4129c36f04a50ea629585952222153425283a888ff0024295916d0cfe045c2ca86f908fe168c2d282f9147a46e42578357853a0d5a23fc11700123504179847f20c213c40e181e310c313447e6447f88fe16a453646f98a5616542a685df10c2168c2d286f890c3045c0048d410b2a14ac2a685df03c5210e2788f7690370424248859c8f070a747f1459785f23f0a2c5cb2503920e9c59e41e385f2266a004c00903c6165c2c546f985f228f22cbc1170846127437e82c31fae14ac1b78d528b170024161858b0b52169400485970bbe2c542d485a500122ed449e8bcb159e1244084866f039e16722cbc0090b1616a42d28b150b2a14ac004858b0b5216945da893d17961244084866f0b2d162e004858b0585167634587b10eb21c5c6bc82a68b2f1a2c3d887590a9a0d9421f458b801243bc2c585970a5616542a6804f1f723dd41b9458b8bbe162a1aac3551ee9165e2ca852b095e0024877858b9482168c702458794aa165c52c41e38012078c161457d816a028c149450f9dd607ba1a7c2fb13010b0e161834f14f6167c5e042c38b52168c2ce8a9a83d733c416f41e383d6165429584af03aa177c08b857d03d6165429584af03aa177c0f1854c83d714ac341811703d63be474082c308460ea40278d528753045c2ca854d0d1e3a3a161c52b0b2a0b0c2eb8fc923090b0e295850f03d614ac341829d213a394418f824f9fde418c70041eb8a56045c2ca911103d60dbc401829f04a507ae2ca911120ee18dc12786830012127c49f82c3075242042c38b7f035a47240f580ed0526409469988fd15a50b0e29585950c6e0b0c287c2df05a70a7483181c085870e1c29585950d0645b431b80090a1e485c2c581eb01da0b0c8318f5905a5143e2ca86370d06427223fca690b4a2e1a169cfdf1ab1094e29583711d6d093e20a8009849e184c004412d9ce2044204bc423093a210a004c24f0bb6165409691b904a629fc54582d308fe19445ec828b012e0754004850f1caa346c7988fcd17aa132c05b8d588a1f04b42ca85db049e11fc04b81d50c92094c53f8a8b05a646e478181170a9a1e0c6a783f307ea319a04bc24f0b2a176c23f864904a629fc7dc85550a9e18dc72a8f010b862f5405b83f50bc23db482d8147090a025c3f4447f849e04b42ca825314fe2a2c16985db23723c0c7dc81170826104423f864b0a1e075410487831e02206c37c81fa903739ec11a47838bb6045c2ca854d0e1a197c6a7919522c5143e430855488ff093c208812d0b2a176c7dc81171a1638747b3899085a7176c2ca8a9d11e612447038df084a7176c2ca8fb90a563dd453b412d8bb61654096802d04a504b62ed85951e5e04b4324865114ee14b43eb8fdf1e9504b612785950bb60b4c882812d04a7006c0eb91be825b093c23f8f2f0b2a29dc2968fdd1eda389416986670bb64414781812d0826045c20880bb04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x18562ea902a86330c6430a4785874e415c3c284ea98ff36443bb84ea98fb20142e0864c98f3037420b4a8b95160d0263bc42b1e491c9620183ff13ed1a9635283531e61059e06081668b9f197c39245398b9a173c29c83b281ef00bc07b80f108f901165bf804504c1319e10f8d62973b0ecc9068c6693bb07ec2e64199973a27740cc8a2098eb45fc4ae49dd925a2e744ee4c6d816a085c1774c61978e2eb41d38bba973f1f6c7e9817f05d5258617482ef065517e64b088e68b7f17e4620453b8a7616fa094c7db08c604a22dfcc750b7e01f45cf4beb9bd6368409a8d8c93ab2fbc5f585ef17e9187e33489d48b8b0294053861e8b7f017463a85c50b7e02ac63048f59d7623d25ebd22904652efe5eb8bbe898b1314264868f1fba35a41da4b9d831e06345ce496192c2064c4964c678c1e1a9a631c67d0c1e450a2e9c5d31565318629c8b9f1c72187a1d7c3af1ef131665be8688913701fc03c8d47113505ae33b81df02d52a1e543847c8b1f0e142c74ba19742325a617ccab19520e5c6524bff81ba3ca254bc4e909ca341233cc67903be316245ec1ad1e460e6e54b8bff07360e74666438f871e30bc45e4bd997b2330262cc3a702d5048e6368123005d31467e790710add313e63e8c7f1af52a5e5ff8cd3072e33ba543c0b71d292a0e54183fd08062a1a541ca9707fe2a0a227c44f0d1e154a609c499092a2a625ffcccf19d60e6467a4bbf97922eb42008bbe8bf331dc62c409b8bf2026c6914be18bb614c42a94bd999860e2c66246258c4a42a25e5cc4f219231425e0ccd519712ef65de855b0aba377a5decdb30ab236fa5d9cde51bae0f0c6a54ba1992a0e5c648405b80b617325cfc5cd0b9e01fc63a4a6b83be29aa597cc972132321a57cce1f1abd1896819862495ef15241394af5a136325256fc4b70cd52a2e05280b5034d2816112911293b33254648838b1925275e06e8f6891eb23d465e45b18bca16c24eac66706c5274e1fe8be093a3178c755461b84aa186a4e6c15707950fae1f582449347353c78a434d80b20d34754441d89263ba420e8dfe92a312343e4494d87e6120249ec5530cca114a46cc401048a1fe43e686330a02090c0b18e868f8701f403c82368f2f14a42f7880c8ee7123458a46b7914214a42f78b2f0f6d18be7cc86a687f700f47b88238832f1794828413d959e24f200ec13d003a126466f401d832e007473289d8832f1dcc00ec197003a25420cbc01d18c22b7a00ec01d027b1adc5de401d8ef2007446c8197058204f433986870f6e1acc390827505ee18bc2f082f30f8a2532186c4cf1f9904f616e813d0e4209d424f8ba0827b06a433986870f6e1e2439084eb05ee04f42958c231c962ecc635413d835216b45cf8da0803b1de446c81970582007418685df0ce61a1c3dc86e10f621c5c16e811507f60bec57c8107027a30c40ab803d00090fee4e887c313450c3616e830c803b19cc00e81a90bbe1a1c3d8871705ba0454444849f0f8635cc6cf8155134500760d486730d0e1ebc38d87b70d661e2439c82dd11e613ac4eb852b1846392c3cb829b05f60acc40089d5139a0fec772840318d618cc1d183a1031600741a390cc927314ac40148d9832e276a3e1c67302121f0c7588365039a3bda437c49d1bd51ade179886e832f0b040cb8778861b410424e80691971065e0cb82dd061a0bcc35b82f70bb619cc34387b70f1223644d785ab127232f246cc529101a2a2c431c5e10f8a26da186c6730d0e1ec43ac830d134624243098af90fb2218c57d430d8bb63f6444482fb18c61ad473584cb13a5065e3bc81a90ce61a1c3dc877f05ba0c340cb82f310d236842d586451b2e23640ef8a7491b3294c4758a4b201a29320cbc30d1d76086416e88f3032e1e5e0d489a315fa24240c78c6a832f188c65e85ab032d0c3633986870f721dfc18682f305ee235c17b879719b240344d6472185e61ade17b896c861b19cc34388f3200a086431187b90efe065c4d18afd12122bd41868af6832f19cc34387b90efe1edc3c4870305f61e5c53a8a0519be23640ef8569212e3ba435b8163032e1c842c44bbd91b20bec4844bb385e621a25d0ccb91dfe3732437c2f711ad1d76437875c92a30bdc17989a08e7717948a68c3521a61cec31648e591ca06c44a84b879fc62e8227ac4f709e92c1e67e8b0713492bfe17c8e8a93af2bfc17d89d68f6b14ac3da431f863e38f2006c3d300192dce0dc8c7891fb031c5b9459f818e167a04bc09711f912ee03984ba8fd70b943f540c1847e03020b5c5ef02d51f4681d87d087b7090c1ed4323816a0c8a5c1c0c51d39018e0b18062801b058c00643df87ba0f7a5bfc5d924552dce1e88f3a8b3f058c91042078b3e081a5b5c5d723091bfe79386fe95a74394697486985ee21a44d6494d934626cc4a689b6924b375c6ee838b1bc9248e5d982f5124a12442468922924b249424c8b8292ab123424c8954959f123424c8950959338047e94013892612640094a3b947643ca54ec3151ba52a6e3ed82ec929b17944a64a8b8bde25321bdc31506f520d617d883494ff0bf4558481b85f6206c4c449c985f6272253dc18f0a0d29de5a38489166129d673082fb1a6d29b60a18ee6857b177415e85ec94d734b468f8c131b1d29a6192922492d729a44b582f912d929a617d899a9473) (q (ReplayFast.packedGroup 6 0x2a8a1ddc6af14a50c3631c87ad1279063e68d83bb031e17b412b8723007a14041448632831f063c18687ff0b12298c2498e1894c70bec4e145898ffe063c186858914c6124c6d24589858219cc34487b10e8a1ffc1dd85df031e1404186858909260bec4f6840114c1162616086730d121ec43a285df0b1229841ff8e128fff1ffc160868d0f6e1ce41dd85df1dee0d940c78a83165a2abc6d24b2d85f627f2557c40307452a0e0c787ff061a298e17d89f68fff0b0434687b10e8a0eec2ef8ef706ca063c280830d14c61ffc5328e188fff2de45b483ff0ffd298e160868d0f621d141dd85df1dee0d940c7850114c6299417d89ed08021ffa532c68d0f6e1ce48b74a63831e0c34709830d0776063c2ef82c10d1a1ec42c486730e8a1404531826307fe4022531c82b07fe162617d8a1e831f1404186858915c626845748ae1083a063c48349878bbe0b0457787ff930e185a2c4c30d0a02346c1dd82c10ce61a243d887450b121ffc69b85df058235a46a68a61a012261e131882a8b13140468d83bb0ffe0b0433986890f6e1ce418683bb0bbe3bdc1b285891366269439283a28b130eec2ef8ef706ca162416086730d121edc39c8987164a2c2487b83a2930f0eec2ef8ef706ca0c342c482c10ce61a243dc877f0f621d1428088e1162a35344e687f891c3177c77b836505821a243d88745083a0ff44e6482b847208cc040803d04ae0f2c89688308b130b043398689061a14041dd8d1b0b121ffe39185ed051200f412b863385b645c22c4cb1f161e1edc35987b10e8a177c1608b471a9a414430b85e11252098c0e4823904662d14040803d04ae2d0c1e5883106ca1f42280c5890ffe3814249858911c20b04280900514c61a243dc877f0776346c81185890ffe18cc4b9897907fa425c74c84d30e0e2612319c2fb0b1114061dd85890ffe08641868d1b065a0b04702849315061a3428087b70f722984416896f10562994359877f1dd2425c1228633031206441f090ae8a0316241dd87ff1a360864196850111c30bec4ba45018ce60a6c16086890f5e1c6c15987b90efe1edc35982fb0fee26044b984010e3e1f2431987f90a02090c06281631d151ffe18686af85f625ea2c4c30d0776086468d832d0582468c5298823104e292c4b68a47149a1a3433983fd0f7239643bf84d31dd206140c481910b1229642f690231f3e29441728e991c9a29722c4c68d0f721dfc1fe861711c21f221ddc30d1a66261c2c48b2d1b021abc64c8ccd1a360a342ed83fd0ffe0bec85e899307763a644cf46af85820c344c385891a361abc61a498785f216265968805061a0b044b58589154e2abc4c38aa315520ff420e8b55200a2ac436881df02ae34e43238d3a8b1330ac160830d165a25ac34687b70e06098c5aa900505fa16244d74b5596aa34c2596c30d1a66358c6c08b2d199b347c4c74b2d999a358c68d830d12d6176c6bc8c9905821a343d7871b200a10740c282fb068226244cb82ff165935e65538aaf15520ff420e8185217a0d0455683151d322ae26b1c2f91b02358c6bc4d8f862a09ea6b1cd1b061a33342ed82c10d1a358c3dc877f07fa3ba40c282fd217a0d044d583151d3226da6b1c2fd135933364b5830d199a358c6998c35882a0be40f18c351b02100c16d8de29ac734cc6984d4d87fe43dc5874d31882a0b0434687b903c636043bf8aed080644a4283898702ae33ac7568d4c999b0c344b58d1b05822d5417c86af9932078c242868d0f721dfc3db86b31b02100c283818505b61aba64cc30d186b0bec4ca4b558582121434687b90efe078c6c08aed21ee141c8948987031e2352576cb47155e2c7c1ff9128861b133c7e6830c90df073c698430d899e3f1c18681e28c2b068c0fd431b8a5a1cc42eb922d0bf618544ae8ccd0636138c787430d899e3f3418687ab9ac63602186c30d0582188c16d8aed10de1eac6be8d1b04c6185c4c88d811f5a0bec1ff914d140121be2d6886e95db1eac1608d7d05b6346c5768b5519323eb417d82f9067a267c17f8c349933264468d4b558582188c2d68cbc95db2bb477e47ab96aa1ffc3d54b559afa072416082db0c4616b464c8d8f04c620145aa8d4b156226bc0418b2099330724311805d193237ba6c7c2db0b26346a6bec5d71fb10cde2ef86910c7206840d18337024a3dec3f44d7b9a5a26b24d4c8d5092220d641a89a88ee71dcc5984d799a3e269a6b4cb4709262c526b1c49911ab358c17d82f911a9358e47c82fd11ad34de58f8493161134ce6c084931a5f34b44ca82f9135934b617e82fb155d347e17e82fb1551106e33e841a94333b2c50c48e991d226dc8508a0e9a3b0ff44fe4d1b803a10ec3bc8cef96fe01241304cd98d0231ba66acecb0bee2942669c9791d9625da5dac5731c4215ba567c3331a16193a09ec13d159e12445da4bb9a05244724aac09322fe31f24a0c955177212444a045518aa2154c2ed85ac999b18ec708856e998b1234765438f871e18ec02f44339a9e10ca64ac63d192908c603e8079013e02ac1184611a45a1842661c8ed208533064ac83a7128d32a67008e2508f9329e1f483e70d4d32964c18a890106290a649cc9303ee329a64ac63b01be3472317ce4f0c5d324613782228b9f09646368e00859308442e782c8971b2e345d283a717311846308860f0175) (ReplayFast.packedGroup 6 0x1eb20c8c2c11a36053c086818f02b219cc34387b10eb21edc3c481c9200a06441d5898b11050eae5908b1106d20dfc21f419b86ca154c32f8f8c83230b0468d814f021a063c8db8159200a07c42ed819105121c8c01e8632832319cc34387b70f1207244aa81910f2e29fa0c8cb2915722d4c04181df05b634d20acc1c9200a0b042468a4b1622077c8a58b191d8a1ddc2b4410d831e0564339814f200a46dc0f88d1b065a0b041d586870f621ee43a287590efe0bec0c8897512f625cc1b483fd214210fc774909707960be4086819a83230b041dd82f905f626344ca898f06d206421ddc2890e4600f424f8b2e875712342448e1282b3063c0ac83bb07550c6e29685db0bf60c6c2e5828908862e6c18a8b9c877710ec67789a882b3053c0c781590757346c0c7814f058219cc34387b105f61d6480291b703e2176c7da83ab05121c8c01e863312ea25cc1b48cd287570be44c683dd06d2263a0acd0051a360b0424682fb13d225cc4f5914b0d6e20ba0a7c14f127a063c0a7815919ee2cc20acc673031e053c1608159164a1dcc58a868706d21ec43ac88e5087d05660a7815905f626cc14d867305821a243d881e30eb2177c7da8a1508421ea4293812513da0d94246843882b319cc0ac82fb029e078c5a38b2514b2238458a41598ce6053c1d582c1145a287c4d989810d12122414d87b70f5e078c3c4871b02b2289c0ef88830f2e0ac42f08a3503130bfc7b9415993fa287c160852b024a27b41b28a64829f0eac0c7814f02b206241f082fb148e2b8c0e482fb106e177c7da8ae708420e9c1dd876915d50eee295812507762b821f0c9c7134226f44b7881b0bbe3ed44e08421074e0f843b489c487c314ac09289bb07770d942468747227505660a7818f02b206264578ae482b305640a782fb15d2162457182c109121a343d88745148e10044c34159829e0b044de89c312de1224200868d0b12185c3d885df04c61d14415414f829e0bec0c78159058219cc34487b10e8a25dc4f988a90bbe298c4f14159829e0b0433986890f620bec0ac87b70f121d641d5818912ea27ec17c84eb131e27e42ef852b1f6a04944f089f506ca33120c4c14f05820bec68d8159075606244bf82b3229626120c4c14f0ce60bec0ac83ab05f206244cc85df1f6a284c73b88e2856717940c5c2db217506260a782c10ce61a2417c82fb02b21edc3598d1b031226348a58197133d062616086890f621d142ef8fb514c6279473b88da82b319cc0a7815905f6063c4bb89f3031222a20acc14f058219cc34482fb0f6e1e2439c83ab02b225d44fb89fb05f21224275898f13f2177c295855313c20d945574159829e0b04339868905f60a6c3d7871b05661ee43bf87b70d66346c19681590fee0eec244824511861fe43e688d907c2090c062818b15fd05660a782c10ce60bec0c783ab05f205641b28189132a45f40c8ca651b01062616086890f621d142ef8a6114c610044f34159858219cc34482f905f61ee43bf87b70d661e2468d81590a5604944a28d811a5e0da453241598582056450e8a251332122420081251cbe197c6018a3082b30b042758a1b0b2e122412281250f9a17844e8865f062a134c354414f858219cc34487b70d660eac68d832d0392264c0a7818918fe05644d389ad135e10041229109091239642f08ccb136d05661d581c90582346c19686730d12264c0a7818918fe0b0434483ab031e0bf468d832d031220944e4852b02b20d940928aa706d221120acc7b90efe1ec43ac8745087e05540ac8191163e43dc28341919a9a0f2a0c4c1c90f721dfc3db86b31046209c4b683bb149a0bf4244824511861fe42f385e903220624745414f93260eac0e482c10ce61a243db86b30f621d1468d814f137e31fc4c889a7134a0da4554499185821a241d582fd0f6e1acc68d8ef71392177c4c88d1e937f0b044df414f9a36264c1d581c9058219cc34487b70d661ec43a28365137e31fc0a789a7134a2aa61ff848d0f92065c89e8a838bc226dc89989aa829f0d9416086890756063c17e87b10eb227240a78aa91612177c2468fb51505053e160868905fa1ec40e487b70d661d9c3ac87451a3626442ef8fb514c62c342108e0d029e10f24c8c1c9154e26440cb8ab893930b0434487b10e8a2c445908ab10bbe298a4dfc6730d121ebc70187b70d660cb4411882712da0bf48a58a5d1faa446c89385e506060c146024993831e0b0433986890f621d145278b1b106a177c5318b0a927b272457748af85f626fa41bc2fd15450f7641a82fb05f23ed44c943ab87ba063c16083ab16ce1a343db8739106e27241ee83ab031e2d9c160868d0f6e1ce421d8cef15d920de21d836505822ba45778aaf15c10eae1d5843b07ba33bc40d43ab8876175c31b85ad075620dc49e43ab8756182433d88af183241ba1eec43b19de2ab21a6c3dd06992ab60f1818f058219cc34487b70e722ab44d48aed831e10ec1b28aed0582360417d82f9155e2652576c82503c60b046c08a39155e2bb2556c43b19de063c4d48aad058219cc34487b1031e10ec1b285d705f23ed43ac883505f6264e7658992955b19cc21d893d99de24f2541cb1b1d962c72531c3ff14c124f60c7843b06ca0b0434487b113521d642eb8fb5106a3b2c3ffcaad05fa26aa3d6cfb519a9162640d85019856))) (q (q (ReplayFast.packedGroup 6 0x66c7624189831201440f8c889091a337a0c4c051021a0b040f88167107629d434687b10f5e1e3470181892162081447889da83e304340f882011f8e1344119c4f11f61080602881f1035246dc09685df02ce143c16f8115021a1a1416086df05fe127c13f8d731b3e3a141bf85ef0a0507c6028812d05be177c0868fb50d7204340b3805105821a340cdc7b10f5e1e347018189907632843c18a7482cf10ec677812d8ef2014608680ed1cf21b540288167025a062449f819b0c3614ac1008287024a3e0c0f842019cf21b5414f861a8337043402880ed062e04b449f84850336177c11c830d06810626096810d033640140c48722825b04340e180ed81da0144242810d025a177c14482871dee3e0c11b807d040224fc0f88190840304b42ef8fd900a203b4096828904c6059c16081f9827a253c89389408323108c1b78e71029f0dc41b789a2825b0144699812d01da133c0288485021a184c81689d721c22d34292862706720cec16590ff1c861162076c14f02ce04340cd85df046603b4865807d0a5606443e8419b8f5601420a7c12d00a2043449f85df04720c3c19e8337068104b64d4805180a20434096852b0336177c14381251f0608dc03e81f1029e1b54830831f03f107c62ef823700fa14ac092819198460df20a7c19b0bbe04b4295812500a20d940868683200a059c1608e55053a19ac20f814f03e21a420a7c30f053a098c7da81910d920cec0ec868d0f621edc3ac8703087208040a782fb11d24534504414f829e0722100c201151d066e096852b02ce0b4c086412d80a204340cd812d0bbe0a241438ef70b5a3e0c1b884af046e197c03e80f91a9d04b60b3819b021a04b414e830f213a197c832412d82ce066c096810c8337014408682c10636177c144828703363bdc2d6806d110e12bc333865f061e1b247da849f19e90d5633f8dd2863701440b3810d1fbe437c88285310aa1014608680510a560c6c2ef823304720494822804906aa0df61b7820f1d6d0d561aa8372863704340b38051053f14ac16941cb853e072a13bc123005e19a41c2848280a301440b3810d04ee177c119823901da0c5c36a90611cf20d0412d81771a1103b62ef8fd90bbe08e4076865f024a12bc37d8f83231616b213bc10d056204340b38051025b1a1414e830f19363f7c6788bb917560514266829d218e1a140968d4f05aa1f542318712825b108c7db8451025906b682086fd08461274096c1b50259066e2d68ef7009246fa0c4c30f01da197c09284af0c723e7c2d640518312059c028810c831f13c483040518d0a01442ef823901db3f7c10785df01f2326c187829d0a1e1b2416a84330092023477b8e2f1f3d014634280f919e23f7c64d830f053a03b416a849f022a3894215906321a214bc6a78217014a02e40498efd0712105c0288b2f0a7a06b47334189821a063c0c481150bbe176c1878c9b06820df40d185ad0aa23bf432f805101f209da0c4c18f021a154c333830f1f6a062419e418f821a063c2ef819b1f6a0a740c4418fa20a059c0868685063615040c783ab853a418a18dc10d1caa064418d85ad0a9e3ed4333810d03132ee40c4433f861e0d0218dc5db02ce04340e18c751f061c8c18d853d0c961f5c7ef431b82ce04342ed8fb50d0a44140c7c29d0b9e19aa0b3c10d245a10ec296816706de3c620b3c18f127e059a158c30f0679059e50585d70d2204340b3818f0d0614b40f8c4d1053a2b7c67841678bae1a440c786370b5a1344023810d0bae14b421d910502ea41dc24f82a9061e33c425c856f0c7a2cbc64b8cab190e331c0b38c20831f35f40c7419b847218e41a141918d2233c419f81a12439063e2eb86911f6a04340c7829d061e33c4712852d087618dc2eb85ad1caa3fbc49b921d0aea02dc83f85ca831f175c802852d236e05d408685d71f6a062614e830f19e2389421b41598b5a12ba0a7cb3123562cd2086c14f031e04348db8d1b03121c8c01e8159200a346c0c8897682b30bec0ac4191851206420c4c18f021a20d20acc14f031e04348db8d1b149e056441a410d8312063c086814f200a46dc0f88d1b03360a24391803d05f618cc4b7419b8312043440d4189821a053c523818f236e346c28081598e4600f40cd4155862a3e7a086c18f021a19cc0a790050582056441286870f621edc3d787b90eb21e2438d877f031210ec1b28cef087e10e476586570cb636043ff8155135a26bc4d3896d212e077c406877b05621a544db4155933636046968d1f02aa10720c4c2c10ce6063c0a79005021a056441286870f6e1e240e48189135a26bc4d3896d134a14a43cb880d22162a0a0c4c2c10ce6346c0c7814f200a46dc0868159104a1a1c3d887450bb606243918081007a066c5268a532332292a0cdc289200a06460f886328313266c16081c914fe064416086730d0e1ebc38d87b70f121ec43ac81df0a5220342f0819b0bc210e432d8189056106460e486730d0e1edc3c482fd17b61e5c55c4159831e04340a78d1b058206440ac863708760d9418d8cef136e26a41d58ec482b325b480289af03be19cc68d82c10392056434387b70f12220c2b488628323063c0868673029e0b040c8843b06ca33bc4d4868707571ec43ac8ecb17361ffa0c8c10d0ce6053c2ed8d1b0582056434387b10eb206445268a4b06d2) (ReplayFast.packedGroup 6 0x51425b868f061e0a742968fef0ade17242e290e1014112f66788f5d061e15f40a38017053a369c700802b097a3be448b457d8afa3122461c2c11c1122be54f904e8b1f009c2c781228a6f37544f644c586fa374a1abc1cd0091094e341825306ad1176160912687c7321c6428391190502be05780491a0102be13d83e30b56165403f854908ba2c5c58c8a4b16223b143db87891b0207540e984c50f7e02bc14e8d110a6e2b841d887970391117622e887f85f627ba22ec45d1b0213161f185490b56176c0e987bf1f6a131483e82ac88bb09ec1f185950b5611743db87890a9201fc17d89e912e627c46c081d503a602bc3df829d1a2214dc4dd83b10f2e27aa057c2eb10fe02bc0104537855a0f8c262907c88bb1a24762867117890c06156844323ea0ecc05b83e30b563f3c83e8e251c023ef2156c3e30b563f3c03f85db0fc622bc2a4853f06023a043e98ef906be0ee48fa83b30172029c05b83ef1d4a277476a804b05d619a433182ad04e63602156c5db0c9a40744618d8117b2276402f8c0f08ba2f2c15685369187230c02f845d0905230e55d8acd131a29ac51e430185b60c041f188af02c2007446182091165231e31e822523cd230e1808161003a09ec05280a3014e0ecc015851184223562180c3e3115e15242d58fcf0602029c1d983b708860b6c288863b217114460b08511007a22ca288c27318290c061f188af0a7e15243f185ab1f9e01fc2ed8ea504120c04740835f07720ecc05c80b707de277476a804b1186193480e8511181e27644e58a2903be260a461c2730a210c0645783e31d4a152413d85ab1f9e230c16b88c704e62db45e68a7d17120c045e148c787c6082432389571f1d230e2ed8d61057a0a247cf85c7188e19345ab87bc91830b6c6528c16915f176c8d2843b07c641bc05b8353241a1f8c2d58fcf1a1e005c17586690cc6327a3f1c5ab1f9e176c71284c5234a10ec837920d016e051c72a8c5b0901131629f84c5115e00ac0a380a3041222cc3f180209167176c49482110c7a08d2457c9cf077113167408ef921220eca1f1c07f0bb60f8c73184c507720ecc05380b70dbd22a60ea81d3005d226e17e88f8898b131425c8fc6898b176c262854f113613162ed8e630cca14b488c84c49137176c73190ab009e343a2f4c4cb097e17a429043e38bb60d841f1870d20de14b48268fc886c33f7486a836084f709ec44d489f8bb6227c2a98e7d1ee2193244fc6cb1c5a193244dc021225e12c47e348878e8e3e7a431c0cd041106ce81d8fce818306cc06081f71d11211678b9176907f32ec2518c5c906f11ac2b64835a0e23d7c324482b9f66199c03548258b4e249a40dc42306de0dc46b741898f621ebc3b38e03031104de8b28ffc8267467440d8133026e311240dc83f18511b4636883ad0c9920360ef89968517177401e8efd051608e23ffc30907650966636814704b11fde0528f468fab39241a147d1801238223e6c5c70c41072e10781ca8f7f177c81481ef003e1eb605285848f5740a48cb82e88eef1994297829f8d0a345414f802e8ee7177c0ea83711ded1da62ef853103a6154a3a3ca5f0b091a9634286a4888319fc29e844086ff04546c28df71b8e1fbc463837e85432dcc0f7410185420402049c0931205093e2cc824e8e37073421d4093928e04543cc809315ba239a02dc52d00b5089e34185ab044d1bee0dc81748df315342a7804f156511061b8844106de2b1a36fc5d503f6192235ccad702162672135c27504d62ad210fc005043e08846b546b791a60bec47546a58542470a319c309077118c624790a084ff0a7430d827e8c4f2efc5fe89d31791186e14e832110fd0a4e06e80bb08220a4a080c42f0201185e03e80790469185605a80b70c41026e299809a8bd3036453c45e78b3a042447d4597880629ea2c9c31506f916263938ea68aa30b6c0b04189a43e062482c45418ffe0bec7a287fe8293230481781491f89140e16d85028a6f0be44d0452583421852283c02b028d140e8198f9b02c242a42fe81a300c9140600d89ce89d717ec3e244bd8a66354a252c4a11c41098613090a488ff3a848aa4459862a18c2228c02b0949072e29b81ca886f19a475e4433813e11fa125c0c704950af614482bc884f02a453643a98d020ea2212c67d0df110067198cf087f30b84644427982ba09e21f0c2db1a250f7683086d50cfe0c5c7ae8fdf053a33c410684bd1ab60fe40c786c88777139c604437d842203f43df433b8cfa295219bc2db0b250c7e68b814305d901161088b7f19de011400b801b1726273c333889f1f650c6e3398b76852b17647ec426185f20bec4cf424f8bd64142118c493212d07e616d833c825b035c8b94049821a01440b3812d0a56049480282310092308c1b78d150a564192024c1670a5604b409285df021a1a0c802805105820a747f78f610092098411b8239041a098c14a80a303f2093c85941f9883e07e41b2868d0f621d64759430d84e6226a169cba3170e2e9a14fc12b000d066e33f8b04831317848ef416782ce04340c4819b0cfe0a7413fc32120da22cc6e94189821a059c33f8189245a10ec296837106de34543358425084e0854352419b821a06240b380510cfe1de41908e3482cf059c0288ca082cf04340b380510582066a100c52d0bae174478291e68337)) (q (ReplayFast.packedGroup 6 0x34d422b8db7078623f43a7872f23d9040e04481031b66061469a8c8f049636c4072c4571b6e0f0c06a8dad001a03946df87330e9a1af430b40e580b2115c6db83d10786044c6d7800d017a03942b284fb04861022089c0d31b2e03546d6807117061aec30b40e588ae36dc1e18347001a12840728d95097e1cb46da40e588ae36dc1e180d31b2e003405e814b04f20db407080e5086a359c01f8112849741dc64742438e9e1cbc395423d817a028c230808707ae180a081c45f0113115c6db8dbb011213f41ea40cf88ca116c5b240899b76033c6d981851a6a0f54121807100b2115c6db83d3001a02f405381630112092c03186c70e961c142048c8f077e0f0c06a8db51b6236b431583b51b79022612184571b6e0f4c64780d51b5a090411e8daf1b560c243a6873f0d7a02246da834b077e0d242ea408988ae36dc05e80a50b8e040c0448da31f2e0864172830b0115040e1e1810306a636c2184c00d08ae36dc05e8409081e364c1df86231b7a0c246da42439b7e15b4038805908ae36dc00682430c52092c1ea4309820615ac2b88308819f36ec20680cf1b6a0d6464780d51b5a090c11e8dbf020636aa185c14b1b29033e22b8db707a6033c3a6873f0d7a0c2c2b6cdad01aa323a185c4571b6e0904121823d1b5e36fc6d581851a6a0efc0448da3037615b46d8804f191e034c18585911b2d15b608f84a30ba90c2e053809f06a200bc1c48e3b0af64592067c00d08ae36dc05e8409077e0ef469a8db1019e36b4121830a881b05b40f3cd35030b032c647416d88ae36dc6dd83d3001a02f403881851b1201540b681e6830b06141eacd97072f034c647430b9b2636fc3848dbc830b36ec0b1807108ae36dc1e9800d017a06140f3c6c51db21d2c2508409077e079a0c2c185001a115c44e84670a45003622b8db7014e00346dc839707220e746478db11b6636f406a80cb01a60d443848dad1a6a365c6df862909fe090c1ea8dbb081a058c2b6830b08de01546c443d588ae36dc0068db9191e03546d683911b660e746de83971b621c246df824307aa034c6cb84ff019634d40388629017a028c2398d8900aa04d40af86b10da63c841df86039ace03cc6da440d88ae36dc0068db9072e36c46478043072236cc1a88794801b115c6db80a70c3200346de8399191e36c406a80cb01a60d4422f8dad1a6a365c1c4846708b636ec31584fd02c6362402a830b0482090c11e8daf1b7e36ac17085808617115c6db83d300e202f43588ed9077e12840f3ce211b69003630c84571b6e029c20687090ae636c4233845f191e3f3c6c48dbb01aa032c0698db51a860c2c02a8dad1a6a365c30b86bb0e4e06bc03181e7001a08f42d786931cf636aa206c6191b7e1ae46dd840d1b62119c6c4805502da180c64746d382a61b4c3554795813e3442301c4571b6e0f5405e80d50196034c6d68d351b2e090c0388eaf0c05103635c8dbb08ae36dc1ea80bd191e035406580d31b5a34d46cb86290786185c27e840c8d73117c30cc4571b6e323c6d9838b20ee36c21dac35302060ed46d585af0a923fac6d146038086185c1df8db506a6180c1b9844b1acd185e0448ebb1b45180e01c85491b45115e06b8c8e81e7052c6ca80f308ad17561728d948b2311846b3457596264452292cb9f090504164bb8a4f020a23ba28ed1b10b090e6e7f28b508703083411a40fd8bb2084485c809501fa21641f785c5067b388c2c2425f8cee135472e41cf80be337a0dfc57504be4082002c523039e0124431833d07020e6c3018005037e35fc6c183c30ba906fe2c8863d067a14740e780490a4618640df852519bd06fe347807d002a01fc30b81be8c33180c2c8863d07360cf41c085230a3a073c024886309961a3c5a68ed1189e2ea424889308c072d3408a45d59b4a2c222e1c5c3215516460e782c10a462d340e780491e120cf41c0811518810e6e19e83810a46073c0248f09169a475c2a482c118810cf629181cf00923c245a6833d009e152445e433d969a148c0e780491e120cf40d181f117cd0cf6291851d0d1e073c0248f09169a17541cd838f021e00b400d86030ae60fcc31e859100ca186419e88888c070e6c1c7857307e6012424686030b2232e430cc63d03ae1d1c73d852505bd180e0d18be68bab005401388bd06e6043c1c74381969a07de0fb89a519fa2c2a0fbcb0713c6041449941cf839e1474265868f169a148c0fb89b5164e2c5c17e8ab703aa3c2445e863d0a921d1c1c78ed71c420e020fbcb4d0c3221fc0fb836905f627fa1f1cbe517a60da45dd41f7839e2d346ba8619115e0bec10588e713de04543cc85490c05073e5a691b7200a45d428e868f0a46175431e8d010fde18e48eb8f010ede08e41f188d3039e296c4da8ab7165e324c0418391183d073e0e78a91130632943ca41cf87c62cbc64981cf15ea0e4435c81f71ad9234e5448b27039e2b523f7c5230a3a1a3c2ea8d010aa614bc08780b300bd1756802910f0a9e3c047204119802a008c40f88ad111a22d408c810b189d087e10f8c668b93006490944bd822a37443f78d72814302842ea829d1eba33c4187852d097a172c5b5863d068205c4831916d028d12f60508fc719e212e47ae84431fbe0854187895f097915f66f088da897b0a747008fef0f560c02050cfa31eba12f42008cf10972) (ReplayFast.packedGroup 6 0x19e03380df01b201b42ed8fd90092475c3cc8c3080cf037c19c80cf0bb63ed414480d9200a010c2a98555003e197c297863d00ce3f6470d86a9077231f408681150f32313c6068be281bf176c067864d02da3f1a067c5db1c3d020e5d68ad113de020c5db85db0056327458b40cd855e27c204bce811daa190a049c2df04e5019633688d6808714b403280430ade01ac31e8b6a808714b42ed8065236248b402184cb234e050c1d786b5052617a2021c0650086176c296922d1c42025c05380b7082228fc2fe84e513ba1b3c36f86d1008e0c041478405113e1f8c19c82e1066a00ac291918114ae424c04980490d5a152413988da812f14b42ed83b320de110c73188c70aa501962ed852d0e62025c0328b9b0766006c2218e63012222ca032c065208e025c29687310086176c27580a50826211436880cd055a0ecc8a785030885033626584e10a41019682380971f9e14b4398907f0086176c2758065014a104c0d180cd01a62114368914f05ae255c0c28af7015d01968238fcf0a5a1cc491685db00ca3e748f3864d0886084c683851b1e1611ea032c5ff0b8e019453c819d1e1633cc17840978a5a15bc03580970c762daa04bc56f245a037c0fd84e9012e176c296806b008e411c02185d103ea084c39884eb108a001416d8efd022a062429080cf009205d2067c34303ea152474080cf1a8e0e2417382730d5a27820c4c1a10ef10616023852d0092154c3b78175a2e2230206fc4130146176c296806b008e15bc7b68731008613ac9168fd91fa205b406f8175030a0b5c8a7802b14ae487417586ad0cc642d40248f6e8057005c0158ef909690616916852d00861cc4209856f1fa205b405183e082eb028c33483e11591010e2ed84eb0a5a48b4050829d0d0a19ac8959063139e089c023817520fe17442b78b6b042a40a431d863d0ba6458418e8fd102da037c02180410aa505d6147873082db145c2868004819f15242ed8515019e193416c825d04e600046a38a7282cb2ef4497415f863a45820aec01d1ae9047e30691e081f70b6c07d411382262cf408f8b311366057c5ae866f02b9057e0f1815f0392282c52c81d30a5a175c612861b169e05d457781df0002164c16b415f823e057c53b85af05821a343d8876702ca2d1c5988113167a1084592858b1902439c5ae4165823e057c53b85af05821a343d88767003a0a745a38113167a2cc42538b5d164a4494859415f985a26cc089914b16ba19bc08f8b31167a05766258918822705745a384cb0225057608f8b3109120b0434687b90efe1ec43a28b25136614dc0abc36907fa273477441538a5a01ac0e981d5245e0ec4017414b88563fba0a0c4210311047e29b811f168e2c94877849303c61a343dc877f0462134c3d8874514b210741fe89b302ae0f1c1d287130b160844798411f899e044e7e681e28207179480b40fb83be0002079c27511d500ce83f803281d70cec00e40e591922caa070c27104de2922065c83108e232bc67d81fd191502663cc8c4f043e2b52045cdc31bf6158c6f940899b8a15746fa40879a8e2a240ef8b6e80c7259c5f78107145d01567b28146807f0fd434f919480070f441e1838b000500d67e58e2d09bd00ce7108478801b0fd405d40038186102c0434001991e3bf40f380551b760e5c6cb84571b6e13f41e9800d017a01c401f84090e9a1d2c3a886bd0de2000c2cf8087000200d40318da3191e38b46d682650115000e0198d67072e365c00180a30296090a01fc4571b6e0f0c01f8db08067115c6db80551b760e5c6cb84fd07a6003405e803302a602746d8803f228a021a01fc00308ae36dc05383bf20de36d2001c4a103ce000c0448c8f01a600fc6cb408987aa115c6db80551b760f4c00180a309fa058c04c8daf0112362426d87710dae1aac6b38069191d02761e191450fcd026602a8dbb08ae36dc0c28d350132167c198856c813301546dd816308ae36dc27e807107a6003405e86eb0de606bc3aa84dd0f46102434986950c460efc6df91c91b6a171c123816d0d8a01646d9408981f60b1201fc1531ace00fc7234055991e02641258db1001a115c6db80bd01aa032c06980891b5a34d46cb8db300e20f0c22f84731b72362427f805502be1b4c1ed8d671b7e00fc04e86bf0dae1cf40b2849b1b2a10d442a409d8006198c22b8db70fce3dac0a58219043a36543f58daa8133323c0698d97011236cc22f84731b7204d46c44089849636c406580e51a69000e64781031b72022400684571b6e02f405180cb01a634d46cb84ff013a36c41e1800302a6052c6b38d9501e60c1c6da84a1079e162408f4003819634d422b8db7013a36c41e180031b66040c6dc80d31b2e13fc044800d017a1f9c36086c30de21d54204809913be04d42398d88813b000c6d980d51b5a022400684571b6e029c1a88ded106e11ac6de85810c56193c29b4003819634d403880d31b2e03546d681031b72022422b8db7017a027c0898db10086000c1df8db506a60fb487c920d0db612846ca814b02ba02740a080e101d631ec23a8d88813b0f4402c84ff0dd21b9c3728755013a1bac3a08269033d000e22b8db707a2034c6cb81031b72022400688fd0e9e1d34397873f0d7a000c0658d3501a6365c2308d67017a028c043823d02961284121c3071b29044e0698d970196)))) (q (q (ReplayFast.packedGroup 6 0x14a458b89ef021601942428523082618ec32386a10b0a197c2e0808280cb2c5c2108e6b0eae197467f402b8c2603b42d5839b002e008c002804309f600ac0328bbb178e2edc6308b170a5210842dd878f0f261d6c3a4876d09563d6c0b4808107be39ac08589ee810344f476583f7090a148a032c04300ca019e67481c880cb03b42d5839b0c26008c002852900ca0e9c3e283e30bc218ec2db85230f1e12143ad806680cb03b42d5839b0a52005c04c80430b761e3c3c9875b0e9201941c583c701021f14380863b076e04e2032c0170c2603b403280990046001402184fb079202040338ecb116a1f143808f55192a0edc08a817f0261019e5f28a170bee2cfa032c391071a0f12015cc0717ea2fdc5e6852906d20e9c2dd878f0f261d6c3a48ecb07220f1200bc613022a001401180ed018e0434323852308ce119408786130b5605d47e780990086019400b8e55244e033c7cd802b00ce199c76782da819f0b7c35280ce80cb03b4063810d0c8e043c309809900ca08bc40280491f361e6416f8c3080cb184c07680050046031c08686470a46119c232810f0a4216ac04c8175008601947cd806705b60cd48434067a1262352032cfcf05be424c03286ad00f6487405180b700ce3854067410d821e03b42d586130132008c00280430bb619344ae810d1ebe14fc00d80911ece10b43f68119225619ac16d864508ee0d0c8498001003a24841cd81df11ed04663f69147030a38943568cb902322104282410f81da16ac7e786130132008c002863d0c76058c087852308ca119c00d835d085a19ac3038181030a00048498cb5194630c46358c4d00ee488c11f918c830b0b6c15a8eda8303060467383d319c506061e783d919d9058e2d581bf236e45d2063c61301da16ac04c8023000a010c06385231f1e18ec0c080490a9223b40c28cd719b6332460d8163078212344a1418599ae336c6648c1b093212441e08ba88303060466b8cdb19c2318424787c513a906060c28cd6818f0264063868505b632ca063c5db1ece184c07681810046120c67c80430132045406380490f3230da063c1150a92031c6b8827303ed031e217842d0c660b6c16f9061018e22a473685ce8303060430981148303184c07680991c4a0604024819f03d60b6a0cfc7991ae1060629f9181196605b615c82da82c724d449d83a7126104c67be8c7119ce30e460e8c5302c604c436940ed808605b407681871cca060417d8b2683030e9c09940ed8086176c076864903020014011816d0a42133c3cc8115013230e20c0cc690b85057e47382fb123503b630980ec82670bec59f40ed82da1e6408a80430302061404c8023000a30fc0768c3d0266057c71284a3184d06062ed804306c205b404c8023000a06040cec1150f3230e20c4c69b05bd061e5178a17074e27fa0c2ccc112cd0606267851e82db026400282c102da46a416f8cbc82e73ec400e416d809205b404c80430582001446a85bf0c2605cc4d48cf482e7176c7dc8e25009211a471b9135171e15320b6c04b2429057e4ac8be5091e2eea08cc8e713de123c50640ed8bb63d9a06cd1370a9d033e00e80878736021c00040998046001402185db007a3ae477f8efd1c963aec83b80690a423b4405280190092133c11c8217013102162a4861f115101e614e86c88047008c2ed8079010a033c54b8691000a010c2ed850b068200fc32640cf804601e43bc40858d0240ec29590050b56176c88f90412382111203cc4e709ca13a402185db1a1601e42098c750b56194203cc4e509d2342c2ed80bb0b0a1a4412d850b0c99008e0428043225e134c2ed8025002a008c0138079013e045c2738e2b0d223f6470e850906e640ec08c907315e6017c45240c7813e01f415e8079002a00940eb80ed117222b44668847111a207c437885a810b031c2f085db010a17842ed80cf0b56057a067c4e7002a009402180cf00923b2464d801c819f232c46885ef1199031e2f080cf01b205b427284e91a1606042ed81730c9216ac1cd8043225e001431184fb030a031c22f84731bda38543da90fa818f178400085631bb6366c6ec8a95018e2e320c2c5ab0bb61b4412881ad0541031e03b80c7100a35141df8bdf115627fc2f881870d6106060b682de82eb09441504173819e142c7a4416d952e033a06cc0430092176c06c828903a61a4470e801d1d4616ac2a487bf02da060c0c0416d8a120a240248e2d1a160fc40e7415f8c923a8c7a440d9809203642d5852b2076013c0eb81b922a503662ed80d91d461a4206cc0491d0237b471686470a923f1c284805f1b01033e2f085db010b229c3264067853a057a002c16d05be001200fc2e905da0a9490e40058086033c03385491e123f1c26584cf0a32145c43185db0a1a001432685ab003e05b406c8d49034a045404283b702e6351c0bd82cb003a251a0b6cfc70a32176c28b850d000a193403384cf019e14fc02181a11f360a1419c802b243a1d4a067c16d0bb6033c289850d0ca20f3432440cf8bb6033c002864882db145c7e3410d9ebe385c1ae855281bf14bc2a9406781be3b4c03380df200a176c323851b0a26153c88786650cbe385c23c406781be043404280d900ce06940bb86a702e6176c77e86911fb2145c02481150f3212f40bd8c0d12d2254a086c0df02da019c12a86b51cd1) (q (ReplayFast.packedGroup 6 0x294c0088ae905b618942d58b4303be0142008cb4901d22d0c33880091226294c0168b4701ce35ec58784990d0e1edc3818739002217847cd86d507ee2d2c1d183a10bde0d942b181c90e3607fa008cd7b01ce00b45a380c7169217740088f9b0daa2d2c3e882ff0ed62be47cf4011969201246bd80e7005a2d1c4898a53169200240748b0f093203b431d8b430ce21a1c3db87030f621e343ac832d043221dc43c81cd0a92080c0ff81dd03b6020c072849f19d60e3c65c8ccf019241c47b1836b06ce09f462b870f01de0042041c0e9168635ec073802d168e408c59b8b1f010603ce294887081db082c1f48fcd10da46a2074cb490012039c0168b471af621ec3418601169640142d5852b03aa074c8ed86250bc22bcc269916d156605b413b40c79d760a2a028c16103e60002016c051005a2d0a041cf5d039101465a480830f6e19c438e402d80a207245a480c70a5a35ec43d8c25141601ac51f8153005a0eca063c0510392039c7ae8d7a81072c7c5298b0f0b4e2c3c02881c91af61acc067905080a3031c0738fdf1af6083c14e80e9169214ac43d808300a103a65a48b43018e039c63288f0818f294c58f8b4915d231fc5a18b0f1b221edc35982c1032e031c5a5409b8b56026a073cc5515f9020675d8ca2805b14d400d802d01022d1c2d5858e81032d2c3378b0f14a616a434487b70d662c7c0cb808120a1033e2f08928818f21ec6a08b470cf6294c82888250bc209d47c68afc818b0a0c1c040c3862a19ec351837b0c1213c40e0409d861e01e204cc1531415024e5658aa080cb09bc1388a7080c70a24161820a804b138c0128c090cc205cc3308d74804b138c7d880248087030c04e402589c6132c08d4017921a010c3ef8017123200146a08913122a246c48580490ce201941fe8e5909a6018c83086450049018e00289131236242c475841d10d2242200bc0171235009647580fb120d005e00b80250086139c03186731f62241a031c0430f8a178430e80f322962422021c0931236010c03180251231024e049847f1235024e48d890b123a19bc486806312320ffc2d187c902062354040c5e10045018e031891d1216026446b4063921a018c48e80811236242c3378ec311ae226c84b84d50125026648d8005121e019448982c120ba24343d887b90e8a1dfc0ab4093a0462442040c90b123601962498063800a244a012c01712262434012824512161e7c24987b32189010e024802b899e483c72d4025921a178448585a3092643143db87b90d661dfc11884d31dc2247446a8197004724a40e440178b46242a002c5db1f6a001402180ed0b56184c00b802b0092008c7d6883b02aa07247d6883b05f63e7c8e58a13146228944f58a0905fe271c21088c3091a157c778402381da00ac024853f0b561654032802300c60bec34687b10f5e1e347018025053a326c04081d301070754559408197b63f8c130402581da16542d5802b00ca008c03182fd05f61a343db8789010200945514081808600ac00e8005233500965ed896b0c82220a011c0ed0056012400b8023000a010c24285230822104c323848506ea00940408341003a0a741758e250901009601280151ac9020668b831d00390196076802b004600140218fb1003a1fec18a863d0d4d018e0318065008600ac8a5801c80cb03b401580490a92005c04c80230cfe4184350863b1c4e41841ba809280c700ac30980ed0b56018c4f189f3140e280c5918a0e80c703b401580490a7e152400b86130b561654011800500c61d7c3dc8ec5145620bc833406380920734031806506d227c44f289e9074e1c42032c34700b2202c5008bdd13ea27844ba89f90bde108424683791cea0dac2948e6b1d0a04843d887b70f720bfc0b787a90e061e24370829901ce1e5c2b489bd03b207740ed868505aa3a6c10188dd023a031409d406380ca020403189f5198a2782040c82f143101964f48cc51421018e02c837509f614a42f78063102620444f28979091a0de41bb8e75087e10e474281210f621edc20f80e902de1e343c484db109a16dc3cb85690ee20e940db89c1002246d434280311add018e1d380810e862132015c61301da16ac011800500860e6c0158063145e27fc4f78a0d142e061c1b4884d0f1e1e4c3ad87490101018e02180ed005616542d58613073601940318e6501062f94548867916e9020e04183e306d20e9c53e816b16d9020e09985ef0a520e9c42685b5018e1e4c0a685bc80c7010c07685ab0c2600ac032808300c5031e1d391bb200e2132041c685053a33c41878e2917722eaa031c083178e2fbc5d2836912ce018c24780c681070e6c17b8b8d17122e645ca884d0f1e24b43ad848f0fb1019630980ed179e2f4c21085ab073600ac0218bdf0bde14a454486750b2a2c9c085806516de077c14d86ec80cb03b42d5839b0056010c5ef85ef0c26026400281151862310c16f863d067d00ae3098099004600ac5e78be300ca2c9c0858115031230c2015c0430056301c7328064805700ac04140c7831a1b8a041ca3705f62d7a015c02b00cb184c04c80430e020edc0c3819c805703b42d5839b0a5200ac10280650c26020c17d8b3f16660e9c21083690f8a10e42f0875c810703b40118005090a148c31d87c480cb03b42d5839b0086184c01180050bb62eec5e38bb7179a) (ReplayFast.packedGroup 6 0xdec18a84d31ee612b42f086090582194c449405182de19c440a866f004605cc004868d053a01443f98491127222da028c1c30186001c49f404782e605bc02880470ce619bc20d8896808f05bc023802302ff40e434485a31c89011e028816f008e008c09088950ce61a240b7814b8b5214da028c16f004603a4028884911420a740a58814808f008c0b7804701d2014445188491bfe00144624047804605bc002807102fe19cc337804682ff008c0bac16f05821a22038c16f1c8a20b441c86731f7d01460c78172808f008c0b7806f112e35044508814804705cc011817502fe011c1448051066e02640b78049000a176c038822b041223b403185ab1bd101c62ed8691013202e403884ba817312c401040718bb60a2411a82e50aa101463d88767000a011c028807100e601dc43984a909aa134c383888e80e31d1403b807105f6202c1e383fd100d011e05c852d0bb61a44039807100ea011c0c08443030a05a425c8d20830b06040b780470092176c34882150b8e095c77c8d55207606cc0c282e509720c020c2c07300e2349437f8d288303011c29685db0b963cc425d82e516d618f40fc40b9830205bc2ed8005030a061c0248e4f140a3e5c1a080b904b61ef4326418782de0b042ed807700e201d46e58d3d0b5625520c2c44312f906062ed8691062a363c86e816f00921f4c13d8ef9157e0b9c0dd862f096609620bac17502ff221417d881882eb02840b7806f000a05b40248fdf026728140998f9682db001467880a1061e176c7ef829d051208347cf81711c7e2be4684864d0ca21c8c2d581bf0a9205b4199402382e61ec43a2802310d605d44324023804617843db86b302de0b0417d862d10160ffc403417780ba016e108805a804705dc3d8817f00460bec494881682ff1e3403b80750b7243d47d388150bc21b640bf41778f6205dc0b78049039a1e347d385e100ea43d440a80770b72060436c885c83031e347d387450e1601dc0388075044618a417c83c710d505de0bb87350302214c427807700e61ec43b38f8b10a21d147ca8fd910ad06063d88745109e3e547da885682ef0be43d888270e1605bc1ab817682ff223c17d882082ef01c403a8c9082eb01dc038915e82e7200417d885e8217042c035416f82de2072082c1050d6d05be17d888a82770a242ee864d0f9e0af2099c311151504ae17b87fc825301f403f80ab015a34aa07cc6770b6101168468c72806703e42c980f9184a001c019804502520d1407c82e306f904a600380f90066309402281290422176433e8fb310560bb471083f91dc504a61088e251f660bb41528325025d01160948424806719f421180f9008a38dc01984cd0ac23434421403381f2001c10885d90cfa318c1be8539064a1f746548033105503e607c800701d503e600382db01f10406569850705d903e66ba867d0725031e2ee82890e8e42a2043c2d7010d02762ee8289110d01e6342812b02020b9416a40078d0a177c003809d02560afc74890bd00f1027614e90650f6a02742238fcc813b0a74211858320ca03e406385df000e14c43428b9305be143c04e40c7853a031c83240f9853a4194003852f0846160c16f80f9193622a207cc68501f1031e3da84491f99001e14e90650a5e14c421185830d0a001c0958fcd099e05bc14f88a90ee6031c09d813282df177c00a809f015a3b043e186f7082e150c186416b830a0d0a0b4c5cd11021742099c04903520b7c0688c6a826329bc4c18193153103460cc85f8819708cc33f8169019618ec19086a281973d0c09985db026205a406e80d102d605bc02480d71a8219fc32585e109be19943eb80cb1822290a0b7c04f1d023be40a7837282d715140e985490a860a7437c416982663d0c6a083290e0205a46858fcd1f961344220819082d33d0c099816f02d60c9c0b48fcb0a7a45b40a791b708d905a67a1813302d214f48b6814f176105a67a1870106523414099816f1a82137c2988bb106e205a20b7c3290e02013c2a485431f9645b4685814f1cfd05ae380877b20de4772099c19b02660c9c7a18d4102e6176c19487010cfe0c84836816b1a0a342c31e81bd22c105ae0b5832104f605d47d084f11e860c9c0b781330bb60ca47e5853f22da051c4548c3b1fe905d629791b482673d0c2ed83271a8205cc2a986670cfe0c8409982d51c4a1fa20b9c1ef20422f820b7cf43216204c406880dd1a82176c1939029033605b661d867f0a8a1da40ea829d06423ec42c382d508c611420b5cf431a821c0433f8389053a0d6a0b4c2df0eed00360bb800c82c707dc61e4155892a165a09cc1550271055e1b4863082ab06d408a83891bda108c54341398272045201dc2ff0075053683a84530cd210a46d388a904b210dc0dd82ee82770a241584139884615da02dc52d1802016c2e2851c82671a140c7916082631c0419483270175048e0048688820f0bec46f4105820a041c084896c82430d3c52c4099a45a026208ec3ad0ae9046e05087608233044c5ad410f8d1e2262086c59b07d5042e299853a81f7028c219403781420702001c037000503be29585df2372036466c8123053a163a076d1ad1d2d03a60048ec481cf14b4035922f1aa903965fc8b7a819315247c1872281070b6c3124051805a0b6c31285ab00a216ac17d8962805b35ec073802d168e))) (q (q (ReplayFast.packedGroup 6 0x273a013c0890ab615646e04015804246e401f80050bbe00f400a80270cd2198c333829d054a3cac06c881b1e464642013c0611a7e00fc01091b9007a00542ef80ef004e0f9c68583330c95009e01091b9007e00f4030801501de34fc567806107ea0fc401091b9000a00fc01e801501de1eac26982df02ca0e6c160801d000e1a1449f837f08c60b4200ac07d002a009c0558c9b00a1018601091b90bbe018414e8c9b0df214ac2978665000a001c41a919280c300fc01e80210bbe018480284af0cca199c32f852f106a1492030c03d00c2008482280ef007a0014076406183aa00848dc803f050608944b086690cc6199c795805106a2120c0308a9a80a32584333866318de2b4c054832a807b014401f815c8043020c29f80bd00021ad401080b91c6231dc1718f4c8043000400286b500661342000c0830a7e074c0ea80c70b56020c2a481d30f7e02f401f800505ae0074000809d00421b2c01e8ea51e12021c6ce914f1b323f3c057838b1b35008604180bd007e00742d5854903a61efc16b8001000a027404f81d50bbe032406280c10656060c01084268193218c63540c185ae16ac00280c1059e021c7e78273015d030600e85ab05ae000400280e2813f16ac041854903a61efc05e803f03aa001406480a50146029c1db809f05ae007419580010202027411580870d961ef4635409f8192027c041853f03a6075406040c98b56020c2a481d30f7e02f429f81d5007e001410480c9015202dc3b583b70182021a064c0831d4a16ac2a481d30f7e02f401f80050356032416b801d0002038e04e8c6a8193020c29f81d303aa031e64d80c1853a2aca05ec083007e026449488b3245e0b242ff82090146144205dc01318b10276098839b01ca077c5b081931395020e0248d75007f038c041803f0bbe1a4404e8f9b000a0a2426880bb01b6466a05dc2db0fa9027616d80bb0bbe0a2406080c70b56027431d816121520b94170882b066645fc1f980c904e63c2401e87228177178406385ab205216540608e4500c60b6c0b0800105fe077c1cd8e091789027612d8c470f99018e70c8ae0807f177c34880c10512001401f806320860af40c385ab013237a201fc5df017602f431290a90b56027401f87230cca18e42a940e3a06605b205ed03302da0b6a04ec0bb206607540e9843102fe00fe060809d05ca177c144803f0992311c2e39194807f026401f40bba35200147cd876b0bbe2be204ec005013a02ec12d87f71f3502ee04e8f9f01820a2400285df01d216ac0c4864d0176185427981710b8e48c205dc5df0512001481181611f3e03a40c4864d013a16ac814849f0d2203041968623043202ec27784b3027639ec68480bd0aa2034c29687230a920aa449f811520c60ae40b18ba1198e30bc62b824904fa1c3c36b826d0f22038c6ab4163822a058a05dc5df051200148118f9f01d20624326849f0b56030481980bb013245fa05dce2f129a02ea0c4c76b1abd03a6819820b0ed603a2060d033062a03020c3c289198617b2063c2db018d06162ef852d04223f2479840ed8bbe03b435a417382e614ac14e8c9b02de2aca091c52d024506063c68e030f0505fe2d580ee82eb10043bc40df86de037a043c01d010d04b60ba8778806b176c2a780051c5a04b401a417580aa01968ee84430bf647da007c00f00c905ce0e981ca825709cc7b38bc08247084451f806b09821ffa08dcebb20ee154a009c009024619c4762812b000e004c3f0811b15b5004e009811b83c204aa009c01300121a3409186711d8a046a009c0130256001c200414b8926125c2be401380121a340958007024619c44dc84930932004c4ad412b80121a340958b851606052a0b7c1d50091052e0048ec502561a340a584911dd9052e0048ec5166a00247628b97025704ac0048baf0d1904ae0048ec503862504346411b97f6125c4b240e98416349c8ed40558cfa1c1c86e831508360c8c27b81471d3e0152011c0230e75035e01188d881ab008c1a64093804647ca040c0231d150196024868302360a4414e82cd05fe2e2c7f7852b08de382c040809300ca2b1413a8a44801f035c06a800f0092035a007c57903b21a0c08d829d0b2a073477c90371d76003c5e084850d1a1edc38181ff1475035e341811b15850356341811b1371032e00285ac818743dc8ab40c182da154203fc91f073501de59c82fb14210166084859c809b08143a34043862a309407e403999a22d0200cc35900fe43548ea804d0dee111431b400380063bf40698da101aa373c05380a5007a352c7258ebb00d2006400d8da91aee0e2401c85570d7e030436b80010d5607b46c682c708de1062001cefd01a6368406a8dcf01ae379405e803d1a96377402c83d11c963aec0349077006236a46bb8dd7176624941108b01000615f4722804304ce07a203ac681210101ce5198a2f0bca28da038c115089a483a023c115099e172445d4023808e04ac011406f81320d12028c0050195011e1798023808e0014011816f00de014440a8d4100e201cc4518dff118901ce0b7866f02e901c60b7884901d201c2028c67111421a2c35b8c131c89011e023802302e605bc0908051119e14dc8a58dff117d0146023802302de052c762404782de008c0bf816f0ce2205433786730caa011c0b9807300ee01d40288891112e) (ReplayFast.packedGroup 6 0x32f4618853f0b5a1a0409b4003818a012404482db004e16a401580010232000c34685470181005e0158001004e02242d480750f6e1c0c06280491d760b6c00b8cbd0a8e045461880b903610316013802b0932123400b4089804e022424c86b68113000401389710056012400080270112048401281cd0d1a1ec438b80c5018e19bc35b80591501031e5b88bd11dba2522062c1cd0d1a1ec438b87b70d661d643a28025018a1adc0638a671dba2a4a063d0510bc219bc0cb824f018e24a454640c58d1a1edc35987b10eb21d1438b80c50cde065c12780c705f22af447f8eb0818f0ffc1b4869d0186407c2b340c58d1a1ec43ac802505f22b640ab8904815f050401c4089804e0004015808902321a343d78e03004a0b6c5238a5d149e19cc05781c923b2449a057c68d0f6e1acc3d88745015e17842b783a5149a030e1b4913a815f414452640898056009402481cd0002009c00e808912e2030c34680af0f5e1adc70180c5148e297452480cf1d05031634687b1111204240e2859c818700ac0f840af815e009c000804912e200742eb802b05ba1a34060c7b70e0602e675d81cd004e32e465e8203093e15242d6812b1ece15cc65b8629197d02be0248001005600940e68119170204f40578059111102be179892a811300040138ac10b4600ac01280890d1a1edc3818049039a02e444480af01820be451d80e1040503062f38aa481730004044868d0f6e01240e6870305e628ec13582028113248c015c0491d760124015800105b610540448cb6814b1e84589825703da1eb40eb408980020136013804d05f61c9468e8a1e80eb0094762831b0d11013e1308fad1fc621f2000c001003a029403a8001002a0b040528025004e00144a58b7d0d0e1edc3c4804f039221f451c80b905fa190404440b9936e1e5c4d0404f92d6252c160802516fa1a1c3db878905f23e4c17d899f132e1e5c4c44001814a0124000804f0a920dcc0c28e808003012405280250e1a000400280b9093e3b54020903b1d02314401382db178102e681d80490a5a0294012870d00023a0462885db000a009c8f3811b093e0e3a052c5db004e014405c85ab014a14b40248e811df23144060904b022103062a48e810a5a176c5c981691daa0104062863b06be15ba052c00500a2007402481330bb6014405c85ab009242f477c8e81014a38940a3817d016e0bbc1c48cf8814b007402880b90092176c85e8d610a923be47409037014a3a9429f87d305da3c1c189904b018205343238339004e030c062c2db04e5030e211846708ca18d416d90930d5a351c46e40c1814a00140d3805100923be42ed80c10039029600e8051025a02e42d585db014a028c146917f0c9a036c0248ef91f2e030685e816b116102e602885db1dde24e42ed8051025a059c05c801d058202f475282db197902f614691ae8173176c296870d01b23b5485e8200815f19bc3398b628007009c2d482db000632f2055c027082a3c8c47a409f8bca0722049c599004d022e76287af1c061edc359866f1faa1174883911b060a0c0c049407f8bc217ac03f407783763be412c403981160bec17b8afb0a8200fc59e8b3f013a00e4528866f207216943db86b300ee072449485e1163a18b404bc3ff004d01de04582fb0a820bdc57d8b3f013a00e401f8b3d14a2169403b82b28117285c04589c10a8219cc0288a15012e284c49489790bc227d481c85a50f6e071c01340978a82022c0288a15135632b404e8039138219cc16086890f6e1acc013819713e9022e4d58cad0142284c50b809d007201de2a080130f5e380c3d8878d053a3f8c0b9807680eb40ec802803f223d01961c8802680c70adc03a40279a02337c013809d0199009e0318d010cde009c6c088670bb208440288929141614dc0b790ef0bc2054c704861d05fe098c08080a30b09018e680866f0d26009c17d8cdf1b0220242ec821100a214b44948a0b0a6e28fc72285e102a616947048af30c3a0bfc511826301f61612013c02703920bec4f540279a02337c04e80cd1a02009c6c08cdf007e14dc1608ec50f6e1acc883806305f60132031c03f0a6e279c88489e0809b030c0164027804e36042ef8d0119be269404e8fb516322c347ec866f1bfa312c2be4027800a14dc68082c105f627ac6c085df004e03ac00e80631f6a19cc34487b10f1a27c44f089e5224e17948d58e0f04c60132013cd0100261ec43c682fb13d6001429b85df19be02747da8fdf13e227844f282050bca383a00bc107002d009604e87790cfa009403280eb004e09fa032c0eb002a05d2012c025013a19f415181230ef1009604e852d0bae009431b854d01ce1de2012c025004e16b202ac09d0ef1009e04e80270c1224a43bc4027813a03ac0b98778804b17ec4948064801b0c548728027004a068c33e90d70d460c8c0064027804e022c019805481170c5401380551c622182013c459013e363c20a852d0bae02741cd86270b5a18dc2a686fb0eea009c30785930a5a175c06c86371dde31dc04b4027804e022a04fc1a1034618442b7852d0bae1a4426780cb1f91027619d8087007e19fc18b829d21b605cc26240898582072443e8883154501d629580751e461532043c67d0726100416d40839daa05a2030c0151dbd01460288021030a0052028c0210bbe470400a90bd0a5a)) (q (ReplayFast.packedGroup 6 0x32d43ed883e80db108c37e90410a26101437a80f680cb019473e8cbc80cb32f46f280ab00da034c24e8deb0a462fac03284731bb9009e1cf802681af0e2c01340d1873a009a067c395004d03362d0802681930e6401340c7890e009a061c4a109f1026625083b68073050c01c4089876200e203bc4b90071018e25b803880b7051401c4059899a00e2028c4cb0071010e21580388083175c02d4037807a2a72017cf3d023d00b634081e4804700f41ee4017807a2f52006c003002e027433d80770102003486b83190ff60a1c27a401780c6005c001867d007a046402180090bc614a42ef802300821e1408680391f6a00b2011c557007a09fa001c051023200bc021800300ee03bc02180090232018c2ef8595004e0ffc828879d0f4a1d143bf8037005a008c0aa80aa806f3ed47ec8039006e0da489e402f813a018c2ef802f0c4617ac02d8009002e01640168fb51fb200e4044803680b302742cd8529005e17ac086805900821e740c0879a811314a433a80f3074e10843c785b519ba3a4a035c5950b3603bc04e40478086002486780628087010c02881188087188c04080a1008601040178017008e00ee311809d007603f2023c5d90422188c0408043005e000405080410cee02648f085330c1601ac1d280470f8e1a5c34c84d305fe0bb4340907f1c4a26c2023c623008e00bc0218080808f1d9c3a280990072008c023802d1f5e05447c88062808f1d1414a8037008e018a007c5d90422014c51f800f0a022f5a03ecdc91fc23f5201ec03d004204b201ec12d018600f42ee86490c0a19445348d0a807b00f4002876a807b00143fb807d0112031c01e8778818f302c11d80dd1ab9022618a800d0ff6329c682407d80f601f4044877901871eec01e40bb85f600aa057c2fb00a901fe17d805e8003000403f406180020182039c00100e502ae000815e813f0004068409d80020e6a047c001115d022e0008798810700040e84081800235d203bc0011119019e000881e80c70004593405f8002260a02ac00113fd013e0008a2080930004519404180022bc201bc001166500be0008b5e8057000451b402580022ada011c0011369005e0008a5a802b00044e5401380022832004c00100cd000e0008b5f013e0462000c0030026000401285d900a2016a000c7790026002405080008013078c02a8015009207343bc80090b4a000c05d87b70e06004c17c82fb0142017c0ff40158012098400187790b4a004c5ed85eb0142062a007c287063e0a02001c0130a6648b42eb801500061a0c7968017077601240118803225619ac4548fb9005e003a011c29d0005005e00985d7245a000c79680150a66005c31b870d01b2053c34180ab00c63d8200bc013000614cc1d58049004601042a48013000600542998bb5218e105424f80168047012400985d7000614cc0b9802b0046020a017c0a105bd00ae7408048802b004c2eb8533200a16ac69180d904363b52009c013002a00dc01540138056004c00a804f1fbe33c40a280490fca39cc0dd8ed5005e177c01f85ad2381013e0158013000e00ac00a829d1fbe01dc024402b8056004e0018015002600de14e852b02e6418c01b4013802a3f7c14e8da7004a40a4024811500261ebc70187b10f1a06ec02781d500f2161a03ac403004d01661229109227d00767728026802b007400a8778803b0094004877900b200740b98ca11076081c53a40598ef2009400e80130f5e380c3d8878d02260bcc0b9829d05a5011e0618026804714fc81b8e811a3100466a8902f0bca01d2004c009004a3afa004c00912d6008c04c801502420b0400880270926100c0818a8d000e00aa011c96b0cde002401c84d5004600540638120804700e426a89290bc2052c047401192d6177c00484891cde00442968099015d00460088049039a00242448e6f0f721dfc3db86b312d619bc16080150242008c41e81c9150a016417980d6804719bc00484891cde1ebc701896b002a048426b82c10f6e1acc10c910921a6441c7ea845d10661364203832f04820202008c0490012122473787b70d6625ac17d80111052293401c8153058200540e49109024100462448e6f0f721dfc3d887670eb20522004c08b00120014357801080130324090808b01423f7c678830f040a011c066809d065a022c00987af1c061edc359800905fa0bec4118a5d0392293c35b84910045033604e81210116004c3db86b30f621e343ac8009130a25fc4bb8dc9220e16e432b8975077a041421e4047840a0274090808b00261ebc70187b10f1a011c4c2897f148216e401c83a712e9011e0248a05019a133c34883410a96011c0d08b3b08a9033604582fb0021022e06480cf005a25ac52680050242291c339809d14ba208c19682190056293c06682c101160722067c2fb05f225ac064803f0242027419689850fea25bc337802b12ea25dc06682c1011625fa066c52d1f3a17844a8802681931c8447940c78e3e009a062c4c3007103062ca80c501820b5a062c52b007e137c2ed81bd1271030629583a91e462e4205cc369004d022618a82ec80eb01d40038aab000e0a745f8801302e602743d887af17d2448c5f94075800e2fb202fc80d1311005e02f802680070004024802b0112009c2d482db002e000c03a82fb1d7632f42a48cb106d2237203acebb0212) (ReplayFast.packedGroup 6 0x2808f001a022c0058081011e001c17d80150012013c03380110c46000c01582110bb20004007828700be00ec8f0860d062600641768237027e00e40e68d510e2a3ac2007c08f0022002400185d9005608440008081000e005433b86231e22014c00c81cd05fe414a004c00b002e020404780110c46007c03082fb0026019c015801500be0a6c02a85df006e003c004806b017200a2007c52b0bbe00440408211001e061400081cd0b2a0a9c04b9158802f0204003808e8023020401280590231002e00580870ef1002e040833b000f005c00882190046326c00580a119e2006c90480b70132001400b8683022a022c1878fdf053a05e416a803f238e007402b822902b6001c055820d041e14ac257812518be0fec1299207032a00c40228c33188630e412687a6803b33c40118c9b0016006c003833e8037005c67880ff0575005e1878fdf19e20a7400b9029000a0454342807905aa05e49044017807e0c3c7ef820d01420d54041805d013a326c005822d006e0102008c0811fbe083c64d829d03aa14ac5594003810200fc033802b00e6013c0018cf1027e001400980ab001a00440e6800b191a203a001c02b002a19dc0278081007e01cc0338009000a004c00b8205003a002c02181d500361a5c34c84d305fe0bb41748ad30006198c062835923f1006e3e586b30035007614b84d5084216cc88d8781008d005e015801500ce005c3c6879d0037019c02f806b00ea18b200bc5b921ea37241d2809d0a4e03bc340859500ea097c0058043003a07546b782a501090046040803f0056002414e8cf11fbe04fc10280170e321c543c58765002243d400e809c802f3f7c1028005002602ac045848b054e196432d8ce51b91000e0408fdf00121a3c01f807b00b600e40318077001622a40ea852f001a02ec00b801b06ea0d447958595070a027429487f10ec61e7c001401b8a5e0d8c2a48041014a163404e40178a5e02047ef803f02ee472408e858505020e0c1b185490e51002e00b80510015005e0068081002e199c00780bb0cce002401f81590cce01340928365095e165414e800d0aae006c02c910705f61e743cf879b0f4a013c00a805500261d143ac87371c061dfc88d80f90796031c21c87f909b20c0c05f80d5004d006e2ef80df0ee6344200bc081007e003402c800d003601bc00b801d8086160a00bc0090bca02742948675002e01fc17d801d009d006e05d800c8033084485c809507de0bb42ec81290032008401c809100362d62010c211217202541f785d9005e0cf200cc21105d20a9417680950146023490480891a21005e3ce879b0f1a380c03e400b9f9a023a001c00305f6042c02a804f009201cc122400782e24822002c00705b60014820800b009a105465b80b3000a4104005804d082a001c366802c8017002c010808e8017176c0029041000e108c8e0800b1f76443c81d90ab0e1a115400b86670cbe02b405380b7106a45cc00c8ee30fb60aaa00cd1791a05002e26380052082001c0058fb6802f00f400b87f718f2188474b400b8bb6006401f800b200a41dc16d890110ea25aa00cc2dd0031002e2a18035015600fc16d817b1df240dc09785f5021d0016003800b00ca01a40388004803306a404f8da11b3e0064068802c800b176c8e08005009640ec855870d0a6201b416e81a9013e00cc6cc8da11ebe0324016406d807a02f4764917280d3002c032804b00424852032c00b000e108c78f806905b6160c04e85ad012632f2014c09700d9002e01485db00161a4202cc2fb009100ce16e81a9013e36646cd80d7005a1f04635402d85ba06a404f8d9c805302ac00384230052396c37e811105b603d42c1809d01960162014c02d08461054026802900ca112c21d80a90b06026c019808e815300b401480650896199c092808e80cb105402680648137020c6f340659b16378c09a8cb71d6a367202cc09300c900b600380f10fb63b3474a80b502220dc421d82eb0cce04943a94029800e0b6a005c00708461134224800b089e197c295813880173d4c01484490f6a02bc226868f0a9a154c02c84cf084600cc2d686810be600b423e91650c6a12941c3800b0152026a014c4490f6a0164347844d0052154a057c44d0d1e15342a98059004200a63c380290546394c0dd82ef2411026e06180591e25001e003808e810b03bc1c280848083105402685570b5a024c6fd403780a21a4200fc09d0b5a024c020867d21ae010433e8fcd0a1a13b42c9801f006d010602085df00c2020c02e86911fb201440068d8700121fb42bf8df9074e02ba00fc311221a007a036d13d0dba441a030c0b10115009601f808e80330094030859505b60062012c3a90049018603084148033127400c4061804a01b4030803f12d5018647983a901360bcc030406d800a00943fb900506e239f42ca806d019e03345ff80c1109503362c6863f0199033e1b88025022e06e412986ee819b14ac5c8877c80db00942ed90050a56165401f81bd1005009604e8025019e00f40668ebe804b02740368025019a1054069803f11e5034e04e80cd12d5009634982f300060bd401240cf80da1052049c093019a0482036c09d012603340028120803339f465c8e7d00ca045c05584cf019e32cc1f283511c2a38ec82086fd084601b4093847301e203dc00c86f5018a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27755 : (runProg 6 (evenMask 217) (s27755,get4 s27755 0) p27755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h93 h100 h102 h107 h114 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s27755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4071 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5011 u78 78) u102 102),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z2044,(R Z5866 u124 124),Z2044,Z2044⟩,Z2856⟩,⟨⟨Z247,(R Z4298 u90 90),Z247,Z247⟩,⟨Z1210,(R (R Z5138 u84 84) u102 102),Z1210,Z1210⟩,⟨(R u107 Z2240 107),(R Z6798 u4 4),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z436,(R Z4777 u76 76),Z436,Z436⟩,⟨Z1560,(R Z5348 u90 90),Z1560,Z1560⟩,⟨(R (R Z2475 u46 46) u64 64),Z6886,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3506⟩,⟨⟨(R u71 Z749 71),(R (R Z4918 u78 78) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),Z5507,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2656,Z7158,Z2656,Z2656⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4119 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R Z5040 u78 78) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z6727 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2877⟩,⟨⟨(R u71 Z319 71),(R Z4504 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5191 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z6825 u4 4),Z2295,Z2295⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z499,(R (R Z4811 u76 76) u124 124),Z499,Z499⟩,⟨(R u93 Z1592 93),(R (R Z5368 u90 90) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2504 u128 128),Z6920,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3606⟩,⟨⟨Z794,(R (R Z4937 u78 78) u90 90),Z794,Z794⟩,⟨(R Z1843 u4 4),Z5644,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2676,(R Z7451 u28 28),Z2676,Z2676⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4179 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z5070 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R Z6746 u4 4),Z2164,Z2164⟩,Z2916⟩,⟨⟨(R u7 Z337 7),(R Z4666 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,Z5244,Z1377,Z1377⟩,⟨Z2339,(R Z6848 u4 4),Z2339,Z2339⟩,Z3376⟩,⟨⟨Z621,(R (R Z4848 u76 76) u100 100),Z621,Z621⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5396 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u114 Z2592 114),Z6988,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3665⟩,⟨⟨(R u65 Z849 65),(R Z4958 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5699 u100 100),Z1931,Z1931⟩,⟨Z2749,Z7613,Z2749,Z2749⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5091 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2221 107),(R Z6772 u4 4),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,(R (R Z4746 u76 76) u78 78),Z387,Z387⟩,⟨(R u93 Z1484 93),(R (R Z5315 u90 90) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2428 107),(R Z6868 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3437⟩,⟨⟨(R u7 Z713 7),(R (R Z4887 u76 76) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5441 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z7081,Z2629,Z2629⟩,Z3715⟩,⟨⟨Z938,(R (R (R Z4991 u78 78) u100 100) u102 102),Z938,Z938⟩,⟨(R u7 Z1997 7),(R (R Z5750 u102 102) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,(R Z7754 u28 28),Z2825,Z2825⟩,(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4076 u78 78) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5017 u78 78),Z1046,Z1046⟩,⟨Z2052,(R Z5872 u124 124),Z2052,Z2052⟩,Z2862⟩,⟨⟨Z270,(R (R Z4306 u90 90) u124 124),Z270,Z270⟩,⟨Z1223,(R (R (R Z5146 u84 84) u102 102) u124 124),Z1223,Z1223⟩,⟨Z2254,(R Z6804 u4 4),Z2254,Z2254⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z456,(R (R Z4786 u76 76) u90 90),Z456,Z456⟩,⟨(R Z1577 u29 29),(R (R (R Z5352 u90 90) u100 100) u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2481,Z6890,Z2481,Z2481⟩,Z3525⟩,⟨⟨Z762,(R Z4922 u78 78),Z762,Z762⟩,⟨(R Z1814 u100 100),(R (R Z5596 u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2660,(R Z7217 u28 28),Z2660,Z2660⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R (R Z5049 u78 78) u124 124),Z1106,Z1106⟩,⟨(R u121 Z2119 121),(R Z6733 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2888⟩,⟨⟨(R u71 Z324 71),(R Z4542 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R (R Z5197 u90 90) u102 102),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6834 u4 4),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z519 u43 43),(R Z4834 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1598,(R (R Z5372 u90 90) u102 102),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4942 u78 78) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1893,(R (R Z5653 u100 100) u102 102),Z1893,Z1893⟩,⟨Z2686,(R Z7529 u28 28),Z2686,Z2686⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4187 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,(R Z6751 u4 4),Z2175,Z2175⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4702 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5250 u100 100),Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R Z6856 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨Z653,(R (R Z4858 u76 76) u102 102),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5401 u90 90) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2602 114),(R Z6996 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3677⟩,⟨⟨(R u65 Z856 65),(R Z4963 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5705 u100 100) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2764,Z7639,Z2764,Z2764⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4270 u90 90) u102 102),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1191,(R (R Z5115 u84 84) u100 100),Z1191,Z1191⟩,⟨(R u107 Z2225 107),(R Z6782 u4 4),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z4750 u76 76) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5320 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u107 Z2434 107),(R Z6872 u4 4),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3449⟩,⟨⟨(R u7 Z720 7),(R (R Z4903 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5447 u100 100),Z1723,Z1723⟩,⟨Z2635,Z7099,Z2635,Z2635⟩,Z3737⟩,⟨⟨Z958,(R (R Z4997 u78 78) u100 100),Z958,Z958⟩,⟨(R u71 Z2013 71),Z5780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2829,(R Z7763 u28 28),Z2829,Z2829⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4091 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1058 93),(R Z5031 u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2064,(R Z6717 u4 4),Z2064,Z2064⟩,Z2866⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4339,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1230 u84 84),(R (R Z5155 u84 84) u124 124),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2258,(R Z6810 u4 4),Z2258,Z2258⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4791 u76 76) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1581 93),(R (R Z5358 u90 90) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2487,Z6894,Z2487,Z2487⟩,Z3550⟩,⟨⟨Z773,(R Z4927 u78 78),Z773,Z773⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨Z2664,(R Z7297 u28 28),Z2664,Z2664⟩,Z3806⟩⟩,⟨⟨⟨Z35,(R (R Z4144 u84 84) u100 100),Z35,Z35⟩,⟨(R Z1123 u94 94),(R Z5053 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z6738 u4 4) u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2903 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5203 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,(R (R Z6840 u4 4) u28 28),Z2323,Z2323⟩,Z3328⟩,⟨⟨Z547,(R (R (R Z4838 u76 76) u100 100) u102 102),Z547,Z547⟩,⟨Z1614,(R Z5379 u90 90),Z1614,Z1614⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6953,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3647⟩,⟨⟨Z811,(R (R Z4948 u78 78) u90 90),Z811,Z811⟩,⟨Z1914,(R Z5667 u100 100),Z1914,Z1914⟩,⟨Z2735,(R Z7589 u28 28),Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨Z87,Z4215,Z87,Z87⟩,⟨(R u71 Z1161 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),(R Z6757 u4 4),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z4732 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,(R (R Z5256 u100 100) u124 124),Z1391,Z1391⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6860 u4 4),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3412⟩,⟨⟨(R u30 Z660 30),(R Z4865 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1689 65),(R (R Z5410 u90 90) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7055,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3692⟩,⟨⟨Z885,(R Z4981 u78 78),Z885,Z885⟩,⟨(R u7 Z1984 7),(R Z5716 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),(R Z7737 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5126 u84 84),Z1197,Z1197⟩,⟨(R u107 Z2232 107),(R Z6787 u4 4),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4761 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5325 u90 90) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2439 107),(R Z6877 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3472⟩,⟨⟨(R u71 Z733 71),(R (R Z4908 u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1758 114),(R Z5463 u102 102),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2644,(R Z7130 u28 28),Z2644,Z2644⟩,Z3753⟩,⟨⟨(R Z967 u84 84),(R (R Z5001 u78 78) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5786 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,Z7822,Z2838,Z2838⟩,(R (R Z4042 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4111 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5035 u78 78),Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6723 u4 4),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z2873⟩,⟨⟨(R u7 Z315 7),(R (R Z4469 u100 100) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5176 u84 84) u124 124),Z1235,Z1235⟩,⟨Z2262,(R Z6816 u4 4),Z2262,Z2262⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4796 u76 76) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1588,(R (R Z5362 u90 90) u100 100),Z1588,Z1588⟩,⟨Z2495,Z6898,Z2495,Z2495⟩,Z3568⟩,⟨⟨Z777,(R Z4933 u78 78),Z777,Z777⟩,⟨Z1830,(R Z5630 u124 124),Z1830,Z1830⟩,⟨Z2672,(R Z7445 u28 28),Z2672,Z2672⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4163 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u94 94),(R (R Z5057 u84 84) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6742 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2908⟩,⟨⟨(R u71 Z332 71),(R Z4644 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,(R Z5207 u90 90),Z1370,Z1370⟩,⟨Z2330,(R (R Z6844 u4 4) u28 28),Z2330,Z2330⟩,Z3341⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4844 u76 76) u100 100),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1640,(R Z5392 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2550 121),Z6966,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3656⟩,⟨⟨(R u65 Z840 65),(R Z4953 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u102 102),(R Z5671 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7593 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4239,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5085 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2216 107),(R Z6762 u4 4),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4738 u76 76) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5276,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2411,(R Z6864 u4 4),Z2411,Z2411⟩,Z3427⟩,⟨⟨(R u30 Z669 30),(R (R Z4881 u76 76) u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1698 65),(R Z5414 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7067,Z2619,Z2619⟩,Z3708⟩,⟨⟨Z917,(R Z4987 u78 78),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5737 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),(R Z7748 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R (R Z5133 u84 84) u100 100),Z1203,Z1203⟩,⟨(R u107 Z2236 107),(R Z6793 u4 4),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4768 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2451,(R Z6881 u4 4),Z2451,Z2451⟩,Z3500⟩,⟨⟨(R u71 Z742 71),(R (R Z4913 u78 78) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z5491,Z1771,Z1771⟩,⟨Z2649,(R Z7136 u28 28),Z2649,Z2649⟩,Z3759⟩,⟨⟨Z974,(R (R Z5007 u78 78) u102 102),Z974,Z974⟩,⟨Z2035,(R Z5845 u124 124),Z2035,Z2035⟩,⟨Z2852,Z7842,Z2852,Z2852⟩,(R Z4056 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4072 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5013 u78 78),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2047,(R Z5868 u124 124),Z2047,Z2047⟩,Z2858⟩,⟨⟨Z267,(R Z4300 u90 90),Z267,Z267⟩,⟨Z1212,(R (R Z5141 u84 84) u102 102),Z1212,Z1212⟩,⟨(R u107 Z2241 107),(R Z6799 u4 4),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u121 Z3059 121)⟩,⟨⟨Z440,(R (R Z4782 u76 76) u124 124),Z440,Z440⟩,⟨Z1571,(R Z5349 u90 90),Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),Z6887,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3512⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4919 u78 78) u84 84) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1803,(R Z5588 u100 100),Z1803,Z1803⟩,⟨Z2657,Z7163,Z2657,Z2657⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4125 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1099 u54 54),(R Z5041 u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6729 u4 4),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z2878⟩,⟨⟨(R u71 Z320 71),(R Z4511 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5193 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2310,(R (R Z6829 u4 4) u28 28),Z2310,Z2310⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z514,(R (R Z4826 u76 76) u100 100),Z514,Z514⟩,⟨(R u93 Z1594 93),(R (R Z5369 u90 90) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2505 u128 128),(R Z6922 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3610⟩,⟨⟨Z804,(R (R Z4939 u78 78) u90 90),Z804,Z804⟩,⟨(R Z1844 u4 4),Z5647,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2683,(R Z7491 u28 28),Z2683,Z2683⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4180 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R Z5071 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,(R Z6747 u4 4),Z2166,Z2166⟩,Z2917⟩,⟨⟨(R u7 Z338 7),Z4670,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5245 u124 124),Z1378,Z1378⟩,⟨(R Z2342 u125 125),(R Z6849 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3380⟩,⟨⟨(R u93 Z641 93),(R (R Z4849 u76 76) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5398 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u114 Z2596 114),(R Z6993 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3671⟩,⟨⟨(R u65 Z851 65),(R Z4959 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z5700 u100 100) u124 124),Z1937,Z1937⟩,⟨Z2757,Z7625,Z2757,Z2757⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4266 u90 90) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R Z5097 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2222 107),(R Z6774 u4 4),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4747 u76 76) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1485 93),(R (R Z5316 u90 90) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2430,(R Z6869 u4 4),Z2430,Z2430⟩,Z3439⟩,⟨⟨(R u7 Z714 7),(R Z4888 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5442,Z1706,Z1706⟩,⟨Z2632,Z7083,Z2632,Z2632⟩,Z3727⟩,⟨⟨Z940,(R (R Z4992 u78 78) u100 100),Z940,Z940⟩,⟨(R u71 Z2007 71),(R (R Z5752 u102 102) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,(R Z7759 u28 28),Z2826,Z2826⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4079 u78 78) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),(R Z5018 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2053,(R Z6713 u4 4),Z2053,Z2053⟩,Z2863⟩,⟨⟨Z271,(R (R Z4307 u90 90) u124 124),Z271,Z271⟩,⟨Z1224,(R Z5152 u84 84),Z1224,Z1224⟩,⟨Z2255,(R Z6805 u4 4),Z2255,Z2255⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z459,(R (R (R Z4787 u76 76) u90 90) u100 100),Z459,Z459⟩,⟨Z1578,(R (R Z5353 u90 90) u100 100),Z1578,Z1578⟩,⟨Z2482,(R Z6891 u28 28),Z2482,Z2482⟩,Z3528⟩,⟨⟨Z765,(R Z4924 u78 78),Z765,Z765⟩,⟨Z1819,(R Z5603 u102 102),Z1819,Z1819⟩,⟨Z2661,(R Z7252 u28 28),Z2661,Z2661⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4129 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5050 u78 78),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6734 u4 4),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2897⟩,⟨⟨(R u71 Z325 71),(R (R Z4545 u102 102) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,(R Z5198 u90 90),Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6835 u4 4),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u107 Z535 107),(R Z4835 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1604,(R Z5375 u90 90),Z1604,Z1604⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6933,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3642⟩,⟨⟨(R Z808 u78 78),(R (R Z4944 u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1894,(R (R Z5658 u100 100) u102 102),Z1894,Z1894⟩,⟨(R u114 Z2693 114),(R Z7568 u28 28),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4192 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z6753 u4 4),Z2177,Z2177⟩,(R Z2926 u128 128)⟩,⟨⟨(R u71 Z361 71),(R Z4704 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5251 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2377 126),(R Z6857 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3386⟩,⟨⟨Z654,(R Z4861 u76 76),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5402 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2605 114),(R Z6999 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3689⟩,⟨⟨Z859,(R (R Z4964 u78 78) u124 124),Z859,Z859⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5706 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7676,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4271 u90 90) u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1193,(R Z5122 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2226 107),(R (R Z6783 u4 4) u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5322 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2435,(R Z6874 u4 4),Z2435,Z2435⟩,Z3469⟩,⟨⟨(R u7 Z722 7),(R (R Z4904 u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1727,(R Z5451 u100 100),Z1727,Z1727⟩,⟨Z2640,Z7107,Z2640,Z2640⟩,Z3738⟩,⟨⟨Z961,(R (R Z4998 u78 78) u100 100),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z5781 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,(R Z7764 u28 28),Z2830,Z2830⟩,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4092 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1064 93),(R Z5032 u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,(R Z6719 u4 4),Z2076,Z2076⟩,Z2868⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4355,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1231 u84 84),(R Z5156 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2259,(R Z6811 u4 4),Z2259,Z2259⟩,Z3211⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4792 u76 76) u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u93 Z1582 93),(R (R Z5359 u90 90) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2489,Z6895,Z2489,Z2489⟩,Z3551⟩,⟨⟨Z774,(R Z4929 u78 78),Z774,Z774⟩,⟨Z1824,Z5614,Z1824,Z1824⟩,⟨Z2665,Z7301,Z2665,Z2665⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4145 u84 84) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R (R Z5054 u78 78) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6739 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4582 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z5204 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,(R (R Z6841 u4 4) u28 28),Z2325,Z2325⟩,Z3335⟩,⟨⟨Z550,(R (R Z4839 u76 76) u100 100),Z550,Z550⟩,⟨(R u30 Z1620 30),(R (R Z5380 u90 90) u124 124),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2544 121),Z6955,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R (R Z4949 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u102 102),(R Z5668 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2738,(R Z7590 u28 28),Z2738,Z2738⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4223,Z88,Z88⟩,⟨(R u71 Z1163 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),(R Z6758 u4 4),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,(R Z5257 u100 100),Z1392,Z1392⟩,⟨Z2401,(R Z6861 u4 4),Z2401,Z2401⟩,Z3422⟩,⟨⟨Z663,(R (R Z4866 u76 76) u124 124),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5411 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7058 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3694⟩,⟨⟨(R u114 Z897 114),(R Z4983 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1986 7),(R (R Z5730 u102 102) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),(R Z7742 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1198,Z1198⟩,⟨(R u107 Z2233 107),(R Z6788 u4 4),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4763 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u107 Z2440 107),(R Z6878 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3475⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4909 u78 78) u84 84) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5466,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2645,(R Z7133 u28 28),Z2645,Z2645⟩,Z3754⟩,⟨⟨(R Z968 u84 84),(R (R Z5002 u78 78) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z5787,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2839,Z7825,Z2839,Z2839⟩,(R Z4047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5037 u78 78),Z1077,Z1077⟩,⟨(R Z2081 u100 100),(R Z6724 u4 4),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2874⟩,⟨⟨(R u7 Z316 7),(R (R Z4472 u100 100) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5184 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u43 43),(R Z6818 u4 4),(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4797 u76 76) u90 90) u124 124),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1589,(R (R Z5363 u90 90) u102 102),Z1589,Z1589⟩,⟨Z2498,Z6899,Z2498,Z2498⟩,Z3572⟩,⟨⟨Z779,(R Z4934 u78 78),Z779,Z779⟩,⟨Z1832,Z5634,Z1832,Z1832⟩,⟨Z2673,(R Z7446 u28 28),Z2673,Z2673⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6743 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z2910⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R Z5210 u100 100),Z1372,Z1372⟩,⟨Z2332,(R (R Z6845 u4 4) u28 28),Z2332,Z2332⟩,Z3372⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4845 u76 76) u100 100),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1649,(R Z5393 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2551 121),Z6969,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3658⟩,⟨⟨(R u65 Z843 65),(R (R Z4954 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R (R Z5685 u100 100) u124 124),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2217 107),(R Z6764 u4 4),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5306,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2423 u43 43),(R Z6865 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3428⟩,⟨⟨Z705,(R Z4884 u76 76),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5415 u90 90) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7069,Z2620,Z2620⟩,Z3710⟩,⟨⟨Z921,(R Z4988 u78 78),Z921,Z921⟩,⟨(R u7 Z1993 7),(R (R Z5745 u102 102) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7749 u28 28),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,(R (R Z5135 u84 84) u100 100),Z1205,Z1205⟩,⟨(R u107 Z2237 107),(R Z6794 u4 4),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z427 65),(R Z4771 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5344 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2454,(R Z6883 u4 4),Z2454,Z2454⟩,Z3501⟩,⟨⟨(R u71 Z745 71),(R (R Z4914 u78 78) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R Z5492 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩,Z3760⟩,⟨⟨Z977,(R (R Z5008 u78 78) u102 102),Z977,Z977⟩,⟨Z2036,Z5846,Z2036,Z2036⟩,⟨Z2853,Z7848,Z2853,Z2853⟩,(R (R Z4058 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4074 u78 78) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5014 u78 78),Z1023,Z1023⟩,⟨Z2048,(R Z5869 u124 124),Z2048,Z2048⟩,Z2859⟩,⟨⟨Z268,(R Z4303 u90 90),Z268,Z268⟩,⟨Z1217,(R (R Z5144 u84 84) u102 102),Z1217,Z1217⟩,⟨Z2242,(R Z6801 u4 4),Z2242,Z2242⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z452,(R Z4783 u76 76),Z452,Z452⟩,⟨Z1572,(R (R Z5350 u90 90) u124 124),Z1572,Z1572⟩,⟨(R Z2479 u64 64),Z6888,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3519⟩,⟨⟨Z758,(R (R Z4920 u78 78) u84 84),Z758,Z758⟩,⟨(R u107 Z1805 107),(R Z5591 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,Z7168,Z2658,Z2658⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4126 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5047 u78 78),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z6731 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2884⟩,⟨⟨(R u71 Z321 71),(R Z4512 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5195 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6831 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z515 u43 43),(R Z4828 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1595 93),(R (R Z5370 u90 90) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2506 u128 128),Z6925,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3613⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4940 u78 78) u90 90) u100 100),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1871,(R Z5648 u124 124),Z1871,Z1871⟩,⟨Z2684,Z7508,Z2684,Z2684⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4182 u84 84) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5072 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z6749 u4 4),Z2171,Z2171⟩,Z2920⟩,⟨⟨(R u7 Z342 7),Z4671,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z5246,Z1379,Z1379⟩,⟨(R Z2344 u125 125),(R Z6851 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3382⟩,⟨⟨(R u93 Z644 93),(R (R Z4852 u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1659,(R Z5399 u90 90),Z1659,Z1659⟩,⟨(R u114 Z2598 114),(R Z6994 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3672⟩,⟨⟨(R u65 Z853 65),(R Z4961 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5701 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2758,Z7626,Z2758,Z2758⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4267 u90 90) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1184,(R Z5099 u84 84),Z1184,Z1184⟩,⟨(R u107 Z2223 107),(R Z6779 u4 4),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4748 u76 76) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1487 93),(R Z5317 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2432 107),(R Z6870 u4 4),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R Z4897 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5443 u100 100) u102 102),Z1712,Z1712⟩,⟨Z2633,Z7084,Z2633,Z2633⟩,Z3733⟩,⟨⟨Z942,(R (R Z4994 u78 78) u100 100),Z942,Z942⟩,⟨(R u71 Z2010 71),(R Z5766 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2827,(R Z7761 u28 28),Z2827,Z2827⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4082 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1051 93),(R (R Z5019 u78 78) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2054,(R Z6715 u4 4),Z2054,Z2054⟩,Z2864⟩,⟨⟨Z285,(R (R Z4308 u90 90) u124 124),Z285,Z285⟩,⟨Z1228,(R Z5153 u84 84),Z1228,Z1228⟩,⟨Z2256,(R Z6807 u4 4),Z2256,Z2256⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z460,(R (R (R Z4788 u76 76) u90 90) u102 102),Z460,Z460⟩,⟨(R Z1579 u29 29),(R (R Z5355 u90 90) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2484,Z6892,Z2484,Z2484⟩,Z3545⟩,⟨⟨Z770,(R (R Z4925 u78 78) u100 100),Z770,Z770⟩,⟨Z1820,(R (R Z5606 u102 102) u124 124),Z1820,Z1820⟩,⟨Z2662,(R Z7255 u28 28),Z2662,Z2662⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4131 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,(R Z5051 u78 78),Z1109,Z1109⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6735 u4 4),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4548 u102 102) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5200 u90 90),Z1358,Z1358⟩,⟨(R Z2321 u61 61),(R Z6837 u4 4),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3321⟩,⟨⟨(R u107 Z538 107),(R (R Z4836 u76 76) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1606,(R Z5377 u90 90),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6936 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3644⟩,⟨⟨(R Z809 u76 76),(R (R Z4945 u78 78) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1897,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1897,Z1897⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z7578 u28 28),(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4210 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R (R Z6754 u4 4) u28 28),Z2180,Z2180⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4716 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,(R Z5253 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2380 126),(R Z6858 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3388⟩,⟨⟨Z657,(R Z4863 u76 76),Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z5408 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7027,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3690⟩,⟨⟨Z864,(R (R Z4979 u78 78) u100 100),Z864,Z864⟩,⟨Z1977,(R (R Z5707 u100 100) u124 124),Z1977,Z1977⟩,⟨(R Z2767 u125 125),(R Z7693 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4272 u90 90) u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1194,(R Z5124 u84 84),Z1194,Z1194⟩,⟨(R u107 Z2228 107),(R Z6785 u4 4),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3018⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5323 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2437,(R Z6875 u4 4),Z2437,Z2437⟩,Z3470⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5452 u100 100) u124 124),Z1734,Z1734⟩,⟨Z2642,Z7123,Z2642,Z2642⟩,Z3739⟩,⟨⟨(R Z964 u84 84),(R (R Z4999 u78 78) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z5783,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2833,(R Z7765 u28 28),Z2833,Z2833⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1067 93),(R Z5033 u78 78),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6720 u4 4),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2869⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4359,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1233 u84 84),(R Z5173 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2260,(R Z6813 u4 4),Z2260,Z2260⟩,Z3231⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4794 u76 76) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1583 93),(R (R Z5360 u90 90) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2491,Z6896,Z2491,Z2491⟩,Z3563⟩,⟨⟨Z775,(R Z4930 u78 78),Z775,Z775⟩,⟨Z1826,(R Z5615 u124 124),Z1826,Z1826⟩,⟨Z2666,(R Z7322 u28 28),Z2666,Z2666⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R Z5055 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,(R Z6740 u4 4),Z2136,Z2136⟩,Z2905⟩,⟨⟨(R u71 Z330 71),(R Z4584 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R Z5205 u90 90),Z1368,Z1368⟩,⟨Z2326,(R (R Z6842 u4 4) u28 28),Z2326,Z2326⟩,Z3337⟩,⟨⟨Z553,(R (R Z4841 u76 76) u100 100),Z553,Z553⟩,⟨Z1637,(R Z5381 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4950 u78 78) u90 90) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u102 102),(R Z5669 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7591 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4226,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),(R Z6759 u4 4),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4734 u76 76) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R (R Z5266 u102 102) u124 124),Z1393,Z1393⟩,⟨Z2404,(R Z6862 u4 4),Z2404,Z2404⟩,Z3424⟩,⟨⟨(R u30 Z664 30),(R Z4867 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1694 65),(R Z5412 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7062,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3696⟩,⟨⟨(R u114 Z909 114),(R Z4984 u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1987 7),(R Z5733 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2800 126),(R Z7743 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,(R (R Z5128 u84 84) u100 100),Z1200,Z1200⟩,⟨(R u107 Z2234 107),(R Z6789 u4 4),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4765 u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5340 u90 90) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u107 Z2444 107),(R Z6879 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3489⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4910 u78 78) u84 84) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z5471 u124 124),Z1765,Z1765⟩,⟨Z2646,(R Z7134 u28 28),Z2646,Z2646⟩,Z3756⟩,⟨⟨Z969,(R (R Z5004 u78 78) u102 102),Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5788 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,Z7826,Z2848,Z2848⟩,(R (R Z4049 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4115 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5038 u78 78),Z1079,Z1079⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6725 u4 4),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2875⟩,⟨⟨(R u7 Z317 7),(R Z4485 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5186 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2269 107),(R Z6821 u4 4),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3254⟩,⟨⟨Z493,(R (R Z4798 u76 76) u90 90),Z493,Z493⟩,⟨(R u93 Z1590 93),(R (R Z5365 u90 90) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2501 u128 128),Z6900,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3575⟩,⟨⟨Z780,(R (R Z4935 u78 78) u124 124),Z780,Z780⟩,⟨Z1835,(R Z5636 u124 124),Z1835,Z1835⟩,⟨Z2674,(R Z7448 u28 28),Z2674,Z2674⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4173 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6744 u4 4),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2911⟩,⟨⟨Z334,Z4662,Z334,Z334⟩,⟨Z1373,Z5212,Z1373,Z1373⟩,⟨Z2334,(R (R Z6846 u4 4) u28 28),Z2334,Z2334⟩,Z3373⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4846 u76 76) u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5394 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u114 Z2589 114),Z6976,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3661⟩,⟨⟨(R u65 Z845 65),(R (R Z4955 u78 78) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5688 u100 100),Z1925,Z1925⟩,⟨(R Z2745 u61 61),(R Z7595 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2219 107),(R (R Z6769 u4 4) u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4740 u76 76) u78 78) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5311,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2425,(R Z6866 u4 4),Z2425,Z2425⟩,Z3430⟩,⟨⟨(R u7 Z707 7),(R Z4885 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5416 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z7072 u28 28),Z2623,Z2623⟩,Z3712⟩,⟨⟨Z924,(R (R Z4989 u78 78) u124 124),Z924,Z924⟩,⟨(R u7 Z1995 7),(R Z5746 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z7752 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R (R (R Z5136 u84 84) u100 100) u124 124),Z1206,Z1206⟩,⟨(R u107 Z2238 107),(R Z6795 u4 4),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4772 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5345 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3503⟩,⟨⟨(R u71 Z746 71),(R (R Z4916 u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨Z2652,Z7147,Z2652,Z2652⟩,Z3761⟩,⟨⟨Z983,(R (R Z5009 u78 78) u102 102),Z983,Z983⟩,⟨Z2041,(R Z5850 u124 124),Z2041,Z2041⟩,Z2854,(R (R Z4059 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4075 u78 78) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u29 29),(R Z5016 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2050,(R Z5871 u124 124),Z2050,Z2050⟩,Z2860⟩,⟨⟨Z269,(R Z4304 u90 90),Z269,Z269⟩,⟨Z1222,(R (R Z5145 u84 84) u102 102),Z1222,Z1222⟩,⟨Z2253,(R Z6802 u4 4),Z2253,Z2253⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z453,(R (R Z4784 u76 76) u90 90),Z453,Z453⟩,⟨(R Z1574 u29 29),(R Z5351 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6889,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z761,(R (R Z4921 u78 78) u90 90),Z761,Z761⟩,⟨(R u107 Z1808 107),(R Z5595 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,Z7172,Z2659,Z2659⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4127 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5048 u78 78),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z6732 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2885⟩,⟨⟨(R u71 Z322 71),(R Z4526 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5196 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6832 u4 4),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z518 u43 43),(R Z4831 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1597,(R (R (R Z5371 u90 90) u102 102) u124 124),Z1597,Z1597⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,Z3620⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4941 u78 78) u90 90) u102 102),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1879,Z5651,Z1879,Z1879⟩,⟨Z2685,Z7518,Z2685,Z2685⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4184 u84 84) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,(R Z6750 u4 4),Z2173,Z2173⟩,Z2923⟩,⟨⟨(R u7 Z343 7),Z4698,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z5248 u100 100),Z1381,Z1381⟩,⟨(R Z2346 u125 125),(R Z6852 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4857 u76 76) u102 102) u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5400 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2599 114),(R Z6995 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R Z4962 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5703 u100 100) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2761,Z7628,Z2761,Z2761⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4268 u90 90) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1189,(R Z5101 u84 84),Z1189,Z1189⟩,⟨(R u107 Z2224 107),(R Z6780 u4 4),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4749 u76 76) u78 78) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1490 93),(R Z5319 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2433 107),(R Z6871 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3446⟩,⟨⟨(R u7 Z719 7),(R (R Z4899 u76 76) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,(R Z5444 u100 100),Z1714,Z1714⟩,⟨Z2634,(R Z7097 u28 28),Z2634,Z2634⟩,Z3735⟩,⟨⟨Z943,(R (R Z4995 u78 78) u100 100),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5772 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2828,(R Z7762 u28 28),Z2828,Z2828⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4084 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1054 93),(R Z5020 u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2055,(R Z6716 u4 4),Z2055,Z2055⟩,Z2865⟩,⟨⟨(R Z294 u78 78),(R Z4311 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1229 u84 84),(R Z5154 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2257,(R (R Z6808 u4 4) u28 28),Z2257,Z2257⟩,(R u126 Z3207 126)⟩,⟨⟨Z462,(R (R Z4789 u76 76) u90 90),Z462,Z462⟩,⟨(R u93 Z1580 93),(R (R Z5356 u90 90) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2485,Z6893,Z2485,Z2485⟩,Z3547⟩,⟨⟨Z771,(R (R Z4926 u78 78) u102 102),Z771,Z771⟩,⟨Z1821,(R Z5607 u102 102),Z1821,Z1821⟩,⟨Z2663,Z7294,Z2663,Z2663⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4143 u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R Z5052 u78 78) u124 124),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6737 u4 4),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4562,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R Z5201 u90 90),Z1361,Z1361⟩,⟨Z2322,(R Z6838 u4 4),Z2322,Z2322⟩,Z3326⟩,⟨⟨(R Z540 u76 76),(R Z4837 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1608 30),(R Z5378 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6940,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3645⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4947 u78 78) u90 90),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1911,(R Z5665 u100 100),Z1911,Z1911⟩,⟨Z2719,(R Z7588 u28 28),Z2719,Z2719⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4211 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),(R Z6756 u4 4),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z363 71),Z4727,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z5255 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z6859 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R u30 Z658 30),(R Z4864 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1675 1),(R Z5409 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7046,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3691⟩,⟨⟨Z875,(R (R Z4980 u78 78) u102 102),Z875,Z875⟩,⟨(R u7 Z1981 7),(R (R Z5715 u102 102) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),(R Z7695 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4274 u90 90),Z194,Z194⟩,⟨Z1195,(R (R Z5125 u84 84) u124 124),Z1195,Z1195⟩,⟨(R u107 Z2230 107),(R Z6786 u4 4),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z4758 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5324 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2438 107),(R Z6876 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3471⟩,⟨⟨(R u7 Z725 7),(R (R Z4906 u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1746 114),(R (R Z5462 u102 102) u124 124),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2643,(R Z7128 u28 28),Z2643,Z2643⟩,Z3750⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5000 u78 78) u100 100) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5784 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2836,(R Z7768 u28 28),Z2836,Z2836⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R (R Z5034 u78 78) u124 124),Z1072,Z1072⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6721 u4 4) u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z2872⟩,⟨⟨(R u7 Z310 7),Z4367,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1234 u84 84),(R Z5175 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2261,(R Z6814 u4 4),Z2261,Z2261⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4795 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1586,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1586,Z1586⟩,⟨Z2493,Z6897,Z2493,Z2493⟩,Z3564⟩,⟨⟨Z776,(R Z4932 u78 78),Z776,Z776⟩,⟨Z1829,Z5616,Z1829,Z1829⟩,⟨Z2671,(R Z7413 u28 28),Z2671,Z2671⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R (R Z5056 u78 78) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z6741 u4 4),Z2151,Z2151⟩,Z2907⟩,⟨⟨(R u71 Z331 71),Z4587,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R (R Z5206 u90 90) u124 124),Z1369,Z1369⟩,⟨Z2328,(R (R Z6843 u4 4) u28 28),Z2328,Z2328⟩,Z3339⟩,⟨⟨Z559,(R (R Z4842 u76 76) u100 100),Z559,Z559⟩,⟨Z1638,(R Z5390 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3654⟩,⟨⟨(R u1 Z823 1),(R (R Z4951 u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u102 102),(R (R Z5670 u100 100) u124 124),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7592 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5084 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),(R Z6760 u4 4),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5275 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2409,(R Z6863 u4 4),Z2409,Z2409⟩,Z3425⟩,⟨⟨(R u30 Z666 30),(R Z4876 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1695 65),(R (R Z5413 u90 90) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7064,Z2613,Z2613⟩,Z3707⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4986 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5736 u102 102) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7746 u28 28),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4285 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1201,(R (R Z5131 u84 84) u100 100),Z1201,Z1201⟩,⟨(R u107 Z2235 107),(R Z6791 u4 4),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5341 u90 90) u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u107 Z2446 107),(R Z6880 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3498⟩,⟨⟨(R u71 Z740 71),(R (R Z4911 u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1768,Z5472,Z1768,Z1768⟩,⟨Z2647,(R Z7135 u28 28),Z2647,Z2647⟩,Z3757⟩,⟨⟨Z971,(R (R Z5005 u78 78) u102 102),Z971,Z971⟩,⟨Z2030,(R Z5837 u124 124),Z2030,Z2030⟩,⟨Z2850,Z7828,Z2850,Z2850⟩,(R (R Z4051 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4116 u78 78) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5039 u78 78),Z1082,Z1082⟩,⟨Z2083,(R Z6726 u4 4),Z2083,Z2083⟩,Z2876⟩,⟨⟨(R u71 Z318 71),(R Z4486 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5188 u84 84) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6822 u4 4),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3257⟩,⟨⟨Z496,(R Z4806 u76 76),Z496,Z496⟩,⟨(R u93 Z1591 93),(R (R Z5366 u90 90) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2503 u128 128),Z6919,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3579⟩,⟨⟨Z782,(R Z4936 u78 78),Z782,Z782⟩,⟨Z1839,Z5637,Z1839,Z1839⟩,⟨Z2675,(R Z7449 u28 28),Z2675,Z2675⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4177 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z5066 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6745 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z2914⟩,⟨⟨(R u7 Z336 7),Z4663,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z5235 u100 100),Z1375,Z1375⟩,⟨Z2336,(R (R Z6847 u4 4) u28 28),Z2336,Z2336⟩,Z3375⟩,⟨⟨Z599,(R (R (R Z4847 u76 76) u100 100) u124 124),Z599,Z599⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5395 u90 90) u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u114 Z2590 114),Z6978,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3663⟩,⟨⟨(R u65 Z847 65),(R Z4956 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R Z5691 u100 100) u124 124),Z1928,Z1928⟩,⟨Z2746,(R Z7596 u28 28),Z2746,Z2746⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5090 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2220 107),(R Z6771 u4 4),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 Z2955 121)⟩,⟨⟨Z386,(R (R Z4741 u76 76) u78 78),Z386,Z386⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5314 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2426 u43 43),(R Z6867 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3434⟩,⟨⟨(R u7 Z710 7),(R Z4886 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5417 u90 90) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z7076,Z2625,Z2625⟩,Z3713⟩,⟨⟨Z926,(R Z4990 u78 78),Z926,Z926⟩,⟨(R u7 Z1996 7),(R (R Z5748 u102 102) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7753 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,(R (R Z5137 u84 84) u100 100),Z1207,Z1207⟩,⟨(R u107 Z2239 107),(R (R Z6796 u4 4) u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z431 65),(R Z4774 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5347 u90 90),Z1553,Z1553⟩,⟨Z2472,Z6885,Z2472,Z2472⟩,Z3505⟩,⟨⟨(R u71 Z748 71),(R (R Z4917 u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R Z5504 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2655,Z7148,Z2655,Z2655⟩,Z3762⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R (R Z5010 u78 78) u102 102) u124 124),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2042,(R Z5864 u124 124),Z2042,Z2042⟩,Z2855,(R (R Z4060 u78 78) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27755 ok27755)
