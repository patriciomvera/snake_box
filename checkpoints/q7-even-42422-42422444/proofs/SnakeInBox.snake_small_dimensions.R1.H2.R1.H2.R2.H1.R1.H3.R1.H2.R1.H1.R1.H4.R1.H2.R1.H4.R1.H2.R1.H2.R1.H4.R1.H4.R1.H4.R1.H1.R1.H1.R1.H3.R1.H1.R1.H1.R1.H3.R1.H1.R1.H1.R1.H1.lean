import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32942 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060401176) (lf 7453376400973216923670) (lf 155653)) (node (lf 123708011454609) (lf 7822338307344378200092) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115221553312) (lf 123158187999296) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805726941383) (lf 134701986414640) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155211) (lf 14228217940) (lf 828755800930730020) (lf 1155211)) (node (lf 12416589961) (lf 12483657772) (lf 12416589961) (lf 12416589961)) (node (lf 57730333810761) (lf 1026937269984608340) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023603) (lf 675614717875765256) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 119858847449112) (lf 891820490707484740) (lf 10134659219)) (node (lf 62125695672337) (lf 112162266251316) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 9150666049822886068324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 1026943867054456856) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 126456051843126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007636) (lf 1103473178103300116) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490121) (lf 6272631656766815633428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335431) (lf 10470088732) (lf 882806692369694746) (lf 1335431)) (node (lf 12013854883) (lf 1116978477548617756) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1008922871206674504) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 1103496271203270726) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 6346382602072256233604) (lf 1026943867054456839) (lf 7674737337554715590692) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 1144026467081486380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981896882577490058) (lf 1144040763417215060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 17047175192) (lf 118759604682840) (lf 46732801155093)) (node (lf 132503030833297) (lf 1035947773143072820) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 16443375696) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 7305649320498383061004) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 16643981336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911211163) (lf 119860459159628) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312652513787934) (lf 12349259798) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3359063) (lf 7453367392674450538516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 864791193073483830) (lf 7231889376796291186720) (lf 4630618117)) (node (lf 11611185285) (lf 9150611967044938924060) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276495052932) (lf 1080989262411497544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735727) (lf 5903588682303826657288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433735) (lf 1117024657037197319) (lf 972868785286086694) (lf 1433735)) (node (lf 97318390243469) (lf 1117012565899018284) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 16107044950) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114775742) (lf 882806691161735176) (lf 17114775742) (lf 17114775742))) (node (node (lf 954862087519248516) (lf 136347495497752) (lf 7969930296323065118788) (lf 954862087519248516)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 108860778528776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522861) (lf 101164465848332) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 8855211860285916020764) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 131956026589296) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 108862389141536) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 7010456384819777716246) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 1080969472745799744) (lf 7969876233336327274528) (lf 319495)) (node (lf 12282290339) (lf 8855247897879028072492) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 14631403596) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792259289136) (lf 828743704423596040) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 918828887084204056) (lf 972878686393663536) (lf 5436219409)) (node (lf 7449468971) (lf 9150666019036560490540) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1117024663613931632) (lf 6375989323) (lf 6375989323)) (node (lf 3326217) (lf 891787499989942280) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 1080980466318344216) (lf 936859779476357194) (lf 48930482233367)) (node (lf 170428463505430) (lf 9150449851752004452406) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769431) (lf 1103486371706159116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162431) (lf 7674521155976508391444) (lf 3162431) (lf 3162431))) (node (node (lf 35736342749209) (lf 954865386053599260) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588483047582) (lf 12885491776) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099008066820260036) (lf 1103486373450989606) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473785) (lf 828759098526138390) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 123154362794008) (lf 891795196571336726) (lf 548875)) (node (lf 8265006124671624773776) (lf 1144026466007744540) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 125357211287616) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 134704134553680) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155085) (lf 125353386082390) (lf 765702103586127908) (lf 1155085)) (node (lf 101166211170440) (lf 8265006130714777223212) (lf 101166211170440) (lf 101166211170440)) (node (lf 99135754527527676485877828) (lf 14631469140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108019663920054450) (lf 7305604282303086018568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 12080021528) (lf 107764488405060) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 981901279079596084) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353743) (lf 17047535718) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162395) (lf 7453160222693544607756) (lf 3162395) (lf 3162395))) (node (node (lf 120409073901723) (lf 1117015860944044056) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 17047142454) (lf 12416639157) (lf 12416639157)) (node (lf 16644833497) (lf 1103486372243030036) (lf 16644833497) (lf 16644833497)) (node (lf 3440973) (lf 7674611227969055965204) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597579) (lf 11543085067) (lf 7674737332057157451802) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1080983767806246940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 123151745466440) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177933) (lf 134703731245130) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 1117015861950873696) (lf 936838889426518052) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307046488) (lf 7305658325498614562824) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 99516339626131) (lf 1035933474257109016) (lf 130854232637544) (lf 99516339626131)) (node (lf 132504104607889) (lf 139652607934516) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 7305676342096147333132) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 6641602571436743295004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102816283967642) (lf 139651668459596) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018337) (lf 114359276273686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 12214951990) (lf 7305703374689027883040) (lf 11074084997)) (node (lf 15369281669) (lf 9150620974244193681436) (lf 15369281669) (lf 15369281669)) (node (lf 47833655337027) (lf 1117019159478976584) (lf 47833655337027) (lf 47833655337027)) (node (lf 1144046262788341934) (lf 828739306377019400) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1695919) (lf 85766739034136) (lf 792726999885283370) (lf 1695919)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 1026943874973335648) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 101164197330952) (lf 3195139) (lf 3195139))) (node (node (lf 47832446984211) (lf 1008918473160097816) (lf 972885278631592004) (lf 47832446984211)) (node (lf 169328347742228) (lf 17047126068) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775720983) (lf 134699302060040) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260721) (lf 882782499758440460) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 837768497206820892) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 1117018064396681316) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007331) (lf 134700912672800) (lf 15504007331) (lf 15504007331)) (node (lf 3342703) (lf 7010483406417541988374) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 123154362794056) (lf 7674737335355692335136) (lf 1368199)) (node (lf 15503646887) (lf 819749695013699628) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 9150593979034708475980) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057660081) (lf 7453151213295266594824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1008900880973791256) (lf 7305766433879904206896) (lf 14026940557)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1144039664710877280) (lf 14027448523) (lf 14027448523)) (node (lf 3293453) (lf 936823495592640520) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 125351037157400) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091751) (lf 1144026467752575030) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 1103496267310956556) (lf 66526426882073) (lf 66526426882073)) (node (lf 3408193) (lf 828747003763834900) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293657) (lf 1116994972639232028) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 9150503900445091135552) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820014244) (lf 1103500667102363686) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3219847) (lf 891813891356016662) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 196619) (lf 936831192845123606) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 136352327729216) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 1507422) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 136348502523990) (lf 7969786163542802956324) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 11543314476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 123159530176596) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007221) (lf 828750301493461000) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 954863182198259736) (lf 108864000032838) (lf 14161240211)) (node (lf 12953460911) (lf 116560312827956) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353681) (lf 17047683192) (lf 132506252353681) (lf 132506252353681)) (node (lf 3473693) (lf 6051252709085342334988) (lf 3473693) (lf 3473693))) (node (node (lf 8043618172539944263818) (lf 1080989262411497496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 1116998273187381312) (lf 16711622839) (lf 16711622839)) (node (lf 14698561690) (lf 114359142055956) (lf 14698561690) (lf 14698561690)) (node (lf 3178833) (lf 891813891221798932) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 954862086109429812) (lf 7305649331493499338784) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8486511165991677591580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1785928) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 13959495760) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 139653278367751) (lf 101166210596902) (lf 1187975)) (node (lf 1351106279510458380) (lf 1008900880974135340) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104460) (lf 131956025983062) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1121531563521802424) (lf 6494019600652427411464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670533) (lf 139650862153752) (lf 891817186132803646) (lf 117108525670533)) (node (lf 12148170915) (lf 1144037462734798900) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 1103472077786349576) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162411) (lf 7305703363693911605260) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 7527046286976412385308) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893667069982) (lf 1080980471284629588) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 12349292570) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 909808495569223700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 1523851) (lf 882806692772347936) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 17046929436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1117024657037197384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144045712428351662) (lf 7674476113383164837896) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214731789) (lf 10469212184) (lf 1071957877793341482) (lf 2214731789)) (node (lf 1062946280693858444) (lf 9150611975841031946284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062962225558880396) (lf 15302606948) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 1117004865827602456) (lf 909835982688829510) (lf 86871553228934)) (node (lf 101716973625493) (lf 954865387798429750) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540282755513507862) (lf 1103464381473275916) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3424565) (lf 936825695286984716) (lf 3424565) (lf 3424565))) (node (node (lf 10805829787) (lf 8486313007608072929308) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 139653413290086) (lf 140200551866543) (lf 140200551866543)) (node (lf 195720049893444) (lf 1103478676735262756) (lf 195720049893444) (lf 195720049893444)) (node (lf 3482023) (lf 720658410059857942) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523976) (lf 8781541979780278698016) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 100067101294636) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 126457528238156) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507124760752) (lf 666607518621007880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879587985) (lf 1080958476085461016) (lf 882802290967740464) (lf 11879587985)) (node (lf 11745452199) (lf 12483723316) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 17047486560) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 74773770780680) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 17046355992) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 12214517814) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 9396092940) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 6493974571253223391252) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 8486367050803601473564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 12885606464) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 1103478677137915946) (lf 57731273252903) (lf 57731273252903)) (node (lf 85770966892568) (lf 101165136936982) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1335429) (lf 17046757400) (lf 7010483408616565243930) (lf 1335429)) (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1035940071326974024) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 1103490773510832196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 1785991) (lf 101166076461092) (lf 95118293049477)) (node (lf 102816082649251) (lf 918828887755554860) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 9150611997831264501844) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114783975) (lf 7969714090555602108424) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465171) (lf 14631256088) (lf 972891881070067792) (lf 29139004465171)) (node (lf 11879686289) (lf 119858847727668) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670224) (lf 16443015204) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211553) (lf 7674566187574735667212) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 1080990361923141656) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 136351925076040) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 134700107366420) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424597) (lf 1071957876316946452) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 12080021515) (lf 7231871362397781671968) (lf 2483101701)) (node (lf 15369281699) (lf 1144037461124186140) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 15033172040) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203907735783) (lf 14496366680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302667) (lf 16643981323) (lf 882796793409601574) (lf 1302667)) (node (lf 97318390292621) (lf 1116987273641639980) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 139653009899606) (lf 130306155323595) (lf 130306155323595)) (node (lf 1999084) (lf 828759097586614280) (lf 1999084) (lf 1999084))) (node (node (lf 954848892909928580) (lf 123151745351704) (lf 7674737355146901635140) (lf 954848892909928580)) (node (lf 12282388627) (lf 9150611980239078457396) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 134702523547656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391789) (lf 891813890684928012) (lf 3391789) (lf 3391789))) (node (node (lf 86321998758028) (lf 8264916049926136627228) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691405495) (lf 126456320278614) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101264032) (lf 1103473178908606496) (lf 15101264032) (lf 15101264032)) (node (lf 3391845) (lf 972858889681436692) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 105562176667712) (lf 101165807943712) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 7822230229749414133804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 9150539935839179931724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454063665) (lf 5903624711100845686792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 810742494416699416) (lf 891806191687614506) (lf 3288473609)) (node (lf 4228259887) (lf 1144040760732860460) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1117019166055792742) (lf 5436465223) (lf 5436465223)) (node (lf 3211529) (lf 7453376393276635529224) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 1008922871206674456) (lf 936857581124190278) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 1080966177365033014) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603593) (lf 1103473177566429196) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359031) (lf 6272568606372032331796) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 1144013271868014620) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 1117024661466447984) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1603338648727093284) (lf 1103496268921569316) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375481) (lf 828752501456273430) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 116557292945492) (lf 972865486751203360) (lf 106507)) (node (lf 12416508041) (lf 954865387127341100) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 9150666036628746534988) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 7305586267904576503816) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 102266661404696) (lf 8781587024572645507120) (lf 1204243)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 9150621013826612281444) (lf 53331750395977) (lf 53331750395977)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077))) (node (node (lf 1270031589404983306) (lf 1785880) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135801968320663) (lf 1080983769551077430) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 1103469879568367636) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227975) (lf 7674566191972782178324) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454623) (lf 1144019868937879580) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624272048) (lf 14631305280) (lf 106115624272048) (lf 106115624272048)) (node (lf 1612345848116068390) (lf 134701583761450) (lf 1612345848116068390) (lf 1612345848116068390)) (node (lf 105557411430411) (lf 7453367393773962166294) (lf 105557411430411) (lf 105557411430411)))))) (node (node (node (node (node (lf 286725) (lf 9328836632) (lf 7674737329858134196246) (lf 286725)) (node (lf 864779649745649808) (lf 8265060165114212745244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 134703329247300) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 1117009263874179083) (lf 7010528450110397169700) (lf 1269899)) (node (lf 828759099600830600) (lf 1080966176693944364) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 14227783764) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 5903651732698609958920) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1008905279020367896) (lf 909834889216999492) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 8855355988668131672116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 1144046262049177700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3408153) (lf 6493929530858903093260) (lf 3408153) (lf 3408153))) (node (node (lf 120409073885339) (lf 1035951066443415576) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1144040761403949110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163412) (lf 1103478675661520916) (lf 15034163412) (lf 15034163412)) (node (lf 3162443) (lf 6493992585651732906004) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 10469212171) (lf 972878684917268506) (lf 1597575)) (node (lf 15235080355) (lf 1008926173768187932) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 14227767368) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 1103500669249847366) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7526974222789667537028) (lf 1035951068658057312) (lf 891802892481642532) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 954857684774584364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 131955623329876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307046488) (lf 7305649318299359805448) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 46732801187861) (lf 105557948629016) (lf 1071975470918910040) (lf 46732801187861)) (node (lf 12953460881) (lf 14631206964) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 2007144) (lf 14698569923) (lf 14698569923)) (node (lf 3227941) (lf 7969732107153134878732) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305635348) (lf 2080792) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454634) (lf 13691732044) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393488019486) (lf 1103489670912180246) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490135) (lf 7674728321559367811092) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 100064618414134) (lf 7305676353091263610912) (lf 2483200005)) (node (lf 15369347237) (lf 1144039660147474460) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 1117018059967332424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452495) (lf 6051162634893771505672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695879) (lf 139654620708875) (lf 7010555475006696325162) (lf 1695879)) (node (lf 130304007577765) (lf 8412724198492798189612) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 16643981398) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114710206) (lf 891813890416492552) (lf 17114710206) (lf 17114710206))) (node (node (lf 1237015) (lf 17046241304) (lf 936856480941473860) (lf 1237015)) (node (lf 20669964324) (lf 1144040761269731380) (lf 20669964324) (lf 20669964324)) (node (lf 1098995421161226388) (lf 1103492968507588616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178801) (lf 1071957875780075532) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 136354073100408) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 1103500666699710496) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 693636812295585814) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 112159514787912) (lf 882793494203629600) (lf 581639)) (node (lf 15503515811) (lf 9150395803058917769260) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 1080983771027472460) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192107217) (lf 7010429355525432049672) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 954857684640038936) (lf 101166881685552) (lf 9731940489)) (node (lf 4228243495) (lf 819754093060210740) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 139654084640880) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 8781541966586139164680) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1117009263874179096) (lf 972891875701358672) (lf 48929945346057)) (node (lf 170427993604118) (lf 12214403126) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287348761) (lf 1103489670241091596) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277119) (lf 7969669061156398088212) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732825) (lf 119859250954268) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371806279240076607646) (lf 8265060184905422045248) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1099008066820260004) (lf 1103489671985922086) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506553) (lf 792716004769005590) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 125353386082328) (lf 7674755344256643710998) (lf 286739)) (node (lf 1008911880453079184) (lf 954848888681562140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 1144039662563393600) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 13960151120) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 126452897726550) (lf 828759099465662500) (lf 42334217805837)) (node (lf 101166882275464) (lf 105564659515436) (lf 101166882275464) (lf 101166882275464)) (node (lf 99135164195684672269221896) (lf 1080983771564343380) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1080962874132037656) (lf 936857586492899398) (lf 12013723795)) (node (lf 11879702701) (lf 8265096207105371308084) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353741) (lf 9150666050922397696102) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195163) (lf 7674521151578461880332) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 139653009899544) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 9150666024534118629430) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007636) (lf 1103489670777962516) (lf 136354476007636) (lf 136354476007636)) (node (lf 3457357) (lf 828759098391920660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 891797395594592282) (lf 1335443)) (node (lf 1351717) (lf 1117012564825276444) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 125351037157448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177901) (lf 1103500669920936016) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 1117015860944044043) (lf 972867686445547556) (lf 647215)) (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1144046260975435860) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775325369) (lf 7674593206973476683784) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670547) (lf 12885426200) (lf 7969876249829001691198) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 8412724202890844700724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 1103464381204840456) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260711) (lf 7969759128750899150860) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 837764099160244252) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1008922877246570580) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1103500666028621846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342687) (lf 891794096388620308) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 1116992771199516683) (lf 7674638256163890004000) (lf 13221568645)) (node (lf 99517413499013) (lf 1144040759659118620) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 16107044936) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080995317645164718) (lf 7231754255613330292744) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7600842271574581133446) (lf 85767678558232) (lf 891813892698193962) (lf 7600842271574581133446)) (node (lf 1062946280693907620) (lf 1144037462197927980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027697860) (lf 15034171488) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227907) (lf 101164197412872) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 1026932871938015256) (lf 107759119614020) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 9150666023434607001652) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9127657480) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309873) (lf 7674737324360576057356) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 7527082315773431414812) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 139653279072356) (lf 105015911309487) (lf 105015911309487)) (node (lf 1035953273856082082) (lf 10738270240) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408241) (lf 7231844335302459260950) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 1105992) (lf 7969885240535582031904) (lf 1630343)) (node (lf 127005875298467) (lf 7527091331768779194412) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 8486529206778466173004) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507124990160) (lf 7674512142180183867400) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10805715081) (lf 1026915279751708696) (lf 7305793455477668479024) (lf 10805715081)) (node (lf 11879702695) (lf 918836590645182516) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 126458870415456) (lf 14027448519) (lf 14027448519)) (node (lf 3162383) (lf 936823496263729160) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421454868) (lf 704536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015777091735) (lf 981901279213813814) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 114358605185036) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440961) (lf 7305604288900155785236) (lf 3440961) (lf 3440961))) (node (node (lf 87045020344130017658339344) (lf 864776895194464284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 116561118134336) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 134701315244070) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 936849887629803542) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 131950455947288) (lf 972859989193064470) (lf 1106053)) (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 17047224384) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 16443179112) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 136347495612427) (lf 792723701350400036) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 1116987273641525292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 9150593983432754987092) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114800375) (lf 7231844327605877866504) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 12214255640) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 8855392017465150701620) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898670284) (lf 1144050660901060720) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3490077) (lf 6125039685380314759180) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 1117018059967332376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 112162668904520) (lf 12953526453) (lf 12953526453)) (node (lf 14698496154) (lf 1103500665894404116) (lf 14698496154) (lf 14698496154)) (node (lf 3342673) (lf 936849887495585812) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 119858847449099) (lf 7674584212968361459744) (lf 1089541)) (node (lf 10773348927598900822020) (lf 123155772080156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 131956025983048) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080994217999302828) (lf 1103512764549021776) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302673) (lf 16107233392) (lf 101166210678822) (lf 1302673)) (node (lf 1351104630041640972) (lf 1026915279752052780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 136354072559702) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1121531563521802424) (lf 7305676339897124077576) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117110136348821) (lf 112155286896664) (lf 891817186803892286) (lf 117110136348821)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 1103473177297993736) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195179) (lf 7969786150348663422988) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 7822194192156302082076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1432179870104141854) (lf 1117009268303659092) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1585320401054597152) (lf 1103490770692259866) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 7969930269934786052116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 136351925075979) (lf 891813892027105312) (lf 11074183301)) (node (lf 1368103) (lf 1144046257217339420) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 139654083772488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 630578721601978376) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1080949679992307736) (lf 7674728333653995716650) (lf 3288473613)) (node (lf 1433647) (lf 1144039661221216300) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 1080989269525135460) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3514795) (lf 7969876220142187741192) (lf 3514795) (lf 3514795))) (node (node (lf 100065692762246) (lf 139651667558424) (lf 909835983359918150) (lf 100065692762246)) (node (lf 1098979476296319140) (lf 102266795900982) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1540279456911376406) (lf 87970325725196) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3473717) (lf 972854492306014220) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 98966515908636) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 16107651184) (lf 140200551866527) (lf 140200551866527)) (node (lf 195720049893412) (lf 1103486373316771876) (lf 195720049893412) (lf 195720049893412)) (node (lf 3506545) (lf 720658410730946582) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205143287027277830) (lf 17046790216) (lf 909815092638990368) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 8855256905078282829868) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 131955086458956) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506990543024) (lf 6493929528659879837704) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14027071633) (lf 1116987273641295896) (lf 7674737344151785357360) (lf 14027071633)) (node (lf 12819226795) (lf 1080966177230815284) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 9150666047623862812768) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 1071931485487693832) (lf 3326223) (lf 3326223))) (node (node (lf 10404098780955983101962) (lf 123159932829720) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841239) (lf 1008926175513018422) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1103464382010146836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195205) (lf 828750302298767380) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972785569808) (lf 105563585773596) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691389089) (lf 1116998268757917760) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 12349423658) (lf 61029808136231) (lf 61029808136231)) (node (lf 98965106622488) (lf 1071957876451164182) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 1597573) (lf 810733703893778460) (lf 7305631313796454940698) (lf 1597573)) (node (lf 12013838499) (lf 1144030864054321180) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 13690830920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 1103496271069052996) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479093893) (lf 1785867) (lf 7305793448880598712356) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 981896880496148524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 1144039663905570900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783927) (lf 720650713478463496) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944596496389) (lf 125356808634392) (lf 114361558089808) (lf 15944596496389)) (node (lf 16174686381) (lf 1008905279020646452) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 16443113520) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3244321) (lf 720652913172807692) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 1117019159478976536) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998273120780468) (lf 17047175240) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690001951) (lf 87970996813846) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473749) (lf 7305766418486741418004) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 12080734260) (lf 7305658338692754096160) (lf 4630585349)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 1117015860944044104) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507192058063) (lf 134706147213416) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433739) (lf 16644137080) (lf 7674737338654227218470) (lf 1433739)) (node (lf 95119232770189) (lf 139649520156716) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 15301640278) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310388927) (lf 7305703361494888349704) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954862087519248530) (lf 125351037042712) (lf 7969885260326791331908) (lf 954862087519248530)) (node (lf 12550824099) (lf 1144039661758087220) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1103486371437723656) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440941) (lf 909828289194442764) (lf 3440941) (lf 3440941))) (node (node (lf 87971467526284) (lf 8412490002516081475612) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691405487) (lf 1523798) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101198496) (lf 1103478676466827296) (lf 15101198496) (lf 15101198496)) (node (lf 3424613) (lf 972858890352525332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 1026926277217255488) (lf 101165808025632) (lf 1105927)) (node (lf 10847144907794593103878) (lf 810742496698466348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457193447558) (lf 13690912844) (lf 126457193447558) (lf 126457193447558)) (node (lf 1657386792662138960) (lf 6124985639985762959368) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957257) (lf 102266124468248) (lf 972870984980430890) (lf 5435957257)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 16107913328) (lf 6376005711) (lf 6376005711)) (node (lf 3227913) (lf 7674737322161552801800) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1026937269984591896) (lf 972886377472131142) (lf 13745439023113)) (node (lf 1499191) (lf 864791188845625398) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1103475376589717516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3424567) (lf 6493929535256949604372) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 837769596718465052) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588751548590) (lf 139654621249656) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 130307497681093) (lf 1103500666968145956) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408249) (lf 7674584207470803320854) (lf 3408249) (lf 3408249)))) (node (node (node (lf 221195) (lf 119860995194891) (lf 972865487422292000) (lf 221195)) (node (lf 12416589989) (lf 119859251085356) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745221) (lf 1144046260438564940) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007219) (lf 7674521149379438624776) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 98960878764056) (lf 972874283515314224) (lf 1543675923)) (node (lf 16040583343) (lf 98961818452020) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 131956697071716) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162391) (lf 7674512144379207122956) (lf 3162391) (lf 3162391))) (node (node (lf 102815008792731) (lf 131956025983000) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 87970862596116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260743) (lf 7969714097152671875092) (lf 3260743) (lf 3260743))) (node (node (lf 106113677893777) (lf 85767678918684) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624272032) (lf 1080983770222166080) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143526599) (lf 1103496269726875696) (lf 131407143526599) (lf 131407143526599)) (node (lf 9060286488) (lf 7674728322658879438870) (lf 9060286488) (lf 9060286488)))))) (node (node (node (node (node (lf 548869) (lf 14630838296) (lf 7969885235038023893014) (lf 548869)) (node (lf 1008894837821505680) (lf 8412634117704157593628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 134703463465030) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 14630436875) (lf 7305676355290286866468) (lf 1400971)) (node (lf 101166882275492) (lf 1116994973712973868) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874249) (lf 1117009263874195540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1026919677798285336) (lf 936856486981271620) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 1144026467618357300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 131956831289446) (lf 123709085573325) (lf 123709085573325)) (node (lf 3490073) (lf 828744804203675660) (lf 3490073) (lf 3490073))) (node (node (lf 102815008776339) (lf 15033171992) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007636) (lf 134702523645972) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195211) (lf 738671709728833556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 1116978477548142603) (lf 101165405372442) (lf 1204363)) (node (lf 12013887651) (lf 1026940572277702684) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1080980466318344264) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 134703462809670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046280383705464964) (lf 15033491552) (lf 891802893152731172) (lf 7527046280383705464964)) (node (lf 1417261) (lf 981901278542725164) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 136353669906516) (lf 1679437) (lf 1679437)) (node (lf 25233924200) (lf 738665112659066888) (lf 25233924200) (lf 25233924200))) (node (node (lf 83418980732527781374738436) (lf 119859652853784) (lf 12348883038) (lf 83418980732527781374738436)) (node (lf 16174817457) (lf 1080983769416859700) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 3162407) (lf 738667311682322444) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 1117024657037197336) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155454618) (lf 1080976073238118476) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 107762206408726) (lf 1843297) (lf 1843297)) (node (lf 3162463) (lf 7969876226739257507860) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 1008906381149601846) (lf 7674611234566125731872) (lf 9463472261)) (node (lf 12148056197) (lf 126454307012636) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 15435874376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203773452463) (lf 6272523563778688778248) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433759) (lf 774704900767711256) (lf 7305703380186586021930) (lf 1433759)) (node (lf 130304007577741) (lf 123156845821996) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 2080854) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204243271870) (lf 936849886690279432) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 47830433718291) (lf 954875276826345496) (lf 936856481612562500) (lf 47830433718291)) (node (lf 20669964308) (lf 131953475846196) (lf 20669964308) (lf 20669964308)) (node (lf 1098997070629994644) (lf 1103496267042521096) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211569) (lf 7305793435686459179020) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 1144008873821437980) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 15033909344) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789603) (lf 118757993938976) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 6493974572352735019030) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 9060401224) (lf 882793494874718240) (lf 1122439)) (node (lf 12282355879) (lf 1144013272941756460) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 1117012568046501964) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192107185) (lf 7231790284410349322248) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 94563771711512) (lf 101166881767472) (lf 10805715085)) (node (lf 7449468967) (lf 7822239241346715402292) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 139654621511800) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 7674755336560062316552) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 139652204494872) (lf 114356189380688) (lf 18143619751945)) (node (lf 105015777091763) (lf 1116992771199664182) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 1103490769752735756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309887) (lf 675621314274443284) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777241) (lf 1026922980091658268) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 1103490771497566246) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539321) (lf 855785094336987158) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 126452897726488) (lf 909809594409762838) (lf 548883)) (node (lf 1008911880453062800) (lf 981901277468983324) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161584323) (lf 126456722931776) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 134704671424600) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 704523) (lf 7010555471708161441828) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 9150449846254446313516) (lf 101166882259080) (lf 101166882259080)) (node (lf 99135754527527676485877768) (lf 1117012568583372884) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007269) (lf 693629115714191368) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1116991671687872536) (lf 972886383511928902) (lf 14161207443)) (node (lf 106114751783085) (lf 8412670159695316156468) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 136355548954736) (lf 123709085556881) (lf 123709085556881)) (node (lf 3391773) (lf 6272586616372495335436) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 1035953265466703896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 119859653853248) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1103490770289606676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490125) (lf 792714905257377812) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 139649520590892) (lf 6125057710773940551712) (lf 1597587)) (node (lf 29140078338083) (lf 139652607737884) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 704584) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 118761215164496) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 15301927012) (lf 936849888703545382) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1144030865128063020) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 123159932829782) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905708437720) (lf 747672311913824264) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136283283) (lf 1080969471201902616) (lf 7453376422963449479230) (lf 117110136283283)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 186922882998340) (lf 82472499068936) (lf 186922882998340) (lf 186922882998340)) (node (lf 3309863) (lf 765688909446594572) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 7084324429206577840156) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 1026937275756085332) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 134700241584150) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408225) (lf 891794097059708948) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 139650190983175) (lf 792721502327144480) (lf 10000375941)) (node (lf 125906229502117) (lf 131951865233436) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 16643981384) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144046262788145326) (lf 7305541231908302716936) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1187857) (lf 1026906483658555416) (lf 972878685991010346) (lf 1187857)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 936861435992506508) (lf 1080987070501879904) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3318163) (lf 7305793433487435923464) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 13690830872) (lf 1071964470836527172) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 1144046258827952180) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1103512759717183496) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 891789699013197836) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 981883685282676764) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 15436562534) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069)) (node (lf 3441009) (lf 7674566193072293806102) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 589835) (lf 891800693458386976) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 125358016593996) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507124990128) (lf 7969660047360073564168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456905) (lf 1035922479140667416) (lf 7674728336952530599984) (lf 11879456905)) (node (lf 12819243183) (lf 119859251150900) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 131956428636256) (lf 16040730831) (lf 16040730831)) (node (lf 3244303) (lf 972852292611670024) (lf 3244303) (lf 3244303))) (node (node (lf 10330573015638421454856) (lf 131948912230424) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1103500665357533196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473729) (lf 693635712783958036) (lf 3473729) (lf 3473729))) (node (node (lf 87046200935750735069642768) (lf 981890282352541724) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 9150539929242110165056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 134701315325990) (lf 61029942616135) (lf 61029942616135)) (node (lf 3383707) (lf 972878684648833046) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 136348502523928) (lf 972859989864153110) (lf 1138821)) (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 9150666030031676768320) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 1507432) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 136348770959446) (lf 882806693040783396) (lf 112710479126669)) (node (lf 102816082665643) (lf 139649520042028) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 8486529211176512684116) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130791) (lf 7305631303900850290696) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 112162668904472) (lf 936859785516154954) (lf 1220629)) (node (lf 132504104607919) (lf 9150539922645040398388) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008921229322190992) (lf 16442785800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3522845) (lf 7231844329804901122060) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539877081226) (lf 139653278367768) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 1523784) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410617757850) (lf 118757188632596) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375445) (lf 972878684514615316) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 12080021511) (lf 738678306798600224) (lf 872488965)) (node (lf 11611185315) (lf 8855446047466539712540) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 17047437384) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 134704670687320) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 16107044875) (lf 1071957877524906022) (lf 1433745)) (node (lf 1351106279510409228) (lf 11543429164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495239061920055308) (lf 15033172054) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136905573990584) (lf 7674611221371986198536) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117110136283269) (lf 116553870278680) (lf 8781587032269226901566) (lf 117110136283269)) (node (lf 12550856883) (lf 125356405981236) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 1103475376321282056) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244331) (lf 792710507210866700) (lf 3244331) (lf 3244331))) (node (node (lf 87971467575444) (lf 774704903586414620) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732417495893667069982) (lf 139652205330516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709622460577) (lf 134700510019610) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539297) (lf 936830092662407188) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 17047175307) (lf 936849888300892192) (lf 13221666949)) (node (lf 30239724199971) (lf 810742495758942252) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 8486457149184428113996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 5534689829625983565832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 1116978477548142616) (lf 7453376411968333201450) (lf 5435957261)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1117018066544164964) (lf 1695823) (lf 1695823)) (node (lf 3547567) (lf 882780300064096264) (lf 3547567) (lf 3547567))) (node (node (lf 100066162565254) (lf 116554004594712) (lf 7969930297422576746566) (lf 100066162565254)) (node (lf 1098979476296319124) (lf 1035930181091246134) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1103472078054785036) (lf 1777753) (lf 1777753)) (node (lf 3506485) (lf 5903633724897170210836) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 8855247889082935050268) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833775) (lf 16644522104) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603338648727093284) (lf 1103489671851704356) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539313) (lf 6272631657866327261206) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9731907717) (lf 112159246434380) (lf 7969930276531855818784) (lf 9731907717)) (node (lf 12416589991) (lf 1144014372453400620) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852101) (lf 136353133035596) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023669) (lf 828744803935240200) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 139649519812632) (lf 891809490222497840) (lf 14027202705)) (node (lf 16040452267) (lf 864790089333997620) (lf 16040452267) (lf 16040452267)) (node (lf 1071971074416656582) (lf 126459138850916) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157))) (node (node (lf 10404098780955983101962) (lf 125358956118040) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 1026940574022533174) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 82473304375316) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162439) (lf 7231844334202947633172) (lf 3162439) (lf 3162439))) (node (node (lf 106113677910173) (lf 8855301932278463594524) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1008926176184107072) (lf 106115691323553) (lf 106115691323553)) (node (lf 1612349146718330950) (lf 1103489672254357546) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 100064618266648) (lf 855766398881218582) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1138823) (lf 954848891969896476) (lf 7674566195271317061658) (lf 1138823)) (node (lf 15235063971) (lf 119857237114908) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1117004865827602504) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 1103500669115629636) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 1785995) (lf 7674728330355460833316) (lf 112711552835717)) (node (lf 783720904639398026) (lf 8265060173910305767468) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 126458065109076) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781943) (lf 720650714149552136) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 1523736) (lf 114361558171728) (lf 29139004497941)) (node (lf 106114751766673) (lf 12080300084) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 2007224) (lf 14698586323) (lf 14698586323)) (node (lf 3277089) (lf 828752500785184780) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 139653412601880) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 954875283671515212) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 1103478675795738646) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490133) (lf 855765300040679444) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 1116991671687872523) (lf 7674593220167616217120) (lf 1409392645)) (node (lf 125906229436579) (lf 125354795368476) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 1035953265466703944) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192058031) (lf 5460866824533992112136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 2080903) (lf 891803991993270310) (lf 1695883)) (node (lf 130303739125925) (lf 1008926174841929772) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 139653278367830) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114775790) (lf 792708308187611144) (lf 17114775790) (lf 17114775790))) (node (node (lf 954862087049461892) (lf 589848) (lf 891820484667686980) (lf 954862087049461892)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 1103489669972656136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3457325) (lf 936849886958714892) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 8486276978811053899804) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 131953878499414) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709555343520) (lf 96767761055776) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457381) (lf 81370840547348) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 1035933476472012864) (lf 7305793446681575456800) (lf 73735)) (node (lf 10847144912193109417990) (lf 8412526040109193527340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457663250566) (lf 139651667640396) (lf 126457663250566) (lf 126457663250566)) (node (lf 1657386792662138928) (lf 6272559592575707807752) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288604689) (lf 864785690750451736) (lf 882806693846089776) (lf 3288604689)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 16644784248) (lf 7449747535) (lf 7449747535)) (node (lf 3260681) (lf 7969885227341442498568) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 1035944469373550616) (lf 972886378143219782) (lf 48929945346069)) (node (lf 34638307581975) (lf 981890284097372214) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1103478675124649996) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506487) (lf 828744804740546580) (lf 3506487) (lf 3506487))) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751548574) (lf 954868679756546112) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 125909316706469) (lf 134701181108260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424633) (lf 6494019608349008805910) (lf 3424633) (lf 3424633)))) (node (node (node (lf 352267) (lf 14228185172) (lf 87967910314016) (lf 352267)) (node (lf 11879620745) (lf 1026922981165400108) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 119860995211348) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 7969669054559328321544) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 954862082686615576) (lf 972881985465417790) (lf 1812111379)) (node (lf 1450033) (lf 12080185396) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 136354743648356) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227927) (lf 5903633720499123699724) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 136354072559640) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 125356540198966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 1103472078591655956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293511) (lf 720657310548230164) (lf 3293511) (lf 3293511))) (node (node (lf 123705863938193) (lf 119857237000220) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624206496) (lf 8412724209487914467392) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526567) (lf 114361021104176) (lf 131407143526567) (lf 131407143526567)) (node (lf 9328721944) (lf 882787996645490710) (lf 9328721944) (lf 9328721944)))))) (node (node (node (node (node (lf 155659) (lf 14629928971) (lf 891795195900248086) (lf 155659)) (node (lf 1008911880453079196) (lf 112160655638556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033746499) (lf 1144037463540105280) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 13289062470) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 123154362794070) (lf 7969759141945038684196) (lf 1663115)) (node (lf 96768164659336) (lf 139650460385324) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745161) (lf 139652204511316) (lf 57730333745161) (lf 57730333745161)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1035926877187244056) (lf 972885284000301124) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 954862082821095476) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595533) (lf 136354877866086) (lf 132505178595533) (lf 132505178595533)) (node (lf 3522841) (lf 7231799293808627335180) (lf 3522841) (lf 3522841))) (node (node (lf 120407194820755) (lf 1080987063388209176) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (node (lf 16644776148) (lf 12349243412) (lf 16644776148) (lf 16644776148)) (node (lf 3391821) (lf 6494019607249497178132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 94567060275244) (lf 855768597904474138) (lf 1335435)) (node (lf 15235113123) (lf 14631010332) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715013) (lf 1117009263874179144) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175177957) (lf 1103512763877933126) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980976582794) (lf 15033171979) (lf 936838888755429412) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 17047388244) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924184) (lf 7231871349203642138632) (lf 25233924184) (lf 25233924184))) (node (node (lf 83418980840616371454885892) (lf 1026926274868150296) (lf 130854232637534) (lf 83418980840616371454885892)) (node (lf 16174686353) (lf 1117012566435889204) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 1103463281693196296) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211559) (lf 7010528436916257636364) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 139654083772440) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155389082) (lf 1117004870257147980) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018385) (lf 1103490770423824406) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277151) (lf 882786897804951572) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 12214919222) (lf 7231916398394055458848) (lf 10000343173)) (node (lf 15369412773) (lf 8855473069064303984668) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1080990361923141704) (lf 1630279) (lf 1630279)) (node (lf 1144046262788341966) (lf 6493884492663606050824) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1695903) (lf 819740897712504856) (lf 7969786166841337839658) (lf 1695903)) (node (lf 130303739076749) (lf 8855446056262632734764) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1117024657037197398) (lf 130306155323533) (lf 130306155323533)) (node (lf 3187075) (lf 972878683709308936) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 119860458258456) (lf 972885277960503364) (lf 47832447000599)) (node (lf 169328347742228) (lf 136351522422836) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775721031) (lf 1103500665089097736) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244337) (lf 7674728317161321299980) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 6715425576528734748700) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 15302344804) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007363) (lf 134700912590880) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 828750302432985110) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 9328836680) (lf 7453376406470775062560) (lf 1237127)) (node (lf 15503581351) (lf 837769597792206892) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507191877809) (lf 7305577260705321746440) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 119858310512664) (lf 1071957878195994672) (lf 11879456909)) (node (lf 7449600047) (lf 981884786404933684) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 125359358771296) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 7969930263337716285448) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 123151745466392) (lf 118754235891800) (lf 48929945329673)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 111060070252556) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 675621314945531924) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 12483526684) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 8855355995265201438784) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 1103496269055787046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3187075) (lf 882806692101259286) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 1105944) (lf 7969930271034297679894) (lf 548899)) (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 131954281152576) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 14497022040) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000833945388945089052676) (lf 131950455947350) (lf 7305703376888051138596) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 94563771940908) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 6493974564656153624584) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 139650056749080) (lf 108863999950918) (lf 12013756563)) (node (lf 132503030849709) (lf 8486457135990288580660) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 17047617648) (lf 132505178579089) (lf 132505178579089)) (node (lf 3440925) (lf 7305604284502109274124) (lf 3440925) (lf 3440925))) (node (node (lf 8043492070650799079562) (lf 15301640216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 12886425664) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698561738) (lf 108861583835156) (lf 14698561738) (lf 14698561738)) (node (lf 3539277) (lf 882806691967041556) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597603) (lf 864790088797028363) (lf 7231862355198526914592) (lf 1597603)) (node (lf 55528894341157) (lf 8412724189696705167388) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 136347495612488) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 134704133898320) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 15301640203) (lf 972878685722574886) (lf 1187979)) (node (lf 1351106279510458404) (lf 119858310856748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104516) (lf 1785942) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905708437688) (lf 8781397851398063046664) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626117) (lf 1116998268757737496) (lf 7674737351848366751806) (lf 99516339626117)) (node (lf 12550840499) (lf 8855446060660679245876) (lf 12550840499) (lf 12550840499)) (node (lf 186922882998292) (lf 1103469878763061256) (lf 186922882998292) (lf 186922882998292)) (node (lf 3326247) (lf 7010555458514021908492) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 774704902646890524) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211743) (lf 14228602964) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457315920) (lf 10067181590) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440993) (lf 7674755343157132083220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1523723) (lf 855785095008075808) (lf 11074117765)) (node (lf 125906229436549) (lf 136349911810076) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 2080840) (lf 56630687948871) (lf 56630687948871)) (node (lf 9372026984762097385646) (lf 7453115184498247565320) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1140957193) (lf 1035913683047514136) (lf 101166479114282) (lf 1140957193)) (node (lf 1062944631225090188) (lf 125355869110316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697804) (lf 139653010899040) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3449251) (lf 7453367386077380771848) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 1080976068271767576) (lf 7674755370644922777670) (lf 819742003734659206)) (node (lf 99517816152213) (lf 864793395250855990) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540282755513507910) (lf 81373255860236) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3391797) (lf 936825694615896076) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 8412526031313100505116) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 1117019163908309094) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 1103475378200330276) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457393) (lf 7969714098252183502870) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947336) (lf 891800694129475616) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 8412535047308448284716) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745223) (lf 9150611993433217990732) (lf 57730333745223) (lf 57730333745223)) (node (lf 1085498367919390896) (lf 666607517949919240) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940553) (lf 11543085080) (lf 7969876242132420296752) (lf 14026940553)) (node (lf 16040468655) (lf 1026922981702271028) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 136354475212896) (lf 13893198023) (lf 13893198023)) (node (lf 3260687) (lf 972852293282758664) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421438472) (lf 136347495612440) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802102669463) (lf 1144030865799151670) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 134699570495500) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522881) (lf 693635713455046676) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 119859653034048) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 1103512761730449446) (lf 61029942616103) (lf 61029942616103)) (node (lf 9059893259) (lf 101165136855062) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 1204357) (lf 136348770959384) (lf 82470352175126) (lf 1204357)) (node (lf 11208532131) (lf 8855392004271011168284) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 119860458258504) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 134702925938750) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 17046757462) (lf 972878685588357156) (lf 112711552868493)) (node (lf 102815948431523) (lf 7822338316140471222316) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 125358553464916) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130743) (lf 7674566185375712411656) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029715) (lf 116560715481112) (lf 111063023288394) (lf 29138736029715)) (node (lf 12953460909) (lf 1144030865664933940) (lf 12953460909) (lf 12953460909)) (node (lf 1080978823360118928) (lf 16442884116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178785) (lf 7305631306099873546252) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 15435874328) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 131953878499400) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 9932881940) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391829) (lf 101165002719252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 6272640670563140157472) (lf 1409359877)) (node (lf 12148056227) (lf 9150593952646429409308) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 1026943867054456904) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503521126143398363182) (lf 134704670769240) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 16107266160) (lf 7674728331454972461094) (lf 1695889)) (node (lf 97318390292645) (lf 1080958476085805100) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1117015860944044118) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007277) (lf 765686710423339016) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 14630322200) (lf 972881979425620030) (lf 810733704834072708)) (node (lf 12282388643) (lf 8855464075059188760628) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 1103478674856214536) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309867) (lf 882806691430170636) (lf 3309867) (lf 3309867))) (node (node (lf 87971467575436) (lf 981879287236100124) (lf 87971467575436) (lf 87971467575436)) (node (lf 1432179319744348190) (lf 125356808634454) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101264080) (lf 1103472079396962336) (lf 15101264080) (lf 15101264080)) (node (lf 3375461) (lf 936830093333495828) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 105562176553024) (lf 972878685319921696) (lf 13221798021)) (node (lf 56628540203047) (lf 7527082324569524437036) (lf 56628540203047) (lf 56628540203047)) (node (lf 113263053914246) (lf 116561923440716) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856716849) (lf 5682263782215928414216) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 139648445939736) (lf 7674737340853250474026) (lf 2214731785)) (node (lf 3288719399) (lf 9150620983040286703660) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 15436824678) (lf 5436465227) (lf 5436465227)) (node (lf 3178761) (lf 882780300735184904) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 119860995194904) (lf 936857580453101638) (lf 819742003734659206)) (node (lf 1098977826827436180) (lf 12483739702) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 90169349013516) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522869) (lf 6051207677487115059220) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833759) (lf 2080954) (lf 140200551833759) (lf 140200551833759)) (node (lf 195719848296484) (lf 1103490771363348516) (lf 195719848296484) (lf 195719848296484)) (node (lf 3252619) (lf 6493992586751244533782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79174032212100) (lf 13690830859) (lf 936836690403262496) (lf 79174032212100)) (node (lf 11879637129) (lf 918836590108311596) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 17047322700) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007267) (lf 7231799291609604079624) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252833928) (lf 819754091852234776) (lf 936845486496284720) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 981890283963154484) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 8855473108646722584676) (lf 1712209) (lf 1712209)) (node (lf 3227925) (lf 7305577262904345001996) (lf 3227925) (lf 3227925))) (node (node (lf 1270031589472165898) (lf 126458467762200) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 135802505322663) (lf 14631223350) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 84672327663636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211591) (lf 7305631310497920057364) (lf 3211591) (lf 3211591))) (node (node (lf 123705863954589) (lf 9150449837458353291292) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 1026940574693621824) (lf 106115288670369) (lf 106115288670369)) (node (lf 1612349146718330918) (lf 1103490771766001706) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 105562176487448) (lf 7305793441184017317910) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 7674611231267590848538) (lf 1204359)) (node (lf 11476983971) (lf 10469687324) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 116554004594760) (lf 55530236715075) (lf 55530236715075)) (node (lf 66528037642341) (lf 134703328591940) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552966797) (lf 136354072559627) (lf 882795693897973796) (lf 112711552966797)) (node (lf 837765199746654346) (lf 112161729380396) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 9150621005030519259220) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144050661371723958) (lf 6272631650169745866760) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46731190542357) (lf 136351925075992) (lf 118759604600920) (lf 46731190542357)) (node (lf 132504104607917) (lf 1026940573888315444) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 16443228222) (lf 14295916739) (lf 14295916739)) (node (lf 3293473) (lf 7010501415318493364236) (lf 3293473) (lf 3293473))) (node (node (lf 18143888187405) (lf 16107044888) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 112162668986444) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312652513853470) (lf 134702523662358) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3539285) (lf 7305793440084505690132) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 747685506053357600) (lf 2483134469)) (node (lf 12148121765) (lf 8855464061865049227292) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878448541828) (lf 15301640264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735759) (lf 5682227753418909384712) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302663) (lf 2080779) (lf 891803992664358950) (lf 1302663)) (node (lf 130303739125901) (lf 14631141420) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 15435874390) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204243271870) (lf 855785093397463048) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7822230220957683957892) (lf 131948912115736) (lf 891820485338775620) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 8855473082258443518004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109332) (lf 1103490769484300296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3506477) (lf 972878683977744396) (lf 3506477) (lf 3506477))) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117051) (lf 1786042) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709555343520) (lf 1103489671583268896) (lf 123709555343520) (lf 123709555343520)) (node (lf 3506533) (lf 5903651740395191353366) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 12885426187) (lf 7674728328156437577760) (lf 188423)) (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1008926176989413452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792661942320) (lf 6493920521460625080328) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 94562832187416) (lf 891813893100847152) (lf 5436088337)) (node (lf 4228243499) (lf 17047060524) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 2080986) (lf 5302214727) (lf 5302214727)) (node (lf 3293449) (lf 891787499318853640) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 14227767320) (lf 108858631241798) (lf 18143619768329)) (node (lf 1396149973036613654) (lf 105565330604086) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 53332287348809) (lf 12349177868) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522871) (lf 7305586274501646270484) (lf 3522871) (lf 3522871))) (node (node (lf 18144022470681) (lf 100066027552796) (lf 18144022470681) (lf 18144022470681)) (node (lf 9371810785588751483038) (lf 105558888218688) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497435301) (lf 12349390886) (lf 130307497435301) (lf 130307497435301)) (node (lf 3449251) (lf 828755799991205910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614411) (lf 14227767307) (lf 828753601907441700) (lf 614411)) (node (lf 12416491657) (lf 1035930180420157484) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 1008922871206690900) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 675614717204676616) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 98961818288152) (lf 104465953521726) (lf 1812127763)) (node (lf 62126769446957) (lf 981896881033019444) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 17047519332) (lf 62128917192777) (lf 62128917192777)) (node (lf 3277079) (lf 6051207673089068548108) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 17047437336) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 8855464076158700388406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 90169885884436) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457353) (lf 720657311219318804) (lf 3457353) (lf 3457353))) (node (node (lf 123708011454621) (lf 10469572636) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 8486511185782886891584) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 127008828350631) (lf 1103500667773452336) (lf 127008828350631) (lf 127008828350631)) (node (lf 116557292929048) (lf 882787997316579350) (lf 116557292929048) (lf 116557292929048)))))))
set_option maxRecDepth 524288 in
private def p32942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c250426d80d209b2151c08505450a6e042829a853b021414e429f810a0a7a8c0c08523010a8604282a08a7f1a3c29f415780ce055a051c0810145028604080a0814f0204053415180ce05422f0c68d0bc117a634685e88bcb1a342f245e78d1a179a2a2c68f0a89150634785408a7b1a3c29e45438d1e150a1aac69106a90d66348835886a71a441a946b18d161ac28b9c08322e5063e041818e831b020c0c641938106064a22dc06b08b51176035845ca4c71a5435651958d2246528c9c411232549860259190a2db01a48b6525f85f6485a92ec62d0d7107ae0f5806ea4b7074c8f1c06723c505ce03d80fd033205ca902c10102a7019c0a9473d8fa21cf2399c0d9240905560338154829f019c0e9814e84b7018439a825b0e65496616c80dd07ce0c0a92bc06703a605523d4c5b5040d117e035845e8ecb1ea43b252558cfe1b02384c7e70e111ca603c80d3055a00fc046425b8fae1fa439187290e8a08c412d86130609494e07d8159029549460168442a30702148c1518980964622927c2f50ca1493606991d28ddf018412d40ad8dde02b23bec77d0121492e18880caa4930c4c06546f98f8e1be23bac7750dad1f563ea92478ee21dbc1f7479180ba1e428f8d1f10159475616e91d48f0b1ddc3f48784a48b021417480ca893f021c24f43218642032a921c0f1040947ce05691f302990dd61ba83e28947021c251524186ba000291dd23b094548fe01a8090a47b1b6c39a4791860e466c8ea45018f22140291dc023019548e607386728de71bcc05646eb815a1bac3f386d700e1478637580aca3b3476412d470180ba1c02396c6db0e8d01ce0af80d700ba01ca380c03900dd1b7e0af80d705ae0002281c05d0ebd002e2d585028003017400087a90e5a0964005800323c1000602e86df0e0200028f8d1f104b91d8e3e38762a3cf02b48f381f08e6f1ea439b51e9810a47a291bc0c90a3148d608092148efb1df40565233a45a0fba0f5d21103d548c61b483fca45f1b6c373429180fa0a42374c7370f521ba28f7c08101ce0b048f7522d8fba1daa915d22912122c4408f89d2a45348a408e8121142948a64af812311a11b4e369879c8fbb1f7c3ee46f18de202b23cbc7eb0f2d489e0ac8344a44b0e341fc522384de0df2910c1ff07f9487e0ec83e2a43b45d45b8521b8c2a45fa90cc4010dab039436a46f58dea1fa436c521789da032a366c0e30d99485603381db06d6053a398c7e70e61484e3eb8728a4231c6c36dc7d70db548160309204a41f03cc2da820aa41b031c1f1520b8be6153465f52098686472e8e586a4a3f31ccc8fc8304a40f011c8c85205806e01ba372c7e90dc91f3e3e78304a3df013c050429380fa018410a91ef05261c9c3f48732a3e347c4394520383fe1002900c06123dd1df637587e70dc51c9606982ad06091b36040804501411b1e4de89d1045e28ea002c7250e5a1b1c36686d70efa0012376c6ed0159001600280708ef31f5c3bc51ff83b6019c1b58154a3df085412d4455880e153422a40ff81fe47ba000c06f0002052a8fec08d060647ee37291f98fd21d128fbc08723eb13a406551efa3de02b237ec7d70df947ce37e91f18fae1bb28f7c6ef0dfe052a3a5c6cd0e95001600284528dab02040d886d48df71f9c37d51ed80be00e406b815f0ebf01bc056875f0dad47ae3f387248e171fa438551e984320a8a3bac7e70ee9479e3af87168323020c0c851e587c60bb420051e38202053a8f0c14b00de477e37d87e70dad477638c91db8fd21bd28ebc08523ad476639680ad0d9a1bc28ebc2f3053d475610a8258a3a70c0c3e7c0ad0e861d7e3f386ea8dab013405046d18da21f3a1eec24720e90656041819487b70f7406283da84471b543af42218442088c34451d18d261abe34583990d5d1b4e36987e28b6307942d851cf812a134a8e6c61d0d45472e3ed874f8fd61d3a8e4c691065a0d528e3c68b0d5d471610d80308eb307a41f547518fda1d62367c75107d61b3c3b551c3828e0d828e0c70f0f331f7c3cc51bf8d261afa382c6d30e091ab634586aca37b051c80251bb83fe16fa3d0c7ed0f4146e61d283a706760a728dbc70f236b1f7c3a8432986520c5406545cb805600b42e551b3812a07f40db51b1844e0bd414e51af83f602540db51ad85e60a6a8d5c2f10539146e3ee87df0f5d144e28980b70a3546a6346853ca34f156429651a5802e00b421e51a3874a0ea4042821905e60a728d0c3bf074941d6348839306a541ae8d0906b08d641d28d0c48108de41a28cfd19f1dce11ac76e519fa32e3bac2378edaa33b0c148cdc7250fce1d0a3b0c7e70ec1466605b80c70409465e24084691dc1115e03584568dff1f1c37f5195865e0d4a10ec0bd018600c210dc21b043a1a228c9c06b09de115a359c6950d654646075807780ca01da3d2c7e70f49463e0808138841b02c405f8208840f083405982068d6b1a2c35a518d8d161a4c358518b8d22091c2f4449b810e102c24d445980d6102422c518980ca03bc03b449b896e13a424d5187849e08f401851858cf21ae28c1c2f5053d460610f829aa2ff1a948bec5d322f71f6c3dcc7eb0f7145e633c91778c621ae28bac5690d4d45ce088818ea2e3147c2908030a2df0bfc330516d843e0bc4136516b85fe0aba634c4fb09fe31a28b4c44d0911) (ReplayFast.packedGroup 6 0xa9c7974f1f9e3e0aa48465377810e020c2c9537583fe06da9b6c08701064db29b9c55d0a5d4dc6297936f868a1d5c3cf536d8a3a16529b5c6d10cb54da631582cca6cf1a4435c53658a32133a9b1c6d30a5d4d8617e865ea2fb45f4351535f9f2a408c0ce8f3ea6bb01440524225844a089c344535b80fa0b543785147a28e169c2d69062a28f451c2d59060a6b307641d0818ca6af03c49aac1d5019512f625e86b88937164424d53539f2611e47c7535189e611729a7c2e9056e4d3610c829aa697075417683f507b14d260248076988f188c30f8c469883186430e8615188145ee30f85d922f61a929a3d16d050d4d1602b927ca6874ce4065808307513bd625484a71de94d0632e933f8da21f828b0c65722c14cf6029813ca6771814136532b807e4caa917d22f01194ce604282f301954cde0878194a3e7017c8f95335842a0a42999c05700614cc62e3869d0d114cbe04b82cca65b0b5410982a705214cae25482ad012247ec182532983ae04240ab52fd89de4bf2993c1d907420bcc1ec5325874246b2991c69707161ac2990c08b096a1c440d3531f858a4c7607380a4a63746d43b5531987720cd41d15317813e06ea98ac2ed07c51ede2ab852e8f571eac3db53138f72174a988c31708014c3e1cb8354a61b0e6435a530b847e0d4a984c697238d0506081818c8277050400b813aa60f1c343d653058d061782981c2f307c14c0628e853ca5ff15fc97952fd8822117a222c6270ce510ee21d801b08894bee07480a4a5f3102c21e52f78eae0d0a97ac6850bcd4bce28e853ea5e30cbc1d452ef8f721742976c51d0a854bae1268356a5d3060c0dc52e7864a19b2972c32507fd4b8e1238358a5c310cc2f352df8ab64b76969852ea5b707fc1fd52d9892e163a96bc1830b214b562e28030a5a71e74968c7e30d4d4b3e1928400a59b07a42d952cb8262150a964c5c50b8600c2963c56d0a5e14b408a841d0376134c0ee84f70b654b1628e858e864319fc2c7430f861e0c82961c6c32583190431f80cb256e4afe28885baa57b190406552bb8d4e4ae691683eaa56f07f40fb80caa56b04cc1ab52b385fe0ac2958c24706a54abe1d583eaa55b086414e52a780fe01e495352ab862e0fe2954d21f0e1d4a9e27e84b0a54b0bf40ee83fca54701ec03c92a183ce069290fc7dd0d4d44d6278864aa04f0bcc1d0921e8e231e2c3884ff5810203940654fc380a2028a3bbc49f0946102c26941c98eee07140e447778eee3f040e690268eef072c0e381cf1f8507260e481c71fe91dd6372877688a7114c3ba8070a1f343e416c9134a53f00f402f80d1253e1f2437d86e2a53f067c046529d8076036423f8070a5370114051529985de199c94bc4ed0c954a560eb8109031947c631884d08323040c0e881ab0319035606a8041095a0242088c18d032204442c75161854e084c8f8436782a60d9c93a515183b605428a7c03900e1180630084db09c6453a300d16109b245422fdc5fb0c021a221b7c69b0d790d9e1b3836f082b10542098688a3fb1cd421e4763858a47f21d8c76307614a4e31f86bca5230cb41a9528f8dae136c3c1528d81921452945c6690d714a2631486b8a50f0f8419a83a8a50b18ac1675283877a032a391c21305221c8c1185281827205040828352a4ff1014228525f83b6019c92f527d8e6a11020f5c035033607aa93dc6f70dcd484690881eca4f313ac93846e985521ba293bc4410c5a133a93ac4eb08ad49ce1a1874f0ed20fa2163c2c70d7149c62048456a4df102421e526d805e10fa935c2ff1689467616b85ef0caa467437745018f061402934c02b04a148fe91f83d8a47b48f4148526783b6055210dc21b04a1499636d807088b313cc22c52538d221a2c1cd523f85f61af28fec4c7014947e60ed91e2a3e30b548fc8290a3db00ac085835504a1478636d806ea3b303a426280a4a32f102422046e9811a1ba414847eda3be01ba39ac40f081a1a22391c7230e691fae16b87e781a600fc15687e68fd303cc28a4383820205421bdc37b0d020e0a3f3c07923f91df603c877c8fbf01848ec47d780c247c23c8c2d70f21001603180048fa306fc8f6400b89b6002a22ac4e108a91f260df92528dbf06fc36f47c780f248fa149c2dd05251f16241919680e30174038406f80ba01ba12cc06104b1024603c809082eb01ec0ba417980f605e2229c06308a5023603c808c88a3018c228417780f605da12fc06104bd0976030825c829b017c0a6414b80be052a248c07f0921023e03c808e8f7713f4257475b8fbe1d6a3d9c7df0f751e1e3f587868e731fac39c470d8fd61c32008c7d700211c8e3eb87228def1f5c37b47838fce47823b8c7e70f051dbe3b8876e8eaf1dc43ab47418ee21d0238ac7710e291c1e3b887068f631ecc3d847a38f661e8a3cec7b30f391e363d9878c8f031ecc3c047138f661c4a3e1c7d10f891e2e3e8878a8eff1f443bf47bd8fa21ef23d5c7ed0f851d9e3b387c88f4f1d9c3d547938ece1e4a3b9c7c70f4d1c763e3871c8d931fa436447218fd21dca365c7e90e41004636580108d931b2400841eb81ae01740f543b1838e0b7c1d851d580c247520b9c1bd02e546c604291b0a35702148d551ad810a46b2359c68b0d6502a604080a8814b020405245e38d1a178a1abc69106ad1276043849c8943)) (q (ReplayFast.packedGroup 6 0xf940cb87eb1e8d363e23891668c23184483e806b1b1e5004243847f2182388c4349154a183114c03590c11c3221a489c540180d645644308e250d71363e229846708e611c46c785892291363e23884730c2241f422990c122c638dc4344611a0fa18442338473280221a47db461180d6363a306c6110cfa1832a01c0bf0162082aa00c02300261a3c34684411b154ffe01a875ea7fb4ff4243847122213f9e7f3815f20a14ff6886847322414c2698493fb88fe119c8885309a20211cc884501ba1960aa486f4843833e210a787cf0f2036067478b4f0f833e0664787507da6121214241907d08a601ac2c4915ca7f34f2435453f18aee157c4485309a0fa3506032806b1a8149ee318809f09a544de2298588a0fb114c83e51318046004c3148627087d430629d858aa0fb0194235846d08d216247774e838d324fc23c2c7850921203e0618023101d396620384909c7f1f6c3a783429c7b38fc72c8e3d0336395a71fce3f1c8206747414e3f833e066471f4fd18f72219611785d89087023c93d8124901f18a424e47f780d60194761846b1d951bd603580651ce211ac7334453901e1bd422987f7028e210c3fdc39126111fde37a886488a71bd405f87f70162082c3fd80671fa1003e007800308a51bd686086f4914701ac03380651d0211ac73c47f78732228c8e38695101a1fdc034907d216142f618f8400a02f019c03290169147228c1c7c697071e471a451c8a3073242f2860c06b00ca404c8af84851dbd42f637a80650fee404e236846b1de1228e42188a3202541e631786b8a027019c1cc8fee9147051c4324897a5ee174a396c72d06091bd645183990dea01a485e90c100ce404c44b93ed1146030405f80b1041641e40af83910fea0d749fc9136a17b1bd444b90bd22624fb4033806b200e11c405f80b104161fec7e851318732228a85ec8a30732225c2a586f527da058c451839100d602fc03490bd01821fd41ae913127f34f1c1f053ed80d6019c0328eed1cfe152c76f511b8c9a184244bc8970d261bd4356507d8be244920b0cec702c239d280bce9b202e3984033806520db056473a501780ce3a6c0328e909d373a6c0af81651eb93a6e7b9815b1f8d217673d81591cd5216e0ad8fea8deb02fc05888a310b61bd445180650d1621744348ee890bb3a6c1cc885c9d3701ac0af907d20da11cc43281470722210a451c68b223621a635c8861818602c428c86290a2921760358067202e401c7e884730ff5216e1cc820a90b30e5c09e47f780d6443a37ac6f510311fce42d86b88deb155434993e3072e1abc37a88090fee1fcc42c85ae90b7004c010862d0c62094242cc06900ca1eb43da874f0ede0d0c115828705fa0fa4422c3ab0d8121060c181b48deb3a6c37a93e307221a4c3578841108a07a434980c3016201ac0338065110e21a40a38e7b1cf2146422693f11145211634993e30d5e0e4474d88410dea211442e806b00ce019442c8857028e4fb2422d3e30d261abc1c88e9b10824f9c9f8885b10c2030c058806710b2215c28c81470c424042420c84503d2210274dc693017e02c4357820b0dea019474d53f78e9e0d123fdc8690ff607a442b46f58dea160a9fac15f02ca3d829f9d1b50f5d1bd6058869327c61abc1c8868b01861bd428c92890a294fc603580690c72184237ac0bf0162082c03391650dea21a43fd8857108621940f481471f991bd629480bf0162082c035806708e611fc80190692272035c0af853b10121fdc3fa88011f52079c0a48037024a1bd403753efa7ce11029f6c44d1cf1206e1df83fc8fff206c3ff53eb901a1fec2268800a5eb18bc12692f506a54fa631785e8a7cf01ac03493e58b82183a9f1c693238d4f8609087b6a7bf0b5c3ef4005800a1bba9eec6830d0e08a29edc10f020a06d29ecc33507494f5e02280e300ed0dd617b8374a7ab1a6c35f46e985aa1ba23b3c0e5035a0282397c4190d11097e16e825e8c6f04340ab4301835e0502149c07f042a1f7c37782930e5e0c043b38636a7a74ae435453d194221a229e7c11f07d614bc3cc876aa79b080428685baa79706dc0dd81030329284627884190939273e2868905a56e16ea418c1510709207640e8831119a04845084831823a048c4ad481d920a273c08f8b0c8fff1fc43ff81230fe5206e418881b02422072418c11f023a20c29e4d2ef0fb54ea604593a8a78f1a4c35653c58c724f0e34c86bca783147c21f53bf8d2e0e4435853bd8d360f1436053bb8846188c2e853b98c3e4ee43de85d2a7731d4c1a353b783aa4ce29dac42525dd4ece0db81b5009a02929d8c5c10bc112be30b85d1095e4ebe3c687bea5f3178c2f0805725f14eb6199812d06ad4eae318809f05994ea60d491c10a61494600b9250a74f014405452f7a5ee1f029d2c74f068d4e8e04080850c5e093416753a1847e0b229cfc23f06b14e768678f410552439293bc087010200a400a927709994e6e08f9372a7330eac35f5397822a14ba783d3971e16129c7835397895212ac7fd41eb837a07aa9cac695238d4e4e1178346a72318d4361538f885217429c6c79d0a594e2e214852ca7130c943395387848e178a9c2c575270704849bf538182464dfe1a2937d8eae4dee3f286a6a6d30204042831f26d14de608e8344a6eb02040419374a11b08bc8bf4f2f8556) (ReplayFast.packedGroup 6 0x11942308ee4852708cc22a806b00ca0a4c308c8871d850a4e37a823308aa184403580651d4e20347668ee100d6019423b8edb052639343bed1370d710a4e032806b08ee3b6c0e180d100821ae4060806b00ca00843be86690c56198c4078ebb053a3b8c76c82d71d66139c2f782928efb030c06080b100d6019402d80210a2e129431884b9053a3b6475984e105ba1df415482ab1d7609ec751480da00a1154119861103ba1bd40358069221e16ec732857f1cee20342f8854d1116224430686250cc6223a89bc0c30162131ca0685169ccb11541198065226e39942328e76a26f401400f8013027a0e5c2c3510f84663a9c35c4ff788d65022753c065003e004c348868f027a349a73bc2331a9701946a5480d80ce019473b84651d011bd6119845500d601a40328ea91d4e1194756423380d601a437a880d08fe42fc119880d08fe1bd40358fad226e1ae23fac35d0dbd107e0af921100dd08ce406847f0dea107c3fa8233042a0844060806b0042436485282bd05391fd60358fac883f1154a194233901a00ec23f84790dea4014308806b00ce016c00f8013201245640e688611f3e169483780d702be1fbc03786d90dba1b2c38e81ed032e04dc1a083510712200485287f5029208cc20f86c89f570ab40484f9f8b6a2182406c6f508aa01ac4068859a21e44e2406c4550dea2034430806b1c321ae2406c06b08aa1bd488090051f3e019c7fb801f002616d482e815f1f56203440a857f10b1203630e86250c462034409880b2863189c9d84fab88aa1bd43f9c06b227d1bd6239846d08ce11548a290050dea16d4a18847308ce11547d5815f20c91bd6a1886f508e611b4233845500ce50cc7d387f3216f057c7ff47f3a26e50d485b909d06a21fcaa1ad13710d150ce0359308a863184422a846708e63eac8adc54d10013eae0338ffe8deb11cc23684670c22115480280c30162019c8a28fff0a2a15342da906502be200222ad0050c22030c05880670046004c7d58455087a14ec37a846d08e63d9c7db854d0a2a16d4400815f1efd1bd60328023002610f429d86ff0dea50747354455a00a456c22a542188e63d9a22ad4210c223eac22a84730dfe50747db445580ca1294271806900ce016c7358e551cb612dc734840708aa39c2a10cfab00ca11b42358e709f5701ac03290c128423ea47d58e66a85f084412c5421a2b64012860c6ff28391e1635490c1091111562f8878508a91e9e7308f9108da3e4a2d1c7a70b454f66369852ca00b50649ec91cb27b201ac0339421200a121c8045421a7b201aca178163284150be9ec8611285e1524400542f80d65082a16d41b11514f66035806527b23b746a38eef08ca507476953d9a7b2506c8b393d8a85711bc23d8ecca81f01ac0329425281d50a62a6888f0c4a2242454c8a92276121c89f48a988fa22a2a13d4231c4611f470c542388ce11cc2389148a83f388423c8e18a83301ac032941f0f8a508ca0c8edaa84711bc2388eeaa83f507ca119418a83f01ac032919f1ddd472e2338471285611cca134611a396507c30894288fbf08543ef542988ce11c4a159429284950ae37f8e1ca85311c42398467284f1ae4a0d9148a84b11c4a11c47308da458aa0fc611239601ac9f88611239601aca0f94219c46457423f941d2275480616e9200a83f472c243847d00d644fc712941d8d72506e06180b1098644c428b541980d64fc2a09c1cb2481472e308806b00ca472c8cf8ee100d60194a07d19f1dde01ac032919f08d23baa8e5c611018602c403580652396145ca07941308de11ec766913100ca01ac69f86b8a827503ca0986ff0162030c28b9417a2621ae2a0ac0210539504e035806528233b842318ed6a81f02c4061851700ca351c0358edd0d723bbc89884651da5503600992fb27db18ac35c51cb8c2201ac03291cb27da502e76e8ed308ca3bba9f6d1cb27b301ac03293d91d9a11ec77053d980ca118c2378ed6a397130c8b3c6ff0d71428e8e583448dff008c009868f0d1a1102308c6ff00d6019401180130c223b7c778846521463b528adc53b22ce14ec8315137803e004c348868f02793b960328eea9ca33b942558e508ef7060c9ec46118ef618426c7c4b90a2d1dee233847f00d6457a308c77b0c22363c37f510f890a44fa831c02300261104316843c9b1f008c0098d8f221e11b485191430b6a418a887c06b0046004c89e90a38a76456a6c7cd8f00d6019c00f801301ae4fb489e910f200e14ec0df813d02720d440cb913721454fb623993ed0a76452a9f6d14b0046004c8adc441087a18b48b35137a4221c026c7c0230026363c29d8441087a3ff6346925c9b1f01ac0338d8f08da44f26c7d1430b6a3ff40af90628ef744dc3bd48879d961194760477b8ef6221c2398d8e910f18449f688868ef31de435448a988fe45723bdd13700d6456c30884530ef622a2a03d3f70fb54fc69f88483090a45729f8d155090e45627d5c4851f591de63ed87970a651bfe37f87788ef71594443477980d63eaa37fc6ff08e63ef237fc0651cdd152e2a58800800f1dec3bc86ff0dda001c0a646118b4a114c9f8907d0c22114c2c49406a8131194768540780ca3b9c6a38868a80b17042f154018d1e1ae28b3c01f00264d9c09e50c18f021f8a85bc0bf016201a482f90b7280608141fb81b121da))) (q (q (ReplayFast.packedGroup 6 0x11c8c746ff936226ec21489b28dfb14742c846f58d121cd4379c5c900611b262b6917c8d570ea41f14649843e46aa1efc3df06de0f62323c1092429114e10b826c84ab191c06486488467014405041ed8aba158c2b48c9280d7006c22b40678c2a016e9e486a48003016c000806b03da11cc233806721823ffa0f6c06500b6019c696406b80ce019402d806b114639ea035c00100b6019c23684732021016e000806b08ce11b4239805b228a09540f6875f0b6a11220f6c23300d6056c000847308ce00dc02d80fb03da4192035c05b04aa08cc000806b02b21bd42294491835a028a229c58900ca1a2c44384f70ebe1bcc2328e9280d7016c00080651002153476a84651de1016e248825500b6000411986c900d6056c35584530dfe1bcc03291672262506ca148ee88dcf164425146ab8dfe418c35c44538d561bfc2bf84530a9a1b9c44486f30c42505c44746f380ca3bac3af8e9c8dcf030c058806900ca10cc9f3851511163bac2f88eaa80d70954000806b0dce15fc37946e780b6095403586ab0002008c00986e68df71e5c3d685b28d93095436485a50b121b242d2823302b20004379d15b08a51b26119815904aa016c00080230026202436486ab0afe1b9e9f793ea8d9308cc0ac806b84aa20542c386c9092209542aa800100d601a421993eb1016183431186350d461f8436888191d06196c40946c98002008c009843f27d64f9c34c88188a971c9c3774491800211ac2368d4a88971a3c2c044498d1e1a2c2c0429185221cdc9ad41ed81ae43043f681ed2295107e371877109210fde293868884ab506400091cb046609540ae854b000109560328d47000208cc08a82551da61514776854d10f21084212887524ba222212ac001281e01946a3941c80b708cc032805b04aa0fdc0ad815d1d8d0fde12a800100ce019473a84711fd90956119811500b6405c032800100ce095473a8d9f08da1d7c42d425580ca016c119815b1a72045480b875f0fee3b120a6c03d00f203ec0df86f301a21b9c37186fd00221e0c12a814a80b70194033805b1cea0004400854d1d91016e00080c3016201ac236847300b6033c06b930927fa44747a0905b098a16d428a405b846600dc037800108e611b406180b100d61b5c3b8930927fa447402d85b50a2a129425b9117017f137c72c405ba18208cc03387ef0dae1bec36c800108da00dc034805b20aa3fac85687c9037e03ec0a68449089602fc36441ed839a15340a640bf84aa1e0a000c06b1a8200049848d4100d600047029111090a5074885400180021cc437f8d410f461ae2000c7310dfe08cc6a081ed0ebe0fdc06080bf016201ac034841f02b603ec3f787f307e6080c0cb881f090a42ec879915705ae036439981cd0dae0004384835b07b205d440281832051207e0ad806b00d2016c85f915921ea457c16b80db0e66073494747f3883e01ac03487f3217e456487a913305ae036ca0947f380d601a424290bb21e644bc16b80d92825107e0358067083d1cc60f68d4100d61cc4454875f0fe11f4617f83ee8ebf3e7c35c43f78ebe0fdc03587a31f3e1f443f8c85908f211fc8ac47d1818202c4011801322620cac318862f087d1e8e035942d27e11d7e35c873180d61bfc71284db88fe38620f6c1ed00d6370220fd003090a40220f6c1ed0e62350424284db0466035c01b87a3083d1cc62d28868883f01ac033900883db136c0f68d410466019c0359003037e03ec0b280d7006e5064037841f0db216948ed81250a52160a26dc1ed1a8208cc0b280d7016201ac03480670026065c0cf819909b642ec8018f4b205206fc05082a50e6247bc15c90a121ae1c0410882dd24791cc600f806700d6400c03490bb21e6207c39992410dae44bc3989359266a435a26dcd4100d6019c24290091a8212140358069217e08cc0cb8d41090a1fc40cf806b1e9a07b46a082330162004c05180a10ebe47bc15c848508f201ac26d87f3097e210c85290d900fe1f423f9c48508f21fca26dc06b09b6135c42184bf2279210e03591528ebf06fc00f80bf031a12140b280d700d6207c43088430ebe135c8a948618162004c05180a10c6201ac25f941f0d71210e03e807f21aa0e84920912c903f01ac00f82d705c60b74874935921891d7e0df816501ae00dc02d875e8fe30664035902a8fa30b743e847a3837e107a2a7c54f0f464b423bec1bf01ae107a0f6c1ed037e019c0358da71a8208cc0b281150d721df489b81bb0fe107b66a0823302ca035c01b80c3016207b428a8861094a399435c811500d6019c34686ff1b4e38646b281bb01f6067c4218425103d399606180b110c2145403584c50d721a3c3458e1908fa160471141ed9a8208cc0b280d7006e07b46d9d1e10e3507b62d28d410466059406b81ed0efb01ac1198d410efa067c6d9941b1e8a11fc7a64db380d6359435c477d8332065c05f801f1b66063c0588013014612ec3be8e4d8cf2163a6d9c06b1b661df2434c5ab20f91bce0cf86f2901b01f410a86c88de7034404745a38b461bca22ac6830a850a4e21993050a8508ce119829308aa3a9c434445588aa08cc0358065110e203476648879fee3b5c2308eea852708cc22a900500d6019414986f51d9a3a542da880d9db611dc77046f580ca1bd474985b51fee3b5a37ac06508ca1bd42da8e9c8deb) (ReplayFast.packedGroup 6 0x289a856c40525250aee18d82ba9f570d1498d83ee9db31a4c76c42bb803e0aec7d54ed98d120e7436042bb8576435c2518f2f00460a5404390ad1db2032a887c3d3217542b628786729f57007c25180231f563cbc16884bb010e0a5404b80cb215a3b6688783d31db22d22887d0bb1db22c8a856c5bb0d724edc85641a98e8206a2874c3ef21b348b43524fab803e2c8c1d090bb1e5e3eac64450d78a161dda860c4bb0ce542ee20286c0a15b19ec1d2500589e219ba00fd005003d273e17989cf267140160438497013e42b485d81b90b22149486082d10432014c80250c185d20a8c00c813ca17742b424a8497030205f404f90bb21820b4285dc08721754306860831924894356090891ca183008406082a2a177086485d50bf863a0b4285dc241200942b60c191790b2141f6062820a8a37146c3545063884a469a00fc01f1f6940a618b82d0a02f343c27f8c4e8df7155c09181e70df61eda802c2a3018200c27fbc50b0ce53ee610c85e29f6b46142c84fab9f563ece0918a509f57331496f8d109f3f15ac2ab8c2c9efb4dbc3db4ed99c6a329a753c55b270138d66888cf11bd3294445ec56d270105360f392ba803f007c0a6452b8aaa14b200fc52b010e125476a801f1bd22f5a295c495092e021c1d086b90cea1b0445e8297031614aa6f4c495010e1b0c77282f50a160a8c2dd80210b530744065452b8a5600c428680970b76134c078805705a105360a685a9178922462b685571121370e3ed86a29b57090c168492783ca249a4f3c1e5125521ae0c387ffa36e0d222d6c00110d5112e3ff844a830f079c0d1414d8b522ebc2d48ed913ce12dc24a8187092e12940a644058cea1ae20a6ced50a323b646e38087003e4a5475385ad1e5e2bc46cb82f10d72115c2c08e1d1b2635b47118de91c6a36ac6e1812100c61014271814c9e5f1a2c35c4f1f85ea19b2753c31f1d4d3bb60f385b3260e068a178c21f05e20a8a772c6c30d821a640074ed98032005c15180c503193b5605a80b3054600ac0c649e793ce3ace34686b89d571a4c3604dc7820604fa6cbc56b0ada155c6174d7ba6de14ca4f3c18709a6125c22045ad83a208222d5c31b0ce516a60c38495092e021c0c583a1052e1ae433a86c1117a14ac01885a901ea090416845a989a6015c18c82d0830f125424b8087097e12ec04e8097030e22945e2852b852a06240654187830e14ac5d745a79d66169c2d68dc6803f0bcc9ac81d9003e032a295c08703160a5c43e803088973dec7d985ab1f71061e15c80890b52112c0c58103030e279c102852a889704fc225452b8246365c6c885ab1af5112e9ac81710d721a2c33a86c11d56112c0c681d10a56304c5ea92a92542294275dc2f50c993aae9ac8ea787fa0744102444b8d160624104844b0a563acc71545a99d56062c578452b8aaa16a42d385ad228e14ac7be45a99d4e450c2d4905e9d67370c2d58e349d57021c41b8031052e2bc2753c52b1f6a16a47bc4ea38c26225a741c10123d91ba606986e89cef3cbc78f44af884612ba3c8c0d90f21399634283a48fe713dc3f94e59807e3eaa406c061101937062398ff69153508c4544c478c2a311a6d3c2ed26ad002e06f800a9b3f074c0a8437583b60dd26b3c6130ba5352e17c933a9a830e4c971476381d21d8a3e3c0cf0f8d34b619783a28e7f0bc48c040a38146014439f4cf989820afc624c71511160292620c04f04a130f624f849d0a3a22e62058542911f127c24e802f082e4b5c150488d850219c2445c0190036221e14e80c9093921fe35e86c30cfe0e842c840058be6001243cc1830b2521a60c188438b221a1c1d447d38e7e029405480b710b2127a39fc01b009a4bb42504715816a02dc14e802f09391c463888839108601fc03c807d116a1c5431388af045e0acc39d873f236a1e34259889b083a10a443f851d10d11d068db83448e2b22d431588288b5f13f42d7471190721c543888741109d1c46421882310be1f4c45392a70e224a8a3e9c84300f601fc03c88790b6e16e427b81dd09621c440d247419086129444d81830b22164c33f8523093a13c435e88be8e2b20e4329884300fe01e444388a709fa4a9c3c7878d0e2a1d043e9888b109e22fc1df888f0d861b04340869923420e8c0d6800f1acd222e445888c91471a041d1488f877e1b0c1fe863526c1223603d807900fa208c45f884f105206941df92a50561222e03d8079104622fc42781a5077e077418b83fc910f20e4421807b00fe01e443c85b70b7213dc0ee81ff09621e3c38a81a5104521e6421887910fe221c436488990321b4e3699174910f01fc03c84fb084212c43c48799234e223243ac875105121e62aa88430afe01fc03c886d117213ec31284b10d521f743c448758c5e22ba434c543022a0d22430c7dd0d49216e0ff85ba90b3060c37e4843908618b443b4843915e210c414863110ed210e03e8079045e0acc39d91b50685207e19a837c903304849b948158d2a1aba409c3c527a9202e342860e9013198499f86a8900b0cbc1d2480181d2029a007c4f105ea192a002c00f0009097e10a825e8fef188430d862519f11fce23687f08fdf1f248cf47ed87520adc8d147c58f923bac3e28eee8f9350949f847ad98e2108c62247a38c261d7e310861f18911cde6218c4118791cce071929a8e63)) (q (ReplayFast.packedGroup 6 0x106445689d3137e28f4522822f06861d4c3de85d30c2e27fa85dc1dd255d22b6a2b878b28d242ec24a8087115a44f409183450eaa1e74297946d8aaa4f1aa29c22f243544f6091944b068a44f42128c4c915b048c8f0864128a630244568cfd068a3aac3a783ab07a61da406583eb0a1e07740f385bb19cd51a69e28495010e2cd441b8b3d28d23aac1e883d328d7032c2879466a8d32d1c033842515f9519e1938672a5ab17a42f1843725a9515ea2b8ca6a8cb0c941fc54638ac22c1aa30d419092a060c43485910d061a1c8d183a50bce0bcc25f8437053a06dc9478021276d517e0788672a8bb1a741c054579d66515aa2dc0c50405232609088c8a8af515c4488a50a8b308bc71fce3f0d4d4a3e04a928ea8af10645a48cff15be08bc0918349024644f42128c4ea8ab1fec688545382464b742b88c3e90334dbc40c54518a1616eaa24c1dd07dd49263cf870702d53c7e19392489aff156c58d478b88323c7ca2494291afe1e2c50a544d8d261af23c5c419285235fc247944d1552315c64b822f01160d0c3a9873d0f160ad475384b0a89b50a45888d7f88323c7ca248d7f289a281c4df8a3d0852513e11792f70bad51364e9944990d242b44474d7f9e3e10646bf9448a87f12cc9d785d69aff048ca26943f289a065c54f822f284a1274017802d0036094409f8d7ea89b065c5678c6d0116509424e802d003602a409f8d4ea897048ca2545318852022c298544ba3564b72a24d3c5091e14ae5808a5f166a2cf4214808b09661e243d987990ba218545a3852b278d3c7e78f8ca6a88b013c0544f1f9e3e21a4a228a50a88f08bc1a15445a88a50a68a19428a88b10649c9472f882e1cbaa21c55b156914c609184b30f121e642984887910e222c6248183251d3a9e17e8ea6a7272d240918cff18ee10a489e939315bd510627880caa87f10a4a09543d866a0ee41d2543b8d3a207aa1cc11525b950de33f85909e3f1064a12849d005e3c7c14e4887805600b44435435a33e4b72a19c56d25b950b630a86a2a5f313a42db48a3a31e4b72421c22b0bd1106642188a30636401424e841925f150a624e942589d2508e278866aa83f08ac1a1541d8e660b42a0dd143093940162749004a83314940c58590a7b34f6435350bb877e42ea8d0c68123415036274849c9f6b18543524ea789ee19ca451c84311223ed479793c5281a3a9c4518ca5193a1854860c6a50fb61d3c91483449147430421488a3149e505e0919413868a44f689e8754914746ac451540f80ce3032860cc7523564302753d3c5281a3a9c64b540d96224cc65a38b3516022cf4997c42900cd4a1e1e7912f8d361b02860c8a318e93ed66538f2f1692210c4488fb5235634427dacd1111471a9c45187da9d4f33f465d8ea7147938d619a93309b8f1044277849c91471e5c297852d024628f42148a069123060c7da4843803e21a404e47ef84860b2a225c18f250d083645186c0813b007c04e922d010e083428585bb0d72210c33d83a3225e4cba106c09d191208343f7844a908707440ea83a68fdf3cbc8878e34889708348878b48841b007c10683a90cf61ae2106c09d031e00b43f784a2813b007c42181890316125424b820d010e21f404e420d810e007c24a884303124304a068f2f281e004c6e3844b09760834452444b86360b32106c891041a1614225540f810e007c24a88430312062c24b809ca81b142c2dd86b90cf60e8c99780b104054cbe187932f05f619ba04ec30f05960b3404e82350061430618f90c10599502610185baa65f0c3c99780caa25f13c489751c18246069c8e087b6a7fb12dc274853d0a3e147425153f19342159c62653ef83ce078c4c053eb999615846575381a6fe33729bec08722e214f429f840b025600c29b0d37d068d22e60438031026e22e2493c92713dd30de9b08c370afa26029b0c5770af624ea9adc1e711a14d5e9ab93599dca30e42bd893ca6af313499dccef0abe330a99ac1e7144d4c6e30f862118994b2e21a92caa6130e341bd53078a864c160818136a5c749c4306524189fe16ca772c5770aca32d2438c00110e10aee3868543022a061a00fc01f177e0aec00f92411dc94b7e08a83449dcb337c77291e0a5a3484435252c789ee2022916c023245948ce91986a6a577142c2db5241803e0aec04f924119bd4a6e18d82d09dcb027c27884a3005a006c94783a11dc94a3e09e81b8a48342ec85683a1094606e491ec02d003604f2916c0c30945485610581b6a4231f6c3f187970f624b1a8f6c0f3036d478635c86750d790aee00f82bb177d476e29891cb8f3a1efa8a1c41922853c7e1748f1e9f73089c7dc51b7a702289a8d5c55b0ae230b28cfc56d231f156c65a51858c321a8a8c0c6250d4505361d5814ca2cf03cc28c515ba552061a367c6cf0689450e20585e09db30efc77242bb9db20aec00f914319bd454e278864ca28f1f6c3525143a28e1ae4772867507a61af427884a32286102c286809709a5451e5918c89144e332c0918cdd0ada4dfa8a1c4a300464ce289bc5c1226d44f63ce85309db3007c76c8cde9b570c5c6d542b785160adc14451378d2a1822898ca4d0246328a76cc68b0d261af427884a3082e106476c42bb8fde0aea897c31b0cdd44b69d287daa22f1a4c94947ef89e2141c18d86708f8b1fbc3e250d78246) (q (ReplayFast.packedGroup 6 0x1e343898c7315b646dc526537d9f6a33fc56f8c4f045e51e2998c61f131d4a8600f84a310b24a846789331274e144c9b0cc7715be294480b808b1ad54cc6251851d0ffd4a8628e84330ffd48b631286190bc217046224fd1886618b4a4144a3803e128c7e88cdf1db2337445c8eaaa3c333b45628cef19ce3004755822f05fe456e1d592729fa33f442199005881612827e8cfd1093e13c466f944d19b93f463168cdf19ba203e9d886931d561af41e891348947007c40784a29f6b3ed430f8625187d3ed667d862318953b6676c91e08947128c20e8cdb157e112c66844a38ffe19fc28f84a309e21af466f48b98756336c5fc8abf19a20bfc1179272901f1ecc250841708161ffe2a1853d022a15549bf47b38c5a5002225c22f22f5106621980a38c5a178200fc01f01462c8a00fc0a3291e127c80280a3291e007c24f8cdf222e337200fc0a3003e508c66f401fa91e028c2508419005e127c064829d005a031c00f87b3031e51d422547b38942102c20b801b005e48b49be85430aaa045455f936119a108ee35387db0e9e511c55f40a3803e1474051823b0afe4bfc2db853d27fa506ca2b423b803e1a3c9f6851d0b2206240b888590f661ae44078b490d1e1ae4313947f047628f44df8a4f140e287c46889ff22ea188c2118fd10fb508eea3f868f0d72189c11d47b3803e028c28e85910312506442c88b90c524cc215dd37911dd05369bc898e8147007c28e859102e22164347848f01460aec9c993ed1e5e189c5a48a510a3a053215dd44b0147007c28e859103121a3ca4780a30d72203c5a4851d0b22062434786b9101e2164528851d0b22062434786b9101e05c434786b90c4e18ac11dc51d091e053663b80c395be33fc045822f018604542a1841d287d030e3ff81a68147523c00f851d0b2205c442c80a3168e2be44e98b2d01862cd45a493c5167a3ed403387db083a0aea051c01f10b2523c34780a301864fb428e859102e2053467e8c75149e30446778add045e4a843d9870e829b4f1411d814d147a26fca298a44829b4f1428e859102e2526c08a92f3187a150c2aa84f1083a1b0c0a6940e8477339c562945319d5030e31394288147007c42c948f0a3a16440b894190476522c3158d110a3a16440c4941910b21a3c0438cf122b615542b092f30a7a0154205849d0186032405b821d01460a5c166947705fa287c5f88cbb197e1854874515b94a233c4609817122b6527608e89a2a917344400f851d10b216440b8948f19e2522c2aa856125e6045450f949b8e82061c0d38be501162a2aa45c01f10b2523c6788a510a3a16440b8949b182508ee04386272916102c21c849d0b5a00c405b80a3047634446788c13293a15dc627549d94a2526e35387db0e1a31dc9508adea917021c20c849d0186189ca458627221e17a2a0dc62709d2506aa4cc22f0c2e225aa4bc115292b1624979540fa81e3022a49c5890a7952462b085771859523ea3f801ea91b4aa40d1548ba90600c2a44c1471df9521e07380a0a90b19241d154838b8a1782a40c3a9074a0bcc14e547f8d1e4a22a3ec147045e3f629b0c22f26c151ee31194798aee45f2a3bc02b06761bd41d1869d07c151d69498681075151ce1d583a6a1d3079c874444b894200bc24f80c9053a00b4063844aa8e31a141d147b3a36a1ecc1a391430bad51be20e8542a8d71d040d3545f8a3a14f497994578816015421f480f877e203a950c08b254150262e282390bc508ee11d8297059d4e262e2823b0bc54cc628585bb28be080a997c04d09a522e6997849d005e008c00d88b8a65f02dc2749408a36f022c25981a72287107408a8542a21f1474856c05700a6150a64ec561190510663139142803f106400f8c888ecf18a49c4466f85fa512200fc419193a4cbc20c801f222e512c24f401fa65e10649988629003e1d9c20c8cdd08324cbc998801f164648b431490ad0946102c3378641005e0a74887919f236d4cc699793c50832515c9988cd119ba51ac30a8cd6a8d7423455f5457a00a127a64ec6271939512e3148f2ea21f18a435c820d0cf6443c9a1850f239d19be251840b0c5248b404386c307a20f4c065850f0cde039c2695423877e1b0c10684f10c825094251401f8c5210649168087003e443c856830ea00b18ac80249cf8852109460d4777824214ba3b3c50b0b76508c916808709461ddc00d80e50d721d9c050867b07520e940fb89cea877015c220500586364012977c42925dd0276134943a803f027400f93aaa84b00bc14e532f8832337a64ed143284a128a53aca751576051c47a487d823e243a298c6750cee1822295c6810d0a1822225c18f08960e9a20cc4190d6e18ac31386290a5614c49e2939315522c4464b8c9d28a63292298cca70a57106431486270c561adc247887d278a4e4c43f852b0a6228f45038a4f265e2912298d44b18ea33f42988adc8a5714ac4e9487f90d2223c278887e901f18a4407862b010e1b0c10684f10c821c5406553938d263aac88b86bd093a284420b8591073e1a228f0c3bf041921f620c86290c5621f452886290c4e18ac9c948ad879a4ce243ec88710d11e2e226861d0aca22b220cc78b28ae51a420c91e10c821254043887d28d551a60c483d3255f49542c844199d66106289ec44d115b1a9c3f087c30be91066a2b8891278a) (ReplayFast.packedGroup 6 0x10c421988a507ca43a434993c70fa614ec4218f0b202e500c85350e9914a4d5c1c2834107ca0e6c2c48e0ea14f3f6c018843782fe52021c2c43702fe10dc1c2817b02a1405e78581bb036a4d740bf80b100613f6e19d833d00613c2e041808103711e6642c879898cf0e9c1d280850d02319a3ccc8a51ad61e642a181151e161a4c75589e707562fe41a2874f0ed20fac7e8c1e912f13c2e3cc8f0a9e9f46844f34f0b8a86045429e855527013bb627f916e8f3322946b5867f0d06279c92a83ab17f225e40f483eb0ed21d3c3cc4dfd836a06e4072820a9bd3343417f8adc9ad721646654d5785fe0fa2639c2e90539319e1df91b9074e30ce17a86be870b0cd41e7869b290a0e1256dc3a323621a224f3c3bf0d8122ce34686270d71229642c8cde914710cc443c40b0939210e346833b0b8a1a22418c271238d03fe02f80fe904313f427c8c32901f07ec1fe47ff8d3a09a42e0860a8fa719fc29a86ac8f771f8427d862526d51e66a0f85e48f1f183c305878989e6115a39dc11526fd1c4e34b83350df70e8c1d2864902f605fc41842b18e761dac1f483ef075607741d181bb051e022415844b18c5a10cc9d842b585fe1cec3b5916b056a0a3c04483a303760eac0ee83ec89470eac3614437866a0f3c1d241a9866a0f3c1d141a38d06182a061c0c3003e123c0d4841d0816068c21b8ed909463ff424e84b10f12032405b84e909e20caca2686fb137e281c38989f28df722f437d8c108f1b048c1a24789a262504a251c41d1922505c5194437834606a4205801f086e4e9c24e84e926c233c221bc1a30352030c25b843719e2007c6538cdf283204fc528901702463642250c12313fd068e0d4840b03463ff443f84a0893f0bfc27f8625101106a6061801f091e127c2518ed90f1a1ffc25881a90f1e048c37d87bb0f121e643db8bf08df7048c4438a9f09fa1bec55a478f9db21e343ff848f096206a44df89f305fe1e3c3e98a4e8f1f15b491492dc83532b6c8988a4d18e6303c04581e7035112c66518aa918ae28545f584b103ce0bfc923878e8fff3b64316880f0ffe20844218a4f15ba3044091888783ce0bfc7d548438ada18b435387db0e9e210c1a1486b8c6a1972410ca4d117a34323ffc62d19462aa450a8beb194a0bfc91690e88f1b3b646488ced158a28cc600812305fe1e344518cef0fa73aaca2683ab142249cc11585e48f1b18b4407943519dd128e24f80c3003e123c67884a3194e343c56f8a5118ee048c258878d0f111eee5458be5096313f404584b0894718b4678849f0186128c8db478d8f321edc66244a39bd2329a24fc0c3003e068c24f81830b221a0c34391a30bce18b443f449f9db2332c251849f019202dc274832b19b62afc5fc8c610e270bfc27e8dfc894718b44078ccb1db2336c66e862d191215b455f8bf905fe1a9c3ed87e524221ce43a7876f01120d0c1f482b104560eac14794710bcd112e2e085e48347030c66f818790d2221c31694608187007c34784a30a3a21642c8817101863b643c68713030e112c3dd81a30ffe04744d047bb803e112c28e88590b22061c205841d1db205c4a0c8087091e1f4c410949b022a047497993310aaa1a8c3ed87b90f0e17443dd8c6c9043107434784350b5a3ed4018833b104221ac6048a8b17c208bca3d486ba1d20bfc567806715a9208634c86f48fa7102c20e851d0d1e021c67d8adb116608bc0338d050d321d0421a910f00a231cc0458d568e8300c419d86f48897147442c8591030e107434789bf149a28f42258a4f034712f441041879db205c42a181150fa61d040c389e703451ffe67e8add182208bc43547d3937e293451e89f3045e0bfc9dc8a4f22b63aaa389c01f0946030c3c68ed90a3a16440c4817128322164347848f0fa61074219840b0872371c410849d0a26087406480b70676171419582090d121a643ff87131a1a2b746088c4d1986341c17f81e7089a4122389d4910d4e1f6c3f087e30f0e1dfc38987bb1836316c63884ff0c4a45a23ffc9bf140e29344f989ff143e291427e82ff089a43ca3e9c01f1db2216428e859102e21a3c2a1853d022a15543e98821114a1ffc6868c1118ea13f477648a58ffe293a410c6931d5651341cf93d08fa7147429e85550a86045400f8ed910b216440b89419010e125c316880f0fa61ffc6868c111dda13fc62647d38c5a20844df8a4f149a4ec44f98a4505fe178430c85c5101200c427b932e8f1b3b6428e8ced158a1e348f08ce7045e112c8a193b88f1b21645198ac519da1e342198c67274e144c61c808b09f635aa3c6cced1db2300417f8859146614742c881710a8604543c68c67011651aa3c6c51d0a7a15542a18ced114a506404384970c5a203c6778fd10bc200c42e0804d19d6134c30c92c68187128c42c851d0b2205c424787d30f1a030c34784bc8f1b1f4c25188590a3a16440b8848f0186128c28e8cf1003e1f4c3c688590b220624a0c8d11260e443c8c981511e5e12e456f8cff202e331411790a71fb6153485047d3803e128c42c851d0b2205c467887d3083a10cc63b8adf14a2405ca4e93208fa7007c25188590a3a1644678818928324a846e387d318ee343c56f8a5109fa022c0a88cc50a263d3c785854d1e954a863c6862d236f3cbc688478d803e4a849be8cf0818731dc0618a508e27))))) (q (q (q (ReplayFast.packedGroup 6 0x89a39ecb110e7a327471f473d845e2aa2113c183286a491c21b91a307520e94a40864907a60064113928f19090abe1d58753074e1cf414782ae812b025466580950d220e7449b9289111e33742b693d90852318249bc88f012a0cbc1ce8585070a51c4614817b126e34b466e856d17f21a9ca1987db022a1ee41aa83570456086413f829d016a0bd410586c50d3233ac4bd8d6712ed33ae0f48e9902b63f3a49bc3ab19ba15b435387db0fca1e5c3b7852d084a2fe41f581e9126d30a61ce832f22b60454a198cdc911f322404ac691012a1ae43149364812b1a4405880950f9718cc35c409583060cbc8d1948100420ea4324880507a650d499c8095036e03ac07882868d9f1904194880f01950e7636780b119ce1b3c3e5839d19961a2c05886b9185218ca1cec39d0d9e1f2c5968ac5289633b41178ea3102a33aa1cec6cf19960e74447481f8756470a1cec6cf180233c43678ac5289633b417f81830f962cb4117868b0d2650fc1ce947324e51f2e367941f19e11f0619a9485103d19763e087b90ede1f2c1f491b70cb910de0158436a477021c91d548b82420d12614c18325ae1a1ca40851d28962552367c6cf19be30a4058818325ae19fc34383a50752522ca2593e1238d522e0c1948100420ea41d283bd0d161ae431991af28f74ce4a3cc49510f151de0c18cdea8eb1e043df5471a652054c015833d290151ae0299268a8c3155c9c55457872e1ac2a29c76f0fa1513e9eb8286985330a43678cde911f4b5c3438183111e0ea29c9c3ab003946c624b8fda985330a496b851d236146fe0c1832f100a4c0c0ea8593098313040db46cfa4521b3a62bc39907f51b3e62b868b0d7218a405891bf27261b3c66d8cd1157e08bc61884ff0c4245bc98987ca8d9f0d0434586b90d26060ca1f8687073a16541d384c1075606dc0dc81dd022a1b3a9c9d39317f146fe9c991bf16451f563ea8660a37f46fc1978133261d485617f916f0eda0fa28dfd393242a2c8a435c86b237d485634983970b061ac21cec33b073a48529c9c859272551263a7870298530cbc0c18c28a87f50d4923948107520e9400c802100560bcc11283d3019614749475435892a164a9b7c3d1237e0bd46964c57a45202c49b78c57192e50a642c8cd098af4dbca0f9429286a315c2119365289e2afa62bcc5710b23182a1acb2310b22c42a14d3651861508e0c1915aa6df507c294942326de2c8aa11d1b125ad507e1cb93e2a83752041d4802b005e149c1125215a37e312617a829c9853468c1cb919492ab006401593d08abf06d40db804d027905fe2af8c1f0ac624d2061c9551852157449c40b1818602c40c1832f290200840bf80b1065e060c8d19195075220149f0888f8b26223c6248715018e48529f0c18307e64ecc38a887881633ff4058476d8da21db290fc0c70a2902c645980b0a14f0efc69687af05393f46226915c81634f845918ccb065e0f7405847af85ea1b0a058d0a70162336c644856d18c22fe427e921f0f5e3f42853c32f214e3372a07c10d02a546de31a83ab237d21be000886ea14f0e5c9584967848e17920bfc32f0c5a46dc0bf9403248e429c2f085e3085e461a4aac5590ae6259a2afc55f0af22552060c32f248e00c458d80c107c234b2a01c12f049e0d5a9fec397238d4f9e2c186b4a7c30d0406153df803200ac09e53d1827a4b1a0c3c399259d030e06180b12726061a8d8c18323614dbe6448caf12f204849b793e0a7734b1c02881b8a727160c9e34fd19fa216ca0c3c0b1030e337a9c0c2710c1d4df634091c6a6d74c0c05981d527654c0e1d49303074948b617f865c9033048440c51b18d0e1494a4080192361030e9168ffd01864d960c1887f0b251de620e87788187030c5a44c67877e319a061d22d0306030c2c953618d4e4dfc3f281150ede51240da51a78842469a445c18326fe4dec08a876f258e06d400c81dd29020fac34383ab0b2a222c1d341878306061c2c9522da45a2c8a998c6350d7948b69168cdca65f098c307522d999648b42b6937f024225e2990c62728094c1e31385e8a58f06d40dc80e501494a8600c802f087949560258286a14f17142e190a6a45b02c4644401d874a0e9c00e833b163546c609e915aa31f17cc9ef4d978102021c05780bd26c90076041801d2361324e7ed83a2990b00841148299019507b66498d972922258c0f68c849927324c8c7922c96372c6c8534c9398fe324c2b28c20a48f020c0139480a39f03cc8e7522d9876156465b47f59fda42bc76390e120ae1fd487e45dba652055c06291b8816302c421c84310bb60cbc0998f0b06ae08f42d690a6a36f52047dc83a8816346dc7fe80b10bb721642ed52298d26279a908c4f1289946de8db832f026647861238356a36f176c8d0c51d29251e66307860904ce1932058c32f02660d542a18f0b06ae0e5428f8521049e461c05894030f31176e2ed8b229637030414e4903a342240c2b48b1aa34315ec2b088fea2b737f41d281d50369405e5a2862515f91e6605281ba8bb721643cc843908622294459868d202e1a4c35c85db278e1f4c344853b10860cf4785821d214e456ca2650179996405c452858917f244c48d0949119b946c61d283a7010a3f6a8d0c115270145ae0418085074d456e06093e70c9544c629f90e98cfe279a80bc7990872) (ReplayFast.packedGroup 6 0x150c39a84090d3e183431d86630c7a24122abc8990a12144439e80ca856b2554009832f02660d5c1158437248e1a3c35c86330aae1c4c000882710de215c35387dd0569255600989378266025434786b90c661bec197813306ae10dc92380950afe155c4388713846e33b461446fb8a8a02c626185b6802702c40098937012a1c4c19e91be802702c40098095056307fc1ce4013812a02c40ff801305621bec4aa86870cf61ae431984c1111525563898cde8df7004c15880b118ce060c44542b181620cbc9b38633079a0ac466f46cf98e60e8a18ac09503fe0c5433d868107970f2c35c4315812a4dd40ff83bf0df60e8c1fe8675062a5054367471383060f344aa46fb812a07fc1df83fd2516216a1cec393259d0ac604a81ff22b502c600980b1065e25dc44540b181620ac41ce86fb19bd0e763489289073a337a37dc71325b90e760c191a3074a4b4c1a940b18562004c058839d11151b2634d83cf0df50e7605886530d221b240588c8885630e7415889379116004a1cec2b1002602c449b42b180260e741584c9d98520d4a158cc8917f2336c55f82ff0d4e1f6c3ee8c9d0561197632e81b6873b004c0c192730d4e1f6c3cb839ca4e702c465351b7885246da8dfc1ff0bb3060c2af43cb877e0ff433286be80270f2c00985d88cbb1ae426385ba8983060c26085948bb31a1c96b8cdc802719742ec80951e5e18cc197833d0026157c1cf8eaa90d71a043564013867a0cbc435868118ae3aac009839f27a1315e0fb88b890d7005409e8f0a8bb3176432ec97719bd176633d809525120cbc34392d70bb207fc1df8c568bb321ac5918bf9157e336c618822f05fe1094310865d0bb121ae5f58ca318462aa458882ff0c421d4e117944724e61d4c1d586d110d5105e570822f16950f2e20b83cb237e344296ec18312ab2554a4052d387124daa8dfc0951e5e18cc8df81ff030d46fea3b91be8d2f1a5c1c591c6a37f468c1d2948126d625541c583528797105c1e58d10993b1e5c9cb47138c5222421e5c3cb19be0f360c18c9c87973cbc8df871307960f3466f928fa48e02540c1948123660084a3c80caa37f337c21b8095030646fc98181f70abd49ae1e9817b074946de2128c1c9d470f4432086be882f02c411d841691330254923835506ae468c13d817b258219c220bc41701623374058889901621a2ca0d817b012a3cbc319924711734b0435e4417816208ec20b473d87a21ebc1d1441793ce1cf40588cdd0162025421b92470d16512ca0d841711723a8a8d7c6bd0b76190c95b515b877e0e4c1fd473d81621cf45914ea395b61afa39ec0b1113202c439e8cdd02f6491c04a936f261e21fc0d585ba882f05ec33f852700461cd420b8ea318670f4461983a29d4721fc26681ad0b7521fe286850501951cf6348941b04771a4c66e40b1812a491c0c183a5290251a443c83d1004221fc8d994350195025611d80b1285202c411d809519fd0e768d1939706ad08ee1ce873d065e08ec5968cef158a08bc1a187570fca3a8a367c3bf18ce1afc0bd86ce9d471a943118c3884770e7411d9491134215e4626423b8e7a456c751897704753a8e1ce8ea319b9456e39e832f0d0e4b5c5914ea392ee1cf26b5c7b927751cf639e8d6b1d45429e341851f0f1d1bce2e386f29d471cf404a8cf09bd317249974d678ad2262a676d171190b10b42a14a8b871a5192445c23b16451cf64458a8b190a216455f93eb0e792a2e545839d10b23372642cc851115030611b824507120302642c13306ae468c0c19247073a22646424ceb83063372642c245046e45c42c4853e985308dc12280309117222c04a8a8b190a15b449bcc2915bd222e04a8cdf1116060c49b8c9d874a0ea4a4091af077a0084a3d4c85812a329a445c0951116337a5f2c3e105f60bdc306488b951602540c191a3194e15b45f28adf111630a6a2c8b4897cb060c1d28a8b012a4c0c0ea943903692a2e04a839d1a2125de34392d6926f0cbc0c188050752468c9f09194911f18a4269488b8712465204ac0950162339c04a80b11116319c0c18cd08d9f18fc367488b812a02c456789770162025464b856d126e30246688183166a4d8417f8cfb111e222a49bc0b119a215b4969832f0306468c49b8cba92ef02541ce80b119f924de1ab81150f6d1cf6a2c8b228d93336c35392890fb631843cb938a8d8b0cbc1ab81150caf4d8c3544557825e09141ab42918c6a1b12113c2d50521026e070865705b61f3a04ac09518ce060c66580950136155c11386c90ada319c0c1823a8d93319c0c18b228aaf02546338183073a337204dc09b0129089e1df832f1a5a429c10c90748137319c0c18c88812b026c6488227012a2b1465a822f0ab638fa04ac09501362cb2113c39d19dd026e364873d012a155c2b6809b0476025439e86c90aae2c8c04dc56d030624dc44592dd26f6089c08a876f0d0e06d40dc859503ba026c24b939307d524de0c1856d14be2c74353937b0fb61dbc3cb87b70a5a045421481b516020774447926b07dd155e1ce8cdd0d921cf404a839d03062d1c56e8cc3055e08bc2ab888f068631d43aa842927190abe56e8de9045e49cc15783428d932fe439e89370ada0254364888f17ca10a49ec46c995f22a2c1178c0f0c3e1b2249bc39d18211cf604a839d0e7a3292447d2890cf6)) (q (ReplayFast.packedGroup 6 0x477634e860e98cf10e4633507d816a41f2871c1d10329431e0dd81b702064cf2861c055027906ce0ea81b2a123093c871506da1323d0415590ce9d373a6c748906d1cc1421e8ee812489a710cc26950838862147c2a14f63810602141d44f338c4e178a793d0cd21c20aa479f4e779cee430c79382ad21053cae0438f629e473c8c8638f3305564242791cf23054e0ab47954f239e460aa4843523b8cfe1e3a415c1811055487e174829ea41f0ba414d51d98166487a8dfd0971e7e0ab487041d783ae05428d9c21905413f3e19783549ef707640ca4f63881600c2736ce7d1ef639b40af8f629d330c7c1684e7d9d3239f40b28fce9d3305640ad8e988c03138430051b185e60a8a8d7c5430cfe1a1c2909171042e45461c0915106f946ae292858f0b2212740c0821ca2cb05f42c84f1d8ce63c7433650e3a30e3f8c871515b8d3a3b2434450e382520d52858c381212b0434344508ba1c2425c15390cca103457c8099164a0ff11ac2428ec2a0b3178c34285c30b8a0d5c7f7c12900613f8e19883330061319e2188c669d930cdc7644fb980a247627cfc0b5016e194278ec4ed0a293b2619c80309a173a042a68ee099d73f8c2a690f498cf04cc62946dfa1623b248718fef0dbe416262bc4f90b65314e9d68357066200c260bcfb905452cfe8b88031025614fa58dc4fb22d1255687e90e107ce415a0bfcf9f02fd24de62984f918f5041608281070d1122b605b80c70415222e19c837c90e3082c0d9456b89f215aa435c093036d20fe95b80cb01264f2a415c5250b21209e27f8821182d15ae210856b22811fd604982cc89830eec94141a9a5ae21e4058c5230939008600085550fea0082011d3f1198500860008555004600840d48cde80430cd404a8183016246cc1d49481074a141401088ac870b15a44b040b183060ea4a4080b105324a3a18ac4c1062906a619a9247012a06a41e793d524d60bd41c240238002155404a92bb00021564011465d989e16f62b28cc48ab31564616855d8afa25aa2acc5650ad224f221bd443154615a44714041a356308c2b28c828047008c0208d10855f12e435c40b1812a07dc2de4041812a3cbc01180010aaa0abc05880951e5e1a2c02042af804600042608ca68047008c21b8b47182233ac15744c1879a25ac2ac893c886f51b40004023800224dc01185550cba0cbc04a855706aa0e5c00e43cd8ae6157461643159906257c15ac5671845008e000855500461a4ca2b4023926e000400ecca5134215cc6264013a55a34b2000c0130d1e007435c80010c66216418a8cde80030254009801d03fe1a3c35c8437079a008c5918cdf012a000415a868113cd10de28e84c0879b007404a80130d1e1ae41e6863303fe197404a857f062a34421e6c0950fea15fc43883cd086e33721e6c0950fea15fc1e68cdc8feb025439ec1ff0b710ad69ba81ff05691bee5ef8b5b028e248a21bc6872596060c21b46e996be24ac0a38bf08d93185430f8b3e803b004c42c801d0046222a000c00128b2209a00ec01d114a004a32ec5b90129155e0fb81ab260502c634380b10a7901062ab80408bb70a7417a82e90ce113d605a80b307c110de343936d23621652020c095260607dc32e401d8046004c34780950d72010400e84f5086e1a1c340833b0a7e3a8c35f829d0cc61bec1d34437812a1a3c27a93c7248e10dc1d283a30d92176c32486c10cfe14fc29e81ab073616fc94591890fe913d61e783d3278e1ba419e815709e91ba61e783d3086e055c9e384f587363fb45c38cc3028e268200ec041012a004c34786b90c6613d437486870a7e14f4965842d0986007437dc1ab0b7d1ba604a924724d60e8c1c2829905ea1afc33f853d259610b458d4385a82a0e122abc6fb035616e227ac0130d1e1ae4319804100460f3c1e984f50d0e0cec19e92cb04a2055c435839b0e7913d61e983d1012a491c1c28021290216e40d5853f0cfe1ab4438438590fe16da020c4f50d021b0427a86810aae0254009857f10e20e7c0208f0b18ae06d2020c4f507a60cec04a85570d023a8c14e80130d1e008c2bf8385073621c435c81310a7609440cb93c511721af41368081105620fc332822f008113d600980950aae15fc438924724d64b0c9359247002602542ab80230afe21c41e888990dd216ec1e88c57256e19fc34c86bb003e13d42a1886f8812116a374c0950afe21c493583d1113221bc2dd4041a0fe422c78e9081212a085402086e891331424288934290df0f449359247012a315c0d5920f256e1a6435d9481003e13d4017845a8aaf008c00980950afe0e141cd94710d1e1ae431985570d0e0cec96582510e7b2b745a38b87198651f44d0471389e248ea2abc09500261a3c35c86330afe008c1c2839b10e2491c2ab83a30c920ad40fe873d0656215a2abd26b248e025434786b90c660e141e8887f0e260ad40fe832b10ae21bc146855708a521be93091910a86006433f91af04d9215e145934905091c4e04a92470d1e1ae4319926b07a221fc2dd81fd0356481c19591a30519155e34c91ae856b49ac39e887f0b75008e009832f02660d541c980228183185c6854023865e004c0998355056a008c197813306ae02548d1817b248e16b42ab40238712025434786b9065e04cc1ab91a302f60d5421b9247072e09c406080230a3e) (ReplayFast.packedGroup 6 0xb5c72e8e5b0742087c1514f8d8a7616e23b9c2a905aa0c0a056d4b3032e34a4a5781dd0d1e16e429a853b24f2531c05686b92976130c06480c709d2163c088818f0056005c016810f087e0e8c317829c815b07742dc85a501a252cca578d290a7649e4a638109033e0f943b981c1015a399c7af80351cc7057ca6140ad81a201e47318e551cde397c27182d90159398e03181c101a201e42398fbd1ece3e34271815f05b2479a3b9ce631f3611cc7ce40ad80c607043c180ad0e2e1dcc0f8815f1cde53262a6859ca98f066c0cf94c59cae3dbe7b584731edd530e6d981f09f8307047e054c1887e00b409b54bb8d72130ca5d54bf872a1ad2694cd29297b14ec0ee85b8a9774a2c07a85169a5352cc49e819f033634a2a5cc0b3018e145aa5bc4e9110d52be0ee85ba9ed306346bbc017295d34a66948d7702be04246ba4f5ba96e04247b44e739eb639cc72f54b783ba3a6aa5ac38d08013c3603e807b1e1952ce0ee94b1a91e03bc2dd454b85ba152a5b4ca7501162da44a9814718b9421e07d9086a95f00b421f54ad805e00b4a565087837e05640cf803d210e07c2a56c33f0e6928c616a830693e328c446781e913e1075e6fe81d30369042608481d6980f011c09e49f981d6082a4c5c15502a602cc00b80769263262c603893103ca27e24c5d4ad1472078c4c554ad83d2079c46b480d8c4e4b9a2a5c80d0a9552ae9eb8282a95318ac16554a782424fda97cd2f90b1d49162608d2d248a0fe2a52c0d90e5a01c2a51c05704a152861cb824726fb4df41a953d9883a4f62a4fc61f22f9527634185909d4f3a9c2d94aa7954e23a42b688e28adf2aac564856f11e52a9e2bd8575154d526e0798670a9270f0c1ff5491864a4c84339866d0bd213b43288f9f05f20a1ca47c04b00ed52161c391c8a8fb0e1c948547b863e0ff2a3cc0571e5551de2f985ef22210a5614a8094a3eb074404180f323e951ce0e8818c8dd70174375417581fa06f40ba4f5b82ca057c7ad5471a15e0d7487e546d81b201c2a2bc67f25ad511e2c28e6ca88708ac143543f83060e92a1ac57b279550ce08e8f5ca82b119c8a253d182b6056474e539789c616829c9c62b063e19b29c4c68f0d1214dc1ab53818c5e11542f351f1813e47c2970c62d25c139660698e58a43b18bc9c4425b85ae096a003c05f000d0c7618d823f05190c3618e830d0195122e2459396a42b01548d2813889174874245850d8d261af417d8eaa8917122c5b3850516c6142c5c2921d0d261af432593810a1a2d7c75583ab09ee485453893878c623cba9c0c621238e2df431685c12762178c9389380908f090ca02450da43a122c5b3850d0a0a2124423938d1d554876489848b16ce2d8c5b8850b170a143428284f7243a21244238b870c4a50543f086d10cc20bf49c3938d07f94e1e5c38b8516c618945b894150fc21b442b38b5f270e45bc1a08a71073618c435c88618d1e161c706448ba7a2129427b8913243a2dc4a19851116c64e4c2b386391702117422688610d261ab48e3857f16da10848d3879b0f2a1dfc3d0848b0aa6057c0ad905d1eee0e5c8d290c290c3244c5b88b630ace48745c3886122ba457c8378587286a4ca4804815f02b2342c7d69439808e01daa1ac6fd16ed50ce9c98635170a2dc49e884a509ee244c5b18517286602d45c3864b0d2650d42bf8b6d234e1e7c3ab91c7072e522c574543592262e1431a8b6328662e1c34c86aca867189499fc65b267e50562b486a2a7272d8ca0a8b85272651343128b86a82b244c5b88b630ace4f4427b8849108e1444a268b8710c250542c386c30d7a4f0c1d5938d0cfe2e045af844d22ea1f6c3f087e50e9e1dfc3b783eb22d212340f1841d02ca277c1a2854302662ba29c9d44d0d7a1b0c34c8b810cea2e1427b8b8716e2244c2b486a30fc21b44330877f16c645a42118b7d27262d7c17f907914e14f4627684e90d7a19fc9e8541b8d32191435f5415a43a16e2a05d2990d85218630e93c517011f3643087cca7e318d432d5387970a2ba4348938722de45dc5385397a43a16ea21ec055087948764248847272e1af436081d505f64f3c90e8912a79f03cc90b521da43a2e1c2db857f16da15549f88b5f272e1af436082fb07560774424884728164adc9e789dea8174fc49cb86c103aa1af417d83d9016e13c4101887916ed48769cb86c127e20eac4898b5f03ba0fac3b587dd24394fc69cb93930d814f86100938ca72f1a645c08693170e4e5c5b886c316c618d43c553978d262e1c9cb8b5f16e21a645c081dd07564f8295cd2b90d494f8695c93e1239a2d8a1f6c2ff07d94f862b28b62a72f4e4c0fc82010d3219fc42488470d864af49cb800f27a3163c5bb53cb823a4dfa9cbc68107462d5a95ec63f25794e4e1df8b56a71b0f241e380caa70f3ed480b862d271a187431293871a094e367da8c4b0c3231149c3c5c1270d467e8cf8c23271715dc648536f9f2a3b1c0ad8feca17f024c85f47eba1c2425c79f87eb215d4dae040808709a14d9604180870b294d8e454940a90e3020c04080af017221c29b0c69d04d21e3a071c0e301494d0e2e184310bc14cbe8c881baa61f07fc96752d38bd2178c2e1843c9ce705940ac8e72a597098419b8228a5871a1433e837e90cf15a42be8866a5071c2c36c52738c061a22923c1ff0375))) (q (q (ReplayFast.packedGroup 6 0xc29aac6310129432607480a0a1271a1433e837ca1130bec9aa4c47988e43241559092988f0ab41549088836707640d947a385de199c19547378e6e311c3d18c50a3bf11cc7d44701865e0d5a0a5c14b23be1c02a6ac03b08f25352a74c46d29a9114607a8450a31f08548c74259a8da000c12c54e786ba0962939c3a5054517fe2ff86070d11485e2fe927288a30bbc90b4007800e1142a72c01b00ed49fe230927ea9c7199c28c54e1844a0a8aa6fc0db0dd5537630294db89e6117aa6cc1db02ad42560859094a9af01f416f86eca6671cd499954d581b601c2377c5f10ddd496617a84f1001e127401793ed05391f7e03e87dea337466c12e4127a4b20f9c0e08126a9a7024c0dd50b1a526032a3e0c69b079e1f027ebcfd71da611b48a04fd788c2119c7734fc786a647240298138991f15d42bd8c8e9f4718ac18d90b09e07114c1464effa0ae3a440b18fc6954f2a9c15582a71e052a9e77f82a91fad15be553856e94b321f44b248d991b229644d981211351296608e811f14b1236647188c50246236277dcfe71d813bd677a8fa29df33be47d784ab1df53be625684a71df1534671d8e250be637b2a67c057088512fe028868d0d1e12fa7f2c055027d12fe20584be9c4f3f941674def83b2044a6f2cde50bde17c47134de59bde17b46f251f380a23e6a7d9cb3308d6121469f400da3e6001c006845094270ea40ec83a293a34e5c34448cf919e284c09089d090fb3ecc43e89d8a99b119c83254cb821e0632a64c0ef28713eae08e8faaa98f03b4a4754c588da118476b5157803200bc2204ee99dd211cc8ab54bd864a0a32a5dc1331e1552de134828aa96713f42d954218ab614ba942c62d08664daa44ed377113936ae3178daaa09f4da404a501b810202149424fe5802a009c18d82509f070aac1548f829e1f3a7c4284ee3811612d2750d04f02be3f923f8c4730fe1365e3168d969c8f17c47714e45a0363ce20b4cf0f02d1390e7228ea11c860a9c7234ea185520aac750480b8d02202a9ccc0af002a01da978c53b08813ac68b588509d3f021404192f09c8b391474f82ad1d614b5631692d4a72f00bc016833ea5f718ac7974455886611549704495892a163a858c23f0595046608c8344966735245998e2e9ecf1a2c347869116963d9c654491181d64d2247bc46d08f242c2463c8f71222048c46352e59ec62142948c68b0d1e161a936c6b70ce542c68588e24966711b471246c98d922ccc30c8b369bf7036c06c8dfaa4cb060ca1e51e781c20c0a47fc57511fd225e1178896a163387c02b8f9aa10f11f470f44bf897e110a7e1c4c51f853ef6014845e9f3b1adc3364f9b8d1a1a3c8cb4f8d8d1a1a2c3478c99195218846134f77931a3dbe30c899093af286409089d6993f32646548613193d3db6320866c92d315d44b44f67824226927b2c1d124853d6e1c994649def07447a74e8d81260b42745c37d0702076c85881509d130f149554e87877e0fe2742c3e90c6a4e6273fc297075139be00c926c9cc703643804e5f845645fa718c5131c613976121862f0bc5396e07582049caf13ec3304db38d1a1ae4264862f26b934a602e805f00c639e251dc0db01ae412a071c61f1475011602280e293fb013c97d48cb80aa14f2423c62f108d1d2631685e8820f040c08385908e3b0e24948471b8a16132a38cc08505ea4f3a385c2e304b9001627280048def033c03845a38d82095224dc2f505450fc6275845c845b0e341348284841f4e3436041f3884617420bbc5b701e616e20bac57f0d5905a677b8f7703363daa0b0c2fb0c99049e0f7871d0e9103e60b0816902be3fb2056c4b7296d023e0158136811b00a421f403d806a0232008c1dd1f1a07742dc817701a252cc05685290b4a0f9484383f103ba16ec93c80111cfe39e40e184e303de1c5c3d281c30b4100460ee85bb24f214d40bb80d1015a16941f28109093600440de81ef0e321c2c0ba401181a252cc0848177011e0fc401e8089248e02b403c83e50b4a1a3c2948e8d1d123a1c74581c300c6101c0f7871b0e321bdc372808d054a03e40088127041e08b41a08e852946045e2ef86b881f3042407c811702a650f41c389c8811f0344a5980ad02ee00f429485a507ca421c1f881dd03e61c6c38c86f70dca049404780f9094a16ec93c85a302a2054c0ed94b9071a4b922d1c3e501a207cc38b87a51cfe39e40e1939687e316941f280d102ee00f40568165074336cc0f941f19f6e11b47d64177a95e05dc0de81c307e204247b6417781a252cc0568089248e05dc0f8803507ca16940f792650e3507c6737927913f6399c2a68e5502121bf44fe417781a252cc0449247015a0f942d28177021207c41f881ef07421c5c72a8e6f0f4a138ca6443a183e211cc08483a1119616760af8f66874311cc084927907423d9a0f8c10924f2399c7af80350ef905de1f280d1015a1694a5981f1037a07bc38c870b02ed07c693c94c4815b02b4a578d29297a49e40cd819f0b4a3dbc0cf810903e20fc60e181bf1ec907c60cf81f087433ef42a68fac83e3042493c83e503e250847af41f1806a034473140ada95e52f493c80d1296602b40cd819f07ca16947338e57021239540df8e6f09c615341d08f5b03e21c5c3d2859c874349e47338e6f09c6018c03c85a507e2397c2d182d305aa) (ReplayFast.packedGroup 6 0x2ba459e942d0fb61f843f187970f861ec42d885990b362c8c8b485b3034a297ca7d8b110f6e047c48441a58e1a18543298af1077e3d3c3618171031218d495e81a5227a17dc066808b04ae14028b4c3ed165a3f444e981e5121116c61f68b2d103e2d1c9e28b3d285a1f8c3d88fd113a616c4484481f903e1aba7e8c3ed16463f443158db29fa322445784db3812a2bc26c8c695280a09c49f24b019d560eac1f68b2d03d20fac578876b250e1d6c8e18ae890630fb459685631211207e3498b488f5718c4a00479fa6821a923cdc26926111e5634a85c1280a20c43c74781823e195a1f6c3ed16911786346907887db1e042f08b45106e20ec3ca8b470afe3aac286944d15fa2c441d58635163a0fb43d584ed0c961e6c580887f07a62bc23cdd1a70f361e7c368876f0cb6188459a8815108e2be46ab8a5e8f570fb43c08795168e2c74a2686350afe2c4457e85550bc22d1440f95070f562cf4580861b234e10843cd877f22d1207e1f687810f2a2d1c2bf8b111212143441b883b120a274c09d811f1b210fb63c08795168e15fc5888b1d289a18d475583ab12122bf4286868b0bc22d1441b883b09ee13ec2dd8b0103ba1eac9f0890515f2274c08f93730f3e1dbc1f6881e8f5717845a280b72a0e484459e844d0c3636cc59a84250bea1eac2e84db38c5a132c6d984ce8f2b2c743c0879509ee16ec48481dd0d4215542f08b4515fa161c27d918116021f643f187e50f421c143b78fd1277a2ba40a3816d08da154a7e8c68f15f21f4440fd17714bd1e563ca8ae90d361af431a8b1d121217845a291750fc21b447e84795963a1e042aa89090d4e1f643d081470aa61e0440f86351212051c2f08b450aaa1a9c3ec87510fc21b4422387950cb60eac35d861f1dfe0d7c59a825327c93f4680b865a903f17845a287810aaa1b0c9e18b3d230a1f643a88909103e2c723c0c5e10b6e13dc3c08af912122c743ca87cd877e2bc23cacb451d561b0c81b8b470c6a3bfc99f47818b6e13dc2f087810b6e16e40bb883710761efc3ca944d168d1e5641d883702ee16e42db87bf278617843ca8eff21b11efe27690888f2b42ec2dc4781968a3aac3619037168e18d477f87cc8bc32d242f08781278e2d1a3c0c5e116924f1459e8afd0c3a16dc58e83f10aca3f422f0cb49278a2cf48de8b0115fa1e54588857f163a2d1c3c087bf083a108c59a85e10cfa4cc43c547bf8f2a2c442bf8b4712122d2458e87bf15f245d43f0877f0f024f1459e8afd0c3a15548b484f70b7619cc0ee82fd24651e56484855516924f1459e91bd16022bf48e68b47163a469c22687950f42154c0a387fb15d1473629486a10b0d3e9621d8fa4a37b18a48e647bf96921e0441b883b0f7e216c35c85090a2219d410747bf8f02473457e93c5167a18749de8ae9257607e43df89090b6e15f458e83f102aa11348de52bb93a62c049e28b3d15fa20dc41d85bb0a1214449c6947b163a0fc452f80a7089a022c7a651cda5761efe94886b88f032d2457e8627166a188c3148b0108464f1459e93bb0f7e1e048e685b709ee2c742b29168a39b189c59a862916022bf49e28b3d27761ef43f0855523994bc68e585d08da7047c36994208beb185c2fa51558852047c9d44edd9dba45523f7c62f062e1fba873c1770a2e16da868d51122da0e8a7a1c43b088201442674ebfa1a23d0c15490e69d433a8475f4c7f80f2017406793fe984313b4a714959803649d20bfcc870aea25c2061c17f018630844ac856718fd3f5629d8fdc9e0301549784aa79faa2a9c780551d871204eaa8dc0f1041554660a38c62aa2f015429d91a5027954560c19480aa270a0ca88c2f704d9543e0ec83e08a970e5c7f64215842a152a1c3c3c5070d1f363e6865aa62708bc989550d86520ff2301c2690c06485c110833eaa170c8c20055098c9a199435c55078d32190c35e55058b1e064a767ced109523b3a7fccf071ff13f7602a923d08813f560448aa71faa0ab47ee5503882a115aa80c019005604e2a2dc0b528b52c3e015802f25424b54220495d825e04a4379490786a24cf2467c8cf12ba047c091890692bb257408e8b0ea9ff0394053523f81d64eda81bc6990d8140b691f86c09e2740b478982ab206d53f60db804d0369082605780b9041144f62b2913ca9f718aca005449a59209342f34c53849a314a8e4c103031d33de08181d1031d318e08e816b28920d12413c38b2391208620a845a8fef24c410390568e6f209c4108c6281831cdc3fb80c10c46187467b40c18fee0304680480989f62022060c5cd0fee0302a7cd2c90bc953de27e865a849704bc125529b8c56090494d54f5825e1c02a20c51f26c13db61898f6ca6df18ac18f8672a447179434283569ebb10d42a14f35a8fa014ca424f2d83c64f4a792c6a902d61c143f14e75847e1c721c3c32d28fa0e1c91183f88497092c3804a17805a006c09b49d5942e047c09089d4942f285c08e8b12988f311c506811d1611311e08f8121139901a6043806905f251020b3cc471e6a3c941538f2c82c74dbc0b18f5d02ce39d20b1c16302ba39821bfc67f0d0e0dfaa79c31f07f13b767eb84791db953c603c82d505521f3aa77c62b0c62145a77fcb3d0c322d123efc2dd0fbd03e607c8efe8bcf18bc2f354ed826a443c38054eb849604d41ab4ced99da)) (q (ReplayFast.packedGroup 6 0x1af2003d341172a0f3c125839b0df6092c5ca83d3079e0eac61885470aaa31349bd876f0eae0fa41f581dd0a92384400385810b7650640ab8da10c6e1534703919324ea148c2c7463795f627ec3c68c1e800f38440e180dd172a0f4c1e78c312682506437e92c502ae4c9c8c98da11be6381c31b82d509c62bec91380068c6f3844962854d2326381a2a4cb95108204548f183451b422b8c57d814711f5151e7078b9507a60f3c6188e11185a15242a38da11c0e4ca431b91930b2d1bee125934115ea2e541e78b5b07561bec08a83450fba1d3237dcb9507a60f3c0aa934104962bd45ef8b95079e30c449186fb103235d45ee885913d51f763a886fb06c1092e625824b283e3132125c3ab26822f84618893d172a3a7c3ee83e907d60bfc0f18a9113fe092c98447dd8ed61f748ba8c2c993b16b464e5017a276405a9adc1471b5d4d065ca933f186138b62c48e2ca67f279c33a867f077e40dc361820d0b1e1ae476c862924b14cc60a38d9aa657048498dcfc306894c262d6886925ae0a5c78450e3a1c606ea8c0c1d10356080a84ac42d0a79052e06c814a81ab153406a4fef8b5a04bc7f747bb8f764602767d09502a1392e7678e4aa577192c361479f8c6a1e7a2cdc5690b354ae60909412a56b4cc4a7b51cda39a0d5a94ec133239a4ad291dc13324764ad2941d23b06ad49fe0af81591a4d48fe1f183f8a4771a1c29f52338c961af2914d1eb0dae51b28fdc70726f547363438542a39718bca0051c5847e4ad28dec56903c6166a8dcc1330a8946ae04f863105a1461606b80d9246545a6a388feca2b304cc5cbc543168b1a1c1aa486b83f621aa3f9c7f31dd650548ac47f38fe62d147704b93a2d22e4c27e8b96a2d313e427f8ba4a033499c75542938c5a0a4a0cec11f2841066e34781050a72207a0ccc199033a066c7bc41999a9e066478c500d85e20b2a805cfb519fa4c6c68645a9810616a2803c68f03da38da006c6bd07c500260709006800f0034004800681ff01ec07f500781be4122800d1710a851386805900109c2401a805c4e309be40327fcc6891e13149429180309e0f3c1c7fc8f09095a402a1c2c38519813f2636085b90f7e16da4b6c57d0aca25b27e0c0b3016a0f7c3614fbf8b12517a0b9c173250601ba685cd0b1de1071e0e381c5037e072c80c41c79f7e06f40e38fc89f7f3f047df4c7f82b631fa1c2c55b070931ae278849c8eeb062c26cc5250225035626c877501a931560ec839f2995306660c8c55084a31aa396c0d90e5a4a72547c0b3018e1462534c3bf0745295600f92c4935f070c0e68fd291bf2a3c46f8a6914aa54644d748d393aa234c091890a9f073e0c6a74ad795ae2b843098ad080df00dc06b816500dd44f607a8518a2774d6461d8563128144e61fc93e108013f5e33984cf01ce3f5a827c6870a3e148461492b4a02f4d644b78c2f0af232da807c6810d0a182a7ebc4cf0466132a0f9c61703e53f461ea941a9f871d3c3ac4f2589fa1982786ce5923f61c92046c015011927ae4f5811d12451d663b488450eb1311e0ea902c94b302041644a1b8e660b2243ec87d14b2286c08e8b16962b030489049d7846a09040184957844217fc134833e9203311c4ab8123120105de0bb82030b71243648689d7023e047458a490d92c62354091890c9e073dfc9e88fd29dbb07648164ea79aee150a600c501180228cc0f189849d33261c49681e711a52846508858e9d131a0433d868729c13a0e08594d899ef043c0c947858c4a1e1262fc4ff09f6317a610c0c7019202f47ed8ec907b12d1e8b591b88f7f03cc3df43b5839e0ed2171c2e329cd2d1623594c48ee7034c3b94b3d8c4e5242484c02b121120ee341883a8043173401040018b9a000259ac0f518410196032923e89b3136493f4b2d8c624d9a3d1c0f50f452c769ba904e8e3718a438d4b11871a3a2251dc0d914752c0618f94a88def00d437b4afd8c563a6257cc1ab19ed2ba603c8f0c94bf03a47e1409b89ba026a4e9c0d32655242600b91aa9077148c91d47af878e1eba41cc0171d050076020801c906f10242098542906b464c93c84ce90633c0c145449181ca124240fc053238911a609b813b00aa4c0201ec2a900790ed617383b488c7207c7eb847108d2118c768481f903e20c423e84751db520c689c84831d99207e76e913a8f9b04c409586f28a0314040f281e913e514069ad892a87db10a42b693f8834b24242d88b451692207c3e68501168e0fb459681a515f215ec58e91750fc61ec49e28b3d0c2a2cd43138ea72465207e5a48af1034a2be42808b470f9a16c45a28b23003e4ae41d583210d811f360d28af907da1f3459645b18ca614045a39017163a14045a383ed165a15842808b470d461f8c3d883ed165a069457c85b10b661f360f489088f6f0bf427b86608f17518430991cb271d1c3631394008bef45dc04a450192122c745a481a516022be20d2cb49034a2d1c9148af0834b06942808eff0d32279c57845018bee2c741f68b2d0ac206945a286a30fc21b449f885008bef06945a285b187da2cb427f8afc8b37051c7924599828e403a280c7cd0d85095e19181fb080106965a481a5166a20349e28b3d163a18d457e91d10f162d1a0d2c1a510622c720d2cb49103e2d1c58e83ed165a3f444e98835107220dc41d93bd278a) (q (ReplayFast.packedGroup 6 0x51862c7849510b61264a06477b879e1dea26cc18109b1517e3228643019551660958030a21f1a3c887821a813b0ee41c6809ca89312540c4ce9f065e41d41c991a303123684a20c2012a1550b619790750726506e12291a31f9e50560818138a8270794a5953ff865e0e4c98553f9868a0692973c32525ce19c431487e89fef18a47fb53f1a976413a9eec13329764f729f0c09f036d4f76827853ea79f048c85153c1821220129dbc1e71aa7022c6a94c6383c6318a9d4cd7720014e3675581d90df94ade34789eb0aaa4ada9b9d4fb01294d062c490568ac707942b19518a673051c7f853338b461afa984d2f3260235dc2345131a8d205da88aca910a7d3f267e486bca207041c2344f3d83c61f42089c1131eba00c218cc30b0632032a79dc6c303aa0f7a06ad1111e82449488e8ff101aa4422728c0b7018e080a727c051263d12b689881ab1e9d0b161df82c5057e206c0d683a689570fd436044a7895612b425484a71e6d12b688184ad1e75392e7258e51094e12b472744ab9e7a44542559104a5874b0c36052ff90a2381a96ac5bb09724b12964cf7b0d81438e87181b8a5874b147bd52c1832a06da4e8c9d109394af63498174a56f04cc91d85450a7e015c9e0524b82663f3a3dbc7b724f5491608a866ea44f1a4c7e4944ca3ef517c962466fa62e19bc8d551f584c64f720d9d02d03661b028f1c289235e0a128dbc289298e0a128d7c0ed00ed075e99481d6a30f4e5ca8151858d06510247dc90515f6032c07481ba8fbb02e406280c703b207543ee8905098e06da464c8fb119145c6a808356901f0efc8b583fd101e07d46cd86c29db343a476c858ea2b745ac708c3231c2144ee05a8516a273080406545ad81ce029a0cdc5ad033540062d690008b5316b42d44ff98b5a3fe2784c5ad1e113f262d68fc8903f16b440f504f8b5a413a4ebc5ad13ad30862d68c208f9b16b43e647bf8b5a1efa78fc5ad1e3d314e2d68c52a16316b4a7c50918b5a5122587c5ad161d24162d689048de716b4379495d8b5a2572844c5ad2a1941662d691f6a02f16b49994ff58b5a51e27f1c5ad211133b62d68cec9fb716b48584f2b8b5a456a764c5ad259138462d6924a841f16b410747198b5a1c62649c5ad19250c362d6830c9c0f16b49c64df38b5a4f826d3c5ad279d36962d691f49b4316b49224d9b8b5a4af26bac5ad20b1319e2d68f2a989716b48d74c458b5a4242260c5ad09812cfe2d68b3e917316b445c4c438b5a3f8a61fc5ad18cd21fe2d6887e913316b444c4c398b5a3b2241fc5ad107d30a62d68c28984f16b47ed47418b5a1d0260fc5ad25a91bd62d686f497bf16b49db4bdd8b5a4ce25cac5ad1b4d0c3e2d6830e96b716b47fa4afb8b5a4ada57ac5ad25810ca62d6832895c716b48c340cb8b5a032a018c5ad00612a462d6917093f71a4494449eba7da000247dc123023e23ea4e7c4291265248e8bb8020816316440588592908716b49bb885b10861ae433485110a124e34910489186421af2421c5ad26ee19e433a9165117118de9bb8636904f04442c944518b5a216c22892028fbb16b406394b912091ef62d6809f262e49ec8f891f503711e3631a93c28e0f151c873867f25f11bae2d686992a0e083a31bc5ad0d26143475593cd0792083c43f92110b26216c08845d78aea0eb22a8c5870b7d14be8d593ab04320bce151849b05e61afa250c393062e08fc25043878d360e1a280c631013e0b3a250d39f051a0ebe9038400875b4bbc6e1438b8b5a083c1919138800f001c627424b81524e9c02685428447048c32b411b822a1c02003c0071d562e541e78b6307a6088c08d8c23000e30c4a0c8151185a24f4459944b028e30fc21d89cf1b49088e0038eab0496069408d8c23185a206449e400782363134020800704464f146224223800e313408d8c2318622e5435387db0f2e14b42978115044630fc313889113fe048c0d282470e01088e08a8b952436273c11586290e02224425081a4800f088c00390368447001c6188b950d821b0c33f86810b1e003c1d14171984e46dc621411b986205c45ca850102363134349838a8237140449e934117c221b4618817125e615545ca937b0d4e1c1c11187d90fba1e8434d945716c630b44ff814723860ebc0f1816b0aa2154c0b683ad0236138c8c286ea8a0324f46188b95187e14040d286370bae1a4c3c6811d10b227fa2ebcc3102e24bcc2aa85d68c6f30c40b892f30aaa15fc2ebcc4d0c6e1a9a280c93d186214740b88543083a4bcc2aa9341172a0cbc380822b0bae1ef43f086a7189a4bfc4139469284614046168b6302aa081c99847dd87162e5231bcc3f189a30c428e81710a86107497985550d1e2e543ed87b90ba2175c805822b27da1c04548945903490e2e2d6851d0a864db434790830872210c7ed80310d12062ca4e4171986205c42a48693022a2e541c594ed0f190e2e61881710a9218dc5ca94690d26045428e868f0df61a241c5812d0f1b4d045f0893d18724c6c0d2438ba682081c5ca8151026e24f461685011b36051c5b183cf07164b0a37dc33d065e04da31bcc3110b22e522a4c6930afe151a0b8c115186214749a08b950a924b5c2c8946902e205dc2aa8be1189a27fc49e81e3291915266188b9510b2162480b9341040e3714280c5011871151e2d693771f92) (ReplayFast.packedGroup 6 0x480c18b931d8c664d9a027c04f05824c72ab6c1470aa555ae1c98296948f054c90285210a7d1866016849c852f1a64a83838a81c7291c30c80e284530a5c11451f5a3ea2a42ab4c6450c15559e34c8546a68f1ccc9a35463a6f61d5c6bfca4d26f2267a523ca470c2a28fa585c11525d915b62b68d7f161515b62b694629aff15b46bf540ba8160ff2ab1c1e50b65557e276800ca83b227433f8de9152147d614b91f4a537014c2a245ab8c5616aa04cc09925353e8e18d862b283a3e8aaacc733050d50768b6823f2839555e3a7834303494036806828699cf0e6c41848bd992e339c45e8a3caaa3326c2ba8994aa8f33a4a8cc57b13291dd619e8774991f323ca8c5541864a54ce146828b08a60bdc1fc552d98aa07640a08354a11354ac12282372111068e3068dc7034554ae1a98359025e310a844cfef18860d520d1c58f0cfe068a0fdc0b5016602dc0fd83e32111543e0fc85baaa1b1bcc30754cb865e46549c4950f23454e261979195255a0e8a8b8c33122e146de3158fa3047e0c6c8b6944f05a13bfe0458efe9db715f49e54dc1863e203a60bc09925a5094e003861d0c4a094c60b8d049833108460c48c98cfa232260bc8b30c3a188c1298cf495c73db41364a11847a2a424b6c133210648ec29f852115c523fe8dd94cb25e5094e0038a110c4a25b476d950d1422189447f819b1b82305c2e08b852a561a6442c86a70fb21d444bd8cb1028e094c197824727124f72129c6a107362c9471f83630456094c8db844aaa5721646714c178c4a284447f8dc10962170460b86992a0e54ac66d40e781ce0f8c910552b81625314a90cc550d81543650886251db6343c9ecc69913cd4e0e44e95371a820f749b0c43106623ed276dca110c4a2f4a6e0ca110c46189467d47f18fe2370476684771db541fe83f8ec508e6442a965c39b25874f5c14651bb83161bf2508c8ff0e1a4f143118cfe91ff23fc6118a1111fe189465151a9a5421c04197948103563cae2c385b891ff23fc0034eff823e353a47fcf2b11fe091c47f85711dfd424e964817d20593cae00381a50ae2189450893829dff4f642254eb38276353a71ad1bb1f72491a60bc6251a1d284602088ff2642091c47f93c5264208aca9949598cd649e43064013818a0ef4009473b92b201da321c3e30bbb02d4133885686d707fc04a426b8de6182a0cdd5210d1a41e4a90836b2a821a6c44e952b04d6092411c8a910c861cec29f853d086217740cd473b86d6548438e8eff0472227412485551d66177c39d90008c870daca90826b047222741248a910e3a550434d868d0d42170413487ff26c23cac20c91a927ca1914321802d1c6a40042c49193142e2bec2dd92c313fa06da135d52b2a42550489783cf23ae424c13585c5259509aea90862d142255041b5826b225e0f3c1ea869b113a305a508d52106d6550489783cf0d3610e450850939d665482612c68d0bba54b21b5d5210e3a0daa60bcbbf0d7a3c2489a858e942317945df88c98d06284435e436baa820dac35085870d3622747e443d7a1263b3a1b5c36b04561a840f6954c86d71a840f695412a4255641d583c507aa0f3c1b5862f182e2324165436baa560dacaab95512ab21a84aa083c5079e0f5c1d581ed2abe5594aa188c985fa551a1b5d5512a4254ac77f8c252ab254341b583650d4255041e781ed177e559c26c88c92ac5559eaa8952b0d4207b408a9562aacb27e402281baaac74dfc77f5561816e0caaa86c6a103da5432a0ed41d050d557eaa28efeaabb144caadc7c5000d5566a9595512a4e5502aabc6a1022a07b4aaad37f0349536ea6d86bcaaa710bc0515551aa421c74a9095410d3609a4350954b003a112c115954caa9f09a4aa5844a809f013c02981baaa9b38fc0d2554b8b824f94204878eaa93081c7365547a6f61dbc1f48b8eaa8b0d04915937eaa870a341b48286aa4f1a6c9994c258c5a549a464c341119e187430c88c918494f561ea864127a93cae2188f2aaa6f091ca9b5541aa8218946275541aa56343aa9fcf090b1d1c76123871caa7b0c5c901553b849208e4018533da67a430c2f25539a5f21272a9bc89d0bca488ca9ac5c30b8a3ed2a99ce3f169109ae2e0869d113a112c21c843104d53cae2e084391e5554c672885ba98a73ed4629552f812a2f5a4c1c9f103c6079c4c1552d8a6a1a22a95c8b32a4154a607c897eaa4f22742f4842f183d53ce9c9936f0f7e53caa92c50f0a0e032aa36c325088909ae135878e99031a6c1eb86c092d351b44b48c80aa4700045eb552191fe001c311861d19e9547e78f8286aa3326042b6895aaa1b16147074a8b87722a2aa7cc0170149539e1e28bd6a9c707d40be93b2a9b308141fe54cb919604da7b4d2ed1ed21bf2a63d255070109ae1358f2aa98b1a3c28e86889e571a3c5488f2aa95319c49369216a91b148c292849d28e6164a92ac32d06d6054408083549f6b04d4a464f43a57e032a6b3c50901951c6e314850b1e861c6a65cc12d0de5232e465853e960f19c48c4828692cb015c92a48ff9f6a4f1467f8623189d23f647f88fd0ad22c1a47fc55b11fd05fe0bf855b0ad225922b0c561197215ec4b845618ac2359a887c51d221d52762759502a7074e0c4cf5491a70a269aa46c12d006151e6100838d06460ffaa38c3b907f551b62b4855b12b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa4ac0899e92d754d422a47ad956a25ac79e8cc087df094c65f8997181a078c92a8bcc851f563424589272296094c35187d90f420fbc1478be10beb2fc460684a38dd211342a9428f84a61a8c25187db0e721ee4a008629051e265c49e898f03e62532147c25303c63cb41d585f5051e1eb4003428fa53a2b3c5e38c6d045634b4045828f05651eb61298067243607cc20e822b23ea316a2fac25319ea1eb42e844a38fb61ee44ff8a45147a07cc4fd8a0687df249c8a5800717fa094c35187e50ede1f8436884a307de267c477916f0fa213dca5744a38fb21d443f087c317e224ac6068c09089a17d48e186350946304a1f7c1e307de46dc56787d119f546de848825300ce486c20e822b239a487c08a82ff0b362ad2848cd0505fe2b525fec2530d461f6450fc7a111a2291450f844d2ad9249e8a586a117fa18ac18d892704860b448db92ca93eb27d40f48a3497fb424449382432296094c3518bfd034945ae9e5891297fb094c9bf811517fa45ac22a9381083a43bca3187e10efe2c6c00350ef929a4f2c5035091924e090c2f449ed83d227b2629d3ad2122179c34294ea8bd34e8c3179343243a17a421c8c52924f1a8449390eea2d7291408e899697fb287c08e896a924f1a84129916b0916081c2c48c0120f5233646693ef124e2ff28b5c23f22d64a761298a3d131e302465d81e3178e495608d859aa2d708fc8a593ad02a6001c129916b0d45487e1298d05133e2934660806703c610748fac59b022a47328b5c7db0f7245ac4cb81f3165a25328b5d16b04a64d6a8b5c7db0f7232fc0f98b2d18b530fe3439586920b4ddc4824637877e4bfa067d33f0c6d00f6067803c91ef009c47b4c1f9d06307a127cc3f049d3da63408f68849f52ec127496da97625b2447c50b111d242601689089d07170caa9437386e63a0a642c51f19093f1e06994f09b430cb47e343a181ae0e82587ce9f1b41096e108825a91ef0064587425985ae0962172c48511ed00161728004a1234e8c8484c93a2d6324a622cc452a5527be129908d13dd46a61298b7d211a29c24f7c001150123364f788cd03d228ba8afc4fb22dd053612986a90fb61d3c0a682baa2970e04895c6a121df0e6cabb414da11a053451e42bb857626fa827d4070d453a26884911108c244726a0c1331a8252ec1c9904f056255ba4b3c3930b82091c4b38d4100aa4a021eed20502a60ccc1aa4189865e0f7434881888e3b0e4c9cf813527fe0c5c74482f10e3941861298c9116da257c0f4859a987f52ec61f43858c5a178a1c0c381165a0e12093d12b21de049c8304385870a38e245bc2530cae32221c2c381047e0e143808e9f026a1a4419793ad0de647d43448699108e22da167d14b22be119c77842a385a20b3c18582a2a34b1a1c1a695889d134c2c11f828327ae01dc9d080b51d11436e962849d018e42260a086fc9ed31a1ca9085908937126c3064edd80aa110a4a2c425084625121c2c3851c731a84129801d0b0e38e21c2c38109420e145eb4723818e3da238ec23f25864e821c2c3810d3239d476e8bbe87030e1412394050c5a17044b386a10e461c0402a8381234a04e48d4809487030e1412383810e4617044b38701280a1c7431693ad0266054c9d395728e472f5c1c0d5770d320e1412394050c5a17044b3869107020cbc38086890e6a14e421e43818d320e1412385c112ce173412986a1253a552c131827504f20e0400e858721b642ac87d8eef05aa0a9c01c872287034eb4218843910a200c20edc69d071209a41be838103b64952827d04f190a4222772c20501d603cca54828a8c87519419286429ad710942118b9c870b0e144fd93c5116f197400382530d4633fc3ed8d6b18ed16f690f828483131ae40c484950c650e162de8d0f1dca16f445b8bd3070a1a84a768cda870b0e14350858517a60254ac548b78b7a094c35287db0f7222da83ac237048a0d4488a48b78d321a4466d8bd319f622dc28e832f28de1a223cfc6a10aaa14fc00e45bd8f3e527c5eb80070b7a55fc1978e9f0d2256441c995750d7241d41aa86332346004c099812d2892063aac8c2530d461f943b78adf19fe268c60987d10002078c528549f8f3e1a849ac858917ae0254197959120ea08aca4f55919262081c6e2557f99fe0004abf546f8b8e17242e88fb528dd55ae28c84cc8f3f1e7c772c3931e1e1a84ab58589000e3b94707558f848a01541ac479f8f3e563c34c80070d421574a7682530d462fe47428abea9db1a64ab38587065e3a7ca7694c528321bca2aec5650ab9563e9ac80952b1b1a842c4958b840e30046e25589990a561a3cfc6990f3d3b7628e85911dba1b02742c7e50ede1f8436882ff1d0a48b23cfc25315022e3c17f879f0d79561e1988fb51eba310aac1c1ed2b054a7632482a1053e172494e55858b0a38e2ac1c5852241560617f88eea837506c8ca557f994e268c52886d3198955f6641814712bd55ee1e99036aaf316ec623cc470d81527ea4f8cfe99731a64aba83930d2241d41aa8689048a32e2abbc2531c2955d61c986870a42147c64e557384a635c46d78b6914a155a61038c011b952e260ff9247020606da114c2630451122e2458b88a9c702cca71529d8d3255a2508d5070161093e099929d0a86093c50855718726383a482d50727861914482556f8726) (ReplayFast.packedGroup 6 0x3eb47a6900922660b6463f4803900627cc24284771d8127ce7658479221127be9a48077026a0d624c7d07f131d277e79b8fe720a207ac81049d58a760576216815c937f144c4cf80af017a14624cfd5750a7a14fc216812d187e32724cbc54d22251ff634887fc931f3b2c88e846d22211ff674f832f1f9e1ff434285c70b9225ae7da835492cf4d44a264961a4ce1b02250c4a1220d24f630d898c925725bc65b81e51441249e89e91670801244e064920c8a67444c85a85f12251128676384672219008e29984a100461554a5f48d3894e306a250c53300260e4c44084a1224122066268d0d2016186c9c189671a0d12862c3938320161284433d3bd1a21128666189a1170e0f7499c401389420e548e3868106a6152c1aa9367294204b49f18bd70c663a7c8d18013031e3274424c4972589202683f8e8890074474762847f2209093697a853b04991ff629b86888a97152c1ca93e68a970e5435a839527c615fc250942d17ad14ce60885330aaa0e5c8c68c128a6727cc3fe94a112562f846078c090c42152c5f58425023e4bc429946e98d2a4ff22a5c57f26461ba4523854a8ffb1ff4a508c088ffb2f8460786212ad1151e34d85468f87219c40185650ff91ede640869b250e1af441384f1093a02c43d6c02d03191de62fc93c88e930be435f46f9937e048c55446dda11a2a02369c1150bf1128e20e84a28d8b18ac04280811c4e0b32187d01b061e3a3406540fd81fa0852337cec91e6517e620e92ec8af71a642aecf690d1109369d1824d18a64bac84184391885128e11584a282bb30fc1aa411b82ba046c2ae893c8ad30454851415d823615ec2ba85690aaa094c3508cb51906291c3528bbb0fb61d3c0ae8cc5226232ba0aec55527ba0e6c0d2834502ba3fc22fac1e51511179e0f189f48bb324242ec45d58862310a2e9c1531d351406098812b1d91052642382430c5e0522251c7b7235510f69c2891c87df091c79985c30c4e462c4fd843d0e010d2648e948b175d0bae46989d512c10496a6484671d95046e092912b02362db44898b710da6277c175824704a60fbc5ab42eb82362dc40928b6d12261b4c4ef91750fb6094c5be92ef16ce0bac0008b5685d7094c04f863125a21eb208dc12504a61a8c3ed879702360bac6418c2d06923ff462d4349884214b2175c2eb2256046c12986a30fc21b443ed8797024a0d24251893d234e3ff44a644a384a61a840a3858703a50fbe74f870129ea0454094877921610d26123825312be22045f58aa9175e1c0408a90610b3607740f18a15025253d47648f33194645bc27b85ba85d744ac08d862f26cd046e129912b07021a8c3ed87b9024a046c1758349127a265c4c7842500cd0d26350858704a60d240a381d28693094c65d917d04561b145dd42eb84a6325c4af8beb1906174c1158baf00021c0450a81152379046e895823f024a094c35187db0f2e0d241758c2d19761094299811b17750bae092834904a61a8c3ed879705d624f4831898e85d70494895838106921a842c382530d461f643ed8797033a051c17583ee86931a842c3825312be55f40e942eb847e094c1a4850105d640521a4c79704a6508408a8701178e4bbc5d14235a74618bc2f1868504690bae0a981552652499c085802b018a49ca15dd45b16b5093e175826c83a740540aa92051316074c7dd8eef02ca41ea11ad4031ae905360aa81d30b7504960928b630bce1a8409282bb073605348a582530d461f84368877f16be2dc40d28235049e29c41a488b317090d268b784ff0f59093e42484a3116610742198b8516362d9a11ac84904a61a8c3ed874f0f721a848d48b7d03e62d9c1278099063646ac1158235069217545489142849f093c58a45e7824a452c5c044a38c5e090c2f393812906170c09894588577053435093f1026614fc127c48b0b110496003914b094604940a6914b04a61a8c350824f0736069471f937f13de08ac08a85f5057622cc4c78cbb028e11343a442bb8fc21b4415d84550bf211343a4814711de25348af899e8bf32ad4660915f18b50aee3ec87510fc21b444c78cbb159e33ec0a3922d05760d8a2fac25319ea22cc22a90911a0a2024638424fa7e204cc2a1841d0bea093c0339429178d093e123824e8beb2f340008701048e33d2092c00722960494251c2530d461f643d085f485773fc4a3b9205106e116a092d4fb0249052616582d122da52aa092c14d032e452c12986a30fca1dbc3f086d10efe1f6c3a78529057606941a1834504560454021866f094617e42268749028e0524092894d133e1be427d86dd0cc2398c24647498fb21e842a945f9995e21645dd44a3979a216466b42bb8fc21dfc8a5825329764fc409991c5047e150c9cf8701049e10748d28bcd00ce31b465d8b1b19f50a3e2198748829b0a3c0a689df22d606920a6c4a3124e0a3c12986a30fb61d3c350839b034a0aec0a68e3f26fe4f2c115811508aa43bc0458d5f12f24e9c97644a3a296094c35187d907df287c4ff428f851e091c25183ef0bf22d7c12986a30fc61ec45b3891316c6078c62b87ad89162dea2fcc9df07df0a3c49383ef000d128e970928512d50fbe123914b04a61a8c3ec87a1143e0fbc2fc84a317e117e68a582530d461f641238a1f07de1f943b787a10fc21f0c38687ad089a17e42a9835d028e)) (q (ReplayFast.packedGroup 6 0xac4a428fcf06aa033c0da42b1873a0e3c00982b102ba0e74027839500d2160c09782c3069e4b6c90182ed07ba06bc3f693e307c61f7479743dd802605741ce804f072a01a42c1920325b60bb49ba81ff036e07641a9c87f0b750b0e1ca92db240607fca3e919506a63cbc06781b70ec616ea067c1d9266e033c98a4069a97627548ac404f80260e741ca8069009e5284161404fa40607fc1ac804f248d0b0e1ce838f002604bc1ce8069072a480c158869107ba1ae4161863287bb0e5496d920326ea07fc8ca8f2f263e06dc0ec931508a25132034c013073a0e540ae858300d245621cec39d02bb52fc158801307ba14dc1c9873d02ba10bc6cb8c4482bb0f742a08057002614dc1c98539297604cc0ae4541802614dc15883930e7a0d6409485411b2e307a2a0c3dd0726563c009923b0a6e14e6220800708121f1426193668a6f0f74009853912da14da216c513085914e69ee843a8a6f0074ab8442d86fa2502207c5e5244617142e18fee86fb30bc5b2837d0b310f76009873d002646e400e83dd002646e400e82b10726249c2758c5687bb001c1c3cc3f070e11dc23c8eee870f3b9c23f916286fb314460e84fd18750ac61c3801306fa0ac41ee839500d10ac600982b10b110df61c380131166103c099923b06fa14fa207c8b3070e27ec21d4387870e004c1ce839522b20f761588582873b004c2c38d410b110e1e1c3801307264d9c348873d000e200c94584eb0cc64b9c200438780260e4ca5f91590c21004e1c9801287034f44740437d8a3e015ca3f843e865b381ca054315927e24cc27e8938854316d43f84297a02211e47ff4013862a004c4f7832301d6100211ec1d507c50876a1e83b9042f04241bd41eb929e261c27d894883132f3485e4069a38e1ad4340853b06a9008e9ab912080270c5438e806906a60d647878331026a4d9c4b58013085a4d84a5e8632802701a4144831500d20d4c9b38359026a1a1438e8013051a0c942f282a080270c54009806906a61a1c29e833128fa0f9434885b508020fec94580232a2101a618a8013031201a478783252aea0a2c1ce81f9064a3d6c11b86912a220bdc14b8643065e2264a8892170ce101a60c483150d22521479a832d00d214e4a3f88b3087e3d6c192840f0d120ddc1454069a90a0c54096832d1e6a1a44034853d264619fc34181ea80d30624009871d290a1504447839d064a510410e81f90b6a0a2c338935100d21fc44694189862a062402b8f0f047a1c7478783150312015c10b899f26390876134837c842f14ec1aa8f0f188627549b384310c65062618a81890a7a3c3caba41eb870e3a2c10b8a91043a21cc9b187c3102d062638e8315172e04d40f58381048e08dc0c48a4526ce0a861ee8a2083130c5411b8013172e04d40f58f0f12d6091c1c08537069e1c7465c818905160c4455a919314424d9a0c4c23705420d3c137826708020fe40fc86ab07c6062457c42a1853a0a8405a80c501922c3a1eed19317f90e0618a81eb07ba004c2bf85b5080209bc123838107e2030494c888121650e061f280238702008a359c9a50c42264a0f5c315172e1c742a081eb048e1acc8c984cd26391ace1c387f1189d07ae38e8387062a004c5cb8541025a0f9434885b508020feca3882ed078654b40a8824704de0df41f88b5f03d621ca2a0d1ef2431004e18a869100260d4c8ca83590662214409a896b0a8251fc3e4853b0812001c3e2928b0d6610023e4c01306a60c54343853d185a16222a0c31500260d4c1988359026a4654428896b0a8214ec204842d2ab915060098b81062a0d4c343853c80270c5400987c90b1251fc1228237073a3d6c8cc81d50fd20814057896b18da0c54009839d1eb6075410280af2aea1f242c4947f23321fa41928541069e3b9422e8463000d1f2660780128d6746643f44013862a1acc5c0801326ae091c4df80c1168a3bbc003886f0f911ace5c086b326ae091c3598b8498db1024aad423d847a10c44b5471d8e3a0c525c0c0130b112d160038b45170125ae621896a929f13e427f894e968b4d6499d4541968a15024efc27d12221002250c4a1000d184600e8c568bdf17bc75485ed1d5d07ae0f5861127f63f9a0f5c61113be11fc0f54c57a6c6001a0f5c46720de40ac0f58f4c8ad731a463c8ca90ad633ca626d1ff27812ff63f88006862b0c545fe8c4d073a0e4c629d20706b131365fe8315072652f261fd149228212147694c2d872a4df260dc6bb0d3d304e02a844097fb0c545fe827f182324449674bfd87262ff411f8c11062a3d6c192942d05160bdc60986712ab618149a84c1383aa03cc10285090c6e032c1f180251b41304618a8587072a303e9ca838f2a8130361008d9a97fb0e7418a4be18932165a5e6d36929e517be2f78e46910344447f89129241644922a5d0df21ba119c75c431587260c542a585872242094c4404b85a01644825c0d1491dde4d8c23c83f122c52df6016801b02712dee940835896e302d4062820496db1a4474f832f1ff12d7e35c8b5790fe18ca55ac5c70c1a454c20d4aa989d644f21bec32d0d3a0df41e1832d0d3a531a10ec415043a540a544c037006a353a522c28b0fe754441fc47f18fe21fca51ed51307f122564549410902f205c2b38894944318cca4384cc943f09c43c749ff9a1632ca4f9c46d21ea) (ReplayFast.packedGroup 6 0x278620883971785277ea2285ad0d9a029c0548287016a275600c826c8aaf091c911870123c221442ab49cf92523712231cb7d242a116c23149bf86b24b124cfd18323ae1afa4cdc15303da511a4c3c5870e0d258e4b18a8c92df07b42c2859d1cda06b410580b505363c8c542496da1261642440cc6519aa2204646496393ee2fa44548d52862b39cc7b88e8f02b63f120f5c1eb0629255686d8bbe929f076436147359f063e021fbc73507ed05de87380c702ed25260cd9582842f085c1d24029805211049b5493383d224ca49fc6a912732f045c68e8514f524d68978c8106de0f5489a8826882310440cd89351c29106e29d85d5083524d60098389023524ce0f189b8925307a40f18a3686ab0d5445481e9146d07c60f88e70924f4bf49624917a90222548e448d38752284c8e448a9925e0d544fb4895818a0a7450948818852476c9c7487385fe36f242ac2ad14e9126e178849a8b930a0450d42298b9208a240bd16501951ff61588e4b02b63c1a296c52d19551fde064826c8927013c009839709251e2e23390088ec72a9c0ad8e42892f161c24b415d8b0e0572250c4a113491cc635c84b90b1d03b607688d4872714fc33f90a687030e4c1c08e708ad715ac2df91408e4716249ee471da6a20fc43354715a58a25fa367d34904fa1b3a312c935139e24ea30ec5bf0c4a187460c46cf8a2219ca359c04b2312519c03b46b182362f522eac3f12a6211722abc4390ba9141ea5c908886b340143918c3c809f004c348804f17ae4fb4a65832f232a0c4c05a823706b2141a09cd3771e12164207cc13921c5013e07c8bd7065e465411b8fcf009e184400986b10aae091c98586910236532ca8a80b501920d646888f2f08ba18cc2dd8923098625d43598ea105da141a359c3ab0d9e313c2a58d0315a60bfc605424d9d2209348284139814a02cc0ca40f98d62013c00986e902720cbc92591951f9e4c2c95892050aae046ca6580b5003a161c9a4800101f2264a09cc6e902711ac60278bd7065e4c2c04a46ab808a4cba34fd3d70b161f12321cee9090a404c76f46258c3a188c64a45c388ee001a2dfc5bf0b863262127c28d049e0a222e1c421084a31ba2dfc423084a3162208c01302350d560f281e318090c7630989a48273004c18e40ed9312079c497404f81da04e4027835901de16fc09c83590166004c03a84110b862dec12380ef016e161c37491c70d020d545be8f0108ba1d8a2e1c32f1f9e505498143db87b61aca250cb8b028e331a208c01301da15fc249413988221ad4076841117ae0cbc7e79195048a4c2c2bf81390206468a208cbd7065e3f3c8ca8245048e004c20885c302722df460981032606031c22b801d0941170e5eb9195046e0cbc98580130b862f5c7e7812d1d3e465411b832f08220914548853d1f6a102484a82470026556ca5c91f70c8510462c38bd7065e465411b930b002610442e1d4cb0626141e14585dd21a1104600385c317ae004c27a8fcf0a7604b419786910822141c40483a90d7207641f086430192363c96245c3800e2f5c19783a30a0f3f3c29d812d1d3e465411b8fb5065e4c2c00986910822202435c85070c864b1424c84b90e2a145a283c0c5299510467e7812d1d3e465411b8fb5065e4c2c009869108221054962869f0c0e190c355828a892f49d41614493823634421edc6250c46264218ec11b17b50936233905281db03b474f885481db004c076930b0d0209341ed8583049b03b4985823f0d0e0cbc340850706624e7c00982071f6a093440b909523ee1ac438e424d81da4e7c98583311f6a08fc343832f0d02141c18e853b092624849cf824d0a764c2c19780130666054c24b8b9a89274c2c11f8687065e1a04283831d0d0a124c1464497840e202420892c50f1503b624b80ed065e506a076c4970ffa03b41aa868100260f6e35887f681db004c1ed811b040e170c1ac80470e6203b494082730d6a07b44aa916916c11fde0f687f68b87004c2e147fd8b06125e009811b092e2f5c3fe86b51a211ff6009832f2996465405a89ef062608dc3fe90d10515125e0098bd7065e46547e794cb046e091c0968fb5018a190c962849710c718cca0047fd90c61ff23b1c7631735218e34a8588902f1a1c9b0853c8fdb046c4d047c981925582249c5131552124c89e478b8a72338c3108bca8b87481410385c28a0f1a441ac93d701da02d4283476397a22f2c30b8e888e3b00b40a985892a511aae06280b30655190e0c793028c234ca48fc83a48b8b260c49445c381f224822cec96f1312258c4c9899b12a21e2c4d2459995ba293c67e8ca522aa31d22a0c38f1a2114e6765905b02be3fc2249c493083514de0b38a8686b34d2403b804706b1141ea7082c8894f021c04084a710c5120e568862115c1120648b81e513c111460408087015e02f4ab5442f8fe20e743e243dd88762ff21cec53b24290e5683b846d20dd0e4e78181650b390e1e339866d0a1e141c17d925f1bde032a1a7c7c524de05760ae8387090e11ec2408ed085874d8c454942b11290a5e14b8e8085633be477a8fa082bb0e1c0ae847d08ea3baa0aeced709064512067c02d088101a683290b71dad013e4888c528027004c1c9804f13be0d62009c393009e004c09792072a1601da027c01302ba0e741ca804f00d2160c0ff920325b6))) (q (q (ReplayFast.packedGroup 6 0x1044a2a417782ee003c096832f2616506a0bbd41f001e04b47e7832f261646543e08611288a1044009831302ee10bc494820726ae4d02189c00f025a0cbc9859195048e3f3c12282371d3e25ac1898f0900261a4489886b91192106ca3485d50a7618cc003849906620f447a1889923222022198d3890c821b0a189c12d065e003c8ca82372616245c7e7430b8ff6013a096c00f025a013c3fd813885430d642c741718b7e05c211ac00f27c506a627886bc832710ec00381ed0b02144c2b54177840e1862096d41f0271043649588a9089a260a07cd501122d003e08680f902660d441cb84110d22003c11a93ed0259003e1c484930d22043435c8193001e05dca2b81a9252618ca0bbc00f0d2204340c980f902660e5c208817719fa075e00e89ea82ef10441cb810d01f204cc007811519c2220466c861319a9003e0c9810d01f204cc1c4849307de27eca2b886910f2003c35e413988222f5207cc10d01f208fc1ab87010712124c1cb841100260a845e140f9821a004c07c813902ee0cbca114177821a03e400983890272075c785839708220c2c11b8247048a09fc1a58f0909b245940bb8557115a082c079845d07b90c2e08680f900260e2409c81d71e16124c1cb841106ae1a1c340833122ca05dc6fe830b2aca0c4c94981352a3d0c4e2ce858503da39b4a8d896e86170e5c09c810d06ae05dc2c281ed071203e434391650d0a004c0eb8f0b08223ccc207891f0a260df4437869f0f8a27e40dd413981f204341c48493002604e438082a106ad04e608680f90712124c41586910d723c2c1cb8237048e091413f827b02723c24319817d0b1e2bd47fa867125da0c2a150c82b0d0e1a044b640f9821a03e404a89e082ef0e5c39140f9821a0e2424983971e1603e4197870124d6091c13f827b02ee0a841858af50ce10c2e2c3800708760fc416142a181f21c04123931c83334fd442e4177821a03e438082470d221ae41cb84110c664adc67e40f9821a3c2c1cb8177046e091c122827f258e03e401693a90886001c2c38497069d05de08683890926004c1ab868106664b2462381b4821b0e241cb8411021a0c2c150920502ee0c4c1a6823f0d2218bc72e85e9231619f402a91fc832710441cb8bd482ef27ec150834d021a0c2c11f838909260e5c0098177130e51a49bb92c50dfa371c00381990b765324a0684e9005e0c64868828682ef0e24249830b047e004c0c985bb0a0e45c45be8177281a0c82189c0c10b124d5c18984a12029118e2088cdc8627001c289858926ae31a48b1412d8b0e04b2150c10d047e0e2424983571ed20a82185c3891f450a861cb810d047e1c042088bc282ef0bcc2e48135050e0c2c99983d9018e48ca09ac26d2a221d22096c0c1000e10ec00e85bf229104361c48397002604b40bb810d06a20d3409a82a122e22df48688edd112a5204a0a8047050e0c4c1938c73230219a42c28007092e118a334c3a3113216ea150c9fb026a04341a68351072e05dc096838900260a842cccfbf258910be1038a8d13ee2d842cc8be88543500428e8591258a175400381990b765324334940d050e00bc8684199a8b63694903842e80cb234c7288af9074a2e540328286826b0e24086920506a210441cb8177025a277c249801313c204d45be81991dba0a8209ac51d258a500486d840b026a0a861038bc9054218664a8892e85432e9c10382a1151a27dc5b0859997e622a40459488854327a44948a8501163c6c78a85cf1e2104d60c985910b760504331894e821b05dc096838900260e5c20884930d2204341978701189a08dc13f827b112a04d41508775085a081c2abc99b134110b62c391308543468c0c791730b961a244be82a103da1614aa442a18542161c00e8e6c8543468ca2d8e510b524ab428883a3183619c209ac32f0e02468c11b8895048a3a7c09a81c9989a3a7c97689ef08164b1209ad3a9031d0436208839702ee0e244ef8013021a04d43f641999e56064e728948d0162163c30c9472821b10441cb891f08220e5c1c4810d26521bf466e410d802610441c48397021a277c0c9827f292a081c5c88929174e06644f44193872e064a0cccac10116353c720815b1df9064e2c49282821b05dc1c4819302a604347534193802610441c4839702ee26fc5c889df0aae08dc122827f000e07241c0889d200217546bb8193033107261c48177002604b44df8411072e2e442ab827f000e277c7288c3d08ba0a840e4842d19a90a86150854483930d2c13d827f046e0e24249839708221a44003808d1aee41d480b81930b6a19c40f890810d7627fc30081c902b627cc808455782ee0e2424989df072e10440098357239a1a0467b85d5000e311c2cc81998aae078c0b4846b08e638f48c4819920391666a5883808aaf292430b8a40885b185c5e74177916604b60968389072e10444ef89a108220e5c0098cdd02ee07b42c28207139e258a0bbc38909260e5c4c34135826a293c0f18598826b2a344fb8be91dfe2fb2096c6910f9610441cb8557026a04b41c4920506a2277c0098a211d3e42c429d886f02ee081c9ab851312c610b44a88a1b125241aa510c411072e155ca9b843121b633724a8c8f312a223549db898892c7081c4b14a1b9252372a2abc6910aae1f2a4dfc9bf25d927ee208839719b927be38087751851) (ReplayFast.packedGroup 6 0x1a841f78119130e2efa1fbc36f225e16ec1ea929687df01941ee8c810d36010431388b9002a4b4a1eecbd707ba229402043dd97ae0104032800f0bc20cd496e8cde808322cc02080650f6e2efc08cc3cf2a4d010632e8c77001e0194020825306b61aa43ec87a10fc21b443bf87db0e9e06946628a511a12313c687844d02324f2c27d848d0aa6153c71f8661039a052a020cbd7260e337c020843926da46ec3374397a4563652020c04104a6003c03283970f6e2944653878113450e5e45b8b2321ae32221a5c6830a02150a17ec73d26b104ce17e935905fa0e5c2aa834b02650e5e02082fc87173dec1acd4f906b10e260ff93b285fb0bf403283538d3a553a17ec35300ca0e2c1a9825307120bf435187e10da231dc0038e571a1d0e2e1e2869b10260c942d14389864a0d4a1bec34d25d9085e19a83b92632192410b435983fe2e24960435380ca0d4c1c694e707f10d4e1dc92248693233c32b8ca082f7443488c8ec708da30d2073c1f9227101962f0817b01ce019404a8bbe82f701940bd80e7001e094c6d986a1292e428a0bdc253001e039c03280950d4a1f6c3a7834915e1039e073855500ca1cf408d40e78d1a41e41ac825300ca1a8c07383530fb61d3c96f811b02f62efa1acc00f06a62c8a0bdc1ff036a0efc40d817b22b6089442d435381ce019408d82530d461f6c0078353022a1d3c9fc4353919207fc2dd92471f721792073ccdf06a6094c35180e70fb50d5e00781a481cf019408d81ff0e9e003c0d2835725be1474a71854301ce491a1abd2df10810d4e66f800f00ca046c1a98bd681cf4d7405a80e686a702540ff85d8869f07e4606434d942e436a032c11b00ca18bc81487ef108e0c5c9a3433194a24f2c4d1406580ca003c129832fa1820692032c11b00ca4c1c3139321167a0c947b6940904da013a032c00f00ca1554129832f069a0cc49f5434d8aaa337c1a5c51d25f24c0445192c4865f019419793eb0aaa003c1298331a5e615a4481432f80ca155438381339862159465740658266343c032813318ee003c12986a914a21f6c66f87870e9e2d2456f8cf1068a13f408a85f91dc504ce099811b19b6091676c8bd2826704cc08d8c611db22e8a099c0650d42144c00384fb1c5901960998d0f0266046c122806519b50916099811b001e094c34c844b27b2541c4cf954b274e21441c582750d52059c3ed874f048904ce1298133065e1a8c3f086d119be14742c8833118ed0cce0d28a0726f22532198d36d089610e421893a7083a094c00387bb09f618d43c28661088e0bf430682630c9200c40b3818b15010cbe099825319be31dc197841d25da04540079554865f1a8c3f0877f1a12001c58d8cc48267046c346832f02664f645df432f8236003c03285b1061f289c9bf810d823a25e2032c0650a3a4cfc2c8818d258a04340158017005a30f4a0684f1016e16ec361807707e60fd451e430b945a2ca4667943512fd0bce27685b68533238408e8a56848f2bfc9e58946848b29844e0937911e108fe35187db0f2e0eb45048c5d2736254a11bc09323d908d62fd8bfc845321fc1ea86c0844b13b436141dba73a03520ebc0f71b350726315830e8273089417941338a3a23242bd412f9402283c3c694f6825b2e745d88bab090252ca094c9191742278ca098bc0824f1c143ae410d80ca050207cc3c90319019606280c707924aea007c00f00420cbc0ed8493283e003c249869900420cbc74f869100ca03e44ae812f24d60434a1f81831ff20f4411b8229251e2842086c6910042003c2498699065e019474f80f912ba1a2409481330822004c1fb85270e5e043411f884723e2049c9e28192824f211c152926b032e1a642d29507063230cc0658afb019a024c0db82c9264e161c00e8171024d043601080950d220084197800f0d321cbc017926b1d3e4f1435c8c33025a091c086412d80420cbc007869918661a4435c8e9f278a49ac225810da90218cc0d7887f099903e600984110926019423180f9240a04b207cc00f29da0082032c00f09261a640108fcf189a118c0108701048a08dc74f800f16da171c4f74021801e1ba409c400f80421a5c0074021801e0e5c9f18492801f104409c800f1a220e2473a87c0801f003c3489289001e2cb409c806503ae1044007802119f90196032869122ee003a032c065082203e40098139065e16140f681c9061503e62498065002604e4197810d085a03e2086c4110272003c7e78c4d19ba1c0412282371d3e27bc78492d880cb004c20881d700ca04e4197800f021a08d40e4c611025b081c4d08cc3170e3004998406582720cbc74f800f00ca08dc0968fb51092245a096c1391f9e072423140658d22124c09c800f0d72004c380800700ca44c428e892725aa14ec398812c80cb1c04249800f065e3a7c00988d3122e45b414c806506620f4c1a94331900a472406392ba8617004c10384111f9e1c0413f827b189a39b447988d5125e26944c481e710e508d674f8701190a150c2908c2883af3ff4007412da40e1fc2086c86f0182081c003858926ae04b4086915c804716240114125a22244240928e88825b16249ab907a809f1acc143400f801e013c1858235009f1044007812d065e4c2c8ca8247009e492c34886b919fa075c31943138a1a192a0bbc98f000d013e0078177009e)) (q (ReplayFast.packedGroup 6 0x4bc50193cb130904be0ce8331278a0fbc04589850d521f6c97786a90fc21b449e593c926fe28d409786d314450fbe198819d01164f1421b433181160cc49bf8985023a28ca0abc19d02ae019a198c0670116003c1f7819d02af2c440ab406784a6019a14cc22f25ee2192033c19d001e0d5c0338481066245f411789b10532428a198c3ed22fa08bc19893cb27b2236a198d17d045e26cc85186a7066204543bc406786ae1204247806722fa4e1411788e0891f0fb4033d17d045e123c9e588e311da428c0338115083a4bb4473448f936626f48518067022a107497689b689030d5c045917d045e26e49e588e8886f003c1f7c5b1165d091e35187e10fc61b443d883ef1396091c76c8aea87df0fbc21b890b11f253dc1df9390886f0794a598af31db22c921f7c9cd1db227220cec08b00ca06746748a432a3201940078b3b27962652185c981145e4f2c595419d81161584129808b07de067400786a926fe4f2408a841d25da0c2a210c51b29650fbe0078b4887bb2cc458b83ed16090676129819c87ab252c4ad842112750eb64a286248117022c1c6819b1c290d3e192822c8117094c0454331936e4f2c473430f921e2c5c2eb8b04848b42341f7408b848a1554007806501160c3c98485b10d4a1f6c3a7897926f2289a187c08b001e43042d8408b848a1554007808b061e336c2408bd2861f022c122800f05d6428c589857512150916007808b00ca091435187db0e9e0b4c2d88331178e4cfc18742d3932228fc9bc8b36848b022c169800f0d4609149e485b1083a428c585830e848b1a8c3ed874f069e0694122830e869f0d3c198c3310b610d3e4d38b4d26f2294a169c00f00ca0b4c40e937f0cae2c32169c08b001e1aa43ed874f05a655142d842d385d60d1458983ad160508fe21b8969211a23f20cec065001e05fc35187db0e9e0f5411f83dc81cf01dca47804725d9022e129832501160674315936915fa4dbc9c993d70a22142431e80cb01ce0ef4806419d81160b4c31c819d00ca003c32e86a30fb61d3c24984a681cf3ac407383fc85a70c94250867105a62f5c1de848e85a70c94250867110020ff40fc82d281170c940458b0115fa45b4a27408b8116149c1a785518c7e0efc42886371be64afa1a7c3251d620d3c1fe454f85ae274a293c08b064a128633885110a1218dc36142f18a7e232ca60853c833b094c192800f033a18ac9b48b0115fa53ec35c93d7027619e43cf936f050e38dc28885090b6a0bc4260947a833b149c9e2819c87bb21f41a28b16833b019400784a100ca04ec43e819d08763e147d383ef045e0f74582452780ca1a84045933f26ee003c293834f05423caa293d33f0d7a1b0c21e867f079206342c78141005a35dc97685872a7114862918be0804300844ab450781063d0a089cc850225140600786028437003c10d44fd87ca260a07fc1c501fd13de3459006895f065c4804157960245b4192955915f9022e03284af02ae003c4ef84f70116551a27bc9c514ca2b2ca1a88f48117022c8a344d9a2064bca0abc4af0aaa055c19289df05e6493c0b38ade895f019435187db0e9e003c25389df095e022e0458d708927124c257c8f5138a4de45324493a6262ca21a4c7b909264c4c1a44493960a2d0c0f9800682af055c66f434995b2124c54a41578692003c03286a102ae155498481ec82af0d240ab8325001e12bc37e8a5503b2003c1be83e305ee2c1a257c6a10b16003c09d887d1f75124e0f98aa086930d2466f448f88220c94288850917ba13040b3882c87ab0f5464d434982ae1a841a481d903aa1bf479543498cba055c00780650d420d241f9848f095e295424944af801e0a842c38e0e891f16d4890434982ae003c1a483bb0b76144444c90590d0e31542ca434980ca1a8415080070aa2019427b8349091e209a0abc15719bd022e989808a894f2654521937916750b4e0aa8201064a3ac41f285090b6a032c169865d1ea642ac80a90fb16d21f9a0abc157018a0c941fe81d1168e0744063948d0b21055e0328157001e128652a82a08903147447f4157864a12040ab94d886931a8c3ed819d069212bc1f793131609055e19283fd02ae19c4284948d104e164424bc7ad2819055e192848107fa029c35086710b6a50640ab801d21f63d4c85588552029124e350848d8b0e16da240c32529360ff2231c1bb02063dea190c64b0b4613c4190443da86e1af2111c571044510be4f28bad176e156c111442d99e20fb4653434da6ea518440b42a18a3a0d34150837c8837409c0db440fa11a103a208c80129fe16ea207cacb15420fb455643ef91ea2a842eb8aac833b326c4ca8a432aa21a8c3ed8797033a32f21eec423000d022e4ec808b16090f56521822316750e2e1c484c107150d4e9cb872e86530ca426083f882672024253406580ca0d4c020411998ce54fa020c133239604cc9f48041026618bc03283dd116604649508c17054504ce1ea86a126ae01041f783d5012a22cc09986a100ca0f7434d82530d52103c8d08938881f025434d8bbf086210e49b68c3912123b24a6243ef87aa0104007809515e210f45d743d587ba019434d83d50aaa1f0c7e443d587de01941ee869b008217841298133116604641ea893e87ef1af494b85ba87ab4db428e836f225e0fdc2c783d509e22bea1f7c3dd00ca) (q (ReplayFast.packedGroup 6 0x17ac34e8269054642bc08082a5062e438416b830e82030e341f2835b0536433412f92130e8e1dcc870827d212e4484155819b0765034e2c493571cb64b3c58a409d871a4d5c2c493d71e7e0cbc58a8653064a4384069809c80df0e3c9ab8589071a3b1c0378b150ca60c9487080d9013a0f0c200858926ae4664102845d01e605ec26c813b10fa3e5204ed0e107ca0d6c87e83ff05b22dc48cc8307223e1d0c3b083b50ca2448a037c38d0d3a09a404e82a3065e01bc86682b7235901be19783c3071a09a48578ec707ca0d6c8ea921323d61d1c36b83b120ae01bc7ca8101070611a4a9443b1a486081407290e10ee63cfa197c38d04d242bc34e82a3013a17ac1f2835b21fa1e6c197870b02120c5c907872b20460ec486644a19f263e3c2308f9086270c4ca26449591923da47fc437f9b3e0dfc2a14493a5fa116c209858e891f09a434e8325069e52dc42b82a300ea0942240c643210105869de85c10ffe09a48ee84f302c20c44326416184d217043ff91dd09e605841fc443785564312217c93d127510b663384ce884f353c7c182ad1f0d10861c181ba881f285c41b43efa77a1fec5458bda87db07b42c581711f490f8e50b845a87bb285c64243b3959223cc0f289c287274ef467293bd24ca2f6a1c5c3b92556085a1bed20325b6095c18883c3032a055a19bd1850d3a0a8c134839306fa14f408091510062102440541018672040419b437d802e232c343915086bf2d2c3098b4086b33fdc21d87f08693464c41a84d0866f09a4a2e433380a60942114cc810d3608a2198c1f929250cbe134869d07fe1e6c4458d9e863f2a44178430fa3360c0a185d365092a032a17ec08514b10a8e015833704c2454214ac09f262e0a540db4247823608fe007805f84a6017a113c2750c1505fe33f9460813347941fd405f8132017c3d5812f01321a3c02f8923048d037626681b10a850266097805f01ba0264318840513ce18c4202852f095618c404f9317036e040c151409982fe1ae404c82270d42161471b417f825e017c04c85cd26aa08fc0bf42c789e61b0a14ac10321850376097805f01320b1c06e81f50c62027c18b9029275608ac16986a50fb61e5c0d293a5022a0bf414a87bd083a467c8bd852c85fb06949d290d5175d0b4e9b7871927250376097805f058e027c31880dc8547431c09e801905450b1e04c952f025d091e36e81a4844f1a842b7908d0ad9026602f8099025e4dd40ff885b279a1bac282832c813304bc02f8099013e18c40ff80dda18e40a204cc099000e15c458b908d15590266a91812e80bf017c097855505f9017e02f812f01320c5c06e822728022e8c40d82c503ba2d9c4a68c5b0b36318408a92e8844f04bc02f81a501ba089c1df824718c1089e5ce93851229037635487db0f72037204cc6a90fb60694989812f0132089c989809514ed089e53586a90fb21d441138a9711c22a648e183ab24420c8c18881951535089e54c888911c1026604c85cd00be069443186a90fb64bbc9898a79267e2a92073c4fb000d03769dd800680bf089c2b08c770132089c35487e30f621f643a887e10da21f6c3c380e7054a0f946878cf10b5e52cc79292a729ee139c0e182db01ba0c0c8e9874300be0184426876107660d7a123c977287d091616390c6844f04bc39e85550d461f6c3dc80070ba2108c63b41fba76a329a0d1d2350c8e06d2073c0990b9a18cca0080e6832b14741a6415787120d640ca40e7848a0c3a04cc5cd02ae04bc04c832501ce203c3508599177d05fe35187db034a4c4c54041578d4204bc04c80e7064a203c00381ed0b16173421d8d6b2291039e0978325013248842a884a0813304bc04c80e726e62f5a073c09929f604bc07380010aaa1cf2073c099025e0c94910937503f6244c1c481d907160f8c07382f70cba1a8c3ed94432aad026604c842d18ed026609785cd02ae0c7c910843b02fe02644f583bd077619ec44c936e813304bc18f922103fe169404c85cd0d8a065c00381fb00ee4dbc9c9925f27da36b46e48e1f1a92109c3be419d8c563c720abc19d025e0c949ba922102fe00040fd8913071207641c580cb05f60bdc0d18156833b103c1ee4157869205fc6e1412f84a6038e007812f065e1a3c8bb80e2825f04bc0d2908d2146045402d85f9157d04be2e681a5211a08fc37c904e825b084c113412980a649a409b410d9cde528a071c2531cbe019e007806501c6019c0cd8129025a428c08e899512ea1a6c0cd80e300ca4a1c045810c825b2cec9438aee8253290c94389e4821b10bc57740e3801e038c033819b00b610740d290a3022a4bb40868a2681c70694033819b2181022e347851d11921572033c11b00ca019c045819d01c6003c61b93d9025d038e032808b033a019c61b800f025a0c2c09486c901c64f2c7bb4129825e0efc35387e10da24dec3ab82d3048e055c094842082af28149e5894a825f2bbc48d93cb13c904b60078253178e0694851881d14aa3342094d2a51e49019e033808b26b1019e129800f00ce1aa43ed874f0665019e1ab819d00ce04a49e2812f062e370c34c874f0d460cc43f086d1256a2f4a094c00f0d521f6c3a78333025e0fb40ce806702ae0d5c18b800f01161ee43a785d10d4610743f187b1066204b41be812886630efc1fe8d7f03ba1082097c08b07de) (ReplayFast.packedGroup 6 0x25e31886790cea164435e86c103b20bec185887f012e3b542dd80f105990d7e29d90c283c307840ef87e6867f06fc103809507b10ce61af8b38866f14d422043358ec60cc62138734811f006404742838d42066c11f839a842b352c01794dc81f70a0c07d847308d63a5a07dd069090a3a52021c0fb0086085202fcb8b00be2dfa197c3351ec60c7e0078010829703ec0a5430f83fe488499281b685bf170434a8a1e85bb078c7d542b78732062214dc5c1070a0192057c67f0d5a19fc0ba88ad015e147c34386830d1e14d43c795030c120be433f8175115a1a1c3479503040e06e40e88da713f22ff2057c67f02ea02e4057820a8527541c6408fd101950a261b2839a85070e5474e426585ae50ba12fc1bb036e040c603424b93e213f40f28bfe849327d40f285e71805090604a829e810f1f342a140818102021c2674125824a119423f8e94843308640078250843b464c1f8886f0995085e8c384568403094c35241cf816a02cc1ec41c5873e0cfa0dfc1d51d5506f620a94da82f751cc2c84161a93a16ea092d05d08e63a4a08bc61702cd0426333944c81ff1cbca0640d9915a1fa2067c017019d035e547902c81ab22b48b340d3816a4a32068cf791d2e056c7e6409d88ba116c05b94e480c33ce472484671e6d014e4a1899d089a25c2020c7fb0b124d5c7074023a36616f2008c38d00c24ef4029838f004601040088587003a383a020c627167a0c94367828a80230e34011805301ae066c9de8161008202749eb934912223d0405b80ef20b611740088e89189d02761c6806101ae066c029821d004617840b08041216609241ad828b1d964d3c86791d523d61b5c7fe837d08223d0437b809d18960f8c092409d8d1a045a020c68d24ba0102011c0d703360e341c7802280c3014c030827304ee09a41c7838d27ae36ac10b8649013a161c00e91212116066c542409d871e034c433406180c20e3c1c6809d0b0e04ec9de873d1292150204ec053071e1a341c680d70336008c2f08217013a49741be409d871a014c1c7826901ae066c01185e1042e1cfc9de806104ca034c137809d0e1a0342069c28f00810276765805d219e0f941ad833121ca0e0c0a080d905aa3fc481281c501fe027436a853880c30e3c1c680610b0e00747ca80d5071a034a06ac38f07262432030c26904c2014c1c680d52106116c2f080d703360404124826f1522400461c82930a7e30941bc83772406092c030410188aa010206bd3bd0a8103561c7838d0b124d5c97993bd19ca034e0cd9120813b4394574939d249a3d02037c2d50fcd018687f90e51d9644448928f411fe23e5c16c84e3039e31fa029d3bd013a0e34029806f00c24c44247826907860f04069945d0cf62d7c2dd40d3871a014c030931104d202741e18151002e20e48f1406180a609a404e806f071a08041fa885680a702741dc83c300de0e3c1c6835b00a64c4403093d7296a0c94191827d018201dc82d8f410032005c02391ad02a23e5c836929f1fe1018606983b907860e341ad828b064a384406084d521660a24765905b00c24d3c06b90cf00fa475416e92130dda06fc0de8ff102124092069c38d01a609dc20040d387720e341ba85a5296a0f94192826f0182416c7658ff10a72426406b8039037e530a029c09d00de0e3410083f510ae02741fa806f040207fc1dc838f071a014c9eb8911240e01dc0258017003651cc22d80d30a8a007458a91bf220e4d7c4478afd0dfd034e1dc837507ea0e342da80d303360fbc06040d3a1ca42647a082ad01a9014e037809d07860f0410080cb071a0e3c0ff83f504c2014c069850905e619c2069cb15003a0a3406982410f560c7a029c09d07720dd41bb837104c20fd4037820103fe0f0c1e0838f071a161c2da92911042040494493ed29fe0a848eb828d131e19c408682510e26076c029819b183a1ff44a0410181820a34892898f1fe24444115854d185645fc617409d80de02742dc806f071a07e4080869d04d21e6c4458150820301bc0fc809d071a4aac1c79225064a030470986b906220c945ab85b681b700ac00b825081a72c5400e828d04a2528c94d409d813a0e341fd40d189aa1174327911109ca44a204ec38f0b0e1a3c0379479071a07e42da80d1013a1a7413483d70f350346903807724c2005c1bf409d80de07e41c692ab071e48941928e110182135487f9125039e03441c5809c81a30dec144883902a10276765805d223a036c39f826f219e426403e82df29ae00e436d94e929be4444437880280df0e3c1c6858926ae01bc0cb809d07860ee40688b150bd61a7413482a301a604049eb842128ba0ce40dd8337180d04061c69057020242bc763840101ae0c5c9078e11219a13543ef4101837e06f47f681092045034e1c690af07720f041f2835b07ea438416b825d24261d1c06993d712221faa069d0af21c20b5c763828301b20c0c152934d18823c9a068c3c30782065c1c683e5064a4b3c12b90e10196034476393d712223cfc84b8afd0fce034c16a90cc81a313548708653077238341f280d1219a4fb4069c3b923ad034606c805d032e0d6c03e879105aa28c485787450e860dd437287831fda00f40e28f3f035a408a04ec38d065e519458a406f871e4d5c2c4838d07ca0d6c03793d71e7e02741e083c30772396c82b80d101a6))))) (q (q (q (ReplayFast.packedGroup 6 0x161a0a0c19b067205040b18d0682ef23cc53181211555058e090831c8283066c64f40f9801a025e6408005040603c494389351fee1eda00bc7fb001b4ddc0068097002e489c2a49117289a3aac4b385b51fc62e5400380eb06b1005e00280970236003c683801703aa050435e80f90cfe163c00f92fd07b20bdc1cd94771bbd050600b81d5001e001404b93770c7e0bec6cd8b9501d6339a07cc1d5001e001408d86bd0cfe19d42c78591003e4bf4994932726960f64064839b02224fb41858ebf1571005e007809726ee1b0436180170cfe18fc320858f0b222bec00f9473005a3fdc24e4097812e03e4360867f000a16440e88eab0406060c35840f9812e1b0433f858f25fa3aac007800501e603ac055c39b02ed025e0a080ab016a02dc0758313012d02ae0ea800526ee03e47f182fb09e202ac1ec40f983aa03e417b86bd0cfe513400780050b1e4bf41cd811b0782341a07cc6bd0cfe1644002937701f2032a0a0c00526ee03c400b934b03aa2e540a086bd28ae080a0a0c1d5000a13c4055c8790405005e07886c10d8619fc177858f09e2005a006c8b3000a00342c9858f03a219fc81683e30d7a060c728864a801b0034a2680050d861af433f85910236341c97e800f073603e405580eb0b520bdc1e040ab800a003436186bd0cfe1644a26800f0736046c99480ab0b6a36940b183d1123d04460d682ba8157003400286bd0cfe164407c80ab11464bb207cc0c91ca2060c79d40ab801a5134246400d916613c4006864a812f003c0028ce6802f4ddc2d48fe3255d003605a83e30cfe16442868005018a00340c18202801b1ac4002d377267e003400281ff03f237cc4138eab0d8219fc33a8591032251cc016849d002e16dc2c384bd0a85005e006800503fe4cfc0fc882726ee37cc360867f0b2251cc016849d0cea0aba002c00d267e16ec0028017087a1b0c1e48637279a044200bc0050b76003499f801701664f3408880b0802f00142dd85b9001a4cfc9bb8637041e3aac33f858f0b22005c0628141015a150c2c34017801a4ddc3758017012e22cc3254097801e001499f82a126ee003410784970b71005ea28864a800b16ec00292210d821b0c17780f50699001642181970b7616e40068097277a4cfc1f293770b4a0f2431b83c711f603349e680f501de03a40099203246a545c00b80ab289a4f0c35e8f2b092619d4294849d053e2d7c01784032a2217340c681c502fa03e403886d90e4210ac8a6913f000a42e20e2c2531a0e2e6430d8bd8831b063412985ef1a0d06367788ee11d7a3bcc7298eb71d5a26bc2718079231d05f607c817d07421df43c5806882fb533483740f9806a00ec7a440ab802e003431b8013279a23249de933f0d7602ac7958523298902ae2dd800d0c6e03a40db80170b1a004c9e688c910564ef4345854907861a2400c81c4802f16ec00686370b7203d490192c50732161a006c097277a4cfc06480b7018e005c2dd84e90a0a0894276800d104d005ea8380c701924ef499f81ff104e13c40d486c30cfe05ec1f983f5002e46444184097a77a4cfc9bb85e109f602ac07c8097252a163c0be80c709d2541c27884ef093248440c685bb0d8600ac00b83f309220fd48d89511087e076c1e0817f84a6341a0bec0ab26ee025c19640ab89f6178415293bd267e0f949bb85a5032e1cf40ff884310b605f425a83c710fe004c003817f11f60c3470394c926520334a8b82450d261a6424b892701820b3c4d780ab03de0c06837906508ce3a72055c71f0e2e1d2c3d2859f0b4233ac0558302848b09142c7937710b613ec0be84b5078e4cfc9de817f11f60c04009887f119220ac4e886b70d1e0dd2291d397093909169bb885b09f605f425a83c7267e4ef40bf88fb061a0c04009884303fe20ac33c867f0a3a085c122813d07ee0b2400c849a82ff05fcaaf4097a67e025c8bb432da67e13ec07c858f093a00b40c694730166543c375832c81f319fc29280f90d8113ee2c88593087a148c8bc8c6a896b4884112830c83e713ec0f98423275e12d2293c4f12589147e25280668a3748240d245198b821a542d8890b1e6650c4aa58271272913f692b926707f9125e34985868223125c08844e79d2a056473c44e59f623ebc2428e6886e71b041b9868889b3046c66e44d1801e0e6a222d307088a462414640bb817602f432844ab818e02cc06285a90dcd00a600a936d0051129e3148fd6891f18a424786b90d22007a247c6291c9a1ae2213c1ed1f2910660ea8b711cb620c21a5c41908664a141a54421921a3aca0abc2ef2a11047e08f811d15c900360068157069b19fc1a64415a7ae097a1c2cffd070906be0f3884527a501360268103035e04da208c02f0036094219cc6c906710ffe34a93b1280a471c6c8805724dd0fbe0ea8e5a87d32bec1f1c6bd07af0bec36043c3827a06ea1e0cddf28ee14ca1dcc46b000d0ed6023800f026d0ece2398006863b0c747b78992863b185418e43b188f2001a1cfc485000d0e5e007813a872b366435c43938d1617da1c5c19b21190e161218064841706fc10543838c16183c2798eba86ff0fa43b6865e86fb3a0ca9d8c1e86f71a542c340c3801e04ec0618583072d09261248e988497092c2e2437981de14621bbc38d26210dd6814923d13ad0c2e89389971fe50b3640e82471219) (ReplayFast.packedGroup 6 0x3ad20a4c031184e39fa076d2070a8501be1aa80ec808309dc020867104f20fe4139806f28fa0f14008822d017501060a4806f02da07fc13c804082db05240b6827907f105b69cc80eb05ee07546b383ee829301bc918840080df09e4112806f04ee100407583f905ee07540c48149113a032c9e2850923320dac48941498ce218ec9cc80ca80df08940fc827704f2003c139930d00de099c111844b0a8a052439e82cd1f2a3e3c7cb847b000d05262a2844b261a05242a2930d0f7a09049eb81ed1e4605b41074223809608a20a4c2cd084d01be11281f904ee09e40078273261a098c0a48045046a065c39e822307f206e4992824507ca08fc0328c8f21c2425c79f806f2199088e7858222848b01140f68f95237e05da11ac23504e60894a02826303f209e4007930d048a0b3444e8222848b361435c423584e609dc13c800f03f208941318149080203ac319948f0895052611a824505fa088c39e823502924c341298192848b052417e930d0e66019c1fc84010592088c07581d517be46c41668e5b1d0e3e2c1798f990caa344a11ac14905fa4c347cb823504460b3211ad30d0e7a088cac14225844a0064114c27704f24644200422584ee09e43f9420f82ee083a111c54500964452107c56f1f2907e613b8279075d05b61299582824f051c0b6812706c507c605a923683df15e427f9562823f231c08f89dd0242271a0efc41b0591076e261851283a3116c22e802f0fed07362078456838b2e5436041c38c2e001a0d9c27b0ce106a6128838d0545064618e89990ebe26320c6c1bf13f105ee0bd88c511ba079c474417b926617d44d641799f963a4c0ad8f7482c3015c10d4111822206b4728414585fe1d4a09bd211093904b60cd86a4824b0e4402040918b82024208cc125060104460e88110820f103419b40ff818e03fa012c025070d0086303802082034ddc08c40ff8192557a07cc03924520992066c22b022a0a6c08040bf8afe4c32058c223192102ae2899010812f056c80840918d2a552c2f2408ba88a16b414340618b6a035201ec29702b63edc23c8fa6802f522c006c7550f3a1dda002c03d000a024434792c5097a4bb2002c00d000a1a64045801700c1001601e800d0d324ddca8383e9108224140028097015608a425d81b28157003401e93c30c8a40dca8393770162076447d4097801a005cab392c50b0d00f6083800f001a559c9e1803d06be02ac05f8f69026e04ec023868f0a3a025c11a40bf815600f400b800d2ace241404b851d0b0d02ae01e8107001e003434c8005258a164c09d81832125025e007800d2786191481b8699000a4ddc2c881d9205a21fc96b817a807b00f4048c017001a01862c39566807b00349e1864519024ddc943809110fe1edc0cb800711920a4c07480ef2ace16d405580cd06b6005c00790370d3217ac002868f0a3a4b1429d94c506e653848c9828906e209346ef854b00c21b7c16b8079038609743eb872709c61b94761803d21950246007800d0b7624140c886fd0275005e3fd800d2a0e4ddc34c868b2ace03fc1f48f692a064f0c3228097019603ac5ad90370f7e077405585490aaa001400b93e3001e024446480b10d12183c993858d04e20b2407c88d91a9e237c0f884e5153e12a48ef8e6a8123003400293c5278615249bb95070c8a025c06580ab01fe1a641f490370f7e2d6c0758f690d16540c00b95792032003c6f49419019a1694252917706fa0a7400387f1090249f49a2803312ca485c04888ef02ce0cc440e862105d5024619a88d91a9e07c404886e30e121dc43d280bf0b1a04b40e6859f028a15340bc8f6a825b3d842428e54817f180427285a1017e07347af40ff801a541c9e18645012e4ddc2dd887f0162232434590370d3200149f180ff1056060c849836506d2058430740ff801a4f8c04b868b26ee1a649e186450b7621fc4648ecf2a0e02c406580e901de02ac0668549206e4f140028f690f6e1a2407f8161264e003c1cb883b1bd209c424a82c900b22d7c20e818d01f223640968519282e238a096cd29062a04b424581471546505c52d412d9eaa3d647ab84e103be04b20c6c2c901f223144d489b3103226d207cd22b066102ae07880f50b75025e006868b206e4f140df85bb03b252e41578592801b4ddc00685bb01f202ac3498eab0a1a06342888fdb03b2025a0c6c0ab001a16ec07c8312815700342dd80ab0b72161c96280ad25d905f630d800681f313a42768890815700342dd80ab28a2141407c867f0cea1cc207cc3e3246502ae055800d0b7605f435e84ed01f202c20bec5bb0cfe163c007817b942e503207cc00d0d820f8c07c40ab801a16eca648005015619fc33a94570b1e45942748731080a12740be8fc102f622cc28b417d801a16ec33f858f09d245949bb86bb15ea44ec190417b801e00143618fc107be0bb417b94ef08220a1a0b1cd491c4a119c70f40ab801a16ec35e84ed07c61b0405580f983b2141c1fb40ab801a16ec35e84ed07c60fdc04bd451016100369bb800d012e06ac2c885930cfe06a41f44097801a041c00280970156311c33f817a81570034007810708d203e433f858f25fa003404b8017001e041c1da80050b6a02aa07cc00d001e00141f186bd1ca204ec52a864a802f15241cb400d802e00342a3836f0d364ddc07c83e90a4e)) (q (ReplayFast.packedGroup 6 0x16241784193a3320efc10786c0817747440118f4f032602546e080ba83273bdc1df86c3041a1c6417a93d923a2008c007919902762434325946d07d902ee0d68dab0325025e2c484ac80cb025c7754023801e008c05d806504561564aa640bb9ffa008e9de8022813f118c0db4023847e33449de809f047e2f1c00283bf0046025410686c305ea4ab4033848f1db1008e1df86c3077e0c5c1fe821921d200149ec92d7041a008c8cc82d30c95027e129809f0d4202ec0029584813f027c130c28f00c9027e130809f2601098635080050b1109761af85d280230e64008424da2fe128c02d424584f2024211ad2930196366c33682ed0d7d07061df8c9281bf070426e80df076e1d9411a42418c5a134a11ec19b241101e603c8502813701e404d423580f21bc2116c0790f9d08a65c98bc4844b3a6c4d0415b801e06940ad8abf000e526405593c519ad088e44b81a483cb088c0f281e317e9088e49281e712e5056e97d80aa828b445c28a412583c6287206bccdf01ae25ec0078b25278e15fc65888191915035e3fd8b7919be003c4bd8b250156334c3498ccd01aa2fec995875919161d3c1a283431962258408a822b028e115411140d5a3a2337a055c0ab19120d5c0038425257225e2055c007024a02ac06a822512e613fc31093871c6103561ab80ab000e04943108cdf11ce03540a2892481ab337c34989e7123102ae1ab8cdf27c60e64112839104520494003862119be1a4c06a8cad17de02ac0ad931a81ab001c1128391024a188411680ab028e2dda055c00709fe337c3498961202202ac06a80d71fa60e4c0f289ec845b001c112822d19be0e443498961024a18845fa8b73028e318c51180ab07262f12055cc5f015508b62b38579195908a61c8822519be04940038621073208a40c69019045a372c6d7814716e607a45ae422d8d16001c6568bef09fe07a43ea907705fe144c8bb8aae84530e641128007024a188466f90191d0208b40a38cad04522fba116cb7316ba08a627f81e91dd6035474e4225a57a337a092c21f0afe049466f821f12f632c42bf8b792032003c5928ccd0ac628a40a38bc10726088e28987371b51087e9e38cde84333bdc40d4215816a02dc41f420f8d0229a43d78699077e4aea100c2a9055a42120fcc1f905560ab46f841f99b9e0aa46e841e1920e1a3c40f41d58f1200b494883668353241c1a8946a834f24340cd82cc83430684988838f272a4aac18b93d7034e544410f82730591069e075885683430e3c9ca83172a65066615e821883132f6400981a503122164670418997b20d040ff8ce1030620ac2af413382e2362a05dc00503d9027e2ef940080ff1eac09d809f218d01f608c800680f713240db81bb02060d7a03cc0bb0fb61e1c03e807b10ee01fc03c886d084612ca03dc8bf00f6229c002889a80f701ec129813300fa003c0d2908d1052062441192a30ab24aa20c4c07b04a601f4099917f0456436492290a280fb22bc34680bb0fb61ce4099807900fa062495988750d71062645988b4826701ec100885f00f604cc11f81890bc222ba0c4c07b047e1f6c39c807900fa22bc41482b304563ff4032413390be0cbc42740bb840201ee0cc80bb0ff2003c41781330312066405d87f9001e20bc03c8133023a01ec0d3419990220d5c099807b00f2078c08e81a103131c3c8da93788267208c099889f0266214c099818910961dec46141898266214c099889f017604cc1ad807b030613446d8412782423242086c3a707a2032a05dc10d002602ea086c8c3021a001444f410d821a003c4428833100e2064093887a821b0434099c00f01771a2c05d41278e225002086c8c3021a4744429800f21d2224c09392d71049049e41e807b00f21c44a0091c1110504368e888aa81771c4435c40638522196a020c00f034a01041c5823e8083046c0cd908d06ad008e1dd8b7107f9004619280111d0e4b3ca3283bd00460104a3681890ce202541028e5b1f3e0a2c14682630c0a528c024c809000d0106a3283bd07764b3c0798205163a4dcc45983292a4a160c21d84eb261a07b4883910d000e11948904023802251941de94410046142444e8328804700441928671288251941de83bb1516215c10a8023273201dc19480190c7609b2011c3250ce23fdc0c49441116651941de8a8b2a820a3431d810d02660ca2008c0110082018c0c4802300920d3a031d46d231250c2024c0490d3a06a2011c011278a0c942ee802280830044192828b296e099c9e28023880208f41fc401183120c94011828d2a820a2c13093bd0022005405d880d04a1004601180112a81008e0c4802300c60c949eb819918224f5c0c4802300c60c941f28445050a0104093825319fa185c5cc4127a1ca3d04867939d0ee61d143729099024e2b4472c872914c62a4c2528197023a108c7cb839d221106666838253273a29fa093d0991cb21ca40cb851e80c70c9432987fb272a1ad48e882b70aaa5504011806d013a4f5c4c5819903aa051c7f88fe11fd23f7c78282d500c607e42f8844f1bbe049c7e3827303c23f620fcc2a915a907565dc809d00462aec9eb939d1c8a17b42f88ebf1bbe3e7c17c89d500ed066604e8b5516a64f5c0118b6314e2113472240238c92008a068c19901a105ce268820720b601bc09788cc82db41147c4901f02e6) (q (ReplayFast.packedGroup 6 0x341c0b8825509da0f5c32541719bca534209fc0f300ae3e6c09f868d0d1e1a441298e251c52352426f8407087650ec25284c5082235bc152841f0f8d05961388d1c82c70a0c4b440f3800e058c68e800701e63524149828f09d608ac33b867504e20594305845c82cb1a2c347869103aa36b42c585b51b92057c28d89a081e705c42758d1d000e11fc23d81651a8e07540038d1d0d1a1a2c347869107b6162c2da80f3120e06a409d807f020608dc28b41719a3a001c346868b0d1e34f470f829302ca38740ea8da307b6162c0af85b51b7d059634686770cea1a2c06082710c1504fe346868f081612dc22140fd8d161a3c07e8179000e05c40b2813f09e649c414f8d3c82f304fc0b28789003646ba0b2c16502e204fc07e868d0cee19d4345860f01820c6c33381791a7e388413e81e7041d05e609f868d0d1605c4060866701fa001c23581791a89059607e816482e303f411d413f81fa04fc0b2c27704ea34e20aec8f7049d04fe09f868d0d161adc0b2828102ba1c740608e1282bb04fc0ae80070d1a1a2c0b880c11bca0c6c6838623159905c610c816582ca03f41298d4882cb04fc07e868b0d6e341c0b2821d035d04fe33b86750c1604fc298416581fa1a34345868f02c904fe35b80fd0d1a1a2c347827704de35246988253027e0d240b2c43b02e234f209fc25301fa1a3434591f31a7a173c67e40fd8cee19d435b8165047a087407e8227000e09b423e820481fb001c136847f02ca1adc8c9823d069247cc2659275005a19e414891f1113a13ac18c867b0572284ca8282c105121a3c00d8691027e100c10e85eb0c0a37b41ca8db501fa37e2148c1650d6e464c11e834923e6132c044829684db059435b823d069247cc8c984cb01121a343458e1f052e0c6c805423d8d1a1a3c21d8290840b1a2c4304165800e1a2c34781651c4a11c411e41658d1e001c345848708e6161c711415d800e1a3433b86750d1e1a44152815d082209f4a1d826f0f1e116c0b1415d854a05940ae820504da49e414b8d3d000e1a2c3478d49053f11ec14dc5871a8d0a5e136927905210a4e24390868523001c345868f003a161c147ce1d08fe38da144c03b00723752136c205000e09b47dc816382c60a1614284db1a7d0a1623284731a7909b66b78d6508e63492102c2770502081433a86770c1e1a343458e130182199c6f2817e840b03d439d415d840a05740bcc2811c110576102816502f2001c0ae8d4504cb38842398e2e840b05940bc82a5000e079c7d9815d800e1a2c34791f302b9079e35b804503ce464c8f984ca83cf0a047028281000e11ac7094179800e1a3434786b71ad205e46b1843b0692133c6b2840b08da11040258d2482f3001c23b8d6e82cb059404482a5000e1a3434786b7040a09940bc820f069210ec136827303ce34f2139c47f08ee3512136c68d0d1e1adc04482a502ca08141328179041e0d2421d80070d160a04701847b08ee161c715420f800e1a3434786b71c4211dc2428e19041e34fa0bcc0070d1a19dc33a868b0d1e09b40bc8e1908fe11ec69f8e2304ee160430780c1111e1872132c20504ca3894136c2e9284a49d2132c2050112001c346868b0d1e1adc7178e25069210ec70f8475047b161c71b4205800e0814239846702f2387a102c2050477352410cc2811c25081604480070d1a1a3c35b846508d6081470d8d45041f10ec06788f7009610b2102c00708de119422380890d1a19dc33a868b0d1e1a4407a81791a7a375470e82770b0250e42da860f1bc6362c0dd8dbf0be2067c363417985d21a3c47b829c82cb0224003868d0cee19d4345868f0d6e059421d80cf069205e4102847311ee083c13b804b0c1e319c0608253099e341c3338de4841f34d41558d3082cb022400386b702ca083c1a4817908ca0812107c68d0d161a3c0b88253040b37741558df882f3375c1558df682cb37541558df481e7059423f80f282cb05e469e81651b1507be7178d49000e2ccc22c84791c3d079e2428e1a835f34cc69f85f31a9903ce695927f1a5d00062ac8000819b482406690a280c74de49f981ee80b7018c079825300b602ee212800680c7018c50a8023040a2fac6488253017615640d740f380c6081400780f3117a0692079c0f3025a1f8c3d88063040a008c459820f19222fac6518a1503ce308c8cf9240841f22cc031820f149a003c031820f0b624e14468420f84a6003c9e781a4816306940588a2e839308f40d2406381e6018c1c2820e80c7081410781c904321dec1e7812d0fc21b443ed819b000e08ec0318cda849b15c49c5406381764ed40318c908477083c0e482190ef63342031c4ff00c508665e38219025a1f84368819b049a2f4a10cc19b178e016c5d7842917450726640820f001e1b149ea80bb0432072405b8fda8433083c00786c5250e4f5405d91e9063618ac3fa8fda841f081404a820f00832a040208bc6841f008c102812d012a1f84368819b11662f4c5c78a81178a3bb4003420581e64a1c0028bbe81771a6c07980bb000a08ea05dc69b017603ce011811a817702ec349869b170d02ee3498cef0d260d5c11d80f30176064c50c94571765064e2b189a081e71a4c05d83571032268205dc6931985025e04b91d1000a008c66e4097a3a202ec04b80bb1dee474410280f30326279c007867f28da) (ReplayFast.packedGroup 6 0xe00e803500061a3433b86750d164a440198e370182182c13c8e0c806700cc01ac05d000e00e468e800301fa1a34345868f0d6e1a4413f93d7082a0b444868035084235f46c182ad04f201341ca804f0905017601c8d1d000603f4345868f0d6e1a44075827f240e01dc9eb801900960b440268177189205e2026c6b701fa0b44346868b072a35f46c18d8b1a9e173c1568ad08073347401c81dd1a461a3c02d800300da1a343488283009a326c4ca8b3b024247ec0b7404d8d1a1a3c3488162807300e434780030d22105201cc0390d1e016c001868d0d22001c126804d089238ac02e85a71c3a32440d2804b019e11047f2802f1b2604040918a2c80bb1a3c126868d0d2238ac2d3847719221094058404d8d1e001c126800329921a34345868f0d22162c71b81a71b2500e6347868b1e5500de2f8817e806703f47ce400b97b6091c5e5400380061a34345868f001600cc0039291006e509c21d850b03da388c23984f6806f4a440038033006e0a4c1474037a4f2002a01ac68f0d2204ea019c68b0d1e0a6c00ec68b0d1e0072005c00301fa49b2001c0f30006026c69186591a41000e07e805d0516000c3458691034a03f40798d151bf6038404d805d0d1a1a3c00582d700660f941c683fd060e017c1d587470db6453c038803700760d1c3a6875106c201cc6db8d791b7e48f409d81a9052a533a019c09b01e601740708d150006002c16b868b0d220694347925306b603e401a8033182a2fac496812d024244b201ac68d0d1e1a446db8dc903363d9c6bc923d03520a9403f872d299e36fa019c691034a1a3c019805b292232aa019c68b134207a46798ce1000a344a005c0fd1bf6379c6dc803300e21b843c9800b1bd500ce346868f0d2200cc01b803b006a00e46c08de31ab2373409e813b009a06a49f09250800703f40798d151bf6038404d805d0d1a1a2c348814102660f941c683f300be057c15280031bc20b6418387470db61bdc0388037027d000e346869105ae0c1c3a386db2426453c37b8071000600dc0a58d7d1b12036c1ae814f1ae5057e07e8dfb06121d1c36d92130dee01c40018037027e052c6c4835d24ae35ca0a5c68f0d2204ec92d81b11aa20b8c6b0413f8d1e1a446ac813f1b0104ce07e805d050e050402e868d0d1e04cc6f6814b054a494c0d4819b1ece36020a5c14100ba04cc6f680f301fa34546fd80e10d1e1a44929819b1ece360409d81970362356401a922f0ded04ce0a080fd01e634546fd80e101360b5c0a583050e8e1b6c909813304b1052e0a086910d1a19d433c82a50822036c0a5889d02be07847b38d1682bf1a34347805b03ce340a0a5c691034a08ac904868d0d1634043488222828303f402e828a82670d6c92940e180ba03f4143868d0d1e03840998d3d01e63514a1d84091a7e11ac6a4413381e603846a284771a91038607980e10266386c1398e2e827f06c409d413381e60384132868d0d1e017407e8965232d0386172805d027d026e07e8d1a80bb03cc099868d0d1601740608e2e80bb03f407081330cf61adc3488165035e0174152809b22da1cfc1ad838d2a860db41d281411c02377470b8dad055a072c6b7804d02220e541c0814a828303f4346868b0d1e1a441298141032207546ce8d8302be04ec0d58dba83ab1a34345868f0d2219646808c15082e374c6be83e7027606ac6db409b8136346407e82530d161a343488339045e340432c8d1a813703f47008ddd054e37e202ec1af02ca03f407980e11bf604cc35b805d07ca0e348b682cb03aa38046ee8df900720b548f387470db601c4a6a8b3310de387a02ec1af02ca03f407081330d1a1a2c34786b70d2207e48b6954306da017412981d50282064416881ef0cb2026c60a8d7d1ba60f9ca8e81b11b6d07be07e868f1b063674a8e81b102be36ea04dc039090a1964a5282d91a3d017607e80f300ba380470b8dad0396026c0f78e3a83f3059407e80f301c237ec09986b7059607547008ddd1bf207bc8b08e3a83ab1a34345825315ad06be0b280fd0519038607082711a7103860998d4904a61a2c34680fd1a6e03cc6a286591a022304348833901c21adc1468d31035e105c11782d1059612fc8b68d432a860db426b8d3b1a560b640e5822c8267348c07e8d1b01e6075409986550cb238cc30280f307663882099c1d501e604ca0f3c691050504ce346868f000e09cc23984851c42386c8cb8605087647cc02b8e33094a35a40998dd883ab03cc346868f1a8a1964003827308d634f469f843b23e6465c30284a51a4a015c6a68d3102670b6c78640f39a461a3434580c101e603f4143826304d20a3400392910d1e1a4492981d50a2610ec16184eb0a2e079c03381a7027604ca0eac0f301fa348c345868d050e0304134828d24a6001c1ed92910d1e1adc34881f909da18141428fdd098a0754168801d09fa0b3473e8e3522cd07e6691868d0d160304003929101e603f433b86750d6e18241298f8d03f215cc1688d4723e60a3a0fcc0072522348c07980fd0d1a1a2c7c684830ae6376c6a38dff055a0a3c2628d6c83cf03f4346868b0d6e03a485f830f02f2094c24141d59b1a11cc69341af9a62173c69e417981fa07e46ae8d55054e356a0b8c6051a9600bc22f413f81fa0a1a079cd1d01e609c433a867700ae3e6c307868b027e)))) (q (q (ReplayFast.packedGroup 6 0x114c8b6804d046a54946d380ef000e05c47378117023104be33186bc825b1a4c002408381060f4c084ceab000902161e9820c8107020c32083d10d85020e01c8083000a042445986930d5a003c026801d050e443c2c14081831e45cc087808081070134041952501de05140024083810a4e640414085801e17843624083810a020c0ab80150f46043200ac015004e003c14388b304a1000e001801c80532364014411b8662059c46786171039045e466824b022e05ea040c5cb00e100a619882b1153d000e00286930d5a0014040802900064b1206fc07f02690206026858280071a4c0078003026d00a645986290052020428780050d26013408680df1b350436a268004810318a433980050c5202043499293009a3c7c06fc6ad271a160a04fd3c50c4e50245714093a10a3c84154908e80df13e4003406783020072000c00119f9018e000822480bb000403740238002341a002c0011a22008c9438001001e06945c38005149e013467781931985008e0008bd4800b00045ea801d0002330c0028cef0306003c0d28023037204547be86fd1949008e00088bb000a025402f946901e6242402e8183004606c46fe405d830653f40db814901260afc290810c8047025c16281b6800338e4096802300ce51fc000402382c2037a000c11b0046000400e80631812000402e8cfa80c700040978ace80bb38e403180070002017404f88a1000a22c20b0c22b001e0722097ce39007a04b4097806682bf164400e414190560072096c11b003a38e40318001025a1dec5e3412d823604b2097c00f04560724031411b801e008c71c811b04c208ac0e4412d800233fa011c0231c720cbc031402380462f5a06fc0631c71027e1ad819b025a1f843f286d10ede48b48b787d11aae0b9c06f40878a3a0072000c247000e04b43ed87b92776000404f405b810e01c2000c05b0002038e42c801c8003000430f80e2813f027c5d14001813e016c000812f29f62e92097c247025e094c04f917f003a08ac3bd8066825f016c04f800129f631ea04fc09f00b7016c0038247025a1f6c0cd81fa813f1eac00040898b1e0072020c6fd0039000600085cd00810006000812e80d318a40ff937525b6480c3ee85bb05da21fa01ac14102f6041a005c5e1062e4884a9e839903fe0ddc01e9375000e00d467e800b000a206c1e48039078e027c5d3821501960224a838d0703e60622005c15f0016032405b81950039002ea9e839903fe0ddc01a8cfd1342001c18b92210346003c01e800b10d6534c04980390206077c39e818904fe0d7c3108069084631d2005c31724424dd4260953d073207fc1bb800a82bf54f40adc3990b0e1cf20abc3bf074d053e420801c829722cc3388639156611345664141829e050423b84611e9a429415690f4828305040a5846b1e920ab484f414f829e055c23290ed213a0ab47a34157a1ee42a41568f50829f3d2c87982ad2141041e083906920ee119482f4107820e4194235905c820f11dc230906e81fb2594143810701f9052e84d82ad1e89050e21d8057019e18c42164141a1e211ac875413f8d26003c3fd81048007000c1a9413d80064a2209cc00302c104ce0018156824b000c1574123800606f2082c003042d0406001813881fb000c10d40f980060f2a010c003004103ce00185f681c3000c28040db800617fa06bc00324b103560019216819b000ca5640c180060412058c00315b502ae00187408137000c37a407f8006088203bc003097901ce001928a80e3000c344406ba5da0072031c00f034a094c066803480bf000c35c405d8aee127a027c003215a086a026c005003900d601a811a807b000c8bb4035804608fc67f4033880a1aba00ec35700ba337c0ad8cd1003a178455f401d977e01744bc8cdf278e0a9400e80950afe32bc40c8c88803b25e4003803519ba007476d800f006a2c9c0198aec803b00d400789cd145615f400e804d26fd007601a8a2b04a600d4515801d13c64a1c66f403980064fb200ec00f139a033400e4035843e00d401e805f0afe00e40f18a0d1032013a01cc035007a017c2bf804f007220645f5405f807204945f7403d809e00d42bf804d001e04ec2aa803900be31f4a53870302d605bc0a1806d1af6107423f8f7f0f5200f202fc039001e00d42bf813b009e013402f85550722018c381816b028e20645b54063809a4fda02fcf731ca21ea402f8e6124c2464403584a080bf01b49a992710f4d013e0078035139a013c02f857f095e04ec1c88d8680bf4efc027c00f1632159c01c8af7139a078c01a8ae7028e017c2bf8a47009e22cc9318b1f1642185c80a405f961212bc924939a809f003c592800f16322b9c0a385670d5a074c34a861b164100d6007804f00ba22cc02f8035163d017e02f804f00ba22cc66f815b0d26289466489751f864de202fc03900ba013c459803517ed017666e8bbf006700e40198cde803b00e400e812f16e9013e01c800f144e013c02e8bf5034a333402f8cc919be1a4c0f2897326f20b743a782ff0ed22af41f5884707564cca02fc0ab009d017600781a5144e013c00380d700c625e2027c03909b2013c3fd8cdc809f00e466d8ccb17f21564003812d0fc61ec427f93350b65013608e8121141900e601c80d519b900e60118cde806b056c66f4033a50e046a00ec35b0235) (ReplayFast.packedGroup 6 0x28e404f911d02fa292a098cb4d023a294a094c1472865046e04f911c81a7034c3b38005011e034c2198013034a205420e800501da4f8c14c899481db03b44c881c3133103b6049842e81a703b4002808f24c200cc05f8b71102a034c4184103800a205408d40ed800a4c34019808f102a21bc29d80bf0206061c0764103a3a20012076c1eb11ae014c7d48f4b033e41a206ec0ed01ba07aa076c06f01ce2b1a06eca6b14ae2a7454c8563136102c682c812a811f00141cc80b108020c8c0478099a87201aa047c06b000a0c443578681071e02649728399102a00cc0098a17011e093c094953b255a1ecc08183a912a902c60028033017e02c4069cf65008102c60028033017e2dc4357867f102a0e641c780ed10610266002881507320e3c01980bf062e4c4420c92aa80e71a0c0584033800a0e64019406980d20e7c2e183b91d9901a60348ed701f23b82034c3b1015244fa019c005071e00cc05f93e3238e4e5433f854300e6034c07980690262026406e92fd009104c60028033238e19fc2a1806900e64e54063845d0091034e0028033238e19fc2a18131080a034c0fa83fb0802076498f81b681a700149f1838f017e034c04c81a10129034e0028033238e19fc0a2854280e700149f1838f017e0594a25807326e6034c8ec923e82cb00148e38405017e144c25c812a8067001401980050732059203fcc8519da1bcc03f878e82d305647614165800a02fc1c7939504ae523caa081db10de058e0b18159822e056488841639d8604bc08b407b837601ec727416181060e920add395000905661cf910a82af06ac103414b9166144a0a4d193025505160d580408257021c04440218a86016c095852b0042403a08bc11707660ee47624117822e3b2a085c0e91d8202a488040e981f20ec476140a58106057a032d0111faa3edc032815924c241da034c2572871011635e86c10c6a0eac1bf403781060072005c00b0009009e7af8e5501523d8200cc02707a9002e05f88150732003c00c800b0d5e19f4031813b267a095c7fe8103006d002e0228399014a002c02f80690c65037e06f90530efa3fa2052c0bf102a0e6400780190276018e7cb80631f1e21bc7c883b3077239848c48f9280c7170c0508f9307e23e42022c0bf102a0e64007801911660c9498787fb02763fdcaa08f97087602747c780a11f21006600780190216013443e4019a6ea0c7c08a924703fe16ec074800b00be131c052801913fa01140da810b2652056c0318815049d001e2e89475000d048e091906920ee0ecc74b4123824602a41dc8e9c82473a541cf906e821f03441c0839f0772139a085c0bf000903567f5815920a901e606a87d30b821a542198431087204bc42393a700e2211c34a954b113a309c39f82630062042c08785c101822054103939505be09e413a812308ae1e2426a8c21058e071c5438e43066a0e7c51d8a8900f205b417090f88247081c09181351355035642387d30b821a5403880d5086210e444e8c27102a1a5421884572a9622b49ed802081ab1a5421984310872227489b93e51bd2507459f80310a76035408793b8826f23c404988ea826b390c1d98002810b02140554133919a024c124412f800a1f4c0568088824738f41d9816882370e64aa0411781524472083c535011103ee2c3837b238d001e244800681f3118400340df88ce001a054c46d000d02862328006813f13fc0034097889a001a049c621000d00762c9801c8117165c00e408583160072041c183003902064598e6e80eb01340c6405d809a082a021c001062500de00583888023003c0084035a8be04ca017d07d067d00a61ac8006804b18a401240278b9a0eb2001c09300063ca41538f308007080421b40018002000c00ac7fb0009000600080830b5500060968083000219cc00a8281004500560268083012a0004949867313ce005410481c48047471c0024015810601344f38095278a0054003886f0051005604180010ce60c9c94993c517fa3ef404f40018106000419d85db278a4a1c34380df009a02543148023010a081c013808b002a199435e4029980203ea00ac01503ae19c2013d399010600148e3888d0c7e09fc140804d012a1b34000833b0bb6021419e81510046081c3148627278a4a1c34380df1b3601d401886fb000e100c08b8027020e221c014802f1e2e3c642358f1a805f194c017903f206a41dc826854f20e500be54f802f20d212a4833402f88d6052c7e69033207a3de48228617008500a60b3802908d640cc78c82ab208900a678b82012091009e003800f1b8e21bc41b811b0051008e314809701f100060418001250e4f1409a8ea3009a025400788b31ec6520444a808125263c7c065801f0b1e3c24091807512ca2ff2000c0010c4e5022000c02f004e0064943804d010602549e280370ce619c4314863f0152027c02e80eb000e39bc22f881b0002471c13f803480030004011405d81ee025c1034001800203ac003881b0c2e05ca01bd287009a020c04a93c5064e0c9409180a1025e09dc14091c700ba05cc1038ddf006e414a097ce6f17f9028600c804d01060254050800f0233007c31484ce813f1af436083d31b35020e943803901064f14026916d012a04b47518135003200bc0e0812f013e0f4c360409fa78a04d401386bd0cce4a4c00c90c9013e)) (q (ReplayFast.packedGroup 6 0x23c0078023005e000c01a8bfd020a13cc00e81ab00be06b426686330ce206cc13a8059028209aa016c4cd005900d6005800302fa09e48c8801b0f1e1a0c044400380160064026802f0042060c2da817d02ea008c8c9813317fa126c9eb828104fe02ec02680030a6e0ee4869909d21da0a9c543400380062a1a017c00b004200640fb81830b6a05f4026808f006e464c5fe818b04f21834307880b00e5008600c817d02ea008c010803d087500860be801902ea008c21d80d302fa00640ba802322ae060c93080210c920a7417480fc8043002c0be801902ea008c21d81f7027a060c03b85b524ee49840fe808f029a01340108275024e00d49714021801e455ca518fdd006e247419a8a868033060c2c1802101b200bc01d804901ba481c00c4049815e150a017c183031e00842c18887020d00860c18583031e06ec0108629005e473c2d480408043002c0c180f3011e495c2c1818f001e008c0be8061004201d402e803d133e001407280f102662ff4a51853b0092014c4778057826a059a029c00b0b0614ec0479257066a2a0c0058061011e495c007809f00ca024c53e4049930a0cd45624021830603cc2c1818f037605f4326802f08a2021c010403b82224f5c00cc01917f900be0c1858302fa14ec29a84350352050403f402d923a1ff45d440238016211c0478023009a00bc0844023916617040be80230342025c3cc40238016023c0be802302ea00b442385c103ee2f5c01d878f04ce19240b580fe807718b4423800f003648f404192c6805b06d474181b68047002c423808f001e1704459817d02ae063c04a81050f31002e00a800a8033464c00e400b801605540638153005a503c99486e70016503c0454011813e01bc0b8400b82b60124011824311660044005801900ae00ec0f8805280af012401182431166074422e8127051500ee08b8e0b01d205640e040198016060400885830092008c12188b3016a02dc418845d0032382c0b1810a8017060400885830046012400588b326924f5c07782410075008e02480570bc619f4011405780920044459800b0c5a00ea029c01910610126005804919fe070c70a4049801601240ad899c8093056c008800b170632fc678800f168606042b1858317a2038c525403b8a2602fc705401981ea05ba008c0fb001e060409b80110276013443e80628023006403680fb030204dc0ae806d003201240c080110b6a04dc01d813f00a500ee00c80570076008c340804d1242017c1d185df0331014e07d8181009a003c0c8951100be01ec42b40498302003c0a0835e807706040368019002216d4007814104b9006607d818100da065c09b800f00d2035401180490cfa027401d80191d364f7c199824e8077028c2f289fd218d00660c08053009204dc01d850b0031014e884910107663b0201dc5a500a603b4765803b01bd027606a85e1013a014a06ac3f10b7502760c08137009a0352029c04d1df6014c880406980da06042da8e0b004601a433f81be80db06049eb8137001e01b4930825e80db060407d809d27ae04dc007825f0b6a07f470580f900d903ee0c0813701f503e607c85c3222101b603681c107724422008c181026e03ec00841c1a202523c76141bfa32602220cac195018e010a09fc23922ad02fe05f8cf0826705f46f440bb976a02ec5e54007800e04ca002c13f0009036600380d8837b001c3d441bb800e41f203ac00700ea00120dbc795000901860038060812302440024111800e04420bdc00702f506d61ff8004815f001400380ae80bb0014003805c805f001c01780048363001c0e74043808600120d7c1bf000906a60038870834f001c60041a3800e23320d0c0071ca1067e6c880048337001ca2d4195800e40b20bac1750009064e00389308323001c27a418f800e22b20c6d2110009062e0038be48313001c6fe4187a78e00120c1d2630009060635a800482ff1ab4002417d8d2a00120bcc00717e105de0038bea82e7001c5f14171800e2f9a0b7c007065505b600383d882d7001c1f04169800e080a0abc007040d05160038c02826f15fc0024131800e2d3a094c03f055a1c9c90986cb0e8e08c40498724824f001c3e4411b800a09fc1224103800a09d413d809081ff020c1d340dd800e055a06accff0176329a069c4c900bd02fe04f89368163031c05b80c90161025e8c9845708260222047c391000901e6002869301fe3aaa005d3e30009001e0028007261a002c2c14033824e0692003c0050732001a009c0790009001e04780070066297c9eb8012800f0014986808f0a7600cc05f80070f564c448cc8c3d0255001e047812f000d004e002808f272a004608b886f02d1001e00280d3000e1fec0028815011e00444788001064a19c40818f9f291d00460028033002602fc0088a73156e2b1c53085631381001e00280d3261a023c40a886f0a7600cc00980bf0ca604c400386af08661a4c06e88f52216018c08b926113160352003c0050ca6023c20e930d017e155408d88ed11d623944748137012e027c003411b800a4c34047853b0066004c05f81650126051408d869312c206945588a6d025226e20b2cac314ba29bc4dd856315650516049811b1595034e002838f01a504c61c7800481a7001440a930d011e14ec0198013017e034c00886af0d26018c09881a5023a) (q (ReplayFast.packedGroup 6 0x454000800f034a4dc44af4005923a000e026814f010606bc0c44001803a0004063800324e201aa001c001018e03140048003000a001c013957b0035001e00280070002031c004817d02ea021c00591d900422ff2005c009003a002c0be800f02ea021c001803d0a8618a400f8027094e2cd44ac4005800202e400e800b001205f400780870006004400283dd1eba150c0558c27030a01c40128e64800b004400980091166001c00080b3001605f40ba8005010e47640538bfd0246020409c817b0bb6015a009c001016600240be81750f560672008c0070002002c004817d02ea00145478010800f00040598034800300049cc8003010e00740098f5d001205f4007800b07ba150c61380ab005600540aa80850225000600c8087003a004c2a1800902fa12c401e81390002008c0058175000a048c0d18357000e05ec11790a9214a02a47524019810e00740098543001205f42588003007a3d740bf800f00160f740009271017a02dc0938c27291e036c07e40138292008c005800902fa05d4002801327ae0042009c087003a150c011800b001205f40ba8005002617846bb808d00320042009c02d002600a40048649012100b6043801d0a8600240be804f0bbe00ba009c087003a150c0118029001600240be8175000a0244009802702ce00b40bd812280530004319805e803300240be80870096026c004802d101500060118031006e22cc00e800b001205f40078005010e150c6bb808d00020064338863b0c7a073406580f7009600b4a8640198012199401381490c1900060048023006200dc4598087003a150c6bb81510002002c00780050ce619ac014863b039a221c00c8714806f003c08c80028063008c00e800b010e00c401e85430c5248e41194031801600c401c93a6806300740354023803a021c0978542803b002c004817d02fe003c29d8041260a011c0a48bfd003a00c4095401d80160024007817d02fe010498280470a7605240588bfc8013001400481370b71002600e802300520022011c087299246242a140098016069c00e802327ae00dc22e800500860024819904b20d23c64016803a8013007401193d7006e117400283b91e2e40c48248009007e0ab432c802d2076096c16b8211265a3c344e9919d2086129483380d720e1010e0028dca807740f416b821102521bba01bc01d016e00d6a4780988043221c044401d8256002c00e802100630494018800f142e1272018c087015a150a010c01d008604ac97e80050246002c0c9401d82564bf40058005016206340c981228023069c091400b810e02940014005810e000c0528087000a14f400e853e800b04dc0ab400380222f5c096800f002a00140018105009a055c024800b021a4f942588847006a460c010814b0896048c00993a7006d00460018bd7000201341a58011045200c2008cbd7009a2f14008800317ae005400091cb069604b401d8ba5013e014453582ff0089014648e8147173d00ee008800317ae005400091cb00762d6448e8147177900ee03781870aaa00ec48e8147177500ee48e801503d24b343da945314cd004600a813117ae01340008003069600440188179028e2472008c01102e6039c0a2403180062f5c007801523960d2c026803b025a25840c38005020a400c80880a107663fec73d84390a761aaa002c0150192031c0b681088007003c0d2805517ae003c00a812d019a0144025843f0092000c000804d12c2061c9eb8023273246bca478005005a14d429d81b11bd2014c080803102260b240338059000e247402d83311e262a9c73b811d06ba276a02dc16501262a0a028c055025e2f5c00a812d12c201240028055030e14ec001805080ab01245eb812d00aa021c035810d01c217f4060405597ae013400080550092003c00a800517fa144c228800300fa04b402990a700b6069a002cbd72a0e001202ac04917ae0054000804d025a00a49eb8023005a429c080805900aa01e41bc40598592059c540405597ae04b4024800f002a00b485381012732014c02d802327ae00a400185eb0002013402c80070b8640f478c904b20660154822405997ae04b40078015009200b4029939900464f5c01480030bd60004026805b0202001c81c9041205e411c78a8055a4020b54109812880a71a149cb878e80a3006448e404997ae0054096819480770d2c0a54019821e0064068403782ce05ea005c11b001500d6081800a805f067c005402d84f2002a014c2810015009e13a800a804709fc005402184e2002a00ec055001e01040d59304803705f488d401980320ee41cf8e668033006c73840038016023c0c180030336055c02681bd02fa05d40118019087649dc06792610342025c099814d004200a43cc801d00a21bca00ec43b001e00740a194a28043002c0be800302ae05d401180190876068404b804d033609d4078860d0c1e05a432686830b8e12ac38d401d80160134047800f007a04ec14e887d066229d4013401b81523eb200cc00b02fa060c00181bd0342025c0cd8bfd04f203ac30785a90d06057a001c00b030605f400c804d0b6a0084001927b0b5600749eb8279050209fc8c882c900360e0c3418089232631ac306401d8016060c00c85b50042023c0a68bfd232600740d581ad17fa464c02680370059000e005818302fa00642da8021113a) (ReplayFast.packedGroup 3 0x6268c007801500020694002800310fa0024002812100060454000875b176a00043b5817700be053c85d80068013000400281a50242000c5b78c8710fa04548e18bb50756017c003c16101fe020c34381b919f2022a002c357000a0f34002800300020ad46434005800600140008ca6800b00341a24003830e1554002800306ae001c000937102ed001e000804d000e005c6484007825a4c6a001c357000200140078115002a0484003811f00062d42003c001000a04840bb804d001e00cc09681e9023a045400a8961000e055c9988a0a800f000c0008bae800b0004002804d018500160c38555000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32942 : (runProg 6 (evenMask 217) (s32942,get4 s32942 0) p32942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h94 h100 h107 h110 h111 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s32942 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u76 76) u107 107),Z7272,(R u1 Z5 1)⟩,⟨Z804,Z5002,Z804,Z804⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5634 u53 53) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2656,(R Z6526 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4576 u53 53) u117 117),(R Z7502 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5231 u29 29) u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1835,(R Z5755 u107 107),Z1835,Z1835⟩,⟨(R u121 Z2957 121),(R Z6762 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4791 u45 45) u76 76),(R Z7741 u28 28),(R u65 Z415 65)⟩,⟨Z1198,(R (R Z5369 u53 53) u117 117),Z1198,Z1198⟩,⟨Z2053,Z5860,Z2053,Z2053⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩,⟨⟨Z632,(R Z4883 u76 76),Z632,Z632⟩,⟨Z1391,(R (R Z5499 u53 53) u117 117),Z1391,Z1391⟩,⟨(R (R Z2289 u100 100) u107 107),Z6118,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3658,Z7083,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4106 u53 53) u117 117),(R Z7354 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5027 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5665 u100 100),Z1723,Z1723⟩,⟨Z2678,Z6634,Z2678,Z2678⟩⟩,⟨⟨Z294,Z4649,Z7547,Z294⟩,⟨(R Z1074 u117 117),(R Z5267 u63 63),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1922 u117 117),(R Z5782 u63 63),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩,⟨⟨Z456,(R (R (R Z4825 u29 29) u63 63) u76 76),(R (R Z7764 u28 28) u116 116),Z456⟩,⟨Z1224,(R Z5392 u45 45),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R u61 Z5935 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,Z6952,Z3489,Z3489⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4899 u53 53) u76 76) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1487,(R (R Z5534 u29 29) u45 45),Z1487,Z1487⟩,⟨(R (R Z2425 u45 45) u63 63),(R u61 (R Z6195 u28 28) 61),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3716,Z7146,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,Z7426,(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5045,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1762 u100 100),(R Z5695 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2860,Z6716,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z328 71),Z4721,(R Z7627 u111 111),(R u71 Z328 71)⟩,⟨Z1114,(R Z5290 u45 45),Z1114,Z1114⟩,⟨Z1960,(R (R (R Z5811 u53 53) u107 107) u117 117),Z1960,Z1960⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z6840 u28 28),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4847 u76 76) u100 100),Z7808,(R Z492 u76 76)⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2186,(R u61 Z6003 61),Z2186,Z2186⟩,⟨Z3534,(R (R Z6999 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),Z4934,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R (R Z5563 u29 29) u45 45),Z1584,Z1584⟩,⟨(R u121 Z2535 121),(R u61 Z6323 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,Z7179,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4458,Z7464,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z5205,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,(R (R (R Z5728 u45 45) u53 53) u117 117),Z1819,Z1819⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6738 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4773 u76 76),(R Z7693 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5310,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z5835 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3359,(R Z6867 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z4865 u76 76),(R Z7834 u111 111),Z553⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5441,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2248,Z6066,Z2248,Z2248⟩,⟨Z3606,Z7048,Z3606,Z3606⟩⟩,⟨⟨Z764,(R Z4969 u29 29),Z764,Z764⟩,⟨Z1604,(R (R (R Z5594 u53 53) u100 100) u117 117),Z1604,Z1604⟩,⟨(R Z2607 u116 116),Z6414,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3862,(R Z7238 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4022 u76 76),(R Z7276 u116 116),(R u1 Z14 1)⟩,⟨Z808,(R Z5011 u63 63),Z808,Z808⟩,⟨(R u65 Z1689 65),(R (R Z5639 u53 53) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),(R Z6550 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z247,(R Z4598 u107 107),(R Z7510 u116 116),Z247⟩,⟨(R (R u84 Z1020 84) u116 116),Z5240,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1839,(R (R (R Z5764 u45 45) u53 53) u117 117),Z1839,Z1839⟩,⟨(R (R u121 Z2964 121) u125 125),Z6772,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4795 u53 53) u76 76) u117 117),(R (R Z7746 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),(R Z5374 u45 45),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2064,(R (R (R Z5865 u53 53) u63 63) u117 117),Z2064,Z2064⟩,⟨Z3441,Z6911,Z3441,Z3441⟩⟩,⟨⟨Z641,(R Z4887 u76 76),Z641,Z641⟩,⟨(R u84 Z1422 84),(R (R (R Z5505 u53 53) u63 63) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6134,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3674,Z7113,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4239 u53 53) u117 117),Z7378,(R u65 Z30 65)⟩,⟨Z859,(R Z5033 u45 45),Z859,Z859⟩,⟨Z1729,(R (R Z5673 u100 100) u107 107),Z1729,Z1729⟩,⟨(R u126 Z2812 126),(R Z6666 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,Z4666,(R Z7559 u116 116),Z298⟩,⟨Z1079,(R (R Z5273 u53 53) u117 117),Z1079,Z1079⟩,⟨Z1928,Z5786,Z1928,Z1928⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6811,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z472,(R Z4833 u76 76),(R (R Z7768 u28 28) u116 116),Z472⟩,⟨Z1228,(R (R Z5396 u45 45) u63 63),Z1228,Z1228⟩,⟨Z2136,(R u61 Z5959 61),Z2136,Z2136⟩,⟨Z3501,Z6975,Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4921,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5541 u29 29) u63 63),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2461,(R u61 Z6215 61),Z2461,Z2461⟩,⟨Z3756,Z7153,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4356 u53 53) u117 117),Z7437,(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5049,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1767,(R Z5700 u100 100),Z1767,Z1767⟩,⟨(R Z2873 u117 117),(R Z6721 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4739 u76 76) u100 100),(R Z7641 u116 116),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,(R Z5817 u45 45),Z1969,Z1969⟩,⟨Z3319,(R (R Z6845 u28 28) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z509,(R Z4852 u76 76),(R Z7813 u116 116),Z509⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5414 u53 53) u63 63) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z6022 u116 116),Z2196,Z2196⟩,⟨Z3548,(R Z7014 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),(R Z4938 u29 29),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,(R Z5575 u29 29),Z1589,Z1589⟩,⟨(R u121 Z2548 121),(R Z6342 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3825,Z7193,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4486 u100 100),Z7469,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z5210 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,Z5736,Z1823,Z1823⟩,⟨Z2920,Z6742,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),(R Z4777 u76 76),Z7698,(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R (R Z5323 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5842 u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3378,(R Z6875 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z564,(R (R Z4870 u76 76) u107 107),Z564,Z564⟩,⟨Z1372,(R Z5463 u63 63),Z1372,Z1372⟩,⟨Z2252,Z6082,Z2252,Z2252⟩,⟨Z3615,(R Z7058 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z777,(R Z4977 u29 29),Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5606,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z6434,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3868,(R Z7250 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4035 u53 53) u76 76) u117 117),(R Z7285 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5648 u53 53) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R (R u61 (R Z6559 u28 28) 61) u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,(R Z4614 u107 107),Z7518,Z270⟩,⟨(R Z1044 u29 29),(R (R (R Z5254 u53 53) u100 100) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1893 u45 45),(R (R Z5770 u53 53) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4803 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R (R Z5378 u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2076,(R (R (R Z5871 u53 53) u63 63) u117 117),Z2076,Z2076⟩,⟨Z3455,Z6932,Z3455,Z3455⟩⟩,⟨⟨Z649,(R Z4891 u76 76),Z649,Z649⟩,⟨(R u84 Z1429 84),(R Z5519 u29 29),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R u61 Z6151 61),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3689,(R Z7130 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4274,Z7404,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5037,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R (R (R (R Z5683 u45 45) u53 53) u100 100) u117 117),Z1746,Z1746⟩,⟨(R u126 Z2818 126),(R (R u61 Z6683 61) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4689 u63 63),(R (R Z7594 u28 28) u111 111),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5278 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5793 u45 45) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3120 u128 128),Z6818,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z484,(R (R Z4837 u63 63) u76 76),(R Z7779 u111 111),Z484⟩,⟨(R u121 Z1270 121),(R Z5402 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z5974,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3517,Z6985,Z3517,Z3517⟩⟩,⟨⟨Z689,Z4926,Z689,Z689⟩,⟨(R Z1574 u29 29),(R Z5548 u29 29),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),(R u61 (R Z6255 u28 28) 61),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3762,(R Z7161 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4408 u29 29) u53 53) u117 117),(R Z7445 u28 28),(R u65 Z68 65)⟩,⟨Z915,(R (R (R Z5053 u53 53) u63 63) u117 117),Z915,Z915⟩,⟨Z1787,(R Z5705 u100 100),Z1787,Z1787⟩,⟨(R Z2877 u117 117),Z6726,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4747 u53 53) u76 76) u117 117),(R Z7651 u28 28),(R u7 Z336 7)⟩,⟨(R Z1128 u94 94),Z5301,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1975 u110 110),(R (R (R Z5824 u45 45) u53 53) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3335,Z6858,Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4857 u76 76),(R Z7820 u111 111),(R (R Z541 u76 76) u107 107)⟩,⟨Z1328,(R Z5421 u29 29),Z1328,Z1328⟩,⟨(R (R Z2212 u41 41) u59 59),Z6034,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3566,(R Z7029 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z733 71),Z4947,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,(R (R Z5580 u29 29) u63 63),Z1594,Z1594⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6358,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z3830,(R Z7199 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4506 u100 100),Z7473,(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5218 u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,(R (R Z5743 u53 53) u117 117),Z1827,Z1827⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6746 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4781 u76 76),(R Z7710 u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5336 u29 29) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5849 u53 53) u63 63) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,(R (R Z6881 u111 111) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R (R Z4875 u63 63) u76 76) u107 107),Z599,Z599⟩,⟨Z1378,(R (R (R Z5477 u53 53) u107 107) u117 117),Z1378,Z1378⟩,⟨Z2256,(R (R u61 Z6095 61) u116 116),Z2256,Z2256⟩,⟨Z3620,Z7071,Z3620,Z3620⟩⟩,⟨⟨Z783,Z4986,Z783,Z783⟩,⟨Z1637,(R (R (R Z5621 u53 53) u107 107) u117 117),Z1637,Z1637⟩,⟨Z2623,Z6450,Z2623,Z2623⟩,⟨(R Z3974 u76 76),(R (R Z7255 u28 28) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4046 u63 63) u76 76),Z7298,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5658 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,Z6602,Z2671,Z2671⟩⟩,⟨⟨Z290,(R (R (R Z4634 u45 45) u53 53) u117 117),(R (R Z7529 u28 28) u116 116),Z290⟩,⟨Z1060,(R Z5259 u107 107),Z1060,Z1060⟩,⟨Z1908,Z5777,Z1908,Z1908⟩,⟨(R u121 Z3055 121),Z6789,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z446,(R (R (R Z4818 u29 29) u45 45) u76 76),(R Z7759 u28 28),Z446⟩,⟨(R u84 Z1220 84),(R (R Z5382 u45 45) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2081 u100 100),(R u61 Z5899 61),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3470,Z6941,Z3470,Z3470⟩⟩,⟨⟨Z653,(R Z4895 u76 76),Z653,Z653⟩,⟨(R u84 Z1438 84),(R (R Z5530 u29 29) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2406,(R Z6162 u116 116),Z2406,Z2406⟩,⟨Z3710,(R Z7136 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4299 u53 53) u117 117),Z7415,(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z5041 u63 63),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R (R (R Z5689 u53 53) u100 100) u117 117),Z1758,Z1758⟩,⟨Z2856,(R (R u61 Z6695 61) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4715 u53 53) u117 117),(R Z7610 u116 116),(R u71 Z324 71)⟩,⟨Z1105,(R Z5283 u107 107),Z1105,Z1105⟩,⟨Z1953,(R (R Z5801 u63 63) u107 107),Z1953,Z1953⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6829 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4842 u76 76) u100 100),Z7798,(R Z488 u76 76)⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z5990 u28 28),Z2171,Z2171⟩,⟨Z3528,(R Z6994 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4930,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1580,(R (R Z5554 u29 29) u107 107),Z1580,Z1580⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6298,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3776,(R Z7167 u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,(R Z4434 u107 107),(R (R Z7450 u28 28) u111 111),Z87⟩,⟨(R Z938 u20 20),Z5198,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1814 u100 100),Z5715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2897,Z6733,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),(R Z4768 u76 76),(R Z7671 u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z5306 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z5830 u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3352,Z6863,Z3352,Z3352⟩⟩,⟨⟨Z547,(R Z4861 u76 76),(R Z7825 u116 116),Z547⟩,⟨(R Z1340 u94 94),(R Z5428 u29 29),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2244,Z6050,Z2244,Z2244⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z4951 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R Z5584 u29 29),Z1600,Z1600⟩,⟨(R (R Z2586 u54 54) u58 58),Z6382,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3858,(R Z7205 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4554 u107 107),(R Z7483 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5225 u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,Z5750,Z1831,Z1831⟩,⟨(R u121 Z2952 121),Z6757,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R (R Z4785 u29 29) u76 76),Z7726,Z387⟩,⟨(R u71 Z1174 71),(R (R Z5348 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,⟨Z3417,Z6895,Z3417,Z3417⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1387,(R Z5485 u45 45),Z1387,Z1387⟩,⟨Z2260,Z6110,Z2260,Z2260⟩,⟨Z3645,Z7077,Z3645,Z3645⟩⟩,⟨⟨Z794,(R Z4990 u63 63),Z794,Z794⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5628 u45 45) u53 53) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z6486 u116 116),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,⟨(R Z3999 u76 76),Z7266,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4016 u76 76) u107 107),Z7273,(R u1 Z6 1)⟩,⟨(R Z805 u76 76),Z5005,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,Z5635,Z1659,Z1659⟩,⟨Z2657,(R Z6538 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4583,Z7503,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5232 u29 29),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,(R (R (R Z5757 u53 53) u107 107) u117 117),Z1836,Z1836⟩,⟨(R u121 Z2961 121),Z6764,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4792 u76 76),(R Z7742 u28 28),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5370,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,(R Z5861 u63 63),Z2055,Z2055⟩,⟨Z3433,Z6906,Z3433,Z3433⟩⟩,⟨⟨Z635,(R Z4884 u76 76),Z635,Z635⟩,⟨Z1392,(R Z5502 u63 63),Z1392,Z1392⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6126,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3661,Z7084,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4107 u53 53) u117 117),(R Z7358 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5029 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1724,Z1724⟩,⟨Z2680,Z6638,Z2680,Z2680⟩⟩,⟨⟨Z295,Z4654,(R Z7549 u111 111),Z295⟩,⟨(R Z1075 u117 117),(R Z5268 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1923 u117 117),(R (R Z5783 u53 53) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6799,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4826 u76 76) u100 100),(R Z7765 u28 28),Z459⟩,⟨(R u84 Z1225 84),(R (R (R Z5393 u45 45) u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R (R u61 Z5947 61) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3491,Z6955,Z3491,Z3491⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5538 u29 29) u53 53) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z6202,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3722,Z7147,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u100 100),Z7427,(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z5046 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,(R Z5696 u100 100),Z1763,Z1763⟩,⟨Z2868,Z6717,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z329 71),(R Z4731 u63 63),Z7634,(R u71 Z329 71)⟩,⟨Z1115,Z5292,Z1115,Z1115⟩,⟨Z1962,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1962,Z1962⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z6841 u28 28),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z493,(R (R (R Z4848 u63 63) u76 76) u100 100),(R Z7809 u111 111),Z493⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5411 u63 63),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z6006,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3545,(R Z7000 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R (R Z5564 u29 29) u45 45),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6334,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,(R Z7185 u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4472 u100 100),(R Z7465 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5206,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,(R Z5729 u45 45),Z1820,Z1820⟩,⟨Z2907,Z6739,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z361 71),(R Z4774 u76 76),(R (R Z7694 u28 28) u111 111),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5315 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R (R Z5836 u45 45) u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,Z6868,Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4866 u76 76),(R Z7844 u116 116),Z555⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z5450 u53 53) u100 100) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2249,Z6070,Z2249,Z2249⟩,⟨Z3610,Z7049,Z3610,Z3610⟩⟩,⟨⟨Z770,(R (R Z4971 u29 29) u45 45),Z770,Z770⟩,⟨Z1605,Z5601,Z1605,Z1605⟩,⟨(R Z2608 u116 116),Z6418,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3863,(R Z7246 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u76 76),Z7278,(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R Z5012 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5642 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R u61 (R Z6551 u28 28) 61),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,(R Z4602 u107 107),(R Z7512 u28 28),Z267⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5243 u53 53) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1840,(R Z5765 u45 45),Z1840,Z1840⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4796 u76 76),(R Z7749 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5375,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2070,Z5866,Z2070,Z2070⟩,⟨Z3443,Z6912,Z3443,Z3443⟩⟩,⟨⟨Z644,(R (R Z4888 u63 63) u76 76),Z644,Z644⟩,⟨Z1424,Z5506,Z1424,Z1424⟩,⟨(R (R Z2294 u76 76) u100 100),Z6138,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3675,(R Z7118 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R Z7381 u116 116),(R u65 Z31 65)⟩,⟨Z864,(R Z5034 u45 45),Z864,Z864⟩,⟨Z1736,(R (R Z5674 u100 100) u107 107),Z1736,Z1736⟩,⟨(R u126 Z2813 126),Z6674,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4667,(R Z7562 u116 116),(R u7 Z316 7)⟩,⟨Z1082,Z5275,Z1082,Z1082⟩,⟨Z1931,(R Z5787 u63 63),Z1931,Z1931⟩,⟨Z3107,Z6813,Z3107,Z3107⟩⟩,⟨⟨Z473,(R (R (R Z4834 u53 53) u76 76) u117 117),Z7772,Z473⟩,⟨Z1232,Z5397,Z1232,Z1232⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩,⟨⟨Z679,(R Z4923 u29 29),Z679,Z679⟩,⟨Z1553,(R Z5544 u29 29),Z1553,Z1553⟩,⟨Z2463,Z6218,Z2463,Z2463⟩,⟨Z3757,(R Z7155 u111 111),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4363,Z7439,(R u65 Z65 65)⟩,⟨Z907,(R Z5050 u63 63),Z907,Z907⟩,⟨Z1770,(R (R (R Z5702 u53 53) u100 100) u117 117),Z1770,Z1770⟩,⟨(R Z2874 u117 117),Z6723,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4742 u76 76) u107 107),(R Z7645 u28 28),(R u71 Z333 71)⟩,⟨(R Z1124 u94 94),(R Z5297 u63 63),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1971 u110 110),(R (R (R Z5819 u45 45) u53 53) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3321,(R (R Z6846 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z514,(R Z4853 u76 76),(R (R Z7815 u111 111) u116 116),Z514⟩,⟨Z1316,Z5415,Z1316,Z1316⟩,⟨Z2198,(R (R u61 Z6023 61) u116 116),Z2198,Z2198⟩,⟨Z3550,Z7017,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z4941,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R (R Z5576 u29 29) u63 63),Z1590,Z1590⟩,⟨(R Z2556 u117 117),(R (R u61 Z6343 61) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3827,Z7194,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4498 u53 53) u100 100) u117 117),Z7470,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z5211,Z958,Z958⟩,⟨Z1824,Z5738,Z1824,Z1824⟩,⟨(R (R Z2925 u116 116) u128 128),Z6743,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4778 u76 76),Z7705,(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5329 u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R (R Z5843 u53 53) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3382,(R Z6876 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1373,(R Z5465 u45 45),Z1373,Z1373⟩,⟨Z2253,(R u61 Z6083 61),Z2253,Z2253⟩,⟨Z3616,Z7061,Z3616,Z3616⟩⟩,⟨⟨Z779,(R Z4979 u100 100),Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5613 u53 53) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6438 u111 111),Z2613,Z2613⟩,⟨Z3875,(R Z7252 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u76 76),(R Z7287 u111 111),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5649 u53 53) u63 63) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R (R Z6562 u28 28) u116 116),Z2667,Z2667⟩⟩,⟨⟨Z287,(R Z4615 u107 107),(R Z7520 u116 116),Z287⟩,⟨(R Z1046 u53 53),(R Z5256 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1898,Z5772,Z1898,Z1898⟩,⟨(R u121 Z3045 121),Z6785,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,(R (R (R Z4809 u53 53) u76 76) u117 117),(R Z7753 u28 28),Z436⟩,⟨(R u84 Z1215 84),Z5379,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2077 u100 100),(R Z5872 u63 63),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3456,Z6933,Z3456,Z3456⟩⟩,⟨⟨Z650,(R Z4892 u76 76),Z650,Z650⟩,⟨(R u84 Z1431 84),(R (R Z5521 u29 29) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6154,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3696,(R Z7132 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R Z4283 u45 45),Z7406,Z35⟩,⟨(R Z888 u20 20),(R (R Z5038 u53 53) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,(R (R Z5684 u45 45) u100 100),Z1755,Z1755⟩,⟨(R Z2821 u117 117),Z6686,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4710 u53 53) u117 117),(R (R Z7595 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5279 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5794 u45 45) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3121 u116 116),Z6822,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z485,(R (R Z4838 u76 76) u100 100),(R Z7780 u116 116),Z485⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5978,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3519,Z6988,Z3519,Z3519⟩⟩,⟨⟨(R Z700 u110 110),Z4927,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5549 u29 29),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6266,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3763,Z7163,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4415 u29 29),(R Z7446 u28 28),(R u65 Z69 65)⟩,⟨Z917,(R Z5055 u63 63),Z917,Z917⟩,⟨Z1788,(R (R Z5706 u63 63) u100 100),Z1788,Z1788⟩,⟨Z2878,(R Z6729 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4748 u76 76),Z7662,(R u7 Z337 7)⟩,⟨Z1129,(R Z5302 u63 63),Z1129,Z1129⟩,⟨(R Z1976 u110 110),(R Z5825 u45 45),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3337,Z6859,Z3337,Z3337⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4858 u63 63) u76 76),(R Z7821 u116 116),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1336 u94 94),(R (R Z5422 u29 29) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 Z6043 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3568,(R Z7032 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4948 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,(R (R (R Z5581 u29 29) u53 53) u117 117),Z1595,Z1595⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6366,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨Z3831,(R Z7200 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4512 u63 63) u100 100),(R Z7477 u116 116),(R Z166 u20 20)⟩,⟨(R u84 Z999 84),Z5219,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1828,(R (R Z5747 u53 53) u117 117),Z1828,Z1828⟩,⟨(R (R Z2930 u116 116) u128 128),Z6753,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4782 u76 76),Z7713,(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z5337 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5850,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,(R Z6883 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4876 u45 45) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1379,(R Z5481 u45 45),Z1379,Z1379⟩,⟨Z2257,Z6102,Z2257,Z2257⟩,⟨Z3633,(R Z7072 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z784,(R (R Z4987 u53 53) u117 117),Z784,Z784⟩,⟨Z1638,(R Z5623 u107 107),Z1638,Z1638⟩,⟨Z2632,(R u61 (R Z6455 u28 28) 61),Z2632,Z2632⟩,⟨(R Z3986 u76 76),(R Z7256 u28 28),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,Z7300,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5020 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R (R Z5659 u53 53) u100 100) u117 117),Z1706,Z1706⟩,⟨Z2672,Z6610,Z2672,Z2672⟩⟩,⟨⟨Z291,(R (R (R Z4635 u45 45) u53 53) u117 117),Z7539,Z291⟩,⟨Z1070,(R Z5260 u45 45),Z1070,Z1070⟩,⟨Z1919,(R Z5778 u63 63),Z1919,Z1919⟩,⟨(R u121 Z3057 121),(R Z6790 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z451,(R (R Z4820 u29 29) u76 76),(R (R Z7760 u28 28) u111 111),Z451⟩,⟨(R u84 Z1221 84),(R Z5383 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2082 u100 100),(R u61 Z5911 61),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3471,(R Z6944 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4896 u76 76),Z654,Z654⟩,⟨(R Z1443 u76 76),(R (R (R Z5531 u29 29) u63 63) u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2408,(R u61 Z6175 61),Z2408,Z2408⟩,⟨Z3712,Z7138,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4300 u53 53) u117 117),Z7416,(R u1 Z39 1)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨(R Z1759 u100 100),(R Z5691 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2857,(R Z6710 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4716 u53 53) u117 117),Z7613,(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5284 u63 63) u107 107),Z1108,Z1108⟩,⟨Z1954,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1954,Z1954⟩,⟨Z3255,Z6832,Z3255,Z3255⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4843 u76 76) u100 100),Z7799,(R Z489 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5407 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5994,Z2177,Z2177⟩,⟨Z3530,(R Z6995 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4931,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1581,(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6306,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3778,(R Z7168 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4446,(R (R Z7451 u28 28) u116 116),Z88⟩,⟨(R Z940 u20 20),(R Z5199 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5721 u53 53) u107 107) u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6735,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4770 u29 29) u76 76),(R Z7683 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R (R Z5307 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R (R (R Z5832 u45 45) u53 53) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3353,Z6864,Z3353,Z3353⟩⟩,⟨⟨Z548,(R Z4862 u76 76),(R Z7827 u111 111),Z548⟩,⟨Z1341,(R Z5431 u100 100),Z1341,Z1341⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R Z4952 u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1601,(R (R Z5586 u29 29) u63 63),Z1601,Z1601⟩,⟨Z2592,Z6386,Z2592,Z2592⟩,⟨Z3859,Z7210,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4559 u45 45),(R Z7484 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5227 u29 29) u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1832,(R Z5751 u63 63),Z1832,Z1832⟩,⟨(R u121 Z2953 121),Z6759,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4787 u76 76) u100 100),(R Z7728 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5354 u100 100) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,(R (R Z5857 u53 53) u117 117),Z2042,Z2042⟩,⟨Z3422,Z6896,Z3422,Z3422⟩⟩,⟨⟨Z628,(R (R Z4880 u45 45) u76 76),Z628,Z628⟩,⟨Z1388,(R (R Z5490 u53 53) u117 117),Z1388,Z1388⟩,⟨Z2261,(R u61 Z6111 61),Z2261,Z2261⟩,⟨Z3647,Z7078,Z3647,Z3647⟩⟩,⟨⟨Z798,(R (R Z4993 u100 100) u107 107),Z798,Z798⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5629 u45 45),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2651,Z6514,Z2651,Z2651⟩,⟨(R (R Z4002 u76 76) u100 100),Z7267,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4018 u45 45) u76 76),Z7274,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z5006,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6542 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4591 u45 45) u107 107),Z7505,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5233 u29 29),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1837,(R Z5759 u107 107),Z1837,Z1837⟩,⟨(R u121 Z2962 121),Z6765,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4793 u76 76),(R Z7743 u28 28),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R Z5372 u63 63),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,(R (R Z5863 u53 53) u117 117),Z2058,Z2058⟩,⟨Z3437,(R Z6907 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z637,(R (R (R Z4885 u53 53) u76 76) u117 117),Z637,Z637⟩,⟨Z1393,(R (R Z5503 u53 53) u117 117),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6130 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3663,(R Z7093 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4115,(R (R Z7360 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5030 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5669 u100 100),Z1726,Z1726⟩,⟨Z2683,(R Z6646 u116 116),Z2683,Z2683⟩⟩,⟨⟨Z296,(R (R Z4658 u53 53) u117 117),(R Z7550 u116 116),Z296⟩,⟨Z1076,(R Z5269 u45 45),Z1076,Z1076⟩,⟨Z1924,(R (R Z5784 u53 53) u117 117),Z1924,Z1924⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6804 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4830 u45 45) u76 76),(R (R (R Z7766 u28 28) u111 111) u116 116),Z462⟩,⟨(R u84 Z1226 84),(R Z5394 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3498,(R Z6957 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4901 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5539 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,(R u61 Z6203 61),Z2454,Z2454⟩,⟨Z3750,Z7148,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4342,Z7429,(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R Z5047 u53 53) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),(R (R (R Z5698 u53 53) u100 100) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2869,Z6719,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z330 71),(R Z4734 u76 76),Z7636,(R u71 Z330 71)⟩,⟨Z1118,(R (R Z5294 u53 53) u117 117),Z1118,Z1118⟩,⟨Z1963,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),Z1963,Z1963⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z6843 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z497,(R Z4849 u76 76),(R Z7810 u116 116),Z497⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5412 u53 53) u117 117),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2188 u110 110),Z6010,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3546,Z7009,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z4936 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,(R (R (R Z5568 u29 29) u53 53) u117 117),Z1586,Z1586⟩,⟨(R u121 Z2542 121),(R u61 Z6335 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,Z7191,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4478 u100 100) u107 107),(R Z7466 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R Z5207 u63 63),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1821,(R Z5730 u45 45),Z1821,Z1821⟩,⟨Z2908,Z6740,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4775 u76 76) u107 107),(R (R Z7695 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5317,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R Z5837 u45 45) u63 63),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩,⟨⟨Z557,(R (R Z4867 u63 63) u76 76),(R (R Z7846 u111 111) u116 116),Z557⟩,⟨Z1368,(R Z5452 u100 100),Z1368,Z1368⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨Z3611,(R Z7050 u111 111),Z3611,Z3611⟩⟩,⟨⟨Z771,(R Z4973 u29 29),Z771,Z771⟩,⟨Z1606,(R (R Z5604 u53 53) u117 117),Z1606,Z1606⟩,⟨(R Z2610 u116 116),Z6422,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3864,(R Z7248 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u76 76),(R Z7280 u111 111),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R Z5013 u45 45),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5643 u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),(R Z6554 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z268,(R (R (R Z4607 u53 53) u107 107) u117 117),Z7513,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),Z5245,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1843,(R Z5766 u45 45),Z1843,Z1843⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6776 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4797 u76 76),(R Z7750 u28 28),(R u65 Z428 65)⟩,⟨Z1210,Z5376,Z1210,Z1210⟩,⟨Z2071,(R (R Z5869 u53 53) u117 117),Z2071,Z2071⟩,⟨Z3452,Z6920,Z3452,Z3452⟩⟩,⟨⟨Z646,(R Z4889 u76 76),Z646,Z646⟩,⟨(R u84 Z1425 84),(R (R Z5513 u29 29) u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2339,Z6142,Z2339,Z2339⟩,⟨Z3677,(R Z7126 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4252 u63 63),Z7398,(R u65 Z32 65)⟩,⟨Z869,(R (R Z5035 u45 45) u63 63),Z869,Z869⟩,⟨Z1743,(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),Z1743,Z1743⟩,⟨(R u126 Z2815 126),(R u61 Z6675 61),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4678 u53 53) u117 117),(R Z7592 u28 28),(R u7 Z317 7)⟩,⟨Z1088,(R Z5276 u63 63),Z1088,Z1088⟩,⟨Z1937,(R (R Z5789 u45 45) u107 107),Z1937,Z1937⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6816 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z476,(R Z4835 u76 76),Z7776,Z476⟩,⟨(R u121 Z1265 121),(R (R Z5399 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R u61 Z5963 61),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3505,(R Z6980 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z680,Z4924,Z680,Z680⟩,⟨Z1558,(R Z5545 u29 29),Z1558,Z1558⟩,⟨Z2472,(R Z6226 u116 116),Z2472,Z2472⟩,⟨Z3759,(R Z7156 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4365 u63 63),(R Z7442 u116 116),(R u65 Z66 65)⟩,⟨Z908,(R (R Z5051 u53 53) u117 117),Z908,Z908⟩,⟨Z1773,(R (R (R Z5703 u53 53) u100 100) u117 117),Z1773,Z1773⟩,⟨(R Z2875 u117 117),Z6724,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z334,(R Z4745 u76 76),(R Z7648 u28 28),Z334⟩,⟨(R Z1126 u94 94),Z5298,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1972 u110 110),(R Z5820 u45 45),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3326,Z6856,Z3326,Z3326⟩⟩,⟨⟨Z515,(R (R (R Z4855 u53 53) u76 76) u117 117),(R Z7817 u116 116),Z515⟩,⟨Z1317,(R Z5416 u63 63),Z1317,Z1317⟩,⟨Z2207,Z6026,Z2207,Z2207⟩,⟨Z3563,(R Z7020 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4944 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R (R (R Z5577 u29 29) u53 53) u117 117),Z1591,Z1591⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3828,Z7197,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4499 u53 53) u100 100) u117 117),(R Z7471 u111 111),Z141⟩,⟨Z969,Z5215,Z969,Z969⟩,⟨Z1825,(R (R Z5739 u53 53) u117 117),Z1825,Z1825⟩,⟨(R (R Z2926 u116 116) u128 128),Z6744,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4779 u76 76),Z7707,(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R (R Z5332 u29 29) u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R (R Z5847 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3385,(R Z6878 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4873 u76 76) u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1375,(R (R Z5469 u53 53) u117 117),Z1375,Z1375⟩,⟨Z2254,Z6086,Z2254,Z2254⟩,⟨Z3617,(R Z7065 u111 111),Z3617,Z3617⟩⟩,⟨⟨Z780,(R Z4983 u45 45),Z780,Z780⟩,⟨(R (R Z1630 u30 30) u64 64),Z5615,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2619,(R Z6442 u116 116),Z2619,Z2619⟩,⟨Z3881,(R Z7253 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u76 76),(R Z7288 u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z5017 u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2668,Z2668⟩⟩,⟨⟨Z288,(R Z4616 u107 107),(R Z7523 u28 28),Z288⟩,⟨Z1051,(R (R Z5257 u63 63) u100 100),Z1051,Z1051⟩,⟨Z1899,Z5774,Z1899,Z1899⟩,⟨(R u121 Z3046 121),Z6786,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R (R Z4815 u29 29) u76 76),(R Z7754 u28 28),Z440⟩,⟨Z1217,Z5380,Z1217,Z1217⟩,⟨(R Z2078 u100 100),(R u61 Z5875 61),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3458,Z6938,Z3458,Z3458⟩⟩,⟨⟨Z651,(R (R Z4893 u63 63) u76 76),Z651,Z651⟩,⟨Z1433,(R (R (R (R Z5528 u29 29) u53 53) u100 100) u117 117),Z1433,Z1433⟩,⟨(R (R Z2346 u110 110) u125 125),(R u61 Z6155 61),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3707,(R Z7133 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4297 u53 53) u117 117),(R Z7409 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5039,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R (R (R Z5686 u45 45) u63 63) u100 100),Z1756,Z1756⟩,⟨Z2825,(R Z6690 u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4711 u53 53) u117 117),(R Z7596 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5281 u53 53) u107 107) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6824,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4839 u76 76) u100 100),Z7790,Z486⟩,⟨(R u121 Z1274 121),(R (R Z5404 u53 53) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z5982,Z2164,Z2164⟩,⟨Z3521,(R Z6990 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4928 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1578 u63 63),(R (R Z5550 u29 29) u63 63),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2498,(R Z6286 u116 116),Z2498,Z2498⟩,⟨Z3764,(R Z7164 u111 111),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4420 u29 29) u63 63),(R Z7448 u28 28),(R u65 Z70 65)⟩,⟨Z928,(R Z5196 u100 100),Z928,Z928⟩,⟨Z1791,Z5712,Z1791,Z1791⟩,⟨Z2885,Z6731,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z338 7),(R Z4749 u76 76),Z7667,(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R (R Z5303 u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z5826 u45 45),Z1977,Z1977⟩,⟨Z3339,(R Z6860 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4859 u76 76) u107 107),Z7823,(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1337 u94 94),(R Z5426 u29 29),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z3569,Z7038,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),Z4949,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1597,(R (R (R Z5582 u29 29) u53 53) u117 117),Z1597,Z1597⟩,⟨(R (R Z2584 u49 49) u58 58),Z6370,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,⟨Z3832,Z7203,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4518 u107 107),Z7479,(R u84 Z179 84)⟩,⟨(R u84 Z1001 84),(R Z5221 u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1829,(R (R Z5748 u53 53) u117 117),Z1829,Z1829⟩,⟨(R u121 Z2949 121),(R Z6754 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4783 u63 63) u76 76),(R Z7716 u116 116),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5340 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u111 111),(R (R Z5853 u53 53) u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3413,Z6893,Z3413,Z3413⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4877 u45 45) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1384,(R Z5482 u45 45),Z1384,Z1384⟩,⟨Z2258,(R u61 Z6103 61),Z2258,Z2258⟩,⟨Z3642,Z7074,Z3642,Z3642⟩⟩,⟨⟨Z787,Z4988,Z787,Z787⟩,⟨Z1640,(R Z5625 u45 45),Z1640,Z1640⟩,⟨(R (R Z2634 u49 49) u59 59),Z6462,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨(R Z3990 u76 76),(R Z7262 u111 111),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,Z7302,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z5021 u45 45) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5661 u100 100),Z1712,Z1712⟩,⟨Z2674,Z6614,Z2674,Z2674⟩⟩,⟨⟨Z292,(R (R (R Z4636 u45 45) u53 53) u117 117),Z7541,Z292⟩,⟨(R Z1072 u117 117),Z5261,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R (R Z5779 u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3059 121),(R Z6791 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117),(R (R Z7761 u28 28) u116 116),Z452⟩,⟨Z1222,(R (R (R Z5386 u53 53) u107 107) u117 117),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R u61 (R Z5915 u28 28) 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3472,(R Z6949 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z657,(R (R Z4897 u63 63) u76 76),Z657,Z657⟩,⟨Z1484,(R Z5532 u29 29),Z1484,Z1484⟩,⟨(R Z2423 u45 45),Z6190,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3713,(R Z7143 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4307,Z7418,(R u1 Z40 1)⟩,⟨Z899,(R (R Z5043 u53 53) u117 117),Z899,Z899⟩,⟨(R Z1760 u100 100),(R Z5693 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2858,Z6713,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4718 u53 53) u63 63) u117 117),(R Z7615 u111 111),(R u71 Z326 71)⟩,⟨Z1109,(R Z5285 u45 45),Z1109,Z1109⟩,⟨Z1956,(R (R Z5806 u63 63) u107 107),Z1956,Z1956⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z6837 u116 116),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R Z7800 u111 111),(R Z490 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5408 u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),Z5998,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3531,(R Z6996 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),Z4932,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R (R Z5556 u29 29) u107 107),Z1582,Z1582⟩,⟨(R (R Z2505 u111 111) u128 128),(R u61 Z6307 61),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3780,(R (R Z7170 u111 111) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4450,Z7461,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),Z5202,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5724 u63 63) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6736,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4771 u76 76),(R Z7689 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R Z5308 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5833 u45 45) u53 53) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3355,Z6865,Z3355,Z3355⟩⟩,⟨⟨Z550,(R Z4863 u76 76),(R Z7828 u116 116),Z550⟩,⟨Z1358,(R Z5435 u45 45),Z1358,Z1358⟩,⟨Z2246,Z6058,Z2246,Z2246⟩,⟨Z3578,(R Z7043 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z758,Z4956,Z758,Z758⟩,⟨Z1602,(R Z5588 u100 100),Z1602,Z1602⟩,⟨Z2596,(R Z6394 u116 116),Z2596,Z2596⟩,⟨Z3860,Z7227,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4574 u53 53) u117 117),(R (R Z7486 u111 111) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5229 u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1833,(R (R Z5753 u45 45) u107 107),Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z6760,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4789 u76 76),(R Z7737 u28 28),(R u1 Z392 1)⟩,⟨Z1182,(R (R (R Z5359 u53 53) u100 100) u117 117),Z1182,Z1182⟩,⟨Z2044,(R (R Z5858 u53 53) u117 117),Z2044,Z2044⟩,⟨Z3425,Z6902,Z3425,Z3425⟩⟩,⟨⟨Z629,(R (R Z4881 u45 45) u76 76),Z629,Z629⟩,⟨Z1389,(R (R Z5495 u53 53) u117 117),Z1389,Z1389⟩,⟨Z2262,Z6114,Z2262,Z2262⟩,⟨Z3649,(R Z7079 u111 111),Z3649,Z3649⟩⟩,⟨⟨Z799,(R (R Z4994 u45 45) u100 100),Z799,Z799⟩,⟨(R (R Z1656 u94 94) u128 128),Z5632,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2652,(R u61 Z6515 61),Z2652,Z2652⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7269 u111 111),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4019 u45 45) u76 76),(R Z7275 u111 111),(R u1 Z12 1)⟩,⟨(R Z807 u76 76),(R (R Z5008 u53 53) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5637 u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R u61 (R Z6543 u28 28) 61),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4594 u107 107),Z7508,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5234 u29 29) u63 63),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1838,(R (R Z5760 u63 63) u107 107),Z1838,Z1838⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4794 u76 76),(R Z7744 u28 28),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R Z5373 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2059,(R (R Z5864 u53 53) u117 117),Z2059,Z2059⟩,⟨Z3439,Z6909,Z3439,Z3439⟩⟩,⟨⟨Z638,(R Z4886 u76 76),Z638,Z638⟩,⟨Z1421,(R (R Z5504 u53 53) u117 117),Z1421,Z1421⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R u61 (R Z6131 u28 28) 61),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3672,Z7107,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4206 u100 100),(R Z7367 u111 111),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1728,(R Z5670 u100 100),Z1728,Z1728⟩,⟨(R u126 Z2809 126),Z6650,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z297,(R (R Z4659 u53 53) u117 117),(R Z7558 u111 111),Z297⟩,⟨Z1077,Z5270,Z1077,Z1077⟩,⟨Z1925,(R (R (R Z5785 u53 53) u63 63) u117 117),Z1925,Z1925⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6810,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z465,(R Z4832 u76 76),(R (R Z7767 u28 28) u111 111),Z465⟩,⟨(R u84 Z1227 84),(R Z5395 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),Z5958,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3500,Z6973,Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4902 u63 63) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5540 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2459,Z6206,Z2459,Z2459⟩,⟨Z3754,(R Z7150 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4354 u53 53) u117 117),Z7436,(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z5048,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z5699 u100 100),Z1765,Z1765⟩,⟨(R Z2872 u117 117),Z6720,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4736 u76 76),Z7639,(R u71 Z331 71)⟩,⟨Z1121,Z5295,Z1121,Z1121⟩,⟨Z1966,(R Z5814 u107 107),Z1966,Z1966⟩,⟨Z3318,(R Z6844 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z503,(R (R Z4851 u45 45) u76 76),(R Z7812 u111 111),Z503⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5413 u53 53) u117 117),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2194,Z6014,Z2194,Z2194⟩,⟨Z3547,Z7011,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z4937,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,(R (R (R Z5573 u29 29) u53 53) u117 117),Z1588,Z1588⟩,⟨(R u121 Z2547 121),(R Z6338 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z7192 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4480 u100 100) u107 107),Z7468,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z5208 u29 29),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,(R (R Z5734 u53 53) u117 117),Z1822,Z1822⟩,⟨Z2914,Z6741,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4776 u45 45) u76 76),(R Z7696 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5319 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R (R Z5839 u53 53) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,Z6874,Z3375,Z3375⟩⟩,⟨⟨Z561,(R (R Z4869 u76 76) u107 107),(R (R Z7849 u111 111) u116 116),Z561⟩,⟨Z1370,(R (R Z5460 u53 53) u117 117),Z1370,Z1370⟩,⟨Z2251,(R u61 Z6079 61),Z2251,Z2251⟩,⟨Z3613,(R Z7051 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z774,(R (R (R Z4975 u29 29) u53 53) u117 117),Z774,Z774⟩,⟨Z1614,Z5605,Z1614,Z1614⟩,⟨Z2611,Z6430,Z2611,Z2611⟩,⟨Z3866,(R Z7249 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4034 u53 53) u76 76) u117 117),Z7283,(R u1 Z17 1)⟩,⟨Z811,Z5014,Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5647 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R u61 (R Z6555 u28 28) 61),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z269,(R Z4610 u107 107),Z7515,Z269⟩,⟨Z1023,(R (R Z5249 u100 100) u107 107),Z1023,Z1023⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6782,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4798 u63 63) u76 76),(R (R Z7751 u28 28) u111 111),(R u65 Z430 65)⟩,⟨Z1212,Z5377,Z1212,Z1212⟩,⟨Z2072,(R (R (R Z5870 u53 53) u63 63) u117 117),Z2072,Z2072⟩,⟨Z3454,Z6925,Z3454,Z3454⟩⟩,⟨⟨Z647,(R (R (R Z4890 u53 53) u76 76) u117 117),Z647,Z647⟩,⟨Z1427,(R (R (R Z5517 u29 29) u53 53) u117 117),Z1427,Z1427⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R u61 Z6143 61),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3679,(R Z7129 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4263,Z7403,(R u65 Z33 65)⟩,⟨Z882,Z5036,Z882,Z882⟩,⟨Z1744,(R (R Z5678 u100 100) u107 107),Z1744,Z1744⟩,⟨(R u126 Z2816 126),(R Z6682 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4679 u53 53) u117 117),(R Z7593 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5277 u45 45) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6817,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z483,(R Z4836 u76 76),Z7777,Z483⟩,⟨(R u121 Z1268 121),Z5400,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z5970,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3506,Z6983,Z3506,Z3506⟩⟩,⟨⟨Z683,(R Z4925 u100 100),Z683,Z683⟩,⟨Z1559,(R (R (R Z5547 u29 29) u53 53) u117 117),Z1559,Z1559⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R u61 Z6227 61) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3760,Z7158,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4407 u29 29) u53 53) u117 117),(R Z7444 u28 28),(R u65 Z67 65)⟩,⟨Z910,(R (R Z5052 u53 53) u117 117),Z910,Z910⟩,⟨Z1782,(R (R (R (R Z5704 u53 53) u63 63) u100 100) u117 117),Z1782,Z1782⟩,⟨Z2876,Z6725,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z335 7),(R Z4746 u76 76),(R (R Z7650 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),(R (R Z5299 u53 53) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1974 u110 110),(R (R Z5822 u45 45) u63 63),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3333,Z6857,Z3333,Z3333⟩⟩,⟨⟨(R Z540 u76 76),(R Z4856 u76 76),Z7818,(R Z540 u76 76)⟩,⟨Z1322,(R Z5418 u29 29),Z1322,Z1322⟩,⟨(R (R Z2210 u41 41) u59 59),(R u61 Z6031 61),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3564,(R Z7028 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),Z4946,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,(R Z5579 u29 29),Z1592,Z1592⟩,⟨Z2576,Z6354,Z2576,Z2576⟩,⟨Z3829,Z7198,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4502 u100 100),(R Z7472 u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),Z5216,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1826,Z5741,Z1826,Z1826⟩,⟨(R Z2928 u128 128),(R Z6745 u111 111),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4780 u53 53) u76 76) u117 117),Z7708,(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5334 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R (R Z5848 u53 53) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3386,(R Z6879 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4874 u76 76) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1377,(R Z5472 u63 63),Z1377,Z1377⟩,⟨Z2255,(R Z6094 u116 116),Z2255,Z2255⟩,⟨Z3619,(R Z7066 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z782,Z4985,Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5617 u45 45) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6446,Z2620,Z2620⟩,⟨(R Z3895 u76 76),(R (R Z7254 u28 28) u111 111),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u76 76),(R (R Z7290 u111 111) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5018,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5655 u45 45) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z6594 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z289,(R (R Z4618 u63 63) u107 107),(R Z7527 u28 28),Z289⟩,⟨Z1054,Z5258,Z1054,Z1054⟩,⟨Z1902,(R (R Z5775 u53 53) u117 117),Z1902,Z1902⟩,⟨(R u121 Z3048 121),Z6788,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z443,(R (R Z4816 u29 29) u76 76),(R (R Z7757 u28 28) u116 116),Z443⟩,⟨(R u84 Z1219 84),(R Z5381 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u100 100),(R u61 Z5883 61),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3469,Z6939,Z3469,Z3469⟩⟩,⟨⟨Z652,(R (R (R Z4894 u53 53) u76 76) u117 117),Z652,Z652⟩,⟨(R u84 Z1435 84),(R (R Z5529 u29 29) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R u61 Z6159 61) u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3708,(R (R Z7135 u28 28) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4298 u53 53) u117 117),Z7411,(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5040,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R Z5687 u100 100),Z1757,Z1757⟩,⟨(R Z2848 u53 53),(R Z6694 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4712 u53 53) u117 117),Z7607,(R u71 Z322 71)⟩,⟨Z1103,(R Z5282 u107 107),Z1103,Z1103⟩,⟨Z1951,(R Z5800 u107 107),Z1951,Z1951⟩,⟨(R u126 Z3204 126),(R Z6827 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4841 u45 45) u76 76) u100 100),(R Z7791 u111 111),(R Z487 u76 76)⟩,⟨(R u121 Z1276 121),Z5405,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨Z3524,(R Z6993 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4929 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5553 u29 29) u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6294,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3775,(R Z7165 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u100 100),(R Z7449 u28 28),(R u65 Z71 65)⟩,⟨Z935,Z5197,Z935,Z935⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5713 u53 53) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2888,Z6732,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4750 u63 63) u76 76),Z7668,(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5305,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5828 u45 45) u53 53) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3351,(R Z6861 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4860 u45 45) u76 76),(R Z7824 u111 111),(R Z545 u107 107)⟩,⟨(R Z1339 u94 94),(R (R (R Z5427 u29 29) u53 53) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2243,(R u61 Z6047 61),Z2243,Z2243⟩,⟨Z3570,Z7039,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1598,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),Z1598,Z1598⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6374,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3854,Z7204,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4539 u53 53) u117 117),(R Z7481 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1002 84),(R Z5224 u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1830,Z1830⟩,⟨(R u121 Z2951 121),Z6756,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z386,(R Z4784 u76 76),(R Z7725 u116 116),Z386⟩,⟨(R u71 Z1172 71),(R Z5344 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,⟨Z3415,Z6894,Z3415,Z3415⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R Z4878 u45 45) u76 76),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1385,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1385,Z1385⟩,⟨Z2259,(R u61 Z6107 61),Z2259,Z2259⟩,⟨Z3644,Z7075,Z3644,Z3644⟩⟩,⟨⟨Z788,Z4989,Z788,Z788⟩,⟨Z1649,(R Z5626 u45 45),Z1649,Z1649⟩,⟨(R (R Z2635 u49 49) u59 59),Z6466,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨(R Z3998 u76 76),Z7265,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,Z7338,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,(R (R Z5663 u100 100) u107 107),Z1715,Z1715⟩,⟨Z2677,(R Z6622 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z293,(R Z4643 u45 45),(R Z7544 u116 116),Z293⟩,⟨(R Z1073 u117 117),(R (R Z5264 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),Z5781,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z3069 u107 107),Z6794,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z453,(R (R Z4824 u29 29) u76 76),(R (R Z7763 u28 28) u111 111),Z453⟩,⟨Z1223,(R Z5391 u45 45),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R u61 Z5919 61),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3473,Z6950,Z3473,Z3473⟩⟩,⟨⟨Z663,(R (R (R Z4898 u53 53) u76 76) u117 117),Z663,Z663⟩,⟨Z1485,(R (R Z5533 u29 29) u107 107),Z1485,Z1485⟩,⟨(R (R Z2424 u45 45) u63 63),(R Z6194 u28 28),(R (R Z2424 u45 45) u63 63),(R (R Z2424 u45 45) u63 63)⟩,⟨Z3715,Z7145,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R Z7421 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5044,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u100 100),(R (R (R Z5694 u53 53) u100 100) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4719 u53 53) u63 63) u117 117),(R Z7616 u116 116),(R u71 Z327 71)⟩,⟨Z1112,(R (R (R Z5288 u45 45) u53 53) u117 117),Z1112,Z1112⟩,⟨Z1957,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1957,Z1957⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6839 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4846 u76 76) u100 100),(R Z7801 u116 116),Z491⟩,⟨Z1282,Z5409,Z1282,Z1282⟩,⟨(R Z2185 u110 110),Z6002,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3533,(R Z6997 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4933 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1583,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z1583,Z1583⟩,⟨(R (R Z2506 u110 110) u128 128),Z6318,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3782,Z7173,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4455 u53 53) u117 117),Z7463,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5204 u53 53) u117 117),Z943,Z943⟩,⟨(R Z1817 u107 107),(R Z5725 u45 45),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6737,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4772 u76 76) u100 100),(R Z7690 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3357,(R Z6866 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R (R Z4864 u53 53) u76 76) u117 117),(R (R Z7830 u111 111) u116 116),Z551⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z5439 u53 53) u117 117),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2247,(R u61 (R Z6063 u28 28) 61),Z2247,Z2247⟩,⟨Z3579,Z7046,Z3579,Z3579⟩⟩,⟨⟨Z759,(R (R Z4962 u53 53) u117 117),Z759,Z759⟩,⟨Z1603,(R (R Z5589 u100 100) u107 107),Z1603,Z1603⟩,⟨Z2605,(R u61 (R Z6411 u28 28) 61),Z2605,Z2605⟩,⟨Z3861,(R Z7228 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4575 u53 53) u117 117),(R Z7491 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5230 u29 29),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1834,(R Z5754 u107 107),Z1834,Z1834⟩,⟨(R u121 Z2956 121),(R Z6761 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4790 u76 76) u107 107),(R (R Z7739 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1197,(R Z5365 u45 45),Z1197,Z1197⟩,⟨Z2047,(R (R (R Z5859 u53 53) u63 63) u117 117),Z2047,Z2047⟩,⟨Z3427,Z6903,Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R (R Z4882 u45 45) u63 63) u76 76),Z631,Z631⟩,⟨Z1390,Z5496,Z1390,Z1390⟩,⟨Z2280,(R u61 Z6115 61),Z2280,Z2280⟩,⟨Z3656,(R Z7080 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z800,(R (R (R Z4998 u53 53) u100 100) u117 117),Z800,Z800⟩,⟨(R Z1657 u128 128),Z5633,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2655,Z6518,Z2655,Z2655⟩,⟨(R Z4010 u76 76),(R Z7270 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32942 ok32942)
