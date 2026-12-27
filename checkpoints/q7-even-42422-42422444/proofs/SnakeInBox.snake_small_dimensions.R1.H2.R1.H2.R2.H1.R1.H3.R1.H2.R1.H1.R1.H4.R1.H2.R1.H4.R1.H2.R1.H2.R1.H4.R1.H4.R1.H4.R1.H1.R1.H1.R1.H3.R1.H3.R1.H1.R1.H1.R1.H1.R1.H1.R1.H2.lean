import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981886982677020730) (lf 155653) (lf 155653)) (node (lf 11812520100) (lf 7084387492795500675124) (lf 11812520100) (lf 11812520100)) (node (lf 16040845519) (lf 1117019159881777254) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 855768598575562778) (lf 1728691) (lf 1728691))) (node (node (lf 79174300680324) (lf 810731504266543128) (lf 79174300680324) (lf 79174300680324)) (node (lf 132503030833297) (lf 9150566945342316298294) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 16845635616) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 13556842570) (lf 3449251) (lf 3449251))) (node (node (lf 47832447000599) (lf 98961684070428) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029098) (lf 963875879145603136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 6375596059) (lf 1117012562409111580) (lf 6375596059) (lf 6375596059)) (node (lf 15302434948) (lf 119855223881812) (lf 15302434948) (lf 15302434948)) (node (lf 15906726117) (lf 720652912099065868) (lf 15906726117) (lf 15906726117)) (lf 3424633))) (node (node (node (lf 1597603) (lf 123154631229524) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 1035926877187506228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933443) (lf 1130525561388253192) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 792723700276658212) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 864774696976515096) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8265006138411358617658) (lf 12148170899) (lf 12148170899)) (node (lf 745557) (lf 1130534359360454692) (lf 745557) (lf 745557)) (node (lf 3244303) (lf 7674755366246876266558) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 1035927976698888220) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956087) (lf 8634085138372831739968) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260004) (lf 1130534361910591562) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522881)) (node (node (lf 123708011454617) (lf 810742496564248620) (lf 123708011454617) (lf 123708011454617)) (node (lf 7047012361) (lf 1117021358502264916) (lf 7047012361) (lf 7047012361)) (node (lf 110620845065368920025317422) (lf 76972793987084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83572212072472))) (node (node (node (lf 10000375941) (lf 1080989262411497479) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 8043618185729653817398) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704818709) (lf 1130525561656688652) (lf 5704818709) (lf 5704818709)) (node (lf 17181909236) (lf 11140923430) (lf 17181909236) (lf 17181909236))) (node (node (lf 11879587985) (lf 8412679151501408124952) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 981886979388637242) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 1130514568553513002) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 122052099637318) (lf 3277083) (lf 3277083))) (node (node (lf 87971199107208) (lf 981890277923356700) (lf 87971199107208) (lf 87971199107208)) (node (lf 175926223028256) (lf 8456405068) (lf 175926223028256) (lf 175926223028256)) (node (lf 130857387704486) (lf 82472499068936) (lf 130857387704486) (lf 130857387704486)) (lf 3514795)) (node (node (lf 15235113123) (lf 864785692092792876) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 9150639020528540401750) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 7453340371076686266388) (lf 62129454063665) (lf 62129454063665)) (lf 5637373959))) (node (node (node (lf 10268844169) (lf 6641602569237720039448) (lf 10268844169) (lf 10268844169)) (node (lf 4228243495) (lf 963870381587398710) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 11812012080) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 29138736029715) (lf 9150620972045170425880) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989974220161190) (lf 8634103149472806371386) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287299617) (lf 16443277380) (lf 53332287299617) (lf 53332287299617)) (lf 3309867)) (node (node (lf 981886983751221386) (lf 8456339484) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 126452293746764) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 882780299661443080) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3285391)) (node (node (lf 15369281669) (lf 981879285223211052) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1026943868799320160) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 765694405930991638) (lf 679987) (lf 679987)) (lf 1035922481624170540)))) (node (node (node (node (lf 548899) (lf 1053944574500093959) (lf 548899) (lf 548899)) (node (lf 11812503688) (lf 8043645206227906461748) (lf 11812503688) (lf 11812503688)) (node (lf 62127843434573) (lf 1130480481410842632) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007221) (lf 104464342564896) (lf 2007221) (lf 2007221))) (node (node (lf 139275) (lf 819738700702728216) (lf 139275) (lf 139275)) (node (lf 132504104607889) (lf 9150593966940080570422) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 1130517866417356832) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 14898937944) (lf 3383707) (lf 3383707))) (node (node (lf 100615582834835) (lf 1026919677798285340) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227823600260169882) (lf 1053947873035190336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772442819) (lf 1130525565414785092) (lf 15772442819) (lf 15772442819)) (lf 3440955)) (node (node (lf 1318945) (lf 1080987063388209180) (lf 1318945) (lf 1318945)) (node (lf 56630151012419) (lf 1117015860944044116) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676909) (lf 765688909446594572) (lf 15906676909) (lf 15906676909)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 9329164372) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 98964502904884) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 1130485979237498892) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 11006705700) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 83568521478168) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8855301948771138011194) (lf 12550824099) (lf 12550824099)) (node (lf 794701) (lf 1130507971215212582) (lf 794701) (lf 794701)) (node (lf 3195157) (lf 999903577189843006) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 100064014286876) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 1026926276613275712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 123158188531856) (lf 8412535047308448284716) (lf 123158188531856) (lf 123158188531856)) (node (lf 7047159877) (lf 136347898544212) (lf 7047159877) (lf 7047159877)) (node (lf 132507192090831) (lf 693635712381304852) (lf 132507192090831) (lf 132507192090831)) (lf 83572212531224))) (node (node (node (lf 13221666949) (lf 819738698689249304) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 8633913996089433210934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 1130491477332590612) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105595) (lf 792726999885283370) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 9150548914451132366872) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1080966172667183162) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 138000118644778) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277089) (lf 122052770775128) (lf 3277089) (lf 3277089))) (node (node (lf 32437539397651) (lf 1053947873035026460) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744817) (lf 1035947767908483148) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454243941) (lf 107761266884616) (lf 62129454243941) (lf 62129454243941)) (lf 3457381)) (node (node (lf 55528894275619) (lf 864785694911365164) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314800843) (lf 1008926171754922074) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507191877809) (lf 909808494495481876) (lf 132507191877809) (lf 132507191877809)) (lf 117657073008668))) (node (node (node (lf 352267) (lf 8486276976612030644248) (lf 352267) (lf 352267)) (node (lf 62125695688749) (lf 1053942375476985910) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348761) (lf 1130496975293464602) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952545) (lf 12751405118) (lf 17248952545) (lf 17248952545))) (node (node (lf 29138736029701) (lf 94563100622876) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 8855473085556978401338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709957996704) (lf 16845979722) (lf 123709957996704) (lf 123709957996704)) (lf 3522861)) (node (node (lf 15944730714125) (lf 125351037141020) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1026938369496236116) (lf 15235375299) (lf 15235375299)) (node (lf 130307900334283) (lf 936823495189987336) (lf 130307900334283) (lf 130307900334283)) (lf 3408241)) (node (node (lf 10847144907794593103878) (lf 1026915281496997932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 8855473108646722584676) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7453340372176197894166) (lf 2007267) (lf 2007267)) (lf 98961147199499)))) (node (node (node (node (lf 1335429) (lf 9328820300) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 1026919677798481972) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 1130494775062216712) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 7231979448788838760480) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 8633895965198249279512) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 1026920779055136822) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1130496975964553252) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 15972810856) (lf 3260681) (lf 3260681))) (node (node (lf 819738705199775878) (lf 98964502642716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559221) (lf 8634040102376557953088) (lf 12953559221) (lf 12953559221)) (node (lf 57731139264549) (lf 16845045830) (lf 57731139264549) (lf 57731139264549)) (lf 3244351)) (node (node (lf 53330676293661) (lf 1053967664244621340) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270597) (lf 1080989262411497556) (lf 5973270597) (lf 5973270597)) (node (lf 69826572574827) (lf 9395961868) (lf 69826572574827) (lf 69826572574827)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1008926172627337306) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 9150593965840568942644) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484952) (lf 8191210142822503530532) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436219409) (lf 1008889885857841176) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 981886979388571706) (lf 29140480991253) (lf 29140480991253)) (node (lf 630813) (lf 137999850078246) (lf 630813) (lf 630813)) (node (lf 3227927) (lf 107758045675588) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421454868) (lf 981886979388424220) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935583414) (lf 117653516222540) (lf 105565935583414) (lf 105565935583414)) (node (lf 56631493189671) (lf 138004682096728) (lf 56631493189671) (lf 56631493189671)) (lf 3391829)) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 5973352457) (lf 981902374967394390) (lf 5973352457) (lf 5973352457)) (node (lf 131957436268774) (lf 738671708655091732) (lf 131957436268774) (lf 131957436268774)) (lf 94567328481308))) (node (node (node (lf 319495) (lf 963853888912588824) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 864791189650931766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135254830145746) (lf 1130491477466808342) (lf 135254830145746) (lf 135254830145746)) (node (lf 2105581) (lf 7231979454286396899370) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 8486511163792654336024) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 8412697184591615311930) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269373646) (lf 138000521019440) (lf 123160269373646) (lf 123160269373646)) (lf 3211559)) (node (node (lf 85231410240267290920763402) (lf 117653516156956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595480224) (lf 1117015860944044108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584161895) (lf 9127657480) (lf 7584161895) (lf 7584161895)) (lf 3457383)) (node (node (lf 11611185315) (lf 963864884029325356) (lf 11611185315) (lf 11611185315)) (node (lf 1053962173398212746) (lf 1035947769519194202) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1153054011731837104) (lf 1071938082557460500) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 125351036682251))) (node (node (node (lf 1400971) (lf 6862999526919656341528) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 1008906378532257846) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 137999044624410) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 111063828348996) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190675) (lf 1026915279751708700) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414164371814629418) (lf 9150666026733141884986) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 2056280) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 2214830101) (lf 136347495596060) (lf 2214830101) (lf 2214830101)) (node (lf 6778626117) (lf 1117010363385823316) (lf 6778626117) (lf 6778626117)) (node (lf 131407411765419) (lf 7453151215494289850380) (lf 131407411765419) (lf 131407411765419)) (lf 3359091)) (node (node (lf 15503515811) (lf 1035922480751755308) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 1053967665586847844) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651)) (lf 1026919677798285319)))) (node (node (node (node (lf 1204363) (lf 128649974611979) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 963869282075836468) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670224) (lf 1130507969201946632) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800631) (lf 909815090625691680) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 7896044216647034552344) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 1116992771602710582) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868826) (lf 137999715713060) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 882809987549134910) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 100061195714588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 8634058116775067467840) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 1130517869235929162) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 1080990361923141660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094343) (lf 1080990361923141716) (lf 7047094343) (lf 7047094343)) (node (lf 69826438324327) (lf 855760900920426508) (lf 69826438324327) (lf 69826438324327)) (lf 3473791))) (node (node (node (lf 9463472261) (lf 119855828156506) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059301) (lf 7084387493895012302902) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933397) (lf 1130507969470382092) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477940) (lf 999889283538681892) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14026940557) (lf 1080947480969510936) (lf 14026940557) (lf 14026940557)) (node (lf 169328347742228) (lf 1053944574500241466) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701915) (lf 1130500274902138922) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 107759119564868) (lf 3490073) (lf 3490073))) (node (node (lf 88520954912905) (lf 102263037575196) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819316918) (lf 126450682986572) (lf 12819316918) (lf 12819316918)) (node (lf 131407143526567) (lf 7453115184498247565320) (lf 131407143526567) (lf 131407143526567)) (lf 3244383)) (node (node (lf 11476983971) (lf 8264979109117012951084) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 9150611998930776129622) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 9932685332) (lf 1974385) (lf 1974385)) (lf 105562444922908))) (node (node (node (lf 1368199) (lf 1053925882802176024) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8633941017687197483062) (lf 7449485359) (lf 7449485359)) (node (lf 135254830145686) (lf 1130507970141470742) (lf 135254830145686) (lf 135254830145686)) (node (lf 1153058959936815292) (lf 999892582073565226) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10403111059) (lf 8634103130781108699160) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 9150566947541339553850) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338137) (lf 138000521297968) (lf 6510338137) (lf 6510338137)) (lf 3162411)) (node (node (lf 120409073868947) (lf 126450682920988) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1117018059967332428) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 7674701293364533772296) (lf 8121032805) (lf 8121032805)) (lf 3457387)) (node (node (lf 12148121765) (lf 94566456393772) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 1117012562812010586) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011597390000) (lf 7010483406417541988374) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 131950724382748))) (node (node (node (lf 81000833945388945089052676) (lf 8412526029114077249560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460909) (lf 100064014532662) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 137999044902938) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 720966) (lf 3252619) (lf 3252619))) (node (node (lf 98966248267922) (lf 819754091852234780) (lf 98966248267922) (lf 98966248267922)) (node (lf 105016045559963) (lf 981890277923455040) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913024067) (lf 16443621486) (lf 6913024067) (lf 6913024067)) (lf 3473717)) (node (node (lf 4228128799) (lf 1053959967663112220) (lf 4228128799) (lf 4228128799)) (node (lf 13222035588) (lf 1035947767908483156) (lf 13222035588) (lf 13222035588)) (node (lf 9224444023324234301610) (lf 7453178237092054122508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539315)) (node (node (lf 11208532105) (lf 1080958477025542188) (lf 11208532105) (lf 11208532105)) (node (lf 14966989007) (lf 8855491124144743727206) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 10335485978) (lf 2056403) (lf 2056403)) (lf 864793387331960839))))) (node (node (node (node (node (lf 286725) (lf 1026922976333217799) (lf 286725) (lf 286725)) (node (lf 96768164659336) (lf 837768492375031860) (lf 96768164659336) (lf 96768164659336)) (node (lf 1071978771065200842) (lf 9150666053121420951658) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9224480056518695862450) (lf 909811792090808346) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774698310208405636) (lf 6863008534118911098904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 981884782781349942) (lf 12953460881) (lf 12953460881)) (node (lf 8120901657) (lf 1130507970812559392) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 130855440597066) (lf 3482023) (lf 3482023))) (node (node (lf 84022336846697872777953286) (lf 963869282075574300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029082) (lf 981890277923520576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 1130525565012131902) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 4228112407) (lf 119855223881756) (lf 4228112407) (lf 4228112407)) (node (lf 6912794691) (lf 1026943867054456916) (lf 6912794691) (lf 6912794691)) (node (lf 15906726061) (lf 738667310608580620) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 125351037140999) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1053941275965423668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6107619411) (lf 137997836943368) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 792723701350400036) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 7896071238244798824472) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8412580091001303466042) (lf 12550856883) (lf 12550856883)) (node (lf 745549) (lf 1130496976098770982) (lf 745549) (lf 745549)) (node (lf 3260687) (lf 909831584239665214) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 1053942375476805660) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956079) (lf 9150593972437638709312) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099004218327990436) (lf 138002668650576) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3547567)) (node (node (lf 123708011454609) (lf 6863008545114027376684) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973352517) (lf 128651317035092) (lf 5973352517) (lf 5973352517)) (node (lf 110621361578709332567638062) (lf 82473304375316) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 810731504870522904))) (node (node (node (lf 11074117765) (lf 1080989262411497483) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 8264979114614571089974) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544182333624451366932) (lf 137998105378828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056427) (lf 7231979452087373643814) (lf 2056427) (lf 2056427))) (node (node (lf 14027071633) (lf 8486466127796380549144) (lf 14027071633) (lf 14027071633)) (node (lf 1098981675319574692) (lf 1026922976333430842) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105784551419033653416149022) (lf 1130517867088445482) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 6980042822) (lf 3178785) (lf 3178785))) (node (node (lf 87971199090824) (lf 1008911876090232860) (lf 87971199090824) (lf 87971199090824)) (node (lf 175926222913568) (lf 981902372551442508) (lf 175926222913568) (lf 175926222913568)) (node (lf 135255434215590) (lf 7453160220494521352200) (lf 135255434215590) (lf 135255434215590)) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 8412580083304722071596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1080981566769725526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662138960) (lf 855765298966937620) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 9060384796))) (node (node (node (lf 684626317392527492) (lf 774702704428941336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 981884780365316150) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 1130534358420930582) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018097) (lf 107764890763326) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004465171) (lf 9150666008041444212760) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161174) (lf 8855464078357723643962) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025113761) (lf 2007110) (lf 123710025113761) (lf 123710025113761)) (lf 3375405)) (node (node (lf 18143888236565) (lf 117653516222492) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1117024657037197388) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 936823494653034504) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 9150593961442522431532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 1053965466563592288) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 111060741341206) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053936880133685292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080969471201902599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8412580087702768582708) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 1130488177992351752) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 111061412429856) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 7896026202248525037592) (lf 253969) (lf 253969)) (node (lf 1080969475564863632) (lf 8634103147273783115830) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6107586635) (lf 1130525562998865952) (lf 6107586635) (lf 6107586635)) (node (lf 3178761) (lf 852056) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879251) (lf 1035926877187244060) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559227) (lf 1116998268757901376) (lf 12953559227) (lf 12953559227)) (node (lf 15772442787) (lf 1130534361507938372) (lf 15772442787) (lf 15772442787)) (lf 3473723)) (node (node (lf 35736342749209) (lf 1117015860944044060) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687948871) (lf 123153758814292) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080994218402152620) (lf 792710506137124876) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1008923973604081750) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 1130488178260787212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 7231979450987862016036) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 981868287690899480) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 794653) (lf 137999849930790) (lf 794653) (lf 794653)) (node (lf 3277077) (lf 104460584681534) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233365) (lf 864793387331960860) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251527134608588390430) (lf 1035933475868033088) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616135) (lf 138003608223832) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 1008911880453030032) (lf 8633895976193365557292) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5973254153) (lf 8412697199984778100822) (lf 5973254153) (lf 5973254153)) (node (lf 132507192058063) (lf 87970862596116) (lf 132507192058063) (lf 132507192058063)) (lf 1026904287253135384))) (node (node (node (lf 13221798021) (lf 837753097467166744) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 9150422830154240180278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 1130517865612050452) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 111062083518506) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 963853891597418520) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319459988) (lf 102263037788218) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123710025195727) (lf 1130534359763107882) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 130849266532440) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 1080969471201902620) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194305052832) (lf 1080983764853276748) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500755045) (lf 9127378952) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 55528894341157) (lf 94563637755948) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 1026940570264436826) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057660081) (lf 936830092259754004) (lf 132507057660081) (lf 132507057660081)) (lf 119856096296988))) (node (node (node (lf 614411) (lf 8855211858086892765208) (lf 614411) (lf 614411)) (node (lf 35737416605713) (lf 1116992771199696950) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120901719) (lf 1130500273828397082) (lf 8120901719) (lf 8120901719)) (node (lf 17248952513) (lf 12751536190) (lf 17248952513) (lf 17248952513))) (node (node (lf 46732801155093) (lf 94563637493788) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1035930177333149754) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 16443375696) (lf 140752589668512) (lf 140752589668512)) (lf 3178801)) (node (node (lf 1946378261) (lf 126450682986524) (lf 1946378261) (lf 1946378261)) (node (lf 1017928978064244931) (lf 1035945568885194836) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307900137643) (lf 936823496263729160) (lf 130307900137643) (lf 130307900137643)) (lf 3441009)) (node (node (lf 10847144912193109417990) (lf 8634112148975479734316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 855766398478565398) (lf 2007251) (lf 2007251)) (lf 98965106884660)))) (node (node (node (node (lf 1597573) (lf 119856096297036) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1035926877187440692) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429430990) (lf 1130496974085505032) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147447) (lf 7453340377673756033056) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 819738703521300504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 8634112154473037873206) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 1130500274499485732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 882809985267433534) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 837769590141796380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559213) (lf 9150548936441364922432) (lf 12953559213) (lf 12953559213)) (node (lf 55531981545509) (lf 138003608223814) (lf 55531981545509) (lf 55531981545509)) (lf 3277119)) (node (node (lf 35736342700049) (lf 1080989262411497500) (lf 35736342700049) (lf 35736342700049)) (node (lf 7047012421) (lf 1117018059967332436) (lf 7047012421) (lf 7047012421)) (node (lf 69826572574823) (lf 9396092940) (lf 69826572574823) (lf 69826572574823)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1035947770123173978) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 8855464075059188760628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 855774096133701668) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 1026904284635758616) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 1008908577555447866) (lf 169328347856932) (lf 169328347856932)) (node (lf 12839366270349736509468) (lf 1130525563401519142) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3277079) (lf 107759119417412) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929301) (lf 1008908577555300380) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565935583414) (lf 119852807913548) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029808136231) (lf 138003608305758) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 2886000675) (lf 837764093791649836) (lf 2886000675) (lf 2886000675)) (node (lf 7047094281) (lf 8634085150467459645526) (lf 7047094281) (lf 7047094281)) (node (lf 131957436268750) (lf 747678907909849108) (lf 131957436268750) (lf 131957436268750)) (lf 98965106622492))) (node (node (node (lf 581639) (lf 981868287690506264) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8043645207327418089526) (lf 3288719403) (lf 3288719403)) (node (lf 122060220809366) (lf 1130496975025029142) (lf 122060220809366) (lf 122060220809366)) (node (lf 2105533) (lf 855777393594843178) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 8634085116382599184408) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8486484160886587736122) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340878) (lf 1130514568956166192) (lf 123160269340878) (lf 123160269340878)) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 119852807847964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 123153758814284) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8121032807) (lf 7231979435594699227144) (lf 8121032807) (lf 8121032807)) (lf 3359083)) (node (node (lf 12148056227) (lf 1035922479140995116) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478159274122) (lf 8855491117547673960538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085498367919390896) (lf 5903651740395191353366) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 126453166161948))) (node (node (node (lf 1663115) (lf 810731501447970840) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1026920777310175286) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 1130514567479771162) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 13154058308) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190661) (lf 1035922479140667420) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414164371814629402) (lf 1080966173606936634) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 16443490398) (lf 6913040483) (lf 6913040483)) (lf 3375413)) (node (node (lf 2214830093) (lf 8456405020) (lf 2214830093) (lf 2214830093)) (node (lf 6778691653) (lf 117656200593492) (lf 6778691653) (lf 6778691653)) (node (lf 129207851638955) (lf 666609716570521612) (lf 129207851638955) (lf 129207851638955)) (lf 3391859)) (node (node (lf 15503646887) (lf 8855491092258906521644) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 9150666049822886068324) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 720660608680460314) (lf 2023635) (lf 2023635)) (lf 1026919677798285323)))) (node (node (node (node (lf 1597579) (lf 131948912148491) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 981883680853753908) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131956429430928) (lf 137997836664840) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986798679) (lf 909815092638990368) (lf 7986798679) (lf 7986798679))) (node (node (lf 113259362467974) (lf 8043618169236979400728) (lf 113259362467974) (lf 113259362467974)) (node (lf 12282405043) (lf 864793388137316410) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331803290) (lf 1130514568150859812) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293453) (lf 909831583300108350) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 963870381587218460) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 8855419045659984740416) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 138002265997386) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375425)) (node (node (lf 87046201075363972919787536) (lf 128651317035036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436399625) (lf 1117019159478976596) (lf 5436399625) (lf 5436399625)) (node (lf 61030076833871) (lf 855760901994168332) (lf 61030076833871) (lf 61030076833871)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 119856096591962) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 837769591349788726) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385285) (lf 137998105100300) (lf 5973385285) (lf 5973385285)) (node (lf 140754200477940) (lf 90166933520420) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10805715081) (lf 1116976278525345816) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995749) (lf 1080966172667117626) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701911) (lf 16845717546) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 1071964470836527172) (lf 3162395) (lf 3162395))) (node (node (lf 720660063086346376) (lf 105558217064476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 128649974677580) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 81372987424776) (lf 135805726941351) (lf 135805726941351)) (lf 3277151)) (node (node (lf 12013854883) (lf 8486340038001930223660) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1026938371241181270) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913489) (lf 111060607123476) (lf 62129856913489) (lf 62129856913489)) (lf 5100503047))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969052184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 9150449851752004452406) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 137998776188950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826438225983) (lf 93465468403754) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 8855464059666025971736) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 981886981804605498) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 1130534360165761072) (lf 6510338081) (lf 6510338081)) (lf 3195179)) (node (node (lf 102264984453258) (lf 128649974611996) (lf 102264984453258) (lf 102264984453258)) (node (lf 5570601027) (lf 125352782102604) (lf 5570601027) (lf 5570601027)) (node (lf 8121098345) (lf 855758701897170952) (lf 8121098345) (lf 8121098345)) (lf 3539307)) (node (node (lf 15369347237) (lf 8486466138791496826924) (lf 15369347237) (lf 15369347237)) (node (lf 5436448837) (lf 8634103170363527299168) (lf 5436448837) (lf 5436448837)) (node (lf 974947) (lf 7010501420816051503126) (lf 974947) (lf 974947)) (lf 837764098019508268))) (node (node (node (lf 81000834017446539126980612) (lf 8486313005409049673752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 8043744286519220420662) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 1130494776672829472) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 852038) (lf 3260675) (lf 3260675))) (node (node (lf 98966046916740) (lf 837768490630152220) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648923) (lf 1008911876090331200) (lf 103916399648923) (lf 103916399648923)) (node (lf 15504023779) (lf 16846274670) (lf 15504023779) (lf 15504023779)) (lf 3522869)) (node (node (lf 6375612447) (lf 1117010363385823260) (lf 6375612447) (lf 6375612447)) (node (lf 125357547602052) (lf 1053962166686400596) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224435015574619766954) (lf 693631314334793740) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3252619)) (node (node (lf 11879637129) (lf 7084369478396991160372) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 9150639029324633423974) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 10335617050) (lf 2056371) (lf 2056371)) (lf 102259682131975))))) (node (node (node (node (node (lf 286739) (lf 1026922976333217803) (lf 286739) (lf 286739)) (node (lf 11141415048) (lf 8412553066105004310580) (lf 11141415048) (lf 11141415048)) (node (lf 1712209) (lf 1117021358905032810) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 909811794104107034) (lf 2040053) (lf 2040053))) (node (node (lf 94567664820362) (lf 7084369463003828371480) (lf 94567664820362) (lf 94567664820362)) (node (lf 16174817457) (lf 8412724203990356328502) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 137999447277600) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 13959364688) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 981883680853491740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150619963546) (lf 1008911876090396736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007363) (lf 138001460822078) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 6375596055) (lf 1026943867054456860) (lf 6375596055) (lf 6375596055)) (node (lf 6912860231) (lf 1035951066443415636) (lf 6912860231) (lf 6912860231)) (node (lf 16175177957) (lf 738667311682322444) (lf 16175177957) (lf 16175177957)) (lf 3473785))) (node (node (node (lf 1089541) (lf 125351037141003) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1080962874132299828) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 1130534357481406472) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 111061680865316) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 9150449835259330035736) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8486367067296275890234) (lf 12282388643) (lf 12282388643)) (node (lf 745501) (lf 1130500274633703462) (lf 745501) (lf 745501)) (node (lf 3293455) (lf 909831585313407038) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 1080963973643681820) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956063) (lf 8634103152771341254720) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074083391570215076) (lf 1130525566220091472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457347)) (node (node (lf 105563922038928) (lf 7084369473998944649260) (lf 105563922038928) (lf 105563922038928)) (node (lf 7047094341) (lf 1117024657037197396) (lf 7047094341) (lf 7047094341)) (node (lf 110621361578709332299202606) (lf 675621313871790100) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 810731505138958360))) (node (node (node (lf 13221601413) (lf 774702701744455704) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 8412553067204515938358) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 1130534357749841932) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 91266445148198) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 8634040080386325397528) (lf 14027202705) (lf 14027202705)) (node (lf 1098981675319574676) (lf 1035930175722389562) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 105785658228184424664121374) (lf 138000118513706) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 999913472794493008) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1026926274868150300) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1008926169741606988) (lf 106115691421873) (lf 106115691421873)) (node (lf 135255904018598) (lf 7453178234893030866952) (lf 135255904018598) (lf 135255904018598)) (lf 3391845)) (node (node (lf 1351717) (lf 8855301941074556616748) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 8634085152666482901082) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792662138928) (lf 882786896731209748) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 5637373963))) (node (node (node (lf 106507) (lf 7895981166252251250712) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1026920777310109750) (lf 7449600047) (lf 7449600047)) (node (lf 6510288983) (lf 1130491477735243802) (lf 6510288983) (lf 6510288983)) (node (lf 17249018081) (lf 111063425695806) (lf 17249018081) (lf 17249018081))) (node (node (lf 29139004497941) (lf 810742494416699420) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 1026922978078392378) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345375905) (lf 2056262) (lf 141302345375905) (lf 141302345375905)) (lf 3391789)) (node (node (lf 18143888236557) (lf 119852807913500) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 981902372551442516) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 74772696842248) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342703)) (node (node (lf 1368103) (lf 8634103141776224976940) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 1080987064327864416) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 10067050518) (lf 2023669) (lf 2023669)) (lf 1080958476085460999)))) (node (node (node (node (lf 1138821) (lf 5637767175) (lf 1138821) (lf 1138821)) (node (lf 58826892337187) (lf 98961684267060) (lf 58826892337187) (lf 58826892337187)) (node (lf 6510223377) (lf 1130491476527284232) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 10738139168) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 8412535036313332006936) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 8855464076158700388406) (lf 1466419) (lf 1466419)) (node (lf 6107586587) (lf 1130534359092019232) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 15972810840) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 1080962874132037660) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 105561572671552) (lf 12685107381) (lf 12685107381)) (node (lf 8634112179769926238370) (lf 138002265882694) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162431)) (node (node (lf 35736342732825) (lf 123153758814236) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 1035953265466703956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 792710507210866700) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1035945571368353878) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 1130491476795719692) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 855774093852000292) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 963853888913047576) (lf 3288604689) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 864793391492759610) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696397) (lf 1130514568285077542) (lf 696397) (lf 696397)) (node (lf 3162391) (lf 1071961172301512766) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 102259682131996) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251522628260181950494) (lf 1053947874377547840) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616103) (lf 16442523736) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 7046995977) (lf 8634058128869695373398) (lf 7046995977) (lf 7046995977)) (node (lf 131407411994831) (lf 7453205263087864905748) (lf 131407411994831) (lf 131407411994831)) (lf 1053925885017407512))) (node (node (node (lf 73735) (lf 83567984214040) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 837769594705231926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 1130534358286712852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056381) (lf 11409227818) (lf 2056381) (lf 2056381))) (node (node (lf 5570207763) (lf 981868290106933272) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8043744288718243676218) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 16845766704) (lf 123710025162959) (lf 123710025162959)) (lf 3195173)) (node (node (lf 32437673615379) (lf 105561572507676) (lf 32437673615379) (lf 32437673615379)) (node (lf 1153027620231151792) (lf 119855223881804) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274597) (lf 111059801817096) (lf 7047274597) (lf 7047274597)) (lf 3359079)) (node (node (lf 55528894275589) (lf 981879282807177260) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982089117834) (lf 8634112174264247173210) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419117745) (lf 81370840498196) (lf 141303419117745) (lf 141303419117745)) (lf 123154631229468))) (node (node (node (lf 1155211) (lf 9150359763266782461976) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 100064014467126) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401625) (lf 16845586458) (lf 5973401625) (lf 5973401625)) (node (lf 17248821441) (lf 130854635290686) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801187861) (lf 963864884028997660) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 8855491099955487916090) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564843680) (lf 16846028880) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211569)) (node (node (lf 1946378253) (lf 128649974677532) (lf 1946378253) (lf 1946378253)) (node (lf 46734412128323) (lf 1053959967663112276) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407411962059) (lf 74773770731528) (lf 131407411962059) (lf 131407411962059)) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 8855473077860397006892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 8855491123045232099428) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 909809594007109654) (lf 2007219) (lf 2007219)) (lf 98961684070411)))) (node (node (node (node (lf 1335431) (lf 125351037075463) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1053941275965358132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751184) (lf 1130500272620437512) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800679) (lf 855771896036704288) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 7084387477402337886232) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 1035927978309894198) (lf 3557187603) (lf 3557187603)) (node (lf 120410684874907) (lf 16845668388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7674728344649111994430) (lf 3178765) (lf 3178765))) (node (node (lf 7896026202252887867526) (lf 864791188308672540) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 8412697187890150195264) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 16845176902) (lf 57731139018789) (lf 57731139018789)) (lf 3309887)) (node (node (lf 53330676293657) (lf 125352782102556) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294601) (lf 125352782102612) (lf 4765294601) (lf 4765294601)) (node (lf 62129856897103) (lf 7231979437793722482700) (lf 62129856897103) (lf 62129856897103)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 1035947770391609434) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1026919679543509044) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1130500272888872972) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 909817289648947236) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 1035911484024717336) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856916) (lf 1026922976333365306) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 137999850209318) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 936856480538820676) (lf 3293463) (lf 3293463))) (node (node (lf 84122774184073) (lf 1026922976333217820) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466746) (lf 123151745450060) (lf 12886466746) (lf 12886466746)) (node (lf 108203214782563847118798918) (lf 1130534363252768862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490135)) (node (node (lf 3422871587) (lf 837764094328520748) (lf 3422871587) (lf 3422871587)) (node (lf 7047159817) (lf 8855446079352376918102) (lf 7047159817) (lf 7047159817)) (node (lf 131957436235982) (lf 765693306419363860) (lf 131957436235982) (lf 131957436235982)) (lf 98965375057948))) (node (node (node (lf 1122439) (lf 1026904284635299864) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8412580088802280210486) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951382) (lf 1130500273559961622) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 8781505956480817807402) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 9150593950447406153752) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 8634058113476532584506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177982670) (lf 1130517867491098672) (lf 122610177982670) (lf 122610177982670)) (lf 3260711)) (node (node (lf 85232590957989897477251082) (lf 123151745384476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620096835744) (lf 1035953265466703948) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 66528037642341) (lf 855758700689211400) (lf 66528037642341) (lf 66528037642341)) (lf 3391851)) (node (node (lf 15369281699) (lf 1053936877918912556) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 1053962168028708954) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445818464107209818288) (lf 7010456384819777716246) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 128649974218763))) (node (node (node (lf 1155085) (lf 7896017195049270280216) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 1053942375477051446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 1130517866014703642) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 13154189380) (lf 3219847) (lf 3219847))) (node (node (lf 810731505810817156) (lf 1053936877918584860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414162721943142426) (lf 1116994970625966138) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 16846143582) (lf 7181475939) (lf 7181475939)) (lf 3391797)) (node (node (lf 2214846491) (lf 981902372551442460) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1008926169741606996) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023324234498250) (lf 7453160222693544607756) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424627)) (node (node (lf 1035927981061849222) (lf 1053936879261270060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 1080989263351119972) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603)) (lf 1026920777309929479)))) (node (node (node (node (lf 1335443) (lf 131950724382796) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 1008905279020630068) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839167571) (lf 1130514566271811592) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 765702102512386084) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 8412553050711841521688) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 864793388674187322) (lf 12550840499) (lf 12550840499)) (node (lf 1126020317460381850) (lf 1130517866685792292) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162383) (lf 936853181466984510) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1008906378532012060) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 981890280339488832) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727093284) (lf 1130525565817438282) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408193)) (node (node (lf 106113677861009) (lf 1117024657037197340) (lf 106113677861009) (lf 106113677861009)) (node (lf 7047159879) (lf 126452293746772) (lf 7047159879) (lf 7047159879)) (node (lf 69826438324303) (lf 909804095509413900) (lf 69826438324303) (lf 69826438324303)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 1026943867054456839) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 837769591886659638) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973385237) (lf 1130514566540247052) (lf 5973385237) (lf 5973385237)) (node (lf 140754200477940) (lf 111061815083046) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11879456905) (lf 83571340115992) (lf 11879456905) (lf 11879456905)) (node (lf 103915996995733) (lf 102263037722682) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364451415) (lf 1130507971483648042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 114355115524166) (lf 3195163) (lf 3195163))) (node (node (lf 87971199107220) (lf 105558753935388) (lf 87971199107220) (lf 87971199107220)) (node (lf 35738356162593) (lf 131948912214092) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255904018658) (lf 7453151213295266594824) (lf 135255904018658) (lf 135255904018658)) (lf 3318163)) (node (node (lf 15235080355) (lf 837764097147093036) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 9150621006130030886998) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 9932832788) (lf 62129856913457) (lf 62129856913457)) (lf 5100503051))) (node (node (node (lf 9731907717) (lf 1116976278524887064) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 864791192469504054) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348821) (lf 1130514567211335702) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 111062486171696) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161207443) (lf 9150611964845915668504) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 8412724206189379584058) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 16443228222) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 119857170497674) (lf 131948912148508) (lf 119857170497674) (lf 119857170497674)) (node (lf 5033746499) (lf 1080990361923141708) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 882780298453483528) (lf 1925227) (lf 1925227)) (lf 3162479)) (node (node (lf 12148056197) (lf 9150548925446248644652) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 8855464099248444571744) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7453223278585886048278) (lf 974899) (lf 974899)) (lf 94563100622859))) (node (node (node (lf 81000834017453136398098442) (lf 8855247886883911794712) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174686381) (lf 963870384271835190) (lf 16174686381) (lf 16174686381)) (node (lf 8120967257) (lf 1130496975696117792) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 114362765934666) (lf 3293443) (lf 3293443))) (node (node (lf 98966248267908) (lf 864790088797028380) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399583387) (lf 1026926274868248640) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772459235) (lf 138001460543550) (lf 15772459235) (lf 15772459235)) (lf 3359031)) (node (node (lf 2080595991) (lf 1035947767908483100) (lf 2080595991) (lf 2080595991)) (node (lf 125357547602052) (lf 1080983764853276756) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444022773874507946) (lf 87970325725196) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3375481)) (node (node (lf 11879620745) (lf 819754093865517108) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 1053968765098475622) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7231979445490303877146) (lf 1859795) (lf 1859795)) (lf 981886979388424199))))) (node (node (node (node (node (lf 548883) (lf 1035930178205564986) (lf 548883) (lf 548883)) (node (lf 11812520072) (lf 837768495193604148) (lf 11812520072) (lf 11812520072)) (node (lf 53331750412365) (lf 1117024657439916144) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 7453223284083444187168) (lf 2007269) (lf 2007269))) (node (node (lf 94567463469188) (lf 819738700165857304) (lf 94567463469188) (lf 94567463469188)) (node (lf 16174686353) (lf 8634085132875273601078) (lf 16174686353) (lf 16174686353)) (node (lf 6376087627) (lf 1130514567882424352) (lf 6376087627) (lf 6376087627)) (node (lf 3547567) (lf 13959495760) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 1008905279020367900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224218816401005428890) (lf 1026926274868314176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 1130534361105285182) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 6375858207) (lf 1035951066443415580) (lf 6375858207) (lf 6375858207)) (node (lf 6912925767) (lf 1053965465221333076) (lf 6912925767) (lf 6912925767)) (node (lf 16175177901) (lf 765688908372852748) (lf 16175177901) (lf 16175177901)) (lf 3506553))) (node (node (node (lf 872488965) (lf 126453166162004) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1116991671688134708) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 1130484879725854732) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 11006574628) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 864774699795087384) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8633941019886220738618) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 16845684774) (lf 794709) (lf 794709)) (node (lf 3178773) (lf 8781560010671462629438) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 1116992771199516700) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 8855464081656258527296) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820014244) (lf 138002668781648) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211591)) (node (node (lf 123156108083344) (lf 819749695819005996) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436383241) (lf 131949851967572) (lf 5436383241) (lf 5436383241)) (node (lf 132507192090855) (lf 84672327663636) (lf 132507192090855) (lf 132507192090855)) (lf 83571944095768))) (node (node (node (lf 11074183301) (lf 810731499300290584) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 8486340043499488362550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 1130488178797658132) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 792726998811541546) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 8855401009271242670104) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1053944574500307002) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105785658223678075989245982) (lf 1130525563669954602) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 114356189331536) (lf 3244321) (lf 3244321))) (node (node (lf 32437673631771) (lf 1035933474257109020) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691323553) (lf 1026940568519524428) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 87970057289736) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613)) (node (node (lf 29140078338083) (lf 9150449846254446313516) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206509461699) (lf 8855446081551400173658) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792259289136) (lf 81369766608916) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 9328820252))) (node (node (node (lf 221195) (lf 8412490000317058220056) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1035927976699068470) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1130494776270176282) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 114361960628286) (lf 17249018049) (lf 17249018049))) (node (node (lf 46731190542357) (lf 819749693805658140) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 8634112156672061128762) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140752589668560) (lf 16443326538) (lf 140752589668560) (lf 140752589668560)) (lf 3440941)) (node (node (lf 2214830107) (lf 123151745450012) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 1008923970718318676) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245347) (lf 74773770584072) (lf 131407546245347) (lf 131407546245347)) (lf 3375473)) (node (node (lf 10846928735012479320070) (lf 8855464070661142249516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 1117015861346893920) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 10067181590) (lf 2056437) (lf 2056437)) (lf 94567329153068)))) (node (node (node (node (lf 1204357) (lf 5637767179) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 1008905279020564532) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353743) (lf 1130493675550572552) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 10738270240) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 8486322012608304431128) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 9150611981338590085174) (lf 3691421747) (lf 3691421747)) (node (lf 6107521051) (lf 1130494776941264932) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 14899019870) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 1116991671687872540) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107373) (lf 8412679173491640680512) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 138002668585030) (lf 1876069) (lf 1876069)) (lf 3211583)) (node (node (lf 53328528777241) (lf 1035953265466703900) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436399685) (lf 1053967664244621396) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929895) (lf 111060070252556) (lf 62129856929895) (lf 62129856929895)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 117657073336406) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 981883683269722164) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 1130493675819008012) (lf 14430134467) (lf 14430134467)) (node (lf 66528440295513) (lf 7453340379872779288612) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5436088337) (lf 981868287690965016) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 102260219150394) (lf 1482805) (lf 1482805)) (node (lf 696349) (lf 1130517866820010022) (lf 696349) (lf 696349)) (node (lf 3211543) (lf 936856480001867844) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233353) (lf 102260219002908) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691405495) (lf 1116998269160849472) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273252903) (lf 16845176920) (lf 57731273252903) (lf 57731273252903)) (lf 3277139)) (node (node (lf 2617548835) (lf 819749698637578284) (lf 2617548835) (lf 2617548835)) (node (lf 7047159889) (lf 8855419057754612645974) (lf 7047159889) (lf 7047159889)) (node (lf 1080995317913796814) (lf 720657310145576980) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 94560953008139))) (node (node (node (lf 188423) (lf 83568521084952) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 864791189114060854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976631447) (lf 1130488178931875862) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105589) (lf 11409358890) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 8412724187497681911832) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8265123232001670463546) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099727) (lf 1130507971886301232) (lf 122610245099727) (lf 122610245099727)) (lf 3162407)) (node (node (lf 50031738740763) (lf 5637767196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231151776) (lf 1026943867054456908) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 9127526408) (lf 66528037642343) (lf 66528037642343)) (lf 3408231)) (node (node (lf 10773132750418740527108) (lf 94566456328236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053955576127045770) (lf 8855473103149164445786) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837136) (lf 1071938082557329428) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 125351036682247))) (node (node (node (lf 1269899) (lf 774702707247513624) (lf 1269899) (lf 1269899)) (node (lf 62125695672337) (lf 981884780365381686) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882073) (lf 1130507970409906202) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 13153910852) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 981879282806915100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 1053944575842664506) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589553824) (lf 2007128) (lf 140752589553824) (lf 140752589553824)) (lf 3244337)) (node (node (lf 18143888187405) (lf 131948912214044) (lf 18143888187405) (lf 18143888187405)) (node (lf 5704884293) (lf 1080981565829988436) (lf 5704884293) (lf 5704884293)) (node (lf 131407411962027) (lf 81373255860236) (lf 131407411962027) (lf 131407411962027)) (lf 3482023)) (node (node (lf 12282290339) (lf 9150620983040286703660) (lf 12282290339) (lf 12282290339)) (node (lf 7449731147) (lf 9150639028225121796196) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 87971265249306) (lf 2056439) (lf 2056439)) (lf 98965375320116)))) (node (node (node (node (lf 1597575) (lf 125351037075467) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 98964502839348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131955422773392) (lf 16845438984) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523800663) (lf 855771897110446112) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 837753099212242968) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1053942376819408950) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 1130507971080994852) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 882809986475393086) (lf 3195149) (lf 3195149))) (node (node (lf 963870386017198214) (lf 100060658843676) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 864795044787683500) (lf 8486484164185122619456) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1603338648727339076) (lf 138004682096710) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3326271)) (node (node (lf 87045020344130017658339344) (lf 1053968763756265500) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352519) (lf 1053968763756265556) (lf 5973352519) (lf 5973352519)) (node (lf 69826572574799) (lf 7453340366678639755276) (lf 69826572574799) (lf 69826572574799)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 1053962168901124186) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 1035926878798266420) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933445) (lf 16845471756) (lf 5704933445) (lf 5704933445)) (node (lf 206716307046488) (lf 909817290588504100) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11879456909) (lf 1053925882802634776) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 1035930175722324026) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 936856481612562500) (lf 3326231) (lf 3326231))) (node (node (lf 88520954929289) (lf 1053944574500093980) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886466742) (lf 125351037141068) (lf 12886466742) (lf 12886466742)) (node (lf 108203214782563847118798886) (lf 138004682096744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178845)) (node (node (lf 11476967587) (lf 8043618180232095678508) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 131407344877774) (lf 792714904183635988) (lf 131407344877774) (lf 131407344877774)) (lf 102258473926663))) (node (node (node (lf 1237127) (lf 1035911484024258584) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 8486367065097252634678) (lf 4228259887) (lf 4228259887)) (node (lf 135254360342678) (lf 16845553686) (lf 135254360342678) (lf 135254360342678)) (node (lf 1941693) (lf 909820589123387434) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 8486529178191163850776) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 8855419042361449857082) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 1130525564072607792) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 85232590957989897410068490) (lf 125351037075484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1080989262411497548) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 7453340364479616499720) (lf 7584161893) (lf 7584161893)) (lf 3441003)) (node (node (lf 125905692565667) (lf 1116987273641623596) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448843) (lf 1080983765792981082) (lf 5436448843) (lf 5436448843)) (node (lf 1153054011731607728) (lf 87970996813846) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 131948911755271))) (node (node (node (lf 80999653353768227677749252) (lf 8043591147639215128600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 1116992771199762486) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120901717) (lf 1130525562596212762) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 13556596806) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 1116987273641295900) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 105558754033728) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181492323) (lf 2007144) (lf 7181492323) (lf 7181492323)) (lf 3424565)) (node (node (lf 2214846487) (lf 1026938369496236060) (lf 2214846487) (lf 2214846487)) (node (lf 15302435010) (lf 1026940568519524436) (lf 15302435010) (lf 15302435010)) (node (lf 9224444023324234498218) (lf 84671790792716) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473779)) (node (node (lf 11879637157) (lf 9150666019036560490540) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 1117018060370149476) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 111061009776666) (lf 2056419) (lf 2056419)) (lf 1026920777309929483)))) (node (node (node (node (lf 1597587) (lf 117657073008724) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204810) (lf 1026919677798547508) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6107603027) (lf 1130517864806744072) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 765702103586127908) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 837753102030815256) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 8043645209526441345082) (lf 12148170915) (lf 12148170915)) (node (lf 794715) (lf 1130525563267301412) (lf 794715) (lf 794715)) (node (lf 3211535) (lf 104460584534078) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1026920777309929500) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 8412724209487914467392) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260036) (lf 138002266128458) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440961)) (node (node (lf 123705863905425) (lf 136347898544156) (lf 123705863905425) (lf 123705863905425)) (node (lf 5973270537) (lf 1080992560946430036) (lf 5973270537) (lf 5973270537)) (node (lf 69826438324271) (lf 909804096448970764) (lf 69826438324271) (lf 69826438324271)) (lf 83571943637016))) (node (node (node (lf 13221568645) (lf 1026943867054456843) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 7896044233139708969014) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130517865075179532) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712122612) (lf 11140792358) (lf 16712122612) (lf 16712122612))) (node (node (lf 14026940553) (lf 8265105198911463276568) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 963872580610719802) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418639) (lf 138000118366250) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 114356189265990) (lf 3244315) (lf 3244315))) (node (node (lf 84122707067016) (lf 963875879145439260) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 136347495596108) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 666607517547266056) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687)) (node (node (lf 12013887651) (lf 864785691555921964) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1035945570495938646) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 9932963860) (lf 62129856716849) (lf 62129856716849)) (lf 9328754716))) (node (node (node (lf 10268778629) (lf 83571339657240) (lf 10268778629) (lf 10268778629)) (node (lf 7449468971) (lf 100061195894838) (lf 7449468971) (lf 7449468971)) (node (lf 5973401685) (lf 1130517865746268182) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563640382) (lf 11811881008) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 1026904286380720152) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 8634085135074296856634) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288929) (lf 16845881406) (lf 6510288929) (lf 6510288929)) (lf 3260715)) (node (node (lf 119859250946186) (lf 136347495530524) (lf 119859250946186) (lf 119859250946186)) (node (lf 97322144410151951708749891) (lf 1117019159478976588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61030076604459) (lf 7674728314962298044424) (lf 61030076604459) (lf 61030076604459)) (lf 3244399)) (node (node (lf 15369412773) (lf 8486484153190006341676) (lf 15369412773) (lf 15369412773)) (node (lf 5167947789) (lf 9150612004428334268512) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 738672808166719510) (lf 811059) (lf 811059)) (lf 94563637493767))) (node (node (node (lf 774698310208405636) (lf 9150395792063801491480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607917) (lf 8486484158687564480566) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288921) (lf 1130500274231050272) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 13556711498) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 98961147199516) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 105561572606016) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (lf 3408183)) (node (node (lf 4228112411) (lf 1053962166686400540) (lf 4228112411) (lf 4228112411)) (node (lf 125357547602052) (lf 1117012562409111636) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177963) (lf 7453205258689818394636) (lf 16175177963) (lf 16175177963)) (lf 3408249)) (node (node (lf 96768164659336) (lf 8043600170231632674868) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 9150666050922397696102) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 855768597501820954) (lf 1859763) (lf 1859763)) (lf 981886982408585274))))))
set_option maxRecDepth 524288 in
private def p24853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e2231ecf7f0476022c2f785f70a8e05846668cfb0c96192431e85d50fc608a46158c3f0b7e3ed23f1c64313d627c42c887e28c7b3e940b082590c9219142fc85ef0bce3b947d1822913be27c431e845113de276c25e846b1a553e8e0348c31185631047d68f9c9377096432386450c86277c4dd89eb13e216447d14f8f8d3a1e2c34a423b9f1e022c11d8fbd98263eee65f8fb9873e331211dc6470c8601c410f823b1efd3e3e02b864d0c92191c3218f8f00e2087c11183351efe00440598063026e0d527c7c08b0bde17dc2a3816119f63334325864918d23e3c2e88fb49f6f191c3218aeb0b222b9a7dac6470c8a2f3c574814b13313ece03983f707a13d361fb8f4c9f630fbc1f98d0c9f5f19e40a78faa9f5b1b4c0c086791f571a84049423b80da191c321821f047607fa7d1c1610c8e0cd419c833b059a09dc37586710d3a1b3c04981eb1f453ea6323864317f22ba410782749f4f023c13a4fa580a2014c6554fa3829e319a7d0c3f901353e7e0d682229f3b06cc0f44f9b844a020a7a6c06d0c8a190c1e84c37841e2ba24fcc249010527ce1ae844b07191f862968cd882c301bc0b0408b99f6191c0458f7f1f3e1f8419a833905b607cc66686490c9a0d543228c37045227cc7728f5f1f3927ce32586490baa1f8c3f3c5bf0b7a349a3f1c64313da27e44f947e199f63e7c0458f7f00b2191c7a6833506720b6c0f98ccd186e0cec32282291f360f841f483f50fc2026c06181a309a234923f0c6430fce1f8c2cc87e093f316644fc4f4d8c9a19243238f4c9f3701a411480a31f353e7e0458f7f1eda32ea7cac05b0002040a7c9c07704e61a5c7c6c78d0dd93ba60398c6b87ee026a62ac77b0d611d7632586490ba11bc6358867f8ef61a82045cf8d18d601b47c5805919f619343248647066a0ce404d833b06aa0b6c7af8f95044a022a047c67f0de1022e1f0864b0c92191c32286431dd2022c0478f9318aa09cc37586710eba3e7477283fd0baa3e7c0be8c5f18ba16fc2af8aed029e2f4a7cfcc7518e631c42df855f0b4214ac63c4f9d9f3a31dc0c28c4e9f3b05f40c08c609dd333347cc83e11f3602a432586490c8a07e40f98c0b18363e5c2e88c2307ee3ba42de852b179d3e6e12c8f5b009e014c62d4f9980ce01a46344f97816202a460f4f9580863e46036808298d701b47c5805919f61934325864704920cd419c833b05b63e3404d8f5f1f2232ec62b8ccd18da097c0be806707c201b40278f5b01523d9c60b4c5598d605f462a4f9398d205f46294f91999a3e4464a4f5380da3d4a7c8c22719751ab63c586ac9f1f16f46644f8d8c9a192432380b51e993e2e32386430372088a7c4c45102253e1e03680809f0b05f40814f8384e63c2c0f34f818f161b3a7bfc64d0c96191c321824d04a201c40db82229efb1e3434f4f7b8c8e0d1c19a4f798d8606627aacf5502ca01b46224f4f8bf617bc02b805905ca3d3a7bbc04300fd1b5606881108d671acc3b086d49eeb040c02d86ad0f161a2a7b9c6c51ee31e343544f6f8f261dc27b6c6470c863dae038821e9ed301b47b3c03901053d9633f86d69ec71e543aac78f0ea93d8636b80930cfe1a920b0c6470c8a05827afc6470c8a057e037815e9ebb06cc0f3416181b205827adc2731eb3024c7abc6eb0f161a727aac16302ca31346228f53808201fa7a8c3f11a2d3d3e32383388edb1e642e286838d061db27a6c35506693d2e306865f1daa18c27a4c06f02c13b663068ed89e4b191c19a47038c96192432182850ba217641fd85b68d0f1a1c38141bd9e4a1c120ddc1bb037a180a7a3cf2b0d131a243c84f4580c205027a1c10d05c93d0630686609e433c843824f3f85223cf631a8f3b856a3ce63bf86f58f1e1bd279bc6091e6d1a063c086810e3e0cfa344c6890efa18d279bc29b05893cd63128f338c0a199c31e4f318c0a198c31c4f2f8c1a18d2796c6890e353cae30c86609e530d0416a871b0dfb1e4c37e46f78dee0d04340871e9e4f1e44792c7930de53c8e14782b48eeb040416a46b98eea178a342c6850d713c863c9877c9e3f10442774f1d8c0a18e278dc6810e020b52399c7930e650aa63238303060a0aa410e4f198f061bda144c28901353c5e00e801f0a193c5632e85c308371e443c987668827104c04a841a9e27186419082d29e23003c00f83789e1f3c1c5b1c071036e087211cc1b70472086a07ac2bf01aa03d25afc60906220b0a5aecf0f16ba15242aa8b5e96bb2d8c2a58b5c9e1f2d645ab854f16a93c367868d6907323592320c6650c813c366b38d6b073a358a785c6cf1e131e2c37543078c8e0c3c1834f078c8e0c1a386c78b0e193c1618986589e0702540d34d67875e0e5c6b34f0180aa02ec09c80629dff0c3414e82c28133025c04c80229dfb02ec09b81a49df7173c77cc40101353bde2f885fd08a93bd633386409de7188431f4ef1817604dc0d34ee9890a3b9477449c7938e0c3c5554eef8c0a1902776c6430c8e2bba775c0c10515116622c85f308a53ba660e849118413b9e30481df0a4d3b8603983611dc13b9627183f909a13b8e02a80bf00c53b861fb83cc9dbf06e410d4edd8c66146476dc77f0e8b1e3c3a24ed98c663b5e32f8ed58efa3b4e3c987909da3184c31a4ecf8c6a177415945c784da171a766c29706360bc2117c26d045d) (q (ReplayFast.packedGroup 6 0x2bcc2c7853d15d540f669085f70bde191c2a389bb15d540ee79d86dca0730ffc64d50378912123c68e503584ee3c2c7ae50338152027c61a50318c92192c2ec502f9e9e0a223edc3fb0c8616cc2e49027205e1f6c04d80591f591f6e669864d0c96191c3ed50278c86191c0388223002a409a3edc06d187a093411487daa05f334c66083190c9a19243258647018602e46438351205b30f4126902b8452403a813c64d0c96190c3238071043e088c04d81b7204d40a62dc8276802f005c04d502781720942812c5291ec13ea61fd85f70bde190c0388f8b1f51408e32185b319a2172468750219a6a112c631501f998e30cc66184911e9a3302802c5c9186a335c7a690049a0f318c68380cf05da055a1dcc3b9156140767f48cba9eab32346838f5505da08940ab80050425406e630849118b940663bd8676877f0efc65e825f1a0d0cb632d832c9f2b30f462284910787157c1e143bf84ba3e52004c25d05da001c0048157077e085a80bc48f15a940562258106a027048c7f04fb19f62345c1f58d20a0231a74049500f867a0bb44d8500d9fe6095c65e4f75812627ac34e878b0dd63dd465e8227192d3d5e7ab8092a017024c19e8f579eae09da804c27d043d401e803826304ca32a2803ccb704c2341a802c49119a5400e3228cbd1982196c2488bd0a00314cc7ce4f619ec207a27ffc5f70bde190c323854715cd3ff62af8cbc8ee71e3c3b985e29fdf19143238fef06360c8456d4a538c8a191c5298b1d064e2a7a7fcc04d1ff13fee17683289ff300ac02d4ff78246029c12a86929feb332c7f38ca09fe709741298cce9fe3157c68e4f9584ca332a7bac33d04ed1a4e02686930e7a1b5c0f3800500063dd2349c04d0d261ad47ca4f5187ea3d4233ac67503d53fbe322864715060c74520432b8cb60caa389c7610e251afe62a86be9ddb3bb45534f7d8016024c7be86728dc31cf43704fe7836e3f9a11bc06d0c86191c11b821e9f1f3e3c0494fed8d3e024a7f5ccb905da333a7f4c0711f153f9e321864700e208d41104fe58bee17bc2a14fe39e761a627f0c0cf02053f7e17682129fbb01a41094fdb863a0cfa7ecc7950e0f1e3c3834197809a029c0bb8197020631543634fd78ec21b7a7eac6e10e7a1a6a7bbc06d016e08fc7bb4fd3834213ba7e8c7810e3d3f362e485b28f37183431947818f061e023a0c6a501251cd639a87410f351cc63c787309e5b0a4415a4f0981721762776c33b0c86191c7968fcd1dd91b6636c8f0904e53f3e02886430c8e3d740f38f9f18d13cb63218f2d06360c9c5964f2d8c862a5c18e8a588e0b0cfc79687049f9b0c845244fcb83ee0b827e4cf3905653f1e13b85b90b5d3f167af8c6c9f87185c25d86609f830a441594fbf99fe0fbc6834fb58a963b727d7c297064e0bca7cbc0b51ea51e463c987911e813e2614882f30e0a1e4c3be86329ed31914324864b0c863b942008f678bb216ca381c64706723db438182670116191c166833506763e247b4809d014602c47d6809707f63e5c7b38c3e9f5b17dc2f786431f53150c2db4fa387f6026a7c4c25304aa328a7b4cfa504e61bbc3bd86d31ed23d746534f699f4a328c65f81eb0a5e3322381c2670116190c3238f25067207cc38185b098a3326c6864c4987e232aa623c0b31ed1309e6248c47184e058c6154c4782de05946234c49989231940b48c2c837b0a440de49df93be313c0ba8c509edf08540498f7d0db532463c586d8985f32446178c328da301447ae86d103d53d663bd86d2992308b41148c909e771dec34749f180a227c2780c55f1959041e02780930de2041a0dec2b3037a0bca695c7930e09346e1cf8d1a99371914321863c98f33ce431949df82ee05f4632423b8db63e3413a408b811608ec4ef4c2f844e30ba5fec03b1e0127c6014805a93df3cec31949df8c8e17ec2f782e5067126ee65685331a1908ee11d89bb13bd1a5e3c6869693d73d6413a49df811633ec4edccab0a5632d24ddc23b19f61f9e299852d1a291d7e76987428ebb178c7b787428da314cc65f467f80d201440d98f9d042a1b4433cc78d0db519d633f86d28ce3010c1f445a180a23e721f4c0b900fd08ee0b08cfb199a0964045864b0c9217dc2f7854704760fa40368671044a089c3ae86750baa02e47a685a10abe3ddc64d45a19f623e943228643179a16843af86790da63e74633848f19591d76113822500d23e9412c86450c8616fc2de8fb704de083c5fe8bcd0eba165c05c87e70126053c63c47e780da3e9435086790da63e747bb8c8e8ebb01a47d28caf1a1e31d47ce83f31f5e1b4a33ac6470c8630dc5fc467187d208ec034808b1f4a17bc2fb854702c233ec66682590c9619243ae8c6703663e7436786d10ce219d437586db042a157c6398f4d0baa31d405885bf1f511d76325808b0bde17dc2a38cfb199a19243ae85d50fce3ed23f1c59117a11d7611d83e9011617bc2fb854719f633347a6875d0fc63ed42de8d1e8fc71914321855f091e2f321f4c23b00d2022c7d285ef0bee151c0b08cfb199a09647bf83e90fc6276c11480a31375276e0348c31185630b47ce80ad02ea3d823f1c6450c860f847d8863d80e60f421f4cccd19f619143f1863d07d20fd41f98d0f1dca344a3f1c0570c8a17e42f7809d016202a40518c3f18123b9409b8063001e) (ReplayFast.packedGroup 6 0xefc049805907a2191432384c505da2b6c400865b013603146944d238d86348a2d2cd1506ae3fa4033804d0b4a3d3c1df80930d3e1e343958d151e9e0d5c7f483d100ce3ee45e483f907fa418c1e18d189e9f10041fd8d248b4b34541ab8fe907a2019c0268f4f077e024c34f878d0e561694685ccbd1a0233ec00b83c319fd1696033804d01261a7c3c6872b0d7a34541e886450c8e13141768adb072a055c0aa865b1a16001c6948ee121361692262c6a30ec21cec34f878d0e5634541ab8fe907a2019c8298cc30cb6005c2628cc106ba12a41e04f4f80ce0ffc1fd8d191a02330c1ae825d05da024c34f878d0d7a1cac84e4c99993233fa684cfe907a2191432186471a2e326c65f82ed15aa32162af8d0c97930f440338d35198e34241e18d1c978b316c8098c8487870d741e148358c8a191c56d8acf09762b32418c17f0302340a1abc35710620f8441a8fad19f60fcc68780171f6120d61f0840507ca41fc849483186ae3d3c1e886450c863f344188835195e031400b86c3013632b467d8071106e157c651483599ca20c47e683571e9e0f4432285f70bde3eb467d85470a6633b441a80c5013520c67e6864706ae0cd47bd83d10c8a1924321840520fe13b47cf8c7b196613745e48bc5106240bc2d98bc70b2233ea7cfcf7b1f3e191c19a86431ffa33ec14285b29f9b3f346724ffda0ae10143238339059a3dec32484ed1ffa33d282bcf7b19013ff6033804d04c60f44322864309ba2f245e285990ce93f361ab8f7b1f9a05d46404fcda13233ec65383570c8e0ce41668067009a098c29986758cea024a7cfc18102ea322a688c25b1eb93266322864300e23ff441b4b1799f632a432285f70bde14cc2a38833106a026a361c6431f990d5e1ab863da0fa33f21abc35707c23eb4263c64507c2190c31e8fb086af131c68a8b1702fe019c0268fad200e024c350877b0e52415c1ab869d0f161b0c345864509a2135c6878ee5190a344409781991ff2059464c8f7718752c5e1e886450bee17bc3218647012e0fe420083fd20c641ac6578d190a8e14cc5e68ad317a2157c18e859120b62c5c5e7827f043d131e68a83d10c8a131c7d68f9f196632bc65b865b018a20e484fc83b01353e7e0bf8067009a131c7d690071f3e024a842cd25198e031484a4f9fa00e34541e886450bee17bc32186470a8e423c7cf853310662f345698bd105da196c2c88cc7211a2f3a7cfc69f0f1a1b6c35e817f07a2019c6949053018a0bb40d9815502ae084c7aa80cb044a31340b68f971889131e68a9099200e40240bf8067009a024c35187610e760f442fb85ef0a8e3e7c6598cb7210a131a7cfc17f00ce013404986a10ef61b4c04b83d10c8a190c323909f0a662b4c5e882ed064e196c6638f9f03d9427e0bf8067009a024c34f878d0e561b6c35e83d11a6a34a482983f70b4a00261768009213b055484dc4b10781426668a83fb1a1e348e1cf8d229a4f14bc69350978f1a1caa84ac071013534561cd8d14a1270f9c68950918182026a847c6450bee17bc32186471a26345c2a3865b17a22b6c5ea88390b1e0bb45eb8cbf211b190c3238071043e0a0404d44c78cb6131a804c09707a219142fb85ef0c86191c6898d170a8e196c56d8bd517a20bb42c78cbf20122f5a845cca3046e30c2844c52f1a09421e61c8237197942162238cb0a10717ec2f782e1022d420632383350c8a19343248ee506a941fe32284d10c923dec27746f181261bc4082507d8742341283dc6451a023b9464149df828a191c0ba89df190641e616d8338a0ef3fa432284d50bde191c2fc8cbd06720b6c22b50758c8616cc2e48ceca0e319147728f7b1a010d5e838835706ba346c1e9c6450c8601cc1e950739e9e026a838c3f30c8a1354222804d071a0e7c2998cb0a0df16e4321864715de164c5744fb795d22bbc2c98aec95d3191c7db8ae8a0db0f64321864715722af42cc8ab6a0d70fe4687506980b2026a821cd191a52157c82150678c8a31fc7728cd4a0cb191482f8ee518fa08dc616505f987e08dc6615049999608dc62250438bee17bc3218647208632ba1e8d0490c8a190c1e8905e99a30c6432686450c92190c3238d0f19a23b946428351067a2a9a82fd06520bd34561d98d14a04b01348125065891e346a698c04d0c8a190c83184d5088a0e341cf85290b6e34c2831c3f9080234a21e8c07307a1418603986450c860f461fe83d09f733fa47dc505f891e343282ec39f1961416e132806702fe013404986a10ef61ca46608ca3197e0134322835d0a660e341cd8445198641661fc84d4a0af345c82ac39f1a61414e350877b0da61a743c5868b199601c47c58cb70632401c02686430c8e3fd40d78ff90446079c08d8015003a0b34167811118c541467f48fba9f53413c6868cbf07c63ea4687504f87d60f946608fa91a314136324864b0c8616cc81385d8a09710047d65049891233d2823c1b30a663d82579c6490c96190c32384050b7e1754579859915d934263228d13072a0e6c6848ee11a4941166598d350bee17bc32186471a26410e2a390418a662b9a00bc0730c8a190c1fb80c5002e0f4a81fc52f1a6d3d460a589969a3f345c1ca8d0a8ec7009c03d45a58d4a1cf43b18d2104be3d44176865b1a1a348481f85b90b4a14ac68f503f8c86191c57785f70bde))) (q (ReplayFast.packedGroup 6 0x6047ab40c7859a019c65782db178a317c2628f4f019e05f480a407f9912001c12980010c8e0ce4166833506763454033804d0c863d7436b86cf0e7a1e2c35286eb012609dc0c085b91e9e16ca003c001191234540cb800507f6409c7dd40058c8e0ce41668335067601343218cc300e23e2c7b68223195e08940d682551f0500066448d15032e0f44033804d191e00047f4900d01261a7c3c686bd0db6031c2d7800719fa342c8068c8f00ce1914321864705da2b5440081570c7a00140658213044a08a41138c9b190a0fa2003c5af018e34546478067009a32240cb80011fd24034049869f0f1a1cac1e886450c86001c6808cfb07863ecc67f40078b5e031c68a8c8f00ce0134644819700023fa480680930d421dec394869f0f1a1cac36d86bd07a21914321864705da2b5456d880102ae001c00280cb0426089411482270c7a01fc1f48bad0b322f241c6844509a90fa66268c451942011c1f4407f8c8e19141e882ed10022b6c033809507f20fdc5e48f950cb601fc6268047194118f6323864515b6190c56a86490c96175456b8d288b5f407400040c79a2a323c033804d1912065c0008fe9201a024c34f878d0db61af4828863d00b234540cb83d100ce191432382ed1002055c00280cb042608941148227018e0fec04d80b918860e8461d40c7989630fc64e8bc5008e025403f40019a2a323c6448067009a16bc80380930d3a1a7c350878b0f1a1dec34586eb0d7a1b4c338867519fa0f4468a820b1a16401c32286430c8e0bb456a8c9b00023c0465b40019a2a323c03383d105da055c00080c70c8e19143ff8adb009a3d747ce805b059a1f8c08d81111a0d19d6338867519f91b462fb85ef0a7d19d63388cab0ce234546478067009a16bc80380930d3a1e2c3758c89032e0f4432286490c96190c36886751a2e1f8c5ea858f0ba22f5a3f1c6450c86191c2cc859318a22b52368c671197d19d603880930d3a1e2c37586430c8e19d47b082cd035a3fbc110822504e519c668a8c8f00ce01342d7900701261a843bd86d30d3e1e3436d86bd1912065c1e886710da21f8c1768ca9200233ea3f1c5ef0bee151c1e880670c8a190c3238ad515b620040ab8ad3000a032c2cc8213189a347c112822900920fa462246d18bde16bc2fb8547200e34546478c8907a2019c02686450c86191c3688ca9197a33ec0388533179a3d845e881ad0b22088411289ea8da341741e88d150b5e17bc2fb8547191e019c026900701261a843bd86d30d3a1e2c3758c890c86191c36880710fc616e44f58277044a3fbc11082cd035a079a3f1c5ef0bee151c1e886450c86415429987e313bd1b46322864719961b442998ad3064e2f42338c5ef0bee151c32286490c96190c65785d51a5214cc3f18bce8b5f3454647819718622f4c7f985af19fa019c02680930d3e1e3436d86bd1a2a131464483d10c8a191c1768adb1002055c0028213044a08a41138671009a024c350877b0da61a743c586eb0c863d7481283211f8d16be68a8c8f00ce01340cb8bd31fe6024c350877b0da61a743c586eb1862131464483d10c8632bc68081b31eba409416685af1fde40a2647c17f02ea41ec4184c3197a632640cb8ff319120f44033804d0c8a191c049869f0f1a1af436d8cc519520bb44008157000a084c1128229044e19c66188671191d3316350877b0da61a743c586eb07f601343218f5d1f3a0b34294852f0b5e16e413b8fef1a0932660cb8ff31a2a019c0268caf1a0206cc0bf8d271ec12f4e5e983fb1f592f4e6448d150c86191c6578cc31a0209840388223043e05fc0d6822517a532260cb8ccc98a30c7413b4bd380ce013404986a10ef61b4c1e88f5b03ce0b347f747e38fc62f325e2c6490c96190c7b34ad78b222b5a4efc6450c862f5c5e98599179d1f2e6678bad19b516962ec85b086af111c662419784ce065c1f083570b4a408c26345a586ae0f841f583bf002e1b0c7d843bf993634621abc3e107ca0f8c628419786ae34540cb817f13be3dec8388830832f34541ab8fe900b2099c1e88067009a19143218647077e32647bd833506720cec16682db0b4a408c67d819704be024c350877b0d6232240628017013601b441b855f0f96321c0b28c3c832f330c63e8c53018a048c067809b032e01b40b28c328b4b019c0268cbf0b4a097c04986a10ef61ac45e24c89809a32248098c5e99330efc68a83571fd2016413383d11a16408c6848d0119f6031400b8c990135346e3228ccb197a330c32d80c5213d342e8358cbf0b4a33f46898bad8c8a191c176865b15b5169668b84c587f6343a1dfcd1506ae0f4403386450c8e0efc18c8339059a0b6c262907519f6342c06785a519ea135483b844504be041a262c3bf06ae191c19c82db059a3dec68a8fe907a2019c02684c519f6342c2d28cf507f20ff46618d1904be2eb22d2c5ef0bf212d422d85a49a170efc1ab864706720b6c68a8fe907a2019c0268c5f18a6005c12f8c5d175b024c1e190970d3d169603386450c86033c2258bad1762167c08344c580ce19142f786490c8617e420083fb1e9e13b422d8cc318be20d4067844b175a084408343bf9a2a0d5c7f483d100ce01342d28d23077e024c34f86a10f1a1dec39587291a1613145e48c9b1f72346c1ae83c31a611316033804d06ae3fa468a85a51a46) (q (ReplayFast.packedGroup 6 0x17ec2f782e900fe3e6466f85f90bde412c22d8fad000e191c1768017015e406c0488cad1a1a3474167844b147d02be322864702ae290456680af0342226c0808c568123190c323901b092232cc1678a49077628ea00bc5f90bde116c1f08fa50c9213b4057901b0122033c6568d0d1a3a137400b40af8c8a191c520883519660b3c630409187c2191c248901b1966322c7a780cf059e02bc52180930d3e1a843c6877b0d7a1ac40a8818f0205020e2fd85ef05d232f46608ca318a60b3c62986450bde17e48258cbf08b6331c225849114f5002665d80091f8a02440414155803e0dfa041c5ef0bee151c04180bd0c86191c0aa8cff195233f467d8b170a66157c1ab41558bde17dc2a380bd00ae191c1768155195a34346908533100e026a0aac2ed0bde17dc2a386430c8e05542af8ae70fce276a0aac5ef0bee151c32286430c8e32dc68b8d370a5e2b4c57383bb156d02460048cbb02aa020c1e88137012a19140488ee5099a06ac1428ce90bde17dc2a3864307d232a46808cfb1a0a1f9c2af85bb17f10fa6321864705da33ec2af8fb682ab32ec00483e100fe3e6404883f91f4a05546568d0d09ba411c69041558bde00242fb8f99197602442a383f900fe190c3238155195233f467d85330abe065c1abcf5115cd05567d283e1012a1914321864705da0d5c2478ad50abe323405780930d3e1e3435e86db1eaa05521abd0431a1d02462018405012233fc68e8d2105da196c81e40918122340c69a82ed0abe4112048c5ef0bee151c2488d0b0122065c2af8cfa8123191432382ed175a02445694083800217dc2f786430c8e304460c8c1d184a0bb42af85472082306a004cfad06ae00042f785f9080200241f48c0a801310041ab80010bde17e4041800907d23082041c0010bde17e41f48c1c80133e9420083e106ae32ec03f8f990bde17e4004878d0d3e024c04183e988a20f4609b80572105020e2488401000e000432286490c8e306460f82ed081a139c5674009892210041f080970182001c324872b001204dc1e88d0119fa0d741e083d9187200e4041827909ce06aa1e8c3e107a1002639586db0d7a1244000800918310d5e003807f07d231d463280af06ae3eb21f4cfad000e32ec03f840106ae0fa426e84c7191602bc7a744dd9a3202bc64344c785da192427685ef0bf21244228883487d334040578c8287a31cac36d86bd0922002203fc07f04ba096c654407f80fe32f21abcfa508020f840038f9901260d5c1e883e918da0f847d280930d421dec3698401098e32a467e90891f39131e166903702ad13162488cf487d30f847d280930d421dec369809707d23f3c63343e987c23e9404986a10ef61b4c20085fb0bde0b847ae8ca9195a32cc248815687a3190c1428fe50b610d5e35187610e760f846608c69197e330c6638c7d092213741ab84c2877f1d84355416182c2318a1dcccd31972157c66d42139fe6403465c41618abe314a063cccb0a66328a045c65b059e2a5203fc2611945005e1679014800f0fec361400180023f12002c183030e31840b08c768003000404e80a901560014003903319aa01b404583fb20e5001e0028001014e415a002c001015602a405383d1000a01fc00390670f96335a003c07f07a20004054809f0156001400386450bee17bc3218017018e33ec67f8cfd0abe341429e852b1799031e1e880010152027c0558005000e031c00b807f013a1914321864705da2b54400906907f2084c5d68ff084270f4400280c70c8e19142f385f70bde192432581f70a4234dc29e863b15a22b4c2a58ad8818f01fc1e880010152027c0558005000e031c61c8cfb1e9a33fc2af8197995233ec32285f70bde190c2a38cfd0a662f32063c6470c8a0f4403f82ed000a2b6c3218ad50bee17bc2a38ad30b3232dc81f8d16812340fc65b407f87a2000405480ab000a029c322807f2066419c6678cdb197201b466b8f8b0cb6329404887e117a1024600080a900fe0014819806d19723e2c368407f87a20004054809f0156001400380a70bee17bc8249065210e01fc02c8fe9198e005c68d8d0b199214f4295900280ff000404f908b014e02ac832800520920f4403f908f0c8a17dc2f785330a8e20cc5e8865b210901fe1e880050c8a17dc2f78547201214cc5e8865b074234ca003c6450c86191c66a8d011a52417c1768bad15aa34942af8d1907fa0efa002c00507f61b0c00080ab0152001c66782ed0c8e0f44322809d206601b43ff809a800b00040558cec8003065c063808b018e00041f08d15032e190c3238335067216dc2d9833b059a16e4002807f207207cc048908104260ee46248cb28773013481a421399a60fb466b407f832e000432183e1206216ca002c3e1000e01fc002903919820fb48408cc6818f000426380c70002084c81c83b919fa0fac67f43b98c8640e41e886450c8e0bb43ed83b915a90f0e326864907860d340ab43c38bf617bc170438d834a13aa109cd151a1e000468a83eb07e234648308d2482af3fbc52940c7818e131c00040c78002065c03f8cbf07e2413c8308cc680ff0f84826400799aa409c65c4001832e00040458001191234540cb86430c8e0ce4003825300fe031c1fd85b703e6190c00081971a2a191c19c8c89000e094c03f80c707f616cc2dc83350676019c02690811966) (ReplayFast.packedGroup 6 0x16442e88aa8802b00e47f4864d0c9610045e283c303f20922004c005000e19243268351015e002400a801705da08dc05f8fe90426192c7d8807b00da07e44fc407b85da05fc7f48f990bee17bc0fc853d06ae031c326864b049a191c66d8c8d185e403a00bc17f0c9219341a88fe904263e643258cb9199631f41f780ad067a07e42e88cc90b7a202c7ba40158012001400386490c9a0d440578fe90c96022c176823703f2092400b807b0029005e1f183ef1a5100560028fe9000e192432683510012022c17686450c86191c00a87fd10120eec3fd40158c9a00147f480070c920d4405781f90bce17bc31d800901160bb40bf82131f32005c04981f3035a00540cb8cec802f17dc2f3864b0a42005c063c0930abe41ba045c6490c9617543228cb9199631f4661833d0b7e123c58d4009800a001c324864d06a202bc0bf8fe904263e643258643001210141fd85b30b6e16e404580c705da08dc0f981f902ae09241ab83bd0786024e04983d118fe028c61643d1815a028461a43c3817e3e421dec3eb077a33421abc05319c9024e049869d0f161a541ab8c7f192630d40b2802f045601da1abcc2f13d508de32286430c8e00ec01c8c27126224dc1dd892c818f32e463e8fa9197e02b4029900a8117190c1fd85b30b6e1014324864d06a23fa4323808b00ea07cc0ab8491203e401464582ed018d002600280070c9219341a8864b0c862f1420085a503e60022057cfe9000219143218647182630540578c0c800f00140008357000a000411b8007000a07ec7f480010c8a190c3238c251826157c1769016800f001400381fb0002307c60d839918450d5e0fd8c18846f07ec60e4005800a3f1210fc03f1dc5001666f8ce9000a123c1e140158c86191c176801483d308b40518f5a835b190c32383b91fd63bb20d5c05103d1065e2e08d3682c319143238a9f155a192468e84b909d62a820a7ccc119a619343258647205902be176833d154e02bc54f40c7867a2a9c057c3bb153502963518092811719343258647049a022c17680a5015e1244645902b188102be3228647153e26dc19e822918590296322864718fe30d466b8165092224c2045c645197230cc63e8cc702ca0cf4248894081070894623407b81663e4200bc6490c96173c6948c451a6e0f645ae40158abe3bb2004c4c502ad001663680090416005c8438fe7192e00bc6548051000a3efc67d8cff00ce401c323864300e2088c0d68cfd06ba14cc00a8c59019e05f400586730f1a1a7c393809313e60294050907b1a050056654800519f633f429985ef0bee151c0008c190012082c8438cff0c8e190c0388223003a005411b85fb015e0b8408381111a0204d409b83d9184e256200bc17f00ce001432380090c8601c411180150c8a17ec2fb85ef0a8e020c1748017020e01ec6568c5d1a4226ec1678a7f0946299a03dc23700e2190c323821f044a088c2f785f70a8e3e940d6820b00f6022c65382cf18be30a462d83d920da14cc1938b60811708dc10586430116053c84580c7195d022e3228643011629fa0a7c6430a66343c61d80c787b229a42cc8a6c81172a4c1dd8a6680f7019c6318d2920923fd468b80cf00f5005e2fd85ef00ce05fc04182e9000a17dc2a38017195a317469089bb0116347200bc6470012190c038821f000a019c0bf85ef010617ec17480c7002e0582063c5ef0bee151c32280c7196e32ac6598cb5092214ac53f40c78bf217bc22d8645091e29fc53d87e72042345a041c5ef000a17dc2a38fb11f4a191c004864300e2088c00e8015043e089411b8fe7041617ec0638107010602f404d82e10222046409a8137099a309c67d814f211632c46578c7b09c225541ec8ce8829f33946408ced19e214cc2708986820f03147d040c78c8e00243218071015e088a002c6470012190c0388223046e17ec2f785f9000e031c200800518ee31c46378c7318ce31d461580af07b20ba4627845b059e112c53040058012031c20080070c8e190c0388223041619142f785f9000a33fc68090871a0633f405783d90922316422d844b1685031e323864300e2088c00a908d0b6500160338005000e190c00480710c8e088c11b820b20963ea405780c7195a31746868d19187a347413082cf019e112c0528106818f412c2f785fb05d23e940338237000e191c3218071044606b410f82251fce031c067814f0922058613c8156829f34946898c9f188201ee1ae802f07b2029403d800b20321a62063c6450c8e406c62f8c2907b22ac45a6832714c5020e0008083183902be00e80150bf617bc2fc82e108a20462041c0011822307c6078c0904c200bc1ec80a500ff3e3c03d40098bee17bc3218647001200147e2817f19fe32a465e8cfb0abe151c67e81970a66053c573400580fe31bc825800480ff412c41840178922406c1678cb28013337c2f780170bee151c03f8fc50bf60024174864705da020c6568c5d1a4226ec1678a46810701fc00b8fc50bf617bc00482e90105024648983211255020e17686450c86191c2478ad51482157c65b82cf18b6318c0b085331ffd01fe00b8fc50bf617bc00482e9197a33046518c53059e19142fb85ef197e151c063848f14fd005e2fd85ef00120ba400b8c6f18e6319c62782cf0c8a17bc2fc904b18e2116c63b844b090e29ea00bc0090106)))) (q (q (ReplayFast.packedGroup 6 0x173662a81968b9717342e586588e6f027c013805a8bdf0cec2f782cd07a2005a397c039017a3e1a395c0f701fa035416147238b6a16cc36dc5030af11b162d4809a806300c472e469b81a204622cac04b06f1102634b86c4806300c4725423b8db20df20a7c35f0c81020627e857880fb15fc2bc40319bee165408d8e3d036609540a78229042a1b8434d80a300d20144040817502ca1c8c3a086db00fa00c46a68e71043e39f4204823a8b2b37dc71e81b304aa053c11482150dc21a6c36f866f014601a4028808102ea05940cc87410db601f426b83e1080e353473e80bf0829053e6fb8d8f010238f42ca814f1a99100e0978e7e829f05d4201872b0082053a395c0b91cfa0ec473f4403880636ea394c72900aa01a40288de301a2044416685e71eca1d041f0809a8e53049473f4595810238f401c80b302ea053e056814f036601a412a8051042a08ec33f86790b7214a47f683e10b2a16d474146e584561b9236dc027013e1b6a393c07909520662392c29105e11c8e056816504521b6a390c2b30dea1c7419f471989c606a2374c1ad0d151afe297867e8d771a8c7bc443f887e03ba206c12b1cfd0efe08286bf02a50d2e0778151877e18f2040ce3d0366094c1a580a9010205446bf8229004e0854370869b08190546040834b1c7a054406180a90366094c73e8d8f0452085411d86e10d36102c35d440d8d7612c403b41e780b6009c6c741ad83663e0464881e7042e0b34175833082a302041a580a91c7a06cc12981510236363c11480270dd105460d98d8f0152094c03481ac8103020470540c782a2031c10b4081869602a471e81b300d202d4040811b0e223e5c11281a506761032388cdbb025a39fa040c0811c4a02a412982270dd90d2e71e871906961c4238cce0b1c7a353405a80390e2b053c388c67f0e1f3a042978e76849736ec6f181211cfd091e1258657048d08ee129823b0429036e00e80db058a078a2e0c5e70d661702380cf3b00b51bee020808682af016c3458691001219bc0ab81528ddb06c401586e9842a40ec02d46e5805e06c436dc0771faa085236cc36506c6180a36bc6fd0de51b563318eee85cf05a417346cd84aa028c017822d0d99020602180808da7010404046d1842e19e438746cf822618ac17042e78196040a16fc2df0bea0b9a206c25308191b360328f9283d301940f4407f80ca01fa364c0511ec11b0e3098f888207097408146c180d23f7a003c177000d1af60bb8ff68d7701943b1467f84b619fa35cc3b11acd016e026805a82a3019c0a841e780a2079a10ac0690429054e033815280ef019403b41ed80a207b20f5c05103d504160278104878301ac1e0407980ca01e203ec06500f9085e034821686a718141a946b18f061ae2355c7830e011aa63c187468d4b1e3c372463b8ef618ea351c78b202118e63c586388d431c8c390469f8e461bea34ec7230dd10d7e3b7835e8d331dbc3ac468f8ede1d4233ec76f0e9118fe3c9863e8cf71e4c3a946778f261d3233ac7190ec919ce38c873e88571d8421546718ec21cea337c7610d9119263c686cc8bc71de42f146418eee178a31fc7710bc512ce39b84b288571cbc215435f8e4a0d7a005c67d001518f633d800a8c7719dc00546398cde002a2f7c2ed02fe097419445e780a234422e0c0cf009e3e122d7c6050c8116963028ef281eb011c07a423980e208e22bec6051de90f3603983cc810f01b404345218c0e1482163c609058d0b2630482c8879f01cc1e745778c8615da0fac05903e9088e0388222843701c410d421d80e208722bdc0711dbd088603882208607191c18144998c8a12622bcc6430af5126e322849a893b191424e44978c8a125a08bc057022d046602b811880c70154031408580da021208ac0570229044e02b81128a3f181c28f45278c0e149a291c6070a45149630385248aeb190c2bc455f8c8615f2295c6430ae90b1630482c48597182416542c38c120b0a270c6050c7d0c263238308860b191c18243018c8e0c020aec06f02b9056e037815a89bb188479844c78c123bfa000c001182913160008c08881b1b6410a4403815a05d4065812902c600a44f8868d0d1e1e343bd86a90d8e03bc253819887d334f40b48d3887a3015c09986d48787142401143bd81a2044602b8110877701047c343b9862609221abc0570222003c04043538c4618e21a5c2291b1d0cf619e816502c635c219ecd7f02d236b2130ce0b02c636ea0d6c229042a1b6c3c686ed0359040e034817f05da040c0a842379f1a1b6a109c52f1d3506b6139833b0349065e0bf8051059e3f820b0c03901663e1a040c06d016a02020abc49f0331053e0368f9a8207085c063cfd70d8102be061841681271cf438a408b84c201440bf8ffb1eba1b4c3bd871080f70d4c329834a802f38f400ac2cf1bc500263c586ba800f032408e8102800b3d7c6368cdf000e06240028fe90c9a1914324864b002a005c176800903f20924674807b1dca17647b4808b0c92192c3228ee50bb217bc2fb853d19f633b45798ae88117190c3238cd90772336c83385bb15d901ee17686450c8e333467a8491136e089c64a4017a03a001200ac00503f600260008c16800f337c324864d000e0d440028fe90002192c3218647001230746698c871982053c19e82ed155a2a9c0b080151a42) (q (ReplayFast.packedGroup 6 0x139a206c28f06420b52204c5fd0a42147c025836306f1101e14d82c688070c4416243e98cf61b8a1e1c62b021a0b8a1c4c219060d0e1625a8498870713f4295436d8c56043422a435f8cae194c2e743578cd60a141aa433d8efe18d2198c2b50bba18d2177c30f0cb10bb67e8834085cf1a741194261843215da125c4fd0a41090e14882f4847f01ac03481a8842f1e043ab421384f20d320f3c7810c6906b61fc8411013506a627a8564832f01b405a809a829b02e4081c0451f0d031e06187188157030c7d04007805a013c05080ab000e1ab434a40ab82de01da046c4cf085a125a045c0d902b5020603b8409033101e62be85af035101d621684c9092d00c60a181108053034c0ad40178b02020200ace4b005200c400a8017014e027c705811b0e22363c7cb8041048201e200bc0170052040c6a680151c7a00c40fe8075035a065a03ac015013a00ec38a8e3c802b00a4045801500e9022628583c280eb100c70540159bee00c40148e3d002a030408d80ab0182022412d81b300ea399203cc23f0e550056060811b015606cc732814d0236399403c81b304b60bb410b86df0e2605fc19d8329059a0d5c00a408b802e353471e8029006237dc0fe825b0116031c036808c832f35fc7038e1b1c3208ac35f40c7817a031a081cdbb081a382a063c11b04b6382c0ba8728811b363c7058e2502ca1b92045c1fd017a096c046833d0115023612d81b300a2382c0ba8760802f00c40608e3d04b606cc014811b011a005c6a281a5068e355c03ac2ed0da217ba00bce3d006207f400b8df51c0a01d46bc822b0cfe14bc7014017806200a408d80171c79022e6c786e51c49005e0fe80c100ea005c055808a802f096c0d982ed002e085c19d86dd1dfa3d643a8408b9b2e38bc752822b042619fa00bc693002e022a046cd4d1bee00c40148e3d02360304046819701570d1c0d2408d8e8e3bf412540898236069203cc0c1034901d605e803b1f0d00a67258df700f201d404f8d8f00f201d405380290da6382a014c07900ea00c401480a71c1602ac73e8347013a06a427280850486090406340838db20de2014c07900ea02240468e3d1b76032c0148e650366014417682170dba3d6431d85a1070639da03acdf700f238f4018808300e9031e6748ce70cb1020e0418d4d018e040a0d6c0a11b1d040e6c780a11c15031e1a38efd068e02746c7872f018e378a041cd4d011a06cc3a486dd0106085203ac0791c7a01d40f381030366023417682170dba3d64046870e80eb01d471e80df0359079e03c8075013a0eea0d6c7531a99040e6cb80a11c2501d671e803100f2027404680750205065e73281b3029901d61308d4d00ea065c77e833b0e8e1a4c6cb41978366065c6c78c47044a085436e8e650b9a378a0cbcd571a860b3c2e041578be23c720a7c29b058501e67258e3d0062065c03c8df702ae05d412d81b3029e06b46bf802700b61a2c7c08c910bce085c16682eb067106b6173814f82ae053c0ba825b1ff21a2c0d683471c15055e0ab82ef03ce1a44337868d0d2e363c705802702ca1c9a177c15705cf096c1a381ad0d16079a0abc2ef04b60b9c34581b3192208541128e0b0662055c6dd4331816e3d4a177c25b068e1ba4173cff9029f3ddc71240799bee065c71e803100f202dc0608e650e76096c0d982ed070a085a0a6c2e71b1d01e60cb8e3d04b606cc034805100620fa407f814f02fe1cec1988d97004e016c345868d1f02324434b8f710bce168410b82cd0c3a0bbc0a3814d07a201e431c8dc109f203bc210836d0c820d7c2978ea4866305fc39d825b036601a402883311f2e3704065802900b61a2c3468f81192218e47b885e70b42085c27c861d05de051c07784210bc61a1c16a414f806238f40cb83e904b606cc034805107120e1410b82ed05de365c013805b0d161a343488f810d461a5c7b8866f0bce16841f082cd0c3a053c6e083d11c26059403c819909ae101c75084190b923a9c2968ea4829f00240a7438584b601a402886dd0cf23cec7ac8fed00b6168401383851b390e260188e3d032e10a412d83310712384c0ab8f531b81055e065802902c6055a1c4c25b036601a40288f971b82032c014805b0d163e0435186390b420e2474d442984b606cc034805105da085c36e86791eee3cec7ac8fed1ff216841c28e34829f032c0b4863902a601e407784f9071210a41b6814e8d2706cc04582cd1b1e0f44173c2e71b750fa612d81b30d2637a417682170dba3cec7fc805b1bba009c1f4469384b61cf434982cf1cc90fa67bb8d748663089411f86ed1c5d065e71e80310e9a37dc0cb80bd1a99065e6a68331032e096c3b183e88ecb13f428f476382ca382a0cbc3471dfa0d1c12d872f0dca031c0cb472f82d2069409c8dba86631cbc6c740c7868e096c0d9817d019e031c1758331059a17023b0c05500d201b4623809b044a0f847b7474d8e9a37da3accf650bcd0fa637281fd1c49065e0fe8ddc80eb01d412d81b302d21d4c6ab83e905da085c36e86df18aa1c4c0cb85ef1a8604cc0d247539cca096c0d982ed042e1b7436f8f590e261d4477e85ef1b751d4600b85e68e9b38f4732825b03660bb410b86dd0e933d64387c70f0b41040e73281b30206032c6dd474784f2311a39fc05701351cf60bf817d1bd11cee0bf81751c25) (ReplayFast.packedGroup 6 0x13d42f78a6087670ecc35c4c298b323d2a613cfd10c65178e30285e289db19a42764c25863a197a08bc1170281199e30286668bdf17bc2b24b9d8b1e2e72611c7190c690e1e1c38534984309e41284c1f8b223d2a3ccc6990f32197a60dc7810f351ac614786b10ead302e2c9873a95a709fc1ac4817842e2a4a3f4c1db0a4d14761b9851c8fab076c29047af8aae2982360c46711591a4e30c86928103028404040db81a2036a344c54b0d110eb62c18c0a87430e841d6425d84ba1b020dcc3e303711a463358ad28a93152434843e986423caa1c1c29d18350b9e2c0838280cb1fa42c3857f0b0a0fa4258806500d21f543d782e70fa10fa62c285b907d2205a40dc04303c52066008821c8487019c03482428fbb17d418042e7847e072c173875a87d3307c032806910361f742bf81cb103208cc1f4823e983f161c40d4c1d85460b823f6c9df07a11fa63f484ad0fd9306e1868300983302d47c84c178bfe150a34dc4fd0b02148208bc1170d36050a0f6c0b9010906ce0d981ec92a7128425784ad12a51e363c68dfe8ec3213c23b885c8e631cc43b08df2982b186c3088617180122ae60984a1095a22aa609c8af094a213a5f5c5570aa2156c5f54c1189f614f21d9c3b31e191ae61d98d6b0d7235b203bc02700ed303e01d80d1026a03da606c8e911e20dd447544d18a0e008a1acc66b0ba906e61ac83d50781027e0dc821c80ef027c03b805a89270ff424984d098170864124446988c611a42378b889543069c53d81a48d13183c2798aa10c650bde344865c84730bdc11c46ed82ee02b43764c099fba1b843a6473182de058c6bd470184da0d0a35ec7010d8d1ade31582e8859f0b3c35e4673898619cc35b44438e62110a5fcc20f1d992f4e2c983210e752f365e68d4b075639ba5e6c39f0722352258dc6110c690ed658d80551a96353c1ce8d5087672f341d943ad875a3ac41da8eb2875b0eac1d643a1872a0e841cf8eb8979f06cc3644bcd873e0e841cd8ec68b43096c2d04bc98e321e6a5e2cc791e450eb61d68ec287672f141d883b31d852f1675e83b51d7d2eb631f877c96fb13ec2904b618bfa17c422b4b4b8cd62a7a2a2c6f5057115062a285f10a812c6e58d83b5073e39ea58dce7907423a2a58bc60d0cb92bce0d78ab695db0c747a0474982fa1d22574c6f505652b66279851695af161428f4ad3862609fc1aa4721851e1c82568c31905d12b3e6a781251a812b3608e8d4082532b3409181291b452b366d5811f1bad2aee1908f2b067e1ece350879c8f3f1ecc3cf4ab784aa1b22558c17d02fe3ca2131c30f060502ce0d78263035500e601c80b300c5242604a85b690f30d841e6432d830e099419645d78266044a0f6c25b03d9174e2e986510bad0efe0be80cf02c604741df47eb85da18da3e1cac9095a2aea3d3c7a70946128459e47a796fa12b45a5469586161a523d1c7a30f4e215407589688f4f039407688b28f4721e448480e7143d1e7e3cf87a701da1e8a3d9c7eb0f6603ac3e147eb81ce03943f54aa18efe1d1428b4a9f8c8e0c2c32c4a938c1e18c253fc62b0c0529ee3368f0494cf189478e4a6186e6294e27a8516947f10b422d49f986e2156428b49f38c1a18c24f8c4fb0a3d1706290851f009617024efc62b08a118762c884f50c3a15824edc4f50e8619ec2b049bb8b1e13dc2b04155801e05524dbc3210681226e02280868db701cc03886da906b099c2e248338d521daa418c6211e65204627a851909f313e43a5480b83b2091a404c1d90595201e7278d9304523982400c07300de126a3ffc1a106a91efe3df87ff096220423ffc4af0f7d1ff6769865e8f7f1f1c25687be8ff7161432c47ef8af2157c2bf85b48fcf163432f47e39b56369c0b28d6e8fc311ec0758f3c8fb712c425288128f9719f437c4791862601b4038827f0f211ed631384568f530c9c76c47a58efe1bd47e047a189ea14623c9c7930f421e9407687a88f43039c07287ee8f271e843da80eb0f8d1dd630f87748f1f0c543c747918b0e0932385c6990e151e3e0ec824e8f07184c3c1478d9b8605a46cc478b9e361e5a343c68705a91e0e16a86350d0f1a1c3c4477b83fa0d523bccdff1c2a05946cc477780e601bc3b8c42d09391dbe3098297056a1b5c16a47638c260a5c18d8f288d170c4c345476182d236023a9cdbd1bf205a46c841bf837e070430147518c060704783474d80d2094c3a04749819e1bb23a3ce1102ca37f2351c06b07da1a8a39ec0f305951cee30a865e846b08d4397c1b704351ca638e871f0dea1e047674727807a018a38cc7910ef914762aa851d0e2b3b6c319471189ea146a387c5c5087f1a0c3c242d985da3b42168c2d10bba0b6203bcfe300ed00d601a843e8de3010c7c346ed809e1bc2374c6230dcb199478e46e38a0a1b7e31486028da302542d9423784a609cc11b8fdc8233036408c42ff85fe086a35fcf190e3d1a5e10785911ca91a5619782a306011a4e1938f468d2313cc28c468b84f20d52337c1d90585199e333865881fb10b424c40f981fa003c07c46418b22197a31cc57f0cb1187628b85ef8d521d5a2f1c6630cb117362ef851a870316142ec437786ee004c1c045c186c20de2297cf1d0be2148227cc69f0565139614e8f06899f18ac17144298cd60a142e844218622077c16544198cda))) (q (ReplayFast.packedGroup 6 0xada59ac58d04ce1752533cb7909462ce2506cb8109462d024adcb771103128c59b42b7856e019424f472186421c8238ac71514a5127e44084a3093e2cd2440cb3309522dd240bc69d0a96205a3a5ca1b0946283237cc4af12891a7e25084ad168d0ade03282b70d333ecc625467b894212b45a6451b8b32185432e433d851e1dcc19e44dd83e630ea15bc065041b128425684a716890466073888080cb0adc639895b02320adc0328973076e16144b4858711d6072c27a894f06e2146c3a1874b0cf61a7c34e85610fba25ac2c68c451231019661e895b02320adc2c28065076e093463884b1039613d42c38b41167e083457b8c8d14be0a3c2f584dd01f222a407282b50df219f43888519072636e2106c1cb09ea19445338a5f051e1f7419086f90de61bd439086991da61bf438e826b0d3a06a42b083e91e2626dc106859d02f62ada61ec95b056e04642c28c710962093461e8b4098e3161c633c4b11395256e15b8757941a12c448046b1895a257a15bc2b7095e1736256895a856f12b415b44dd8ca231ba15bcc8b190e04642578585076e173415b84dd076e16142e682b712ae072c4b0858512ae13d42c383b718ce1ac43ab89170ac21aa62c68c44856f16144ab81cb09ea19444ac8c710eae3c6435482b70a320a3c2a5891714ce257a2e6c95703960edc64785cd09bb13744af45cd92ae072c4b0860d087a1732647cc710eae1aa42208710991704642568c8a991b0a8c34a832f0c4a027c1704c8b8b0e322625788e8990f12b425788fe942312b45084c85894e2472641c4f30c1e3ed2640c2870bb131fe27b8599070d31f6142834c8f971f2c15c4c698956287262cc2a3185b18a41724c1d885a277a530c4fb12ab18a463446b189ea0a3c30c87dd0df21bcc33e863f086e1c422e6c6350efe1d1437a82b9056611042e6466798b23b42331c4a7163d181631a877f0e8a1bd438884410571178e25389068897027c60e4307850a0d6217dc28701350be62ac8a60849b12c459b4233895a255a08cc24d060e112c4a784a912ce19a44aa8233089609341838973120223ac639864712d213d40e581190d2a0c2c333891912e2186463e4119849a0c1c22588eb120225a40e5897318e6191c49e86b112e218142f18663079e0084009836706d2078c616849912c60be417d86030c4a046448c444b849a0c1c2f5866912aa093418385eb0cd212c45a08a0d139631cc3238b37039631fc59f86050bc62a7c63a8663079e0084009836706d2078c616849916620be417d86030c4a297c08cc1190642376c718844b1c5931fe59b8c3d83961ac63068c7e860f12b4257830711fe19a43588955987a25541e746b1895e12b44b0895b0c8e0edc4ab84f51902257c30285e30cc60f3c1b38369185a12644a882fb083a185c30186250c42245c3588c70990312bc25689570c1a12bc25688e9039631fe27a8c7d8ab23b7263dc043010d31c64b0869d12b131be0d084ea9033072c3eec28f05651d6e0e28b7c8d3b13dc2cc856085fb06242764233849a0edc10588190fba0bf46378c71120225b4475894f12d2072c0d487570eb61aa434e871107be08ca638c4b118e6272c5068b37167e13d40d481cb0eae1aa42ac851898df0bf425684af12be256c1db820b049a20643ee84ad095e255c0d48757095a12bc47f8c678f023c6425784ad11d2072c767843d0571317e18582a3065e0c0a61dc62918390bf63238663079e0d9c2f182fd0931198e331895587ee0ffc2e74819803a08723eec819187a0f3c61d80988de30c1c2f5894f0952259a2f5c4ab09622cd2183c4ad094e12bc4aa424d8c8e0c3c2f183b70bd60c1c63386f118e631dc63a830f0fba253c4b984a912ce317c2f685e50bd2181c180896906320cdc27a824d0f36152c634896a8fbb0c3c25584b1166a2d0462f85ed0c0e0c0459b831909ea093463746f18c8e0c3c2f184ad094e12bc4aa895b12c2257c49d8c5f0c1a17b4303830112ae0c6427a824d0c6a11843ee8950849b19a43bf87890eaa1a842b0833f0b1a099c2ea8249049a104437845eb876e082c323830f0bc617ac6398c7118ef25c42588b3e98eb2bdc258893c98e72cec258896c98e331c44a784a912ce317c303896909ea06a43ab86a913f131c625584b1166a2d0462f8607166e06a43ab878118df15643cd45eb8c8e0c3c2f184ad094e12bc4aa895b12c2257c62f860d0bd61794303895703521d5c3c0863508c211444a84c6d87ee139a634c1f30a851f764ef8451066e1f72633c66b04fe092412680431e123e1a183c601092a0c1a632c5991891318e1b4850c98c308240b0825098bf19a41774c5d87ee0ffc2ea4159886a056424c4c5b87ee0f3a62cc28f1f910bbe32382ee8fdb1fb422c4c578c4e151a610c313184115162a28634975712ec5d54c538e12079e30681e698a30c6c16c4c4f86420b62626c42f0045312e33484e698931864190865e988b07cc2a04c438cda139c20285c298830c743cd8f210e4930fe7968f390f3530f61b483610a3d30ee0e081b70a4130e62a78b9f1837306c3cb4a938a9e2a4a61ac5930a9e3d2a619c2e3186303640ae4c2f8aaa17125cfc6150b2619725cbcb97173d30b63118450972f164c5cb4b998b2216645cc4c2b81da03ac42f45458a8a1dfa155c02305561ae621886028bdf) (q (ReplayFast.packedGroup 6 0x353c08f8de48e331c644f946cd9cbe389c6c886cd1c7d0e86037807309390e4e1d08d61072635b26bdc10f08ad35e614382009aeb28c42388cad19ae2a22581cccd1a452be608482e486db04341b68601099d0ade15b8af9095a2c0a392c20f0e49204e25084ad102513fe293852109fe0de26b8c5ff0be20b8a6b5c33505c5351e29d86029a1312d42754883863a220a652c62b021a115a597c335099d2a266528a8883af14040eb852095332a645974cc78a02352260ac62b198d2efe60a8bbe959b11dc6844703899203f2262ce291b2608ac72742b789420ada094c1291a8e2b3469d400180021c0c2624d678b4e15da6abc2270e491ae631386b89a9b15ec2a04d4b80de01c47834d498b0a14826a2ce4d1cbe08a46c849099212174a33ac0730ce9350e6a18e471b1608ac7104d439a86089c1168d869a87360c1148e1c93470c8418e89a29a7b0c741794a7f8be6150a38bc42d14fd092e38b824a9a73242420a4d3786323b62381cf6d0e0608a47de41b7836e088269ac29d0589349e06c81108e2f161427e85c11a4d19d61b080228497161412545a38b4619d438b4d33819204121e9c3d300090d9e1b383cc9a63044c1724ca588fa329237bc6f70565103630c840c95332bd418d8a989a530c741a04d2789fa161468cc579036e3482367c6cf05bd0e4e1c98d648ddb033c37646d78fba1b5c20644158bb210542e846878c1a1a1c7974aab9a322aaa577c31b15dd325e23e8c969a4b0b9406e86029a4718ac35c4d21843615e268ec29f0542008a666c2a5199910561fd8414999b0a9c0114caf8c1a333217bc60d05ed2aae555832714b5328e19a82e088ff32bc651847f1711229608482de88f311e44524cad9a3a11dc6564d1f95963f045144ca7821a0b7a591cd4f00ee3642585c60105c12a265448a7688e3329c58584711645329e23b8ca69a3b2ea42388be694973124525865e913f0c6c44f4d1b953a0c9c5284d198642292e18e8a4a81ab035406b86029a2f0a9c17047d589fa160c3ea4c1b863a302a5dfc60f177d2c4e60d8b16914b2294585447988f2118423c847b11452c0613883ee93bb11bc45c4479960211bc450446d88da11e44ee48a59626118c4524d138aaa344a68ac5911a270c8476c4d1188ee120c4314d0f88ee120c45b48ad88ee120c45649d193a2118423d886493a3274423788629a1b11dc23589d09a1711dc2358b6c9a1311ac5804b6588ee11ac5b2446d96e211b445d49dd88be23224ebc9d713ba118c4364d078222115a682c4f513f1158627a85609a07081c39382009a0315345ff4ad18c2e2b42531c4a1095a298a67fc1011bc930f60e58c3c99fb33b41614a2386420cfa364c5910e1e27ca168c6c905a128362568a22870f163c1c3467b8cf6283267dc7b30cbd33d631086e499e3025426a42898cd60a241aa45198952297a27cc4f90a3132f6313860309a3141426845078a0e32f2568c7331da6108c25e844d0cc203fc56847358e6a1132648c55518363242611c60d184531f63358c7c83cf3f0c0f3879699db074c0ee802299d318a40f98c098a0a150a388c62b1e851b8e21786e287df094c604433d8c260cf21e0c3ef07811816302843b087a1c425a7c6311db61e823fec4ad169d1d9e3fe876699cf029433884c299cb16443cc4cdf851e03ac15a4cdb894e2e8a66cc75f0f412ebe25c84bb175d335e1f48f270fb91e663cc8cd589ea158a3a8c6470ea230ea650cca10939334e1478cd18396204235fc6bf0569333e04a84d2999b3b5c31a4ccb8632082c1c14cc983be148a663c42f0c0533162c88c7299870cdc18145c584da1712660c3fd079d32fe2c8826d18e510fe638843f152532f60f88542997713ec2914cb98c52150a65bc58516f932d62c285268eb716143ad46b7821a1ada659c5910b85127e008802106f10836106849e8dbf181c27d86de996312d428d4caf88f2328a5d6c60f09ee2eb45494cad88fa2e2a544c471151132ae37e81e519530a3c30982d2994f11f45824a31994e28c42388a26994f11f423b8a1c994b11dc5384ca391aa11c445d4ca187fa134a232cca108e211f42324ca1994611dc6504ca396ce11ac5c44ca188be2eda232c46516e1327e30686130c1e2a5264ec11305bd326e1fe8c92993313dc2c78562860b01bc0388304992f120c45fc46b117d32560778f730331324e1b083ce9923164458b4c8f8c1a164c2a78f14991b18a40f984fb0a7d322e25e8b1698e71c3c3cd4c718b26153c2e14b87970e12ac4b6451f86d2147a225c695065e112a61ec60d18792fb62ad855917d930f63cd8ae99dba1dfc2ef8ae889f3177427c42ef8b0e0bba5d5c4b9175530ee10e8f0696f30a3c79e43af875e0ea41ce8eae96ef3b6c318437b80920dea5a8c50103aa14824f8c58513e11f2e31386028e231f2c388495f96a2257c254898a96a312c42558b5095e702b457944d986422dd426f84d906821ecc7954b7586423b44627877d09b63b4c7954b5396a62d6e25484ab12ad2bee5ad8afb0962250a5adc4a9095624ea5a9cb4f096226124c6cb5b16a612c44c64b5b895212ac4b04b4597c212a45ad48ff91fe283e50784b1120d23fe25484ab11fd1cee2cc869d1ec61cea59bc4a3129d2b4e52f84a314dd1a662c38ad28d031a0431942b789462bda032c0650d32) (ReplayFast.packedGroup 6 0x96c5e74eff851e35b26c1c6091b053bd62c68de28a471a6c2914ee3815a27aa650cca109311a1e1938297020211bc34343859f5e0c9c0a28385184539261078b0a9c5f0c6465748358b0638bc124858d1069388e2c182190af1387e069815c913f17fc2f882e0912b16240ed8b7c910702b4771422d9106227c1908327112908a61148e490456388a114c22d0452387a2e4c5c905153bce1888f369ddf16c42da83ff0af13bb63df809a9dc709647d54eb589fa14926a3c0c51f4514e629c8d469c1316342a041bf837e088a05ec055017a026a6b4c5710b6d2f3e0348bce9ac33c2c0f54cfb850e1764575c0bf04112aae5558d6107363ad2555c38f072a35a223fc47f116311dc241847d11612a561618f37008e03da52bc47b09022e0a3f1c58704fa33ea0b4c1690fc5214e42784a110a5291e583831d1585272652b8aeb06362a524deca9116520c6c57249a5934a29541938aa2934b0c8418e8a449347295c190831d148d229e45389a513620c9c4e448a7934626bc18d89bc913f220c44f88a69107220c449412f825e382254ccaab1531239608c88bc90c3218477188eb01d62392771c0e501ce2682430c863108a03b443046af8d5e19e412e4e03808203ea615c04901f522162d38e0290af215c4b580eb1215220e4418884823330ac08c891094870c741908a429dbf29e4565831b161920ae0b28080904317041bb481f895e12c459c47cd850a08223e4c1f3040d01f6039807100f9119e233846108e620aa233c81f08ce20823e3c7c700de118423987c90e061f32382c26d0e0935ce7688f211d991e3e03680710f1d1cc63988d729db7077c65b4ed7816208da4dbc9b707d1352e1858d4a9d9f09f42e847258bea17fc29e46bf9a561c920a4c2910d7d051e0a381491ef9302e2c28c0a982f17d460b47ef812e01cc03887ee9d4f05940cc42138626084a752c1f30a8617fc17044e580e201bc18684e4998317c42fa8cc09d4307cc13e82009d37056c24e4e8396ee294a595c55916552b0656084a5094224ba560c931095e2b02740c4a9096224ca73ec07100e6005a73bc219061e0eb41278e71816e3e1a67dc31503b2092214ac31d19f634a2071c29501c60ad26e0c31d1b8234a21bac37514a506d605d8726835f06bc0da82b298f3184c63c87dc9cdf02e41fb84169ccb35f4454475d8eba145a72ec4b11151204e0fa81fe8fb7204c3ed87c69cab06841ab4971930212844b842ed8c260bb2670c37719c1392e24185591165391e5c2848111692346239847b11a138f64b880eb121d2e6e5cd85ce9c6b11ec4604e318c520ba266cccd90c8138be2c185030aed38b606a80229c4b00a424e4e21837e08726b3c1cb09f132560ed85890a412ef605d81a696072c0c0114b9b8802424258bc5850b9d0d9e2168366870f15441c34735809a02a412980a48cb3191432c44b989722c5a30bc6170e6a19821e9c4a312a10326064817719290d861e9836100092cae17c847716ed2c2e193829705e12b3e2c8856291c310042d9416f8a06359a0b4c16f02d22b3a0b7c16f159d118e5de88e108c62e6a552c5f31615295e5958aa5064e295a382cecd06361c126f7c1f3040135f61b88516936f1ecc4db4d7789ce030c2754d739ae636a40b28dae959f35f40b18d7682d305a46f7412f959e04bc0918de48c4b0fe431248ef894623ba70ec0cf020937560df821a8d7b08a4129827283371af40cd417982f23752649c3f71925326e1db849685e70a5c179493f85b601ea451c0bf09dd08de0d88227046d1b66010801f055a1b62312c285082d138631284e08977199427740d981b2044a0c8c4bb114606540c888509147228c0c7893e8a470da424e84991936148a70dc5850851378e2c08de285af013c02882d68373170c0dc85609c330c4c13c834d0ca209221dcc5870771385632b85d89c27034408a4c6d899631b424b4ae9821a050227ccae90bb613e2574cae90c6538462d5853e8a5f077c70882c30cae194c2974e118bea17fc78e86510a41079e23381e69c17347401180f10589322664489ca99830b0c32b852086cb16140ef8b511dce14841638365009203c4011465d8c1e166432e43698bfa126424e83691981381e1fe83cc9c0b18042fa845493af27444eb47a98b26153c3d44d8f95ba0c9c5424c2f9db231cc419c3191b1d15262c98549106630ba701c5030a7d34de188814e98170a143358cb70bb2174429083fb09fa16da3afcc0b0ebe15221a8c5911a6e0d441338c729bfb012c33a46d78c321b5a296c5330a5a39ea3c5c6190f163caa635c06f018631aa6fbc0bf00aa3e820e0cf6b043607042954df58ae216ca6f4c0b907ee3e1c00983cc9bc713f42bb4dc19b821c726eecf271e59376e1f48dd78f6634a26e0c7071b7136ee0768f229b730a441794dad828a3eba6d5c2910c7d369e14b831b05a536762c3866b04fe17426cccf8704a1365e65c85ff05d1363e133834c84c3160c130405b823a016a6b3c57f1acd362e18883568bd712bc2f543ad861e0eb20ebc58903ad34d61868d348baf03442eb4ab18c4a1b920d5c1751561016e0bb8d328007016c00181aa8e93019c3a44d878b4e0f3a337c3150cdd360e18a86589b030a841624d7f81863e8a176c2ed0c6535b60728f3c94d3248c2588a688d7f1afc694411f9b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x37746c3848908e924762528b8086630d0438e871f0dea1e041984907920a1284480487f966e25923d4c941094224f2361c6550c9a194c32b8d77154213aa26fc973095a258226dc4af145112ae2558e3d01ce039451344ab91762174076887e877f0c3c1df84558e06022c2648458877f1154189830f062a0efc4c684db0956257c253892f09be24f226dc4ab121e136c2398900877f0c54507830f1266241c315831308aa189c4c683bf095e262c4a18987123a1ea46d689891b6610f479643bf920e18ac1898455061e189c4c685f1090a11145828b89170a29c452183bf096a03f464a81451706152c361496781ca2392483c98d17ce241c1898afa920f241c18a88fe920f0c3c48384ab1c39241e2168907093212d450e8aed063a0a447508d870f2a1e7437a86a1056a0d0421e816312cd287618789339d022aca483c1451bea12d45f3898d06260c3c18a8907095612bc2588a1d12662c1250ec315143924ce7508ab2920f391c483893312863a865768fd917fd391e254893b094e240470ec4a909be24b26fac30f011628fa5f3c45512bd23f64cf84ab17cd136e48784db122123ee18d82f289b712ac47d84db11f9188e18e831b1251115618786f10c4610b438184c908a9178e25785e298d331a4480499b933612bc5d14ddd98a62ffa5c5c3f51a810efe5c583bf14e1285650a8f2e9b5b18641938c230c6a12d43bf80fd0e0e36b26e1c0ed114136e66dc892f01d6212a6dcc0ed01ca225a1dfc31b052e0efc1f44455811611526d9c3210c32194c32b86f30dea3b4c38e865f067e163413385d088a710b407e808b08a5368e6ee8aec9b1b058c6944d89895e24aa6c3c31d184536160ad87029af32e544dec4af132926964d289bc9acb00a43814bff863a36e249ac4af126917b62fa85ed17fd358e17982f115561acc2d04c6f8bea2ffe2fd8601037d29f61938fc2860b184c3068a7c85530c14154461582ea2ffa195c187065514de30a85368903065424046bd81461af239ac0690e6929fe2fe8a7e8b9319b463745058c4e14121dcc0c50b9100067bf800084ff09fc1dc4c098c4e30226afc3ff1be92efe3168bbe8ecb16043b24d25854e3492690c57f1a4135762d58d8681b7003c06d47178c8a1c5a5dfc60d177d11b6456846c9a8319cc6994d3d816a040a5ffc0a11d4d2aae0be8e1c8657099419545718ae22d8a1d8c3b115560e7c1cb83911abd0ec65ff83b107560e8c6b143b19d5e0ec46ae4bff97fe3ac2240cd291fa21202683cd9d1a0e28923fdc6070ff533fe27d88e10a791dd614b87748e1f1c3c3194c0788de33fa602c1450e0528567e88d28941b283450a4bff9aca3af23b6c26d0a9e164c3b68b9e97b32f640a5899e97f72fec5ff859918052fee2c8859317f530066008c070b1e301269dce0b01e63cda29bc4f70b3214da691c251048e0c3c1114d0787f60c4c1ab80c3013534065b9847b119533462da852a8ecf1d9c2e148ad88d622b25cdcb9b0bb131ce22b80d11a0d1f9e16187a58bea3c72330c59318e5176e0ce8c4c8a77160475a453989e2176c3f3857689b70c747978c230f12136c29d448189023cba26fc31d0c1a14e43308c230f3a137c29dc6a11a510efe3c587950f3a1bd438386a1077e3cb229cc4b509b603f40a28dc0877f34a41df8d3c855b1e9479741bb83e614ec29c81bb055933361b98371167931361418354859f370c6db8da51a7e36bc1678db297e7004400e80f68477012411d485790ae2fcc07380ed10f52fce45a80e514412fae05a808497d319b454f4bd78b2233521e6c3f707992f561078c9881af035c6264bd1833a3d125e3c4cd08b11c2e2b1870b05e11dc60148770978719a431c4bb797d6143c2ac855317d1143e5f58bf30a1e2fac680424f8b060864187824e97630c6c0c682ec8c73190c31c4b678fba3c9c6244a258cd6161c13f85d893c30c44165483b862234dc0238f3690730a6c07982c690230a6c1e1473f831a1faa305c60b0c1a183c5e88613188a2a0a368c6850f0d1416282853c8d7f0a6c388460b8c22183c309860d0bba182c41c8bb115062f4441d86d1145e1cfc2d38bd51022181c27d8cb713e2071402581f3112a075460489e1004633340878d2305660b8c32386f306321afc56d48118c1a28bc5e585590c1a183c5e886131506177466889e110220714750473f8c1a183c5e88613150607cc3088bb10c16150c2fe850311c2277a368c60d0c1e2f443688bd70b56184c541883b0c222ec441c860b053607cc1728c09021e1cfc6768d788da3184c3068a830536182441d860f17a218445d888390c161b443218503182a348c0f98ced14370b8469b890d898e0cd2368c5b90da218343088bb10c1e2f4441d8613150620e430581f30a863be42fe845091ab0c540ec814e91a30c4414d8d371f960d32464c4ad169122fe45f80e701d6243245fc96f01ca289223ac47512ca039450d447581ce03ac482446988d211d423d848116cd1b064688e4687fb01cc1fe809a845308a46c68d85044e362225bc6510cae0d3223ac469176e11a423a8b7088bb12dc5e1412d978e2ebc5eb412786160d3a090c6c111aa22ec22e88c8823f047c0908da3025a3502090c127024234ea360c8bf08e61b02269cf0309a53c162f9860105c5359655583a71ac93c06185815a979f) (q (ReplayFast.packedGroup 6 0x1e54056817700b61c1c62a82f30d8e02e40cc40598122015c033831b052e0c3c01280590dd20efc2228315013a051c15a86f30dea3b4c37e8d2b0e3a3b34179824317b218640a48a4b07d210347ed83f504be0494376409d8122015c03383bf0ca600942228315044a027409e815e82cb194c38e8795068224f4576415f8c260c6c176863303121dfc3be84eb0e0e3b4c25a82f315da24440a58a2e827b0894222802500ae0244033809d0aa6184c18d82970ca60c542418559027a057c57684b509d6062469487630e3a1c7c38386ab1ac60b4a0afca35112a28da09ec2970f2a1e5c38386ab05a6358c16a410583b609f465a81d70d360e0407dc14d1a450276309831b052e1dbc15a89ef0de61bd437e8d2b0e3a32a41798341067e09540d580cf024a02b40828d630d6a153c7d3409180ae0c5402c830f077e00943748091013a04f425a80fb02be368c49384a51501057e07d816501da057c53b81631d4104f632984eb031204f407d815f02cb10f448c415f81da29bc0a58dc0827b052407d4137852e1bd438382b505e6052c08540fb93fe129447c40df8ca6385205cc14b16fe03b451640b586823f443cd405986260c3c07d80b901be043409e80b500b23812085cb8101da28ba05cc3bf0cf60c4c18780fb062a042c05c82a70169042e03380570216194c1a984b5077e0c540c4813680b303ec0cf8313061e01642668eec826f0c740a483410e363b4c7a0814682170c3c07d810d0626381405a40fb804a0efc07d810b026e217c4b9847b133d04de257891c82330464472897301ca28a2085c315077e009402b806701f6042c25586c3096a0c747a0879d0d4234a4095817110a502ee0a580ba8217019c02b831506260efc01280fb0ca6042c25a838c821704dc0a3810b10e612bc423410b88f6042c4804147945a129448741379b4604dc45d84af10b904de6d18149031a25c2085c31d031a12945168dd71e8103ee32983528183007c00980fa8173043409e8ae9007603ea05ac3350785015e18983bf056d009e2ac8b14804b0c3c189802700ae016401240819b122a7202cc10d0c56016422b83350c021ada012c0270ca6009427384ef099a067c7764067877e0c3c5604057804a0c3c1df8315062608943748653066613bc0c484e7096a057c02b8081125628e450089c7155a0a3c3098067184502060408091948212944894081936e281c57a8939051e0b6430980911e79015e0c4805701020c6c16c8dff1bb62f62040c0570102027654184a5125102460768ede8103361c18e89271502052c6ff405780ae297452d891513f61834611829100cf3cf40768d1a80af37e47348053064e052c58e404d80a60242012c30f077e057c6fc804d1cbe194c013802509d6015c09b810d07a2051408d806680ff2edc7454067848208943a98b22809b009c012830f0626013422c810d066501360138653004a13ac08d84d7077e1114189822500fe37a411e8245010205fc02680670172027472c80b51bc102e671c8ddf016b12441f686731555027608d84450362097436e8c5515563792033ce571c6e37b40d886af1555013622281371cfe095c0bf8d4f009a02a4744806709220fb467340819d523a8c729818109220fb426187390ce2315439a8aab1ab63bf46f5407f9cd2009c329802509d6051408d83bf088a0c3c1898d9101460db403f80811bca0f4474487530922014c498408184ae1d241f68e8880ff194c013802509d60efc02b81371cfe3b841c9405788b200960128d91004e138c266831500da02e402b80550135015e0a081430216380a029c62300a62532012c4e3004e135c012402d9e2230aa012c11b088a015c18a811b044a042c706816502ea0204012802d01f636f202bcde51556315436386151c19014e1938914804f23343d483bf062a0c3c329822501f21b0c266815f016a015c1678da91b8e019c029802709de1cc46d78de9047a0914120814d02ea37246da8db11b6e37141f5835d04a606c401b80ad028e0fba013c053061e057c6d48057062619543268657044a138c5508efd032e0cd46e5809d018234fc3c68d6f07ca36dc013817f04ae0f6403f83e31b910b3e187815f062a03e418982cf032e21e419a878c859f0c3c18a879302be03e432984ef0e6202e404d40bb88ea22bc0768876816b0c3c1898335061e0efc361815f099a0c5407c88cd0f520c4c32a864d0ca6195c11282cf09de2a8404e80bb016a03043c6879f10f321c418e887901ca370a43cc4a5141121c64838db910e11e7e6d48da51b6e372c69f8d6f02fe013c12b802707b237241f1807f07ca371a1f1c3dd10f237121ecc3d907c50b3e18783bf02be0c5407c8ee50e6201b412080b9013603e402a80590f3e0b3a483c0e501ce280a466c9070f520efc18a830f0626057c4a0893312ce12944664967831a039458e814b01f236a2499c94112660c3c1df815f120e1ea418a8df30296233407280f91b5d25061df830f12821ea21f1c3e300fd24ce3d483bf061e195c3268655062a241c55080b5126525062528ada9267057c07c89671ade05b46d449078f520efc18a84a5145d1ea61df8315120e0c3c1df8313062a250442987a912661ba44b849419282260a4a1c55913290e366bb838c928312844b9493d83123422499cac10c1a18d43bf86f51e5a) (ReplayFast.packedGroup 6 0x1f22074ce090cbd039623b87ca81c307cc39480e51c123cbc3c386850c1a32bc18c80e101d204c42ac897681d3156446040e1897e18a444280e9195e0c6479787870d0a183407040e98c1a03a42578443046503961468943120203940c683310632184458d86d102611136226887308de2862226c46108f621d20e5cc870ead0386158813112d23cbc3be87330c1a21443bf86f50c521f043e280e1125e0a8c1318e3115a223ac07f80d912ca072c24c82b3096a178422642b19cba213a074c4af083a3cbc3bf860d10b2215427a80e90ee60ac430249339a02118423788bc919b07cc31487bf050a13446f787c9007a22bc46681b51b16078a457c2850f9237bc01e81f30c521efc1538061115d24c62ac8a2a9257156450f491d8ab228d2489c58d1c5d243e2ac8b0e920f156458f49018ab22eea47cc55917c11f2e2ac8b94851b156446f413181ca35b40c68131051a1f2a472c55916511ca639487a8919b00741528d30915f026c2618e1091070bec03087c88f3307cc31482a70f7e1e62394c1f30c520a9c3df83190e52017e02f84c312a91ca60f987c9040a099c0e2872890fb07cc3148d171939216e32b83028f331e2c3cc461781a63d2228ac6290c2e17fc65c4511841e393225fc55910b5110e07580e98c6a151479e877f0a2a178422140e188de28540c58b1b0f121a843be8ed30efe1bd43088f3f1f822bb418e8fdb0a2203a407081c9097e197c44184250c7514467e085111b5521e6151832f1866317a43bc4c91839216e2ad8993095e2e42429c1a3050601ea093c32f024d0ba623784611165098e15182e901b2098a30bc4bd08460b84172831901fe185a428c5fd19711e7e3cf83350f5120e62578232854f0a9c57c480981b20ba23ffccb1092d12a62548b568f9703fc71847298e520cfa3d4c6291d4916f62de833e89bb0cbc26e479f898e077446a830d05461efc31481f305ca036c3ccc4c319711e56592864116511e4e0f986290536328a3b1c29b1de61d8c06882e48f1b3494698478b83ba20e23b7c55b17b91d8e1e18d368e931d245c6474f96b61ff23a4c4af131d1ce66248b3514451cd669a829d16be074c0ee81530c12191c06b87310966140c07886c68e63035c3e543518cda06841a8471b885e12ca37fc1a318991bb63be8ed30efe1d545eb8ccb0c811b1e14e830b16be07747878d350d8b034c07b458b9dae170a08ec58b17d1032608e80c88d870c4463e46b7834201ea35ac66909d50e1621683848d630edc03a46af82f60fd42cf81930d5b128467346ab8b221a9e10787988ceb1b241138bd68ce7082c29c46718cda1ffa169c327052e183409e8ed118a21dfc3be87890d2605ec38386fd0d420fd458582d31fb602b45e7462384da19fa30cc26d14450dae1bb836a8c2b16b404d45f9831a1c022afc0890abd15a6136870e817b080405e820485932fcc16443b58506026a042c0b70109067e1da819e82ff0ed40bf4183876a060a0b2c3b502c9058e1da816282f30ed40bc44f3876a34ea26dc3b5173513461da8d0685f70ed417d4365876a0d921fec3b507f9035e1da80d689870ed426844b3876a32f2248c3b50d8911d61da8ee888d30ed46fe4441876a351a155c3b5055510d61da8d7e87d70ed463543e5876a382a1f1c3b50ce90f661da8d1c85130ed414443c3876a33b21dfc3b521290e661da9090835b0ed40d640ab876a02aa1c3c3b51df1041e1da810686db0ed477d409b876a026a011c3b5004506ae3aa874e82a70a7433740cf841e1c2a004c29711f60c6c3c181ab0682033c0b38153001212ca1aec2910e2a11044f743538812125a044c3b501110c16219849685e703c416dc3b519f90b561058ef4859f13dc1c342958622098633681a1069d090e2a7824284bb132451f424583be1a6a121c60f0b1e1c3a11ec669047909060e284c6847b161c6c142179baa15e20ebc559156906f65f68bef0aae300a0cfc06f0135066675c8ec3071e3b1a0cbcec11d8a0e64764418380de059470f418189ca0cd20bfc62b08ae2d842fc860102f105f6308830482f33054581412188d204820b2c6450c06058e21a84330045057e71183ff04c1052e0a5817d02ee060c6f8414b829605d40bf8dd8829705e46e94149862a20220a3c46113b9014e59c837316a901360268053127104f67688ed5189104de54982171931015602a803b1c5904ae16d81f4824b119403f410b895a23a205ac0b518ed03ee45f885b01da21f2077c5fd0ad21272065c4b1168102e62588b30816b12bc358409d895e2142048c43501ed019e5fd8c0080b715342798d7c80b309f40ed869b0ca6195c0ed87e90702075c07d4057863a02d2012c025077e0832012c3bf088a0c5426b802500ae1ba404880670636016404e81250216059438382f30172016c21e896480b70c6c0b2870705e6032c37a87dd00660a5c21e805b091226da02dc653031204ac27580ef096a1a9c3c586ad00b5042e04e810b087a25ca085c445024a0c6c09b810b0dfe1c740a58ca9067e06f40f28267038a0802092c12509b62442092c31b09ae059438382f3017210f448040b9852e184c0d5814b02c611d414a89b717161d8a04ec653088a051c04e8ba901da267a04ec4ab023602746e089b7017212244c0409d86360a5c26b818909d612d41f48abb0f16))) (q (ReplayFast.packedGroup 6 0x64c0ca888119cd0e0e37c813d1da216343c484af16ea12b425085050d420cfc13385d3130a103c1e78075168d062e09e8c4f1846167c2ce85e880d7009c2ac87bf0e6a216c1c1809f0416189c22286af00d6209441188b304663b44190813d189e1dfc611858d0b3e16740c58193032a1d5429f8ce709e2121c2b246af964a2364627818d132101ae013885b0706027c1058627088a1be4190813d1da2313c611858d0b3e16743bf878916ea12b4250817b0a7e1d5435084f1067e1594056806b102a339a131c529004e1cc4131866386721b0a131c027134a1fd442788390cc6135c13182d30df1098e5518263100a200c09e8c4f0d5e308a3faca55111a1fdc3fa8a73151629146c38481142a1abc6574731804e18b42ad81bd151a279c5718ed11e4239221d4c08d004e1efc35985590ab60ea45488bf1172a27a45728bf508ee083c19c82fd1ae62ca21d4c0270f7e023435985590e620ea423b8a7315860ce419383771cc51cc601387bf011a1acc19c80270ab21cc44d28e68909f156456182d3046520e6592875185a62b82331c66305a62dd456e47318ab6156436182951722129c5ee46b38c12191c14e84c71a6a074c0ee80f109861cc2046c08d0d5b1f2c2ac89bc811b0234059c0b3056b156443940b381660ad22f4c17b0326065435640b38ab21e8c01385591e5e1df437e8319184612d4657858d0c4e216c654828f03ca1e0c29f80ff1ded0236046855908ee0932046c11b056a14a42ac808d004e1e8c059885a811b15643d1855b0ab2046c18c860d088a009c31685e9011a06f45468b91051e20e22f4c45b18a6213a22dc027050a216c3338f2f038a1df46558200811b189c3df82850cd60c2c1aa85db013616ac15485050ba617f42ff85e918b602ac22d8751011a30c215ac2b50ab21acc439c48308ee22ca359c5590d661e8e508892a8d67009c42d828f0c1a1e8c79e42b58d660ad2428c4ad19111ace01385590ab611dc1d48a7317220bf411983770642398a15ac11b088a14a401385590ab63cbc3bf877d0f121bd476986a110a2216c059892b141a1fcc3f88a0b189e31241f48a2302f62dd4250859d0b3e02b467340b39e5e1df437e8ed30efe1bd4222828f0cce0ad44398c4907d2103478981851a661acc05948739e5e1dfc37a8b071b76251242dca7310ab12bc48f485185fa28cc5468b911b76264a427c55b0ab2009c31681bd151a279c7248ae285130c4404d819d051120e679e8783195e308c0c284a7094216746a0481f82120a9c0fc813e8a8b09ec030820889a3035407b443188621b42143c3351ae1009e143854f004e11ce2688472804f298401340eb81d611ec2a24287850e1e7c14387a9895a12bc4ae479f967a12c44b7479d82c6125a3ccc1df029d1d5e34e84b519351cce275810709dd1ca625284b116910a1e01386f10cd216143df87330bb22c5c1438491004e161437886690e662c5c53084090b6e0ffc3944733804e1bc42c286690f7e10443ab85d109221cca3c3c553103d1cce01386f114c2161433487570e651d8e23683928eaf103c3df82fa8e67174420785b68e53100424b89530aa6299a081c14d020602dc48446d18c5635ea2cac58515ae165429046a98d221efc6ce843514491a1678b80d48cab3cbc3c486a10efe1c1c18e82ad1aae3f6a317c2870921009e013860485d30ba471a8b688c0b20e4126c24d12d1178642a84af1165145637c8b068a0f141c5b5846f1169141e23d84611185009e2a5802708e6009c2a584d1895e12e6256895888e7207c4b54443942612b4510434384fa0eb2198c8cf08e622ca184c30b065e31f217ec7bf050a0c2417e843500f500167d98004861319ac25b85d0838307042ba42fd8cd6037c1a642a98b5614f20ebc0e905c904c62fe849681d30a6c08980d105890386207809a80bf12c42518964804f18a425f87bf03e6017c6048027050a1d8c26882010f9200f428381e2804f017c25f80e9004e038409884c912a6392a098c05f03e618a4428845081d3009c25f805f01c222c2013c1f30a8203a409884bf00be07cc6048629110a075c01384a10467156458341d78b560f3c03a413191ca07cc2a0890700be3cbc3be8ed30b1a0bdc25c84b5183a009a074cc45097e03a402f81f3181216342d581311e5e32bc17b878906320c7425a86a104660aa40eb84ad0ab2291a154cc090c52221433483cf00ea1efc1518e31013610442ec8c3110b5098e2ac889c8467099c13e83b905fa0d0a098cd5d00ea19ea074c1f30a82017c0f9858d01d20bdc42884b513bd03a647c84a70f9503860f9810d194e22bc62c833480bf12fc466805f0f3e24c4074846b01c103a62ac8a0a81c312fc466805f01c21e7c48e81f3188a12fc31488850b1a32bc18c831d10a203a432382a304c638c406c82a90612195471040e98ab22812070c05f0f3224c4070846112550386622805f0f32247448987a880bf12fc466805f159a12fc466805f11ca07cc07080e90d523cbc3be8ed3121e18a46578c8b0632009c428849901b2365a074c1f3096a382417b40e58822026a070c4bf119a017c48788e5055e07cc28a80270a8216ac3d4862903e622143df8a7f01c2220c1c340e1892e019419a405f8c5a0384236862f03e618a43df82a70f520c6407280e90f3a1a8419f826700be) (q (ReplayFast.packedGroup 6 0x59e30981671ae60c6c6d38623067d0b6e4d2879484c70f6416d416784c623ec18d8c5102ce23b43ba884488e3076c13c820888b7164409e43e597462b2c5868bf913b10b6e1f2801d05b511462cc813c888b0c4430481d904f2054c3378c6f04910bce18682f31a6910ce0d081168753077407989e085ef12c417b83a8885f19b47e941bb83762c321e7c46112ed051e0a38b6f08f6231a1d4c9990a96264a198c953066212c41c1c4a516650d861b085cd12d90d8625784b116750cc64a9887e86031ea43cf42fd862609e433842f78a9e15543a442d9971e12bc4c842d1828603440a042c987f616ca02cc89500b1074600881d11b310aae4d189c885531a7c4ad428d851a2a4214cca57066109d676f84ad14da2bfc18d8abc84672a1c2538a748197137c25780ca83cf31d425784ad1275065644484af1091062e0c58194837706ec4e04193866e064a0ddca9d1c922c220c9c29d061a131c5b1830083230a7c16441038206053652f84b11231040e25784ad122d033e14b80ce8003154c0008787097225aa02cc58704fa01643f481db02060942082c587020903fe1b78052818329b42588928804b270c5928e491545000600080250ab61e7a035c32114461ecc32040258002156c3d44001804a22540128cb703be01ac0a68001017311ac025c0b912c50006313806b004a32dc00081c513e2012c2c28607004e03fc1bc8f11005a10242828c09018211443da81f703f206ec7b4803081ff189c3168a891aea11c46568a310dae12d407f8a3f041901ae0128cb703be009465b8001029a07142c2802700d605f431a877f0dea1c1c0c9823303ce19a40c8858d195e0bdc25a8065081231d424b832115a508ce514866714f1079e0ca866718d1065628c8a708327064c68f8a0d134227f47248a0280d7000401289f109f6009c31382a900d60304378406b8c0e0ccc1b0806a8327199c5288a3d134e195453c414d804a3b6c23b814c818319a4060414d829a19a4378414d829a009465b81c50b0a009c0c8858d032612bc49486671221064e2c282f7096a0194204849712a503062c28b510c8e32dc4f8804b09f6181c3df86270556007c21780c10a0a302422b81f703f200c421a8380829b11dc012814d0cd232dc0e280270316199c2f1414d804a000418b8027066632dc4f88585032216ac0a641918ba207dc2a0414d86c21fea000c0250b0a181c5a581930cd6009465b89f103be0a141c08c93032211ac000814d12c612945b24191804a27c43358027196e064c14283811926077c0e2814d15a6199c3a5414d996e16145a889f100961efc0b18190800300944f88381029a009c0004193804a16143038b4b0cd600944f88585050a0e046498f1108123a6c4a9419193e23c4474d418b895e3212035c6d90b29000627d8627055232dc4f8804b0c0e0de460486d903f200041b04025897e0094035855901cb11ac23b8b68811b0c2c72a406b8ab201ac2c38025004e1aa40468a730f962da4119827d064204f40f3858d04ea2e0a046c559137a009403585590d52062c2c382250b72009c0be827d0c6a1df476984a7095a2bf409e83e90b1a17443348bdb107e20f4072406b8ab20094294806b011a06540c889bd0f9506460c8882511662e3c5b4823302023b446278321027a1e0c611877d02f6064c1fa859f05321bf416841918df20c8416c8c23031212d40c886b50ff90ad637c82d3126902362ac806b032a1ab408d824d0df20c8409e8ed105b2308c1fa878902f61a8419f8259015a1d3c26b84af0fa21f3c35d406b811a009c03581c78d861b1c19c406b811a0c440e3829d098e01ac78741c7811a009c331408d8ab202340128529004e05f442d86350efe1bd40e387cb123a36ec4ca41c78f4618d43c486a10efa1bf4769877f0dea199c5bc81c71b7608cc0b88c4e838f0a3c4bb88f10fa225140e3813d189e0fa45118f1307ea02b42608ab6851b2ca45f889e915ca098e1078d72816722cc5b48687158502362ac8027004a05f417e83190f46009c42d828f08b63cf43e580ed128501ae3df829d16be34d402380f109860c3416d82891c3e10cc1e2836a804b01ac012808d04c615642ad847701662e42072c59f01c9098e046806b004a098c05985590ab62fd213ac6690ba1098e0358025011a15643048529004e156c1318a8d03b2054c57182c318de0b4c59383391c31098e035802501660232072ced10f121a8409e83f5189e288c0bd8ee2816718240ec81530fc631bc161408d811a02cc3e5891d051a15640138a910c260a3c3f040b381660236356806b011a1564072855b08ee2e42072c5590b0e09f43df847708fa03945c141bd88ee29ca072c6690ba217642d580e4811b046c0358225088a156404681951e5e1dfc3be87890dea3b4c37e86a1037a156c1318b26837b156403581951e5e1e24350877d0dfa3b4c3bf86f50236089422285b9037a098e1f4813d07ea313c511817b015a096413a86ef18aa098c3f987f113d5098e7918d33081906f60358559011a14520cac02714e6062e0138854811b009413c86a90ce21dbc2ad84a880d71ab41d482b50752023422280270c5a1efc2ac82630e6a01ac18c885b032a06f42ad8b27108621045c8818b11b50656013885b088a0e0c412882311662e3c119813d189e308c2cf859d02f6) (ReplayFast.packedGroup 6 0x2cc03540ab802a05140be83110f7e0ea41428d8b04c60084331829d1a6a0a2461d85ab1c3e174c0b183c50156125a0bec1930666000406581e7020605b61908e6a828b00540e3814482cf11b474541458002032c3cd877f0e8a0514302836103ce0be427a82b11afa253c08183210e7d05160008d0f10e611dc24184f51cc904f61b98a5e823b0dcc1b88aae802b0054180402589ea1c5421b863e802b00040128629053607cc1708319002a1c44059831101d2032c60f836081d3000431680c1027a1192059c29b0c5207cc170890d0c5207cc14d82e10302145479b81d3053618a40f982e1054e1e2c30484c3030630ec19a4015804a0a6c31481f305c20b9418c86090002047403583111a6e20ec26e80e901b606dc0a28f4b183e1c642c680b31e92059c0398837090e00520b3c83b03e618a42618546828b34dc0e2829b0c5207cc17082e5062203a430683190002051424187ad19b21eaa0a2cd3703a620ec77980d7107607cc26189df11c2315a08ec29b0c5207cc172860900d60c4469b883b01d2036c33d80b38c8a1ddc21684b280d70a6c31481f305c20b94792879309ca0c3426380e9053618a40f982e50c12043c37183c2804b0004012817d0166047423e831100d6131c0e281450c62059c1a8836082cf2d4c376851d170d05161888001027a1652035c06b08f904f61a88d0a823b05f409e811d00d701ac378413d8002131c0e280c10c621dfc3a2899b0f4235e208ec17d01820a341f28a7916562a5a060c46b08ee2dca059c0250c1214a4059814502ce030408e800102fa18c409e87890d4205b452c889113561c040c6892282db1e1434185910dda29542e289a88183059c36380c082cf05f4000846b0906232c46088c50dda1e6a0a2c17d00020514318877d0dfa05b40b383110cda062c53482b5095e25e442c8687126d059e000817d028a18c43c486a103761414000814503760b6c29f837302fa059a0b6c00102fa0514254899b02da29e45958a9082db0c440be86310efe1c1c35281bd02d9062e60f88330d9105b63368bbb11be27a45728101052e083c3c182f506320d344ca826702da08c20a2c46b0906232c44c888b10ca23044628297064e083c2c884f50e1502ce0128529192e02cc36380c1027a062a059c00102fa18c43be86fd0efe1d543a28237028a0cec05982330aca1b245eb82f9169e089c4d340b3800202cc15a84a717662b7c34388d2856b137c45b40b389e2307c05984a71b1d08de000817d0c621dfc3a284a906222d1411b82f9037a29e211bccdb17c506f60be86310efe1d1417c8b4f16e622f40e28c071c260b2a0a2c17d000218c43c486a10efa3b4c0dd8145150e224452c8481149105160a28b21162229f4553414585a6136419f89b8804b14a400086f1004a153c1c281bd05b2051453481bb93e61dfc3aa860d183e164436489a5114e33541378b4f04da083c11b4145800227cc3bf82db037614fc25084c10e06051415a42d9870a153c000828d05b20f942a58a96837b0e142a7847705b2183418d81bd147a269c53a8a51063a1aaa1c2c54f00d50c6e306800106362c244ea8c27067d0c6e30685910636344c54e89c11a361a9a18dc9a51db10b662a78acb1746276453c820f0e0a2c34035c33905290096378852900020094272873500d603044f9877f0e8a122409ec00113e61e24350860d05b21bb409e84af11ea18644a4413d800227cc3c486a10f0a1a0c58489d5027a171a16cc00113e61e24350845b13ca186459240c18182000430986310efe1e243a286a11af212e44cd82f906362c32035c4770906344468788bd11422224136860d00d50096000859d004a0c4424789f30efe1d143aa82d914d20f6442d86750f410b6600089f30efe1c1c336833b05b213c42c584af094224dc1c2897e8b172b1c4b68faf094a05143818b7a85b30004617859105b1123e000848f14f22a5c548854b949a26bc250820f15061ac42f7448f8002184c318877f0e8a1c1c3aa854b13360be456589d9052e083c0d482f5076e123c03a8b808a972e544f48ae517e2128410782971796301417a45059492152c4d544c196320b4c56a42db800227cc3be8ed30c1a269416d8c1f0ea112a6000828d07ca29e454b889306e612a21f2c0010c2618c43bf878903761a844fa833f1659009600086370efe1d140128703028a0f9415a848994d20f6442d82f90a090ad63838faf056a13040ddc7070e8a0be40dd42b5856a2b0a1f2c745051a266c1f282f914f1009600086370efe1c1c2c58ac107ca0b4c01286931f5e13c42448b1887cb184c38383e5051a2cac4cd459d88ee120c68888731a1e222444b88bd041e184c1938ce48b2b18b4232458b94c62b4a2b2ca73094e2a122a7c4e50d651456186833488b7116c28a454b94b209b47ed433f84da0cfc5118aee8a7f2e8c56382d3161106ee1f2845b0375146618e8c1e8a0b294465f8a7889e3184c31887850d061dfc3aa8b4f09ea307c2c886c9159e0c9c2c544df958e2db41938774897322f4257885e863725cc2fc89d8827b288c2df813c82cf000431987890d421df437e877f0e0e1c5418d84b902ce130649b84af158d12e6499861913a112a652987150cfa18343c28a7908f618da23ec00102060d840f38d1501950f664d384af11cd0c6e4a484af1611)))) (q (q (ReplayFast.packedGroup 6 0x17cc1b5423b83a605040ef87c900fd050679a8831020104b609681a1049904b612f81f702860afc0a0866d0692119408b81df025a01fa0a0c2d1050607640e983a900f2045c093821b028210bc20b83fb08ea025c2af414182860afc30481df00f2190c0a08311069e045c16e823b04be11941c9425f84be093620983b2849319c4378423d9d0a39e41c78e72834f3bbc2bb413d827a2992061c09d0b6a3bbc2848098813b15dc2ba8073011101e6188809d00f2030c6c58bfd0595030e03c87cd013901e603c809d0622030c0da8356818708f40ec8079013a1b0c36383b30622030c0d3840f01360ce400c820e847b362c04e42378cd60c440fe8237069a3cdc118cd35067101e604e866b062239546c585db00f21194745800112bd06361ee80538a66014a074cd0b1782117c5d0409d86c2027431680e908da0632009c01f002603da0ebc72b0595017e3c2868f00bd06ae0d086f0800702a412a82730dde3cec7ac800281d3027400083111d1603a4012c477004906566fb84ea825b18a417040b386221824059411593b61e82080c1f5040d039e33686fe81b716443b340d5849204b2067cc3713d90276167824d013a16bc236409d819e15f404e823c81673bcc107862901a9027618880db01661b1c04e829b0c5207cc0eb409d822a379404e8557177223740808a8e813b02740738b71020229da04ec09d1175039e07381010561039e2578926819f15f45d288e3133a039c6de8bf301b61b1c4fb8af10442144204ec09d032a107430f82970bc100d601a85570aa2235a01ac0351196033c4458327113100d620e80350356187c14b40cf91862194445889909ee163c06741ab8f5e1d0c2578677046100d601a886711ae06ac44e429789ea0dcc3ae84af052e212a0d5c1ab17a90b3e126825f01690ac6257897a84bf0c44338866d15621f9c0fe8432849b15f44af412d976a2f9425e812c84932ebc22e812c847b019c167423782721dea055c0ab059506de3108f1c82e3120c609405f80be08dc0db823d02e231fc2528960847b2d0c2528950846f128c258898312ea31fc4be41b78e5225620b8cb4d18fe2d220a8c383129d041663388ea80d713dc2cc851b088e14d2032c065096223ba032c8e9094a273202fc6110c1612941e9403591b606dc46b400b87aa0f746cf400997fe3634796400582060d8403586f10016054400480050cd200d40f382b112a6093201ac4c908a6132421684eb0fda34d2004c06b001605443788613000201940f386330efa3b4c0048953039600d43ad8c78806b017c5a08c651671001603580050de219a4082400580d600d4378823d0cd2161c304861303ce000431987890d421df4769867b1b06062c39c8333000900d60f386f102a2002608d80010c0a072c01a800880cb01d4264806508a5002e0a8800b02e20ac403541a988d608da0b8c24902e2002c30981e7000218cc3bf824d0e8a12bc0d4424d8c260004319877f0e0e181427a87151dba0714263824d0962272c5fc8aae849b30345fc892e8493092403541a988c206a44a84249801609240a841a986ea25da0b8c2d90015038e0ef84c68017002c0e5403388d62afa005c0010016184c319877f0dea3c8c21e80b8804b11ac5b7400b839601ac0f3800118f207140058cb705a5002e0a880010016072c30986330efe1bd408d8035049a36ec1e7400b83ce054417781cb0013000408d84d70c0a184c319877f0dea3c8c63c80330efa1bf414782d70f121a843aa870709ea3a0c11f825f19a60724012833d0962038c25281710016109400487eb0c760c7c36e872d1fba33541e081a885df23fc0f3800102a2046c5a985eb04bf184c5a78e83006e18cc3bf8755047e13d43be86fd0e0e1bd41478f2303920cf401282d704be1094213834a8563077c1408cb5001a006c1bc4249862a161c0a4815303b209f433780f304a209247c3428186ca077c2ff8d4882a3054415a82b082a3120c0c640d381a6330a01ac6130c661dfc37a8f2318f200cc3be86fd051e0b5c3aa84f5047e1c540e48035095e1dcc07184a506b618f4235842a806b00cc319877f0eaa13d411f871503921dcc066835b02a200d211ec645047909262c382810bda092216dc68501ed0b6600a81e705a711cc22880ca81f703ec45f88b8859f16c474640259da21df4309828f0049097e40c800b806e08fc27a8613051e3c8c0e4833d05ae0d6c066800b0c7a1b84215848b091a15840d488fb04be3f72164c4af095a254215ac4ad095e2132146c5851dcd0a262c789bb07ae170a11bc237096212945a1423787a625d2119c4f70b360e2c29a4231924a246c0db8920844f0a74179420f85362a52036c06d0135071e3098efe837b160c73b41bb8a0e118a0dbc61b059d06360008e8a831719a417740b389f6077c0598cc8822b384c08a82a10805036e0a982790cde076430480da82fb05f4230847b113105f644b846f157d005600a8153002a076418a860902fa11140a48b5f04f21944637880b0da60d520bec01511aa19bc14f817d00d5060e0908e8a82fb088c3f1414586e60dc445440db841231bc0b0880a802b00540ef8cc118222df43288cb70de233fc16484e681671084055c0490e5501ae23e8300802b00540558629053607cc172806b062234dc7798d8b01b604cc54a406b8156) (q (ReplayFast.packedGroup 6 0xd9a02ac46d1d2d010628186db0016182431380b30c060154020842d03fe185c10d8eeb077a05240978036828b05b4302814506e204741b985590906058457b8bb1129d06c62818d18832713542734161922e29ac443873f149d054e0a9832706422a6a0a9ca3b063a293a0a5c7a5058d0266044809900e202720a4ce511c5608ac6ca4139812a0ac2069c0d317322e5a08dc1df0a75025604a85b4813316c42b785670131038e2848d2081a72e9c5ce8ba280ef0ee410340318aa615645c6402f805e038c3788153006219a42d78077098e07143028473190602d203bc4c70016034c2a081f70ba215fc0c94031806200bc071837709ca089c00f829d001606440308077082e0afc1fb83f9060901de11e83af00ee3adc1cb8eb281a7169c0c9407787460e4475f406784da1522017c0d30cde17fc64a80d303b200bc16886f0806f354c6ca874700ed00be06981d9005e09f42c38c60805f034c018800b06660ddc13a8037000a05b40178bb700ce16c475d402f8cde0a7c2fa85fb0c020764177811b0c120abc2948139005e38aa09cc161037d00be1128e7104463654728802f0362073c36586491f021a342d087371c8607ec6a94037801600c406981d9029209d41bb86f109ae19bc14f833305de160c3c782630c2e083c112811b176e151414b8e331c023a641dd8139026a00dc6cd8e17029620aa107c583041e31820b0c1610411083e392827b0c2905b610b82a11725034e37885af02da1bc4005860901a602d20b6c03100160bbc304816d0a5e077c16582c301e218042fd85f50bfe0a7c10782d282db1814378800b02da0c040f382750196040c23985930476344c0e282d10169098e16e826282db002c19985a5016a0c040f380cb020615540b642f39dbe346c18e832114790bbe0ee873c858b007c00d82c485bb007c162c3cb02c63a6a150c36f06e62d6210bc37106e62cfa107c53b0b020f8c10b41d780c21052069cbc300090176434886b10ce1d7c4374031801600c4107805d066e02fc0eb81df06ee034c13a811081a70a740698d348223399c73583a51cc500c6018829d1a6a131c0ee800b01a7034c07b40ab89aa13aa018c6f101560b142fa86e5001602ac16285f506661bc4018811f045a0b741774031858a0a84088803085df11b473440ab80160ccc177852f03be0b0c0558cb50c0217d465d853b000a16c46398a9900ce11b475642ef80260dec0c842dd84ba22aa13ac1e704ea0c8408142d98b62001454c80671cd90b4e00280b485a319943f342cf855615344d2416f82de169c6a642bf82ba330a158c28b10250a664148461105d0a561728c2d0be21fba0d3c21b034d097e1e58e9a84930d340fb82de848f071411dc605060211cc3af80ca846f1fbc0bc40998a12027404c85b484630a6464186c08247354470781231bcd035e114806480171bc406b800b0622039c107867103fa07ec1658c0f0f7e2f1c05e420f8e4e018c01d82ca837f091c1288583037d04061b883731395035e18880d70bf6097c16140d781ae002c3788101062219c4218820e8203002c06b862b0de219b4080834711a1040615886f081af1bc4336800b062208c433883550222035c16286010bea115a06bc6f104621efc11b8047062219c433683550222002c0e980d70f6a0402118c23b00161bc418882c5046217d4300866d06220a541a7811108ad08ee37887bf057e0c4437880e70cda002c1a783d1178e026a11bc6f1001608ec5af85f50c020c44165866d046e0d5211dc6f10f7e09241a3823a856319b418882b0857f0c441a3866d056318240cb424986220b2c5af86f10bea1804336800b069e08de1e88456833317f4368808882230f446c08110832f13bc27580c50b9606361fc8416825b236c1b988b880f304b403c8395074e3a72096ce951aa60e6c74941258c86140c05940d5870e0d62061c57f0bb102ce35c871b004501e66aa838f1ab1017e62f832f00a7036416f403d80be18c2005c31100f204b40058b5f098e0b2c3df82a1053e00ec5fe83570afa00f402980b30436030a059c6510b020d54399812480a704b4188800b059618245af85ff007601e432185f509a209240fd8c16807b002c09680790b060584610400b825a01e401e81fd03f2077c0ec8c47046e1c9c0da857d06ee025405f8d8b00f611b40058053176e16d47228da11d8e3ae4761818d1d95014e32183110a0602cc2a08c17067215c416286c51e0d002e0968237036a1c9c05f81d9188e077c1bb857d08da362c04a81f901aa2edc2da8e451d8e3ae47618ecb0016014a06ac12d046e1c9c18880e703fa06d41aa8ccf0ca215f4236807b1b1602fc03c81d903be074c1bb85030af20bfc24d819701aa06642ab855b17ee2eac5ef4237825a0c440fe86710afa119411b81df08260ddc11e412d825a082412fc1df049b0ddc0c8cbcd072504b60968311049a34dc0c880ab04be0a5e0fa820484bf20c43b1424d850a04b40ef857d08da01fc3df81f7050601e430a8540847719b4399414188da01fa096c12d1a6e131c331812d04120ea40968d3716be0a7c15084c700f209e410d814106ee10cc20983b0828314ec1f18016825b01e41888609025a19ac31c412d83a6077c1d48079062204b433882070282119411d81170f7e0674131850903ea026c30a83c70a7a) (ReplayFast.packedGroup 6 0x642638bf30436053c329801b0afe002c03e82870aed01f62bf807199f61242010c029080e03c401080238f16190c14d800b0c12204435f818103de02240bc4021898e1824005801b00520a6c203814f0f1603c401186530afe01c401081ef0a1601f41e680810a5501f62bf80bd0a5601f42d484d4817b381c03e4071898e1824005801b00520a6c203814f0f1603c43298070815f0ee410440718afe086c04e802300e102061dc820080fb139c37840718b521bec01380710772035a038c1930de1008e0378089028617cc71283cb0792008c0f7833505be303c17d81fe80df047403e4067822635c200dc0290036002c00a864303e618a430485031a4a0a6c1708181006a33a41e140358536286a00dc12f0052009c0058609006a006c033862b00de191c2638d3503ba0b6a037c00b0052009c097801b00ce01bc0e2823110ee02f2037c00b0052009c097801b00ce18ac01a829b0c12101c0a78bf30026194c326850d0c061c5c106838d089e2cba033c0af0482019a00dc0ef00521e2c00586090036204435f810d030207bc0bf401b8016006c038800b0052009c01a801b041a053c32987a700de101427384b501960adc0a5806480df2efc0658ac1056e0d8418e80da803700a43c5800b00de020400c801b00e6060474d8aa503f20df40c84081806a01bc0e981c5005204945df878b025e058c0408e9b076e342c06080e5004e045423b8b988103071401380f1021204fc0728d0b018207e416f831919b20092037c029024a00d43c5800b025e0a6c203814f01e2194c080808100de01cc0c082990f8e0e84233813d09363c1425a813309de101464784b1103904060f78f6b066a227c0e1408182c63a6c1db81e70c0a009c065836108e60c0430e869d0e7610ec3aa831d0ed20202033c62d12660ba423c89d7028e019c0dd4035806a03be26381c5020100d601a80ef028900d60058029004e04bc01a80af028a071422a8230828b002c0148035029e194c0a2820d071a12d415b80650f4e19ec0a5c76d08e5051601484070016009c0978035015e359437840af8c5a24cc0be847913ae051c0dd8c1b0b2602ba077c00b00e3071405e4035806a0714038800b017b2b0415b867b063a08ea01ac0290f16002c203814f01e2195c01a81a703de08141008061051501c6014878b017a074c0a282c101e2052c037807100e6025c3f780ef0e4602720a5c78b058a13ca0a2c1d30f163cdc32b8145006a1fbc0a4c1d302c6097c1e14145903e17c40d340bd8052002c3c5829b0c12101c0a780f10cae00d43f781430be63a6c1e483cb004607bc05e414382ca07bc651413d904e1184416413994ce1284464412f8052009c74541118c1e2d3a040c11101022b2c562812d8b261712088c111136904960058335102104762fe83a08237044408bc92f09622aba088c4af095a24b2080c605190611ca07fc3f51dc503ce22c846c818f387c61d40b38c122f0c37840af8836171203cced9008311cc2c983008063327c319877d1da611cc18081e717a6040a017ce9b066100a60208029005e195c01881df0502003427f4031801600bc18686f10b5e0ddc13a833300f202cc0188e93073a3a5a04cc1fd03ad010604c8079005200bc329865700820ddc24f81df052d0266014828d0daa026202ac72703fa0152018c16d0062154c07f4099801600bc186807901320ccc731814501330b3c17989a506e60aac54c822d134a2b6464f848316ed01e6014800b005e0c3418a816f0ca606dc169405588221762020c03f043e32040314037834a13ba01ac50b013100a6005802f061a00a4020827503be091a014c0f3005214bc1bb402981e600bc329814b0de203cc017865300aa002c017830d008203cc297827502020ccc3298079006a00a40638f1d0be612640578037055102be7498d53073e3a5a01bc5b1015e0dcc0698eac806b010437880f30dd2002c0178315061a0ccc297827500f204043298f1d09d617cc01483f9022e135424e8e6f1c2604bc5f982210b62046c0888037015e0dcc3bc80351321046e5f98e13044204bc08d4037829200da088c863112e22f434b88b6820303cc017865302961bc40798041001600bc18683150ca6195c080805597fa01545fe84ba820309d419980790202070409c83fb0a163342080c33304ea01e408083f702ae044208dc86b025a0522088c5770af6105c06281fe820315b408040f38082002c017830d066603cc16c869b06ed04066af8eee81e7002c1698041005e0c34005811b176e0ccc13a80b39d323a7c1c88eaa8083002c02086f119ea0b4a02ac0bf031a13aa020c6f119ea002c017830d062a195c30486db048a010416081d303ba0aec0d8812500a902be1d583911aa9015613a833306ee04441fb8417015e02fc0a18377066602cc02a4041805e195c186831500820b1c122800b06660ddc13a80f30a061b6c2bd85770b5a044420b844115d503ce28185f50a8502ce0a289a506e60bca020c00b005e0c34122827506660ddc0208e63061a002c18a824501e603c415e85030cae1b6c05981f10386082c3028371199a04740808373027a1c1457b40b380460b74302837106e60542020c24506ee00bc18a800b061a1bc467a8275057a140c199864d0cae18245f98013028a015431380410c0615ec2bc85770b5a))) (q (q (ReplayFast.packedGroup 6 0x1df43478ed3001a00a434d804b06c211cc03580ca8053003401284610591003601a8025177e00bc014802d0c661df476987850d061a3c3bf87550dea0034112800b006e012c0f381cb06c20c0423980cb00ca0a243208519026e14dc1198271101a0c940d783ee806f00a40128bbf005e00b4319877d1da6003429d80450196079c18084731836045a01ac025177e00bc014802d001a089400580350592032c20e86330f0a1a3c25784ad03ce072c1b0830108e6019403887bb0a322eb409b823304e20c9414983ee806b00940178029005a003429d8045177e18cc3be8ed303ce032c1808473095a12bc60d892c805b003434d8058801b00a4005802f0d36003401680f903ce0d8418084730b1e090c13685b110c23742016c6f1004a0034316846d0b0a0094006869b0052002c00a802f0c0e0d8423983310c6e01243bf87850efa0c5c06587550d1e3b4c15185990a6e1a7432e8f4b03ca0edc25a8319007a126c2f98808804b0054378887706610036378869b00520054017800d004a18ac086825d0661003665a800b005a00342c28cc709fe00fc102812b027d003634d8029002a00bc01a8cb50de21a6c0148015005e003401ac025021a3c1465240258c5a2efc01a8acd01d2343406080250b2215a2006c6071a9217dc2ff85f10106003401f820905f6103c1d94035977e18c43c2868303ce0c04065847318e2010420585c5191100a601480150c5a00dc01a847e806f1bc401b86f118160054014806f006b18b42368877006901be33681a109de13ac1fc8417017e2f4449f81fe80cb0d8418086c901950066151830b065e1a5404f8018806f172421780c50c4900a601b8279006e1a6c005802900fa3dac042802f01f2396c71d8da11b9a08ac43040298de200dc014866d034201941a2802f0c0e34bc0cb4065869e195c29340298de21a6c01481a11e2201f40ad8037068e3dac0428015005e01bc262806480df01dc29181131e0900a6788807d0d3601bc32b802880df00dc336860700de192c0cb402980520cc203ec69b002a0a8c1978695043a027c00e849f0a021494328812703561b3a01bc0151bde1bc4336869b002a002c01b86570b0a162433880f901020d547b58beb0b62021a03bc62b1b0a043c12e40378a4e19b401b858900ed00de005802d093e1a6c00a802f113600dc32b8081044208a4338807c81030cbc25b4037806e0cc203ec8611b9900de605869b1136002c016849f002a181c01b85b106160884040803f00fa021e6a188611b9e0104065407d834201f2040cf11093e0de41f183631d3501f60ff893f027500a6014852080ef0c4c1288d3d06a901c660f8c35132d01be01b8330802b005460586f106021a6c00a802f01960d842c8879b16261e1425a86831885019e00581ca80c30fec200841880a71d4c3664045837a011412740498cd2196201ec9f30efa3b4c19883610ffe11ca01bc66d0cb100be34d80008053056c1b440238046258c21189648047107c20e8974803f02140f685d480371d94000400b80521384005401398f602146238087040600440fa400b816a002c46a80288017004c0ef801b098e007c3cc8657004614942f8829b00160cc41b4833501160b8a011c01303be006c26384070f32193414d8609004603c40248083093e17cc1f1802e8047004c0ef801b080e012414d84c7001603dc0688cc11ad5007e12280128037004c0ef800b002b1a6c00240138036004c00a80290c5207cc44240138052006c00f801305360c3426381d31a6a139406386f1004600ce20880e0804719a427384cb0b6e0bec2e9401f8052008c009801f038a04943788877004e00cc01ac47702e100ce1b08605022211ca011c00b0052009c009801f038a2efc09780e5159a030468587a10e8611cc23b8ed30b323094019401f802600a4013829b003618b40058609080e053c32b86530c9a33ec00f862b006a07bc029812505b6003401d820900c211fc1c68107006d007e0098029004e00f401183770052101c009801f076e3894033809100760e4a033c029080e002c009801f076e38941bb8335072604d4782406195820adc33d831d0cf60d84614813880a71c5c6318770807b06a45df803d06c1008e23b80b8803f0d843028473102e032a00cc0530605004e0148013003e008c00c80270c5a059a011c1dd03a6190c14d800b0c1218ac11b82e505c2142408781810785007e0098029003207740e98643004e0a6c3168609003e13940b38199046d007e00d801303a6077403881f9032100660148019001620440118181003e089c19a40198026006416080b300350066014801303ba074c00d857f0536002c69a8f370ca600642d4806700e201bc03b8061013201f477e80aa80fb0a5404d407780ee0ec2037c1dd001601bc19a88a5029101c60aa837f08d2038a033c01303f2093200cc0291e6e194c00981dd003615fc00c8067013a15dc2f882a680cf006c01480131a6a3cdc329857f046a1742010c36f06e6255a00cc1f70ba1004e01480190042053c329829b098e101c00d800b17e6004c10d806700fa15fc19a84cf021e03dc006807080fb15fc2ba83cd06bd019e19a84cf01161c0c3784019804200a42638407003615fc0058bf30026086c1bd8019001e00ec1d880af0aee0cd403340198052101c01080f701a2) (ReplayFast.packedGroup 6 0x3eac0bb81751bce03646fd402b8cda1a2c197833b20f215ec015803903f607e4018803f19f6012a01fcbb71b26383c727803f1cc2379c7148253009e05dc0f4402b865e19b4345857b20f207bc18c84d7005600c402b8f1f009500ae19d828503ee2edc7078d511bce048c71480a7005605dc0cd4057976e082409181c51036201c02e404d803e01040d1809b1e6a0d1c0a0840f00c2174a020c87d003e3cd402082850281010642984b7013601840a0840f060d00fe1f085b51cf60fcc74840379c7e0cbc19d82cd068e397c12a81eb1eb21bbc01b8039036a1b3201bce3f1cbe09546a781ff015209cc112872f1036351200fcf3502420cec166805700723644026832f177a383405080370a5218a40f9801d1c7e00fc11282791cbe095400f403f86760b3410d8e4d03663d6437786bd1cbe07f47138e8b0456009c01f403782422ef403f866b050a0d5c3488031008200dc05f80de809b048401c8d9110fa01fc2dc82851cbe01ec0518ef1009a013c6f240579e6a04841bb8392809b397c19d82cd1cd201ec12b8f0309a609dc74486eb011e39e40c3870d0d460fc41958e7f0e9a3a346b48e4c8097026c20780d509d9012662f832f06160364124404594c20a14184866b1c360e041fd824b0b6d010e0218c188033112c315801880830a143358d39085100fe4f1886d031e23da01bc57f0136124462e81c08063194432b8354805b036465040298bfa18043c640219206241425e8c8b173e1634622890a803f3584139401d803a0a940f78d308027002c2ac8009038a13e40e54009807e002c37880cb005a00a400f802700260054306879b0efe1df43aa8ed30396079c1b08d6709f200f40e4800905d60084257880d00620c042c88c91198a19045eb8561030e0fb4580403199ee062a010c4f50f361dfc3a2802080131e6c3c486a10efe1c1c37a860d001224b41ae894e805b00a400f80270026072c0f38d67007a160c0168031019500b6151802c80631e6c3c486a10efe1c1c37a8031001312bc0048aae80631e6c3be8ed30c1a24b44a78291187e011421c863e805b093c0de8389075a0104007815d02be132c1e481308053002c01484ad0962007c01381cb0196359c3cd803d0efe1d140168d0506c100b63cd87850d060c3c2ae8343075a0c0401b82670cc100a60e58029003e004c01381e71ace12c42568361019624bc3e087c50c1a310418e805704222f2476c868102f6164407f40298396007c013802909f2072401682250aba12c42568030808b310418e86728063032c49787c10f8a1834620831d00ae1a04129821517923b64056867907ea05ec7f6402d808a007a014c01303cd007e378801f006200a42aa895d095e2cf2014c0130062019c01485290602040c0f386130c661df43c48ed30dfa1a840168035901e12bc3de4031802a12fc014800b002612c425685290602040c0f381cb0f8a184c319877d0f123b4c37e86a1005b032c63c828f1a261034511832107d23c4c2cb818515e60bb2014c00b0196135c00980150c5a00a45ae80308053004c00a82f70c1a1e6c3be8789096212b437e86a10052110c4a3892109f20c841768bc5081a288c0e680ad019100a63cd87850d061a241ed8c710601007e2ac8013000a01341a1801f0052002c01a8a168053002c02581ca803f007c00980050686002c0168d670051007e0098005068615fc33480150092169c00f8d9307be0ddc73a404980161e6c3bf87450092016c221404d8196004c002857f0cd201340a98ed90b1a3b3c3cd87890d421dfc38386f50016072c61e89bf11d200244d9404d8f361df4769877f0e0e1d1400980050afe12c4256804d13f2177c29c820b05e224ba009c0130de1011601380448027004c01fc0150c09004e01f8013004e34dc336804504f2084c18c8def00f2032a022c0450395012e61e803c80931e6c3bf8745187a12c402d88f2807f005430280130092009c022803e80930a1433685870f2209fc189821301ce074419783bf044612442078698807f004c69b81ca802700fc00a84bf002a004c17e80670c0a01166b3803d90a20412009c015007a004c302800b039613e40e481cd02060d84309828f09ea18cc5e283310e2a1dfc3c2877d090a1d543b986830dfa08fc066835b05ae18ec39681b90b22032a009c0150c0a00f40338d670016004c08186130c662f143bf878510c21c1c341831304f220d41d6820b02362c2c065403d807e0c02009c03d00260bf43168045066100f600982fd001600fc64f86310efe1bd4024803d002a1814180868901960ad421f83db1151012600a8605007e002c64f86310efe1bd418080cb039611cc081843f0d12337c0e383db129d00f642b887b1e46223a009c00b002a004c23b86050196072c61e8104802700f40d08c9f0c621dfc3a280150c0a0ddc71480131c1e39d46c981730a260082022c46d099203f469380f2807f0cc43368285007e1efc00080338066030a01fc645007e161c17e8a7b0bca34b4456825d0992349c07e403f850a00f404683390d6d00f6005801501961814306803d007d010605b806c807f21841ec8bc5039500f661e81ca8043145c1b88021129d00de4b6896f12d6086441a40359ace273a016c4b1122100a625689d8802b0054530800c804b0f8c3ce400d804a00bc5df86330f0a)) (q (ReplayFast.packedGroup 6 0x7c00380cb0006001425780010c1a004c004801511ce00ec48a400980ce0014257801300020054008810a800f004c00783008007004c065800f00ce009c01781c50006001c4e289ad0fca2d9c01686d7008e335c1fa8259030a00d2003c003000a019c009802f038a032c30680eb004e003c26b84af129624943eb8b67005a1b5c023866719ae0fd412c826b030a112401940038026032c0028067007a00bc0e28027095e12b448b802912750006000801300ce000c00a81c518f2040a001c0cb00020014009800f059a00240018007095e12b455c87c306761e6c3be8ed30f0a1a0c3068019009a1904659825707ce061c19480b10e261edc01c400980120b3406580050026003c2568007001a26cc3e180010f361e14341812d04da171400c858d191a2b9a006c0010f361df476987850d0618344d887f9154e2aa400c804d0c8232cc134826f0055001e06580010f361dfc37a80070025002606580010f361df4769877f0eaa1bd40028013001e019c32382a3001207140ea81e1057203b42508045002e1b7c1b0800d08e5005e3cd87850d06058c53087d30f721ec409687d8800f00c403340058196004c00281e7002e16040208013002e005400384fd0b02170200bc013002e29840098015038a00043cd877f0dea019c3ee8102802f004c00780d30b62000474840058026003c00b833b000a004c53080d30602008c1928323009600043cd87850d061a3c3bf875506760014166860d0b8a1c3c2e187df13a6275401b84f70a6e1d642b140178026003c00d814d002600540e2860d004e0124258803d002e25ba00dc03f00ce1834007801d06421c2438f8797068231241f481890b1a12d46f182e709d2082c7668015038a075463c804300362b240128ee08027004c302404d8aba164402540438c1a1f740218c788077071400b4003865e0c2c1308002806700ec252803280970004589404180822fa2024cb3d002e272a023c28f06421bda01ac0ad006901164a98b3309622592021c6f30dea3b4c38e85bd0cbd0106677860719c60e44670403f83c20052012c159004900ae1f38187005500de05883e7006d00ae1948093006d00460e2802700561b9c3b580110016079a015cf190f0200ac159403380661aea01dc03319cd00e601980a4806f00cc3a0403593d600ce01a84ad09621f1200fc01f0fb900ae2ee80270c65007678c87810fba00ac31940198aba0072001c003003100964008024805b184c3908321038a00b2018c01f1f8100b60178680802f18cc3bf87850d4a1a0c008c22f05aa1712007c0110b0a1024007849709960e8433482fb035a0e02008c01700221ad200bc02d0b0a19a400b809709a900b62c28669005a17441c084110fb60e1a016c4cd0fb60bea00bccf120b20db2008c5850cd2004427187bf09b5004600b85851896004401687db086900b62c28c4b081e19a42e887bf073100460088352802f005c3348e7d0065005e00b8e7d0c5e0b9a015c1c5005d00a61368720801b1d5c32e400b8faa002c2c08b5080170114530858109fa069c001c64305460c2c1978d4b001600343788261000618ac03a8878801b1374184869518be0cbc79a8d5f005219b4249800d00561a6c00488fd005a143c748402d8cb6143c735402b8d363a3c013850e801b317c1518d4b005219b4005832f005601ec01682df099e00340ce819f07920832016c0290cda193c34a85730546317c6188717092a0f24016819d033d00ae1518d4b18be0cbc0fb82df18620f241da40298d2a0c2c1848d5f0ad6317c197855d069e0d341f5828307fa0cbc17582cd153e33e46798ceb19ba33dc2dd826507ea0cb432d85a28047000476c402183b6005200fc1c5002900760008cc4802f1bc4007c00f00e6161433483810b9e0ffc17d400f8b0a003c008cc5b1926147a007c76509fa161441040078e5e005a001c00d0006181c003805f1e6a0044013801d003e29845df846d1c7e18c407c877d001e3b4c42b811901f630d461c8319096a0b7c73c80d90a6237e424c816b004600846d58ac0803f19b42c28c0b050a0154103401d8022009c79a818280233cd423680f9095636f2006c0031e6a07cc00881f9001a02d2008c0f9000611c400880271b7e3cd401381830cda07cc430800d03ee01243978c7b100d004679a80b4801f36f40be8933187e1132003c5f30051000e003801f0cda000c0ca84ee800f001c00f866d000601041978f350e6619b43458629003a07cc1aa81ff038a078c40d800f008e044c780812902d221743b0884b10be0ab44234003800e07cc020832f003e3cd419d81a3068e000c01c81b517fa018c007815b08da014a001c041003e068c04d8347000e18a400e81f30a523cd419d81ff002208940158c2d01ea047c2368d4f1cbe000c71f402b865e19b406c85d702260374636846d1bf236f401b80bb10e10046197804303c6003c023815b08da1d4c01b400780820cbc00f866d1e6a0b34026868b007e00e40158285050607f45db80631c1e364c008800f0076086c0898dbf098a001c6f3402b807e00ac336868b065e00c41aa804f1146012a027c039176e340c72082011cc2025405f82391d223a1c72788070a5a16fc067867e807f00ac19782cd040e0a141da8bb707c239041028d511c1e014411a80a71c9e01a42f3825b1eb2) (ReplayFast.packedGroup 1 0x6f10b5e02d400980210de2004c00080030016040c0098015038a001403384770ccd000e065801300ce000c3cd877f0dea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24853 : (runProg 6 (evenMask 217) (s24853,get4 s24853 0) p24853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h64 h78 h79 h84 h87 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u100 := (R u36 Z1818 36)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s24853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4392,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5327,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5868 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7368 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4798 u127 127),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1224,Z5486,Z1224,Z1224⟩,⟨Z2261,(R (R Z6312 u28 28) u92 92),Z2261,Z2261⟩,⟨Z3333,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z503,(R (R Z4942 u78 78) u106 106),Z503,Z503⟩,⟨Z1495,(R Z5608 u106 106),Z1495,Z1495⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R u7 Z720 7),(R Z5034 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R Z5767 u106 106) u127 127),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u126 Z2803 126),(R Z6942 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4564 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,(R Z5377 u106 106),Z1074,Z1074⟩,⟨(R u57 Z2091 57),Z6020,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z7518 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4828 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z5514,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6400,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z4961 u78 78),Z550,Z550⟩,⟨Z1560,Z5634,Z1560,Z1560⟩,⟨(R Z2608 u116 116),Z6672,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3619⟩,⟨⟨Z803,(R Z5198 u106 106),Z803,Z803⟩,⟨(R u36 Z1828 36),(R Z5784 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2848,(R (R Z7032 u108 108) u116 116),Z2848,Z2848⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4681,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,Z5423,Z1116,Z1116⟩,⟨(R u46 Z2154 46),Z6092,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z7595 u28 28) u92 92) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4870,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1331,(R Z5543 u106 106),Z1331,Z1331⟩,⟨Z2420,Z6472,Z2420,Z2420⟩,⟨Z3446,(R (R Z7827 u99 99) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4983 u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5716 u102 102) u106 106) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6754 u28 28) u92 92),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3763⟩,⟨⟨(R u65 Z856 65),(R Z5237 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z5812,Z1893,Z1893⟩,⟨Z2897,Z7139,Z2897,Z2897⟩,(R (R Z4081 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4768,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1146 7),(R Z5455 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7695 u28 28) u92 92) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z443,Z4896,Z443,Z443⟩,⟨(R Z1389 u92 92),Z5573,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2472,(R (R Z6538 u28 28) u92 92),Z2472,Z2472⟩,Z3524⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5011 u78 78) u102 102) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5746 u102 102) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6859 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3823⟩,⟨⟨(R u84 Z906 84),(R Z5291 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,(R Z5842 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7234 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4405,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5344,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2033,Z5956,Z2033,Z2033⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7444 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4803 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1228,Z5492,Z1228,Z1228⟩,⟨(R u46 Z2299 46),Z6332,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3341,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z522,(R Z4946 u78 78),Z522,Z522⟩,⟨Z1499,(R Z5613 u106 106),Z1499,Z1499⟩,⟨(R u121 Z2550 121),Z6620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩,⟨⟨Z758,(R Z5039 u78 78),Z758,Z758⟩,⟨Z1777,(R Z5772 u106 106),Z1777,Z1777⟩,⟨(R u126 Z2816 126),(R Z6980 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4588 u106 106) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5381 u106 106) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z6036,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4849 u102 102) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5518,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6416,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3413,(R Z7791 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z557,(R (R Z4965 u78 78) u127 127),Z557,Z557⟩,⟨Z1574,(R Z5642 u127 127),Z1574,Z1574⟩,⟨Z2613,Z6688,Z2613,Z2613⟩,Z3645⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z5216,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u36 Z1832 36),(R (R Z5788 u106 106) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2854,(R Z7064 u108 108),Z2854,Z2854⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4736 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z5427,Z1124,Z1124⟩,⟨Z2196,Z6112,Z2196,Z2196⟩,⟨(R u126 Z3195 126),(R Z7641 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R Z5548 u106 106),Z1339,Z1339⟩,⟨Z2428,(R Z6488 u116 116),Z2428,Z2428⟩,⟨Z3472,(R (R Z7849 u108 108) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z605,(R Z4987 u78 78),Z605,Z605⟩,⟨Z1641,(R Z5727 u102 102),Z1641,Z1641⟩,⟨Z2667,(R (R Z6840 u28 28) u92 92),Z2667,Z2667⟩,Z3780⟩,⟨⟨Z873,(R Z5246 u127 127),Z873,Z873⟩,⟨Z1911,(R Z5822 u127 127),Z1911,Z1911⟩,⟨Z2914,(R Z7159 u108 108),Z2914,Z2914⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4779,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1186,(R Z5460 u102 102),Z1186,Z1186⟩,⟨Z2249,Z6248,Z2249,Z2249⟩,⟨(R u126 Z3304 126),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z454,(R (R Z4926 u78 78) u102 102),Z454,Z454⟩,⟨Z1393,Z5578,Z1393,Z1393⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6548 u28 28) u92 92),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3534⟩,⟨⟨Z657,(R (R Z5015 u78 78) u106 106),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5755 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2751,(R Z6874 u108 108),Z2751,Z2751⟩,Z3827⟩,⟨⟨(R Z940 u20 20),(R Z5302 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),Z5854,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7259,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4516 u102 102) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R Z5367 u102 102),Z1038,Z1038⟩,⟨Z2076,Z5980,Z2076,Z2076⟩,⟨(R u57 Z3021 57),Z7453,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4809,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R Z5498 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6356,Z2310,Z2310⟩,⟨Z3355,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4951 u78 78) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u126 Z1539 126),Z5621,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2564,(R (R Z6640 u99 99) u108 108),Z2564,Z2564⟩,Z3609⟩,⟨⟨Z774,(R Z5043 u78 78),Z774,Z774⟩,⟨(R u36 Z1820 36),(R Z5776 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2827,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2827,Z2827⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4624,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5401,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7536,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4861 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R Z5534 u102 102),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6436 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3425,(R (R Z7799 u99 99) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z569 u28 28),(R Z4971 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5708 u102 102) u106 106),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2629,(R Z6700 u108 108),Z2629,Z2629⟩,Z3708⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),(R Z5795 u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7091 u108 108),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4742 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R Z5433 u106 106),Z1128,Z1128⟩,⟨(R (R Z2236 u99 99) u108 108),Z6176,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3201 126),Z7652,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),Z5560,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6508 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3500⟩,⟨⟨Z620,(R (R Z5003 u78 78) u102 102),Z620,Z620⟩,⟨Z1656,(R Z5736 u102 102),Z1656,Z1656⟩,⟨(R u36 Z2672 36),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3789⟩,⟨⟨(R u84 Z891 84),(R Z5268 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1921 u102 102),(R Z5831 u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2926 u116 116),(R Z7172 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4785,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R Z5466 u106 106),Z1202,Z1202⟩,⟨(R u36 Z2253 36),(R Z6268 u99 99),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3318,(R (R Z7742 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z469,(R Z4931 u78 78),Z469,Z469⟩,⟨(R (R Z1469 u30 30) u61 61),Z5584,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u46 Z665 46),(R (R Z5019 u78 78) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u36 Z1724 36),(R Z5759 u106 106),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2761,Z6895,Z2761,Z2761⟩,Z3833⟩,⟨⟨(R u84 Z947 84),(R Z5306 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),(R Z5859 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4539 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R Z5373 u106 106),Z1058,Z1058⟩,⟨(R Z2080 u102 102),Z5996,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3031 57),(R Z7468 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4817,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R Z5508 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2344 u110 110),(R Z6376 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,(R Z7774 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4956 u78 78) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1553,Z5628,Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),Z6656,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3613⟩,⟨⟨Z780,(R Z5048 u78 78),Z780,Z780⟩,⟨(R u36 Z1824 36),(R Z5780 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2836,(R Z7005 u108 108),Z2836,Z2836⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4646 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z5418,Z1107,Z1107⟩,⟨(R u46 Z2143 46),Z6068,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7561 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4865 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5538 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,⟨Z3437,(R (R Z7813 u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z583,(R (R Z4978 u78 78) u127 127),Z583,Z583⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5712 u102 102) u106 106),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2652,Z6725,Z2652,Z2652⟩,Z3753⟩,⟨⟨(R u65 Z849 65),Z5228,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z5805,Z1874,Z1874⟩,⟨Z2878,(R (R (R Z7130 u28 28) u92 92) u99 99),Z2878,Z2878⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4747 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5439,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6200,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7682 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4890,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),Z5564,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2455 46),(R Z6528 u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3517⟩,⟨⟨Z644,(R (R Z5007 u78 78) u102 102),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5741 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2680 36),Z6851,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3806⟩,⟨⟨(R u84 Z901 84),(R (R Z5276 u106 106) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R Z5837 u127 127),Z1928,Z1928⟩,⟨(R Z2930 u116 116),Z7193,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨Z269,Z4793,Z269,Z269⟩,⟨(R u84 Z1219 84),(R (R Z5472 u106 106) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u36 Z2257 36),(R Z6288 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3322,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4937 u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1476,(R Z5600 u102 102),Z1476,Z1476⟩,⟨(R u57 Z2521 57),(R (R Z6566 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3568⟩,⟨⟨(R u7 Z713 7),(R Z5025 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5763 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2769,Z6926,Z2769,Z2769⟩,Z3841⟩,⟨⟨(R u84 Z999 84),(R Z5311 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2012 71),Z5863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4397,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5330 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2024 u99 99),Z5869,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2964 121),(R Z7377 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4799,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1225 84),(R Z5487 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2262 36),Z6316,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3335,(R (R Z7758 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z514,(R Z4943 u78 78),Z514,Z514⟩,⟨Z1496,(R Z5609 u106 106),Z1496,Z1496⟩,⟨(R u121 Z2544 121),Z6592,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩,⟨⟨(R u7 Z722 7),(R (R Z5035 u78 78) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1768 36),(R Z5768 u106 106),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u126 Z2807 126),(R Z6955 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4565 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u87 87),(R Z5378 u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u57 Z2095 57),(R Z6024 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z7520 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4829,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5515,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6404,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3386,(R Z7783 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z4962 u78 78),Z551,Z551⟩,⟨Z1562,Z5636,Z1562,Z1562⟩,⟨(R Z2610 u116 116),(R Z6676 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3620⟩,⟨⟨Z804,Z5208,Z804,Z804⟩,⟨(R u36 Z1829 36),(R (R Z5785 u106 106) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2849,(R (R Z7043 u28 28) u92 92),Z2849,Z2849⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z5424,Z1118,Z1118⟩,⟨(R Z2160 u58 58),(R Z6096 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7597,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4871,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1336 u92 92),(R Z5545 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2423,Z6476,Z2423,Z2423⟩,⟨Z3469,(R (R (R Z7828 u99 99) u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4984 u78 78),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5717 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6758,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3775⟩,⟨⟨Z859,Z5241,Z859,Z859⟩,⟨Z1897,(R Z5815 u127 127),Z1897,Z1897⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7141 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4082 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4774 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1148 7),(R Z5456 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,Z6232,Z2246,Z2246⟩,⟨(R u126 Z3301 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z446,Z4901,Z446,Z446⟩,⟨(R Z1390 u92 92),Z5574,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2489,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2489,Z2489⟩,Z3527⟩,⟨⟨Z653,(R (R Z5012 u78 78) u106 106),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5750 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6864 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3824⟩,⟨⟨Z915,Z5296,Z915,Z915⟩,⟨(R u7 Z1981 7),(R Z5849 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7251 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4457,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5346,Z1023,Z1023⟩,⟨(R u36 Z2042 36),Z5968,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3018,(R (R Z7447 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),Z4804,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u87 87),Z5495,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u46 Z2300 46),Z6340,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3351,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z523,(R Z4947 u78 78),Z523,Z523⟩,⟨(R u126 Z1530 126),(R Z5615 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2551 121),Z6628,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩,⟨⟨Z764,(R Z5040 u78 78),Z764,Z764⟩,⟨Z1782,(R (R Z5773 u106 106) u127 127),Z1782,Z1782⟩,⟨(R Z2821 u102 102),(R Z6988 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨Z2105,Z6040,Z2105,Z2105⟩,⟨(R u121 Z3060 121),Z7531,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4851 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z5519,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6424 u99 99),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3417,(R (R Z7792 u108 108) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z559,(R Z4966 u78 78),Z559,Z559⟩,⟨Z1578,(R Z5646 u127 127),Z1578,Z1578⟩,⟨Z2619,(R Z6692 u108 108),Z2619,Z2619⟩,Z3663⟩,⟨⟨(R Z809 u79 79),Z5218,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u36 Z1833 36),Z5790,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2857,(R (R Z7072 u28 28) u92 92),Z2857,Z2857⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4737 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z5429,Z1125,Z1125⟩,⟨Z2207,Z6152,Z2207,Z2207⟩,⟨(R u126 Z3197 126),(R (R Z7646 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4875 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u92 92),(R (R Z5550 u106 106) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2429,Z6492,Z2429,Z2429⟩,⟨Z3488,(R (R Z7851 u108 108) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z609,(R Z4988 u78 78),Z609,Z609⟩,⟨(R Z1653 u92 92),(R Z5729 u102 102),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2668,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2668,Z2668⟩,Z3783⟩,⟨⟨Z882,(R (R Z5258 u102 102) u106 106),Z882,Z882⟩,⟨Z1914,(R Z5827 u127 127),Z1914,Z1914⟩,⟨Z2920,(R Z7163 u108 108),Z2920,Z2920⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4781,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1196,(R Z5462 u102 102),Z1196,Z1196⟩,⟨(R u36 Z2250 36),Z6252,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u126 Z3305 126),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z456,(R (R Z4927 u78 78) u106 106),Z456,Z456⟩,⟨Z1447,(R Z5580 u127 127),Z1447,Z1447⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6550 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3545⟩,⟨⟨(R u46 Z659 46),(R (R Z5016 u78 78) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1706 u99 99),(R Z5756 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2755,(R Z6876 u116 116),Z2755,Z2755⟩,Z3828⟩,⟨⟨(R Z942 u20 20),Z5303,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z7261 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4524 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5368 u102 102),Z1044,Z1044⟩,⟨(R (R Z2077 u100 100) u102 102),Z5984,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),Z7455,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4812 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),Z5499,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z6360,Z2336,Z2336⟩,⟨Z3357,(R Z7769 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z541 u79 79),(R Z4952 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1541 126),Z5623,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2570,(R Z6644 u99 99),Z2570,Z2570⟩,Z3610⟩,⟨⟨Z775,(R Z5044 u78 78),Z775,Z775⟩,⟨(R u36 Z1821 36),(R Z5777 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2830,(R (R (R Z6999 u28 28) u92 92) u116 116),Z2830,Z2830⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4630,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5405,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7537 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4862 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5535 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2370 46),Z6440,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3427,(R (R Z7801 u99 99) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z573,(R Z4972 u78 78),Z573,Z573⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5709 u102 102) u106 106),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2632,(R Z6704 u116 116),Z2632,Z2632⟩,Z3716⟩,⟨⟨(R u1 Z823 1),(R Z5224 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1837 36),Z5798,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7103 u108 108),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R Z4058 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4743 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5435,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6188,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3203 126),(R Z7656 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z5561,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6512,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3501⟩,⟨⟨Z621,(R (R Z5004 u78 78) u102 102),Z621,Z621⟩,⟨(R Z1657 u92 92),(R (R Z5737 u102 102) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u36 Z2674 36),Z6848,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3801⟩,⟨⟨(R u84 Z892 84),(R Z5272 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1923,Z5832,Z1923,Z1923⟩,⟨(R Z2927 u116 116),Z7173,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4789 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5467 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2254,Z6272,Z2254,Z2254⟩,⟨Z3319,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z480,(R Z4932 u78 78),Z480,Z480⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5585 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z6558 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3563⟩,⟨⟨(R u46 Z667 46),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u36 Z1726 36),(R (R Z5760 u106 106) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2764,(R Z6897 u108 108),Z2764,Z2764⟩,Z3835⟩,⟨⟨(R u84 Z952 84),Z5307,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1996 7),Z5860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z7303 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4543 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u87 87),(R Z5374 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6004 u99 99),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3032 57),(R Z7477 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4818,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u121 Z1265 121),(R Z5510 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2345 u110 110),Z6380,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3378,(R Z7776 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z546,(R Z4957 u78 78),Z546,Z546⟩,⟨Z1554,Z5629,Z1554,Z1554⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6660 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3614⟩,⟨⟨Z783,(R (R Z5053 u78 78) u127 127),Z783,Z783⟩,⟨(R u36 Z1825 36),(R Z5781 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2837,(R Z7007 u116 116),Z2837,Z2837⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4648 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R Z5420 u102 102),Z1108,Z1108⟩,⟨(R u46 Z2147 46),(R Z6076 u99 99),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7562 u108 108) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4866 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1319,(R Z5539 u102 102),Z1319,Z1319⟩,⟨Z2407,(R (R Z6456 u28 28) u92 92),Z2407,Z2407⟩,⟨Z3441,(R Z7817 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4980 u78 78) u102 102),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1606,(R (R Z5713 u102 102) u106 106),Z1606,Z1606⟩,⟨Z2657,(R (R Z6738 u28 28) u92 92),Z2657,Z2657⟩,Z3754⟩,⟨⟨(R u65 Z851 65),Z5230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z5806 u127 127),Z1879,Z1879⟩,⟨Z2884,(R (R Z7131 u28 28) u92 92),Z2884,Z2884⟩,(R (R Z4077 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4748 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),Z5441,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u99 99),(R Z6208 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3231,(R (R Z7683 u108 108) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),Z4891,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5565 u127 127),Z1384,Z1384⟩,⟨(R u46 Z2458 46),Z6532,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3519⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5008 u78 78) u102 102),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u1 Z1668 1),(R (R Z5742 u102 102) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u36 Z2683 36),(R Z6852 u108 108),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3809⟩,⟨⟨(R u84 Z903 84),Z5280,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z1935 46),Z5839,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2939 57),Z7206,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4200⟩⟩,⟨⟨⟨Z270,Z4794,Z270,Z270⟩,⟨(R u84 Z1220 84),Z5473,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2258,Z6300,Z2258,Z2258⟩,⟨Z3323,(R (R (R (R Z7752 u28 28) u92 92) u99 99) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4938 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,(R Z5601 u102 102),Z1479,Z1479⟩,⟨(R u121 Z2535 121),(R (R Z6568 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3570⟩,⟨⟨(R u7 Z714 7),(R Z5027 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5764 u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2770,(R Z6928 u108 108),Z2770,Z2770⟩,Z3854⟩,⟨⟨(R u84 Z1002 84),Z5314,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),Z5864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4377 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4399,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5334,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2030,(R Z5871 u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7386 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4800,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u84 Z1226 84),Z5488,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,(R Z6324 u99 99),Z2295,Z2295⟩,⟨Z3337,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z515,(R Z4944 u78 78),Z515,Z515⟩,⟨Z1497,(R Z5610 u106 106),Z1497,Z1497⟩,⟨(R u121 Z2547 121),(R Z6596 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R Z5036 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1771 36),(R Z5769 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2809 126),(R Z6957 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3862⟩⟩,⟨⟨⟨Z35,(R Z4567 u106 106),Z35,Z35⟩,⟨Z1076,(R Z5379 u106 106),Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z6028,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),(R (R Z7525 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4836,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5516,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6408,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3388,(R Z7785 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z553,(R Z4963 u78 78),Z553,Z553⟩,⟨Z1563,Z5639,Z1563,Z1563⟩,⟨Z2611,Z6680,Z2611,Z2611⟩,Z3627⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z5209,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u36 Z1830 36),(R Z5786 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2850,(R Z7049 u108 108),Z2850,Z2850⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4734 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z5425,Z1119,Z1119⟩,⟨Z2189,Z6100,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7628 u108 108) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4872,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1337 u92 92),(R Z5546 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2425,(R Z6480 u108 108),Z2425,Z2425⟩,⟨Z3470,(R Z7843 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4985 u78 78),Z599,Z599⟩,⟨Z1634,(R Z5725 u102 102),Z1634,Z1634⟩,⟨(R (R Z2664 u99 99) u116 116),Z6773,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3776⟩,⟨⟨Z864,Z5244,Z864,Z864⟩,⟨Z1908,Z5819,Z1908,Z1908⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7148 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4775,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5458 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2247 36),Z6236,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 Z3302 126),(R (R Z7735 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z452,(R Z4921 u78 78),Z452,Z452⟩,⟨(R Z1391 u92 92),(R Z5576 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2500,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2500,Z2500⟩,Z3528⟩,⟨⟨Z654,(R (R Z5013 u78 78) u106 106),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5753 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6865 u99 99) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3825⟩,⟨⟨Z917,Z5299,Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z5851 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4513 u102 102) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R (R Z5363 u102 102) u106 106),Z1030,Z1030⟩,⟨(R u36 Z2048 36),Z5972,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3019 57),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4807,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,Z5496,Z1235,Z1235⟩,⟨(R u46 Z2302 46),Z6348,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3352,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z529,(R Z4949 u78 78),Z529,Z529⟩,⟨(R u126 Z1533 126),(R (R Z5616 u106 106) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2556,(R Z6632 u99 99),Z2556,Z2556⟩,Z3606⟩,⟨⟨Z770,(R (R Z5041 u78 78) u127 127),Z770,Z770⟩,⟨Z1791,(R Z5774 u106 106),Z1791,Z1791⟩,⟨Z2825,(R Z6990 u116 116),Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4604,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5395,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6044,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z7532 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4859 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1282,(R Z5520 u127 127),Z1282,Z1282⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6428,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3422,(R Z7793 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z561,(R (R Z4968 u78 78) u102 102),Z561,Z561⟩,⟨Z1579,(R Z5649 u127 127),Z1579,Z1579⟩,⟨Z2620,(R (R Z6694 u108 108) u116 116),Z2620,Z2620⟩,Z3665⟩,⟨⟨Z811,Z5219,Z811,Z811⟩,⟨(R u36 Z1834 36),Z5792,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2863,Z7076,Z2863,Z2863⟩,Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4740 u78 78) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R Z5430 u127 127),Z1126,Z1126⟩,⟨Z2212,Z6168,Z2212,Z2212⟩,⟨(R u126 Z3199 126),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4882 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,Z5551,Z1341,Z1341⟩,⟨Z2432,(R (R Z6496 u28 28) u92 92),Z2432,Z2432⟩,Z3489⟩,⟨⟨Z611,(R (R Z4990 u78 78) u127 127),Z611,Z611⟩,⟨(R Z1654 u92 92),(R (R Z5731 u102 102) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u36 Z2669 36),(R (R Z6842 u28 28) u92 92),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3784⟩,⟨⟨Z884,(R Z5260 u102 102),Z884,Z884⟩,⟨(R Z1919 u102 102),Z5828,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2924,(R (R Z7168 u108 108) u116 116),Z2924,Z2924⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4782,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R (R Z5463 u102 102) u127 127),Z1197,Z1197⟩,⟨(R u36 Z2251 36),(R (R Z6256 u28 28) u92 92),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u126 Z3306 126),(R (R Z7740 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z459,(R Z4928 u78 78),Z459,Z459⟩,⟨Z1461,Z5581,Z1461,Z1461⟩,⟨(R Z2504 u110 110),(R (R Z6552 u28 28) u92 92),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3546⟩,⟨⟨(R u46 Z661 46),(R (R Z5017 u78 78) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1717,(R Z5757 u106 106),Z1717,Z1717⟩,⟨Z2757,(R (R Z6879 u108 108) u116 116),Z2757,Z2757⟩,Z3829⟩,⟨⟨Z943,Z5304,Z943,Z943⟩,⟨(R u7 Z1992 7),Z5857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z7279 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4529 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5369 u102 102),Z1046,Z1046⟩,⟨(R (R Z2078 u100 100) u102 102),Z5988,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3029 57),(R Z7457 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4813,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5502 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2339,(R (R Z6364 u28 28) u92 92),Z2339,Z2339⟩,⟨Z3372,Z7771,Z3372,Z3372⟩⟩,⟨⟨Z543,(R Z4953 u78 78),Z543,Z543⟩,⟨(R u126 Z1544 126),Z5626,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2576,(R (R Z6648 u99 99) u116 116),Z2576,Z2576⟩,Z3611⟩,⟨⟨Z777,(R (R Z5046 u78 78) u127 127),Z777,Z777⟩,⟨(R u36 Z1822 36),(R (R Z5778 u106 106) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2831,Z7001,Z2831,Z2831⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5407 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7546 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4863 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5536 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6444 u116 116),Z2401,Z2401⟩,⟨Z3428,(R Z7808 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z574,(R Z4973 u78 78),Z574,Z574⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5710 u102 102) u106 106),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2634,Z6708,Z2634,Z2634⟩,Z3722⟩,⟨⟨(R u1 Z825 1),(R Z5225 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1838 36),Z5799,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7114 u108 108),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4745 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5437,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2238 u108 108),Z6192,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3206 126),Z7659,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4887,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5562,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6516,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3503⟩,⟨⟨Z623,(R (R Z5005 u78 78) u102 102),Z623,Z623⟩,⟨(R Z1658 u92 92),(R Z5738 u102 102),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2677,(R Z6849 u99 99),Z2677,Z2677⟩,Z3803⟩,⟨⟨(R u84 Z894 84),(R Z5273 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,(R Z5834 u127 127),Z1925,Z1925⟩,⟨Z2928,Z7179,Z2928,Z2928⟩,(R Z4107 u78 78)⟩⟩,⟨⟨⟨Z247,Z4790,Z247,Z247⟩,⟨(R Z1205 u20 20),(R Z5469 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,Z6276,Z2255,Z2255⟩,⟨Z3320,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z487 u78 78),(R Z4933 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5586 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R (R Z6560 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩,⟨⟨(R u7 Z707 7),(R Z5021 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5761 u106 106),Z1729,Z1729⟩,⟨Z2766,Z6911,Z2766,Z2766⟩,Z3837⟩,⟨⟨(R Z969 u87 87),(R Z5309 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1997 7),(R Z5861 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4544 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u87 87),(R Z5375 u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2086 57),Z6008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7508 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4820,Z334,Z334⟩,⟨(R u121 Z1268 121),(R Z5511 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2346 u110 110),Z6384,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3382,(R Z7777 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4959 u78 78),Z547,Z547⟩,⟨Z1557,(R Z5631 u127 127),Z1557,Z1557⟩,⟨(R (R Z2586 u54 54) u58 58),Z6664,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3615⟩,⟨⟨Z801,(R Z5054 u78 78),Z801,Z801⟩,⟨(R u36 Z1826 36),(R (R Z5782 u106 106) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2839,(R Z7016 u99 99),Z2839,Z2839⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5421 u106 106),Z1110,Z1110⟩,⟨(R u46 Z2149 46),Z6080,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7591 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4867 u106 106) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1320,(R (R Z5541 u102 102) u127 127),Z1320,Z1320⟩,⟨Z2413,Z6460,Z2413,Z2413⟩,⟨Z3443,(R (R Z7823 u99 99) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z4981 u78 78) u106 106),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1614,(R (R Z5714 u102 102) u106 106),Z1614,Z1614⟩,⟨(R (R Z2660 u99 99) u116 116),Z6742,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R Z5234 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5809,Z1885,Z1885⟩,⟨Z2885,(R (R (R Z7133 u28 28) u92 92) u108 108),Z2885,Z2885⟩,(R (R Z4079 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4749 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1143 7),(R Z5442 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2243,Z6212,Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7691 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4892,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z5566,Z1386,Z1386⟩,⟨Z2463,(R (R Z6534 u28 28) u92 92),Z2463,Z2463⟩,Z3521⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5009 u78 78) u102 102),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5744 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,(R Z6856 u99 99),Z2719,Z2719⟩,Z3818⟩,⟨⟨(R u84 Z904 84),Z5283,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,Z5840,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7209,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z271,Z4796,Z271,Z271⟩,⟨(R u84 Z1221 84),(R Z5480 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2259 36),Z6304,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3325,(R (R Z7754 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4939 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1481,(R Z5602 u102 102),Z1481,Z1481⟩,⟨(R u121 Z2538 121),(R Z6576 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩,⟨⟨(R u7 Z716 7),(R Z5031 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5765 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2771,(R (R Z6936 u28 28) u92 92),Z2771,Z2771⟩,Z3858⟩,⟨⟨(R u84 Z1008 84),(R Z5317 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),(R Z5865 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7362,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4404,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5339 u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2032,(R Z5872 u127 127),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7405,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4802 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u84 Z1227 84),Z5490,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2297 46),Z6328,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3339,(R (R (R Z7761 u28 28) u92 92) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z519,(R Z4945 u78 78),Z519,Z519⟩,⟨Z1498,(R Z5611 u106 106),Z1498,Z1498⟩,⟨(R u121 Z2548 121),Z6600,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩,⟨⟨(R u7 Z725 7),(R Z5037 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1773 36),(R Z5770 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2813 126),(R Z6978 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4572 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5380 u106 106),Z1077,Z1077⟩,⟨(R u57 Z2099 57),Z6032,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4837 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5517,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6412 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3412,Z7786,Z3412,Z3412⟩⟩,⟨⟨Z555,(R Z4964 u78 78),Z555,Z555⟩,⟨Z1566,Z5640,Z1566,Z1566⟩,⟨(R Z2612 u116 116),(R Z6684 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3644⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5212 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u36 Z1831 36),(R (R Z5787 u106 106) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2852,(R (R Z7058 u28 28) u92 92),Z2852,Z2852⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4735 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z5426,Z1123,Z1123⟩,⟨Z2194,Z6108,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7639 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z387,Z4873,Z387,Z387⟩,⟨(R Z1338 u92 92),(R Z5547 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2427,Z6484,Z2427,Z2427⟩,⟨Z3471,(R (R Z7844 u108 108) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z602,(R Z4986 u78 78),Z602,Z602⟩,⟨Z1640,(R Z5726 u102 102),Z1640,Z1640⟩,⟨(R Z2665 u99 99),(R (R Z6783 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3778⟩,⟨⟨Z869,Z5245,Z869,Z869⟩,⟨Z1909,Z5820,Z1909,Z1909⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7154 u99 99) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4778,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5459 u102 102),Z1182,Z1182⟩,⟨Z2248,Z6244,Z2248,Z2248⟩,⟨(R u126 Z3303 126),(R (R Z7736 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z453,(R Z4922 u78 78),Z453,Z453⟩,⟨(R Z1392 u92 92),Z5577,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6546 u28 28) u92 92),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3530⟩,⟨⟨(R u46 Z656 46),(R (R Z5014 u78 78) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1703 65),(R Z5754 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2746,(R (R Z6867 u99 99) u116 116),Z2746,Z2746⟩,Z3826⟩,⟨⟨(R Z938 u20 20),Z5300,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5852 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4515 u102 102) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5366 u102 102),Z1032,Z1032⟩,⟨Z2064,Z5976,Z2064,Z2064⟩,⟨(R u57 Z3020 57),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4808,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z5497,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2304 46),Z6352,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3353,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z535,(R Z4950 u78 78),Z535,Z535⟩,⟨(R u126 Z1535 126),Z5619,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,(R Z6636 u99 99),Z2560,Z2560⟩,Z3608⟩,⟨⟨Z771,(R Z5042 u78 78),Z771,Z771⟩,⟨(R u36 Z1819 36),(R Z5775 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2826,(R (R Z6995 u28 28) u92 92),Z2826,Z2826⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4620 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5396 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6048,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3079,Z7533,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z343 7),(R Z4860 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,(R (R Z5532 u102 102) u106 106),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6432,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3424,(R Z7798 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z564,(R (R Z4969 u78 78) u106 106),Z564,Z564⟩,⟨Z1580,(R Z5652 u127 127),Z1580,Z1580⟩,⟨Z2623,(R (R Z6696 u108 108) u116 116),Z2623,Z2623⟩,Z3703⟩,⟨⟨(R u1 Z814 1),(R Z5221 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1835 36),Z5793,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2872 u127 127),(R Z7078 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4741 u78 78) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R Z5432 u102 102),Z1127,Z1127⟩,⟨Z2228,Z6172,Z2228,Z2228⟩,⟨(R u126 Z3200 126),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5559,Z1358,Z1358⟩,⟨Z2438,Z6500,Z2438,Z2438⟩,Z3498⟩,⟨⟨Z615,(R (R (R Z5002 u78 78) u102 102) u106 106),Z615,Z615⟩,⟨(R Z1655 u92 92),(R Z5732 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2671,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2671,Z2671⟩,Z3786⟩,⟨⟨(R Z885 u20 20),(R (R Z5267 u102 102) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1920 u102 102),Z5829,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2925 u116 116),(R Z7169 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4097 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4783 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1198,(R Z5465 u106 106),Z1198,Z1198⟩,⟨Z2252,Z6260,Z2252,Z2252⟩,⟨Z3317,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z462,(R Z4929 u78 78),Z462,Z462⟩,⟨Z1464,(R Z5583 u127 127),Z1464,Z1464⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R (R Z6554 u28 28) u92 92) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3547⟩,⟨⟨Z663,(R (R Z5018 u78 78) u106 106),Z663,Z663⟩,⟨(R u36 Z1723 36),(R Z5758 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2758,(R (R Z6891 u28 28) u92 92),Z2758,Z2758⟩,Z3830⟩,⟨⟨(R u84 Z945 84),Z5305,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1993 7),Z5858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R (R Z7297 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4531 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R (R Z5372 u102 102) u127 127),Z1049,Z1049⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5992 u28 28) u92 92),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3030 57),(R Z7459 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4816 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5505 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),Z6368,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,(R Z7772 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4955 u78 78) u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1547 u78 78),Z5627,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6652 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3612⟩,⟨⟨Z779,(R Z5047 u78 78),Z779,Z779⟩,⟨(R u36 Z1823 36),(R Z5779 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2833,Z7003,Z2833,Z2833⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5411 u127 127),Z1105,Z1105⟩,⟨(R u46 Z2141 46),(R (R Z6064 u28 28) u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7553 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4864 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5537 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,⟨Z3430,(R Z7810 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z577,(R Z4975 u78 78),Z577,Z577⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5711 u102 102) u106 106),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2635,(R Z6712 u116 116),Z2635,Z2635⟩,Z3742⟩,⟨⟨(R u65 Z843 65),Z5227,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7124 u108 108),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R Z4065 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4746 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5438,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z6196 u28 28) u92 92),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3208 126),(R Z7674 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4889,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z5563,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,Z6524,Z2454,Z2454⟩,Z3505⟩,⟨⟨Z625,(R (R Z5006 u78 78) u102 102),Z625,Z625⟩,⟨Z1659,(R Z5740 u102 102),Z1659,Z1659⟩,⟨(R u36 Z2678 36),Z6850,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3805⟩,⟨⟨Z897,(R Z5275 u106 106),Z897,Z897⟩,⟨(R u46 Z1926 46),(R Z5836 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2929 u116 116),(R (R Z7192 u28 28) u92 92),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4109 u78 78)⟩⟩,⟨⟨⟨Z268,Z4791,Z268,Z268⟩,⟨(R Z1207 u20 20),(R Z5471 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2256 36),Z6284,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3321,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4935 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1475,(R (R Z5598 u102 102) u106 106),Z1475,Z1475⟩,⟨(R u57 Z2518 57),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3566⟩,⟨⟨(R u7 Z710 7),(R Z5023 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5762 u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2767,(R (R Z6922 u28 28) u92 92),Z2767,Z2767⟩,Z3839⟩,⟨⟨(R u84 Z997 84),Z5310,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R Z5862 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),(R (R Z7356 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4556 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u87 87),(R Z5376 u106 106),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u57 Z2089 57),Z6012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7510 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4825 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5513,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6392,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3384,(R (R Z7780 u99 99) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4960 u78 78),Z548,Z548⟩,⟨Z1558,Z5632,Z1558,Z1558⟩,⟨(R Z2607 u116 116),(R Z6668 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3616⟩,⟨⟨Z802,(R (R Z5056 u78 78) u127 127),Z802,Z802⟩,⟨(R u36 Z1827 36),(R Z5783 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2840,(R Z7023 u108 108),Z2840,Z2840⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5422,Z1114,Z1114⟩,⟨Z2151,Z6084,Z2151,Z2151⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4869,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R Z5542 u106 106),Z1322,Z1322⟩,⟨Z2418,(R Z6468 u99 99),Z2418,Z2418⟩,⟨Z3445,(R (R Z7825 u99 99) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4982 u78 78),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5715 u102 102) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6744 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3757⟩,⟨⟨(R u65 Z854 65),(R Z5236 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5810 u127 127),Z1888,Z1888⟩,⟨Z2888,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2888,Z2888⟩,(R (R Z4080 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4750 u78 78) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1145 7),(R (R Z5454 u102 102) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2244 36),Z6216,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7693 u28 28) u92 92) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4893 u127 127),Z440,Z440⟩,⟨(R Z1388 u92 92),Z5568,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2467 46),(R (R Z6536 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3522⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5010 u78 78) u102 102),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1680,(R Z5745 u102 102),Z1680,Z1680⟩,⟨Z2735,Z6858,Z2735,Z2735⟩,Z3821⟩,⟨⟨(R u84 Z905 84),Z5287,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u46 Z1942 46),Z5841,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2946 57),(R Z7211 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4213 u106 106)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4797,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1223,Z5483,Z1223,Z1223⟩,⟨(R u36 Z2260 36),Z6308,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3326,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z493,(R (R Z4941 u78 78) u102 102),Z493,Z493⟩,⟨Z1487,(R (R Z5607 u102 102) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩,⟨⟨(R u7 Z719 7),(R Z5032 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5766 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),Z6940,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3859⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5319,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2019 71),Z5866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7366 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24853 ok24853)
