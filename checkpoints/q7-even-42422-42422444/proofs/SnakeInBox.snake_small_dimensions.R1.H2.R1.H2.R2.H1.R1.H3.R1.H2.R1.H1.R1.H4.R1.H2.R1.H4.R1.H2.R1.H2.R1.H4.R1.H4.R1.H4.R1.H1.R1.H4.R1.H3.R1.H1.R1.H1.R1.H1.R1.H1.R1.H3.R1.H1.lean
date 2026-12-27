import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33772 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 8560081973902582349860) (lf 155653)) (node (lf 15637815461) (lf 963856090620674076) (lf 15637815461) (lf 15637815461)) (node (lf 1495239061920104516) (lf 8486529204579442917448) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974899) (lf 6125012661583527231496) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 963882476215304203) (lf 1071978764487606328) (lf 1269899)) (node (lf 12953460881) (lf 12080070708) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 125358956118106) (lf 14430150867) (lf 14430150867)) (node (lf 1040449) (lf 90169349013516) (lf 1040449) (lf 1040449))) (node (node (lf 12013756563) (lf 1026906483658555416) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 7822338321638029361206) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 134700106973204) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 765693304271880212) (lf 3178801) (lf 3178801))) (node (node (lf 121506572181645) (lf 116556688949272) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 1026940568519524410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 138000118251562) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 93468823470106) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 954862082686615563) (lf 999890383050047526) (lf 1204363)) (node (lf 783720904639398026) (lf 7822230229749414133804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132676) (lf 981896877409255500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 7010501413119470108680) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 1008923973335646294) (lf 8781650089261079969866) (lf 95118293049477)) (node (lf 1387139475112869908) (lf 8486457135990288580660) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916693) (lf 1117015861346893920) (lf 14295916693) (lf 14295916693)) (node (lf 3211529) (lf 7010528436916257636364) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 98959939239960) (lf 117110136348821) (lf 117110136348821)) (node (lf 11732696719620923932702) (lf 8265123229802647207990) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 105785658228184424664121374) (lf 1130514567211335702) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 7674728321559367811092) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 125352782102552) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 1032250) (lf 4899512329) (lf 4899512329)) (node (lf 57731273498697) (lf 138002265882680) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424627) (lf 104464611000356) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630814725) (lf 105562444922938) (lf 1044928579018096682) (lf 4630814725)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 882780298319167496) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695889) (lf 1053965467436007520) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 8634112153373526245428) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 16644030584) (lf 15101255893) (lf 15101255893)) (node (lf 3162391) (lf 8191264172823892541452) (lf 3162391) (lf 3162391))) (node (node (lf 117659959222406) (lf 12214255640) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953567408) (lf 900825483422728250) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 1130534358689366042) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 127553416003606) (lf 3408201) (lf 3408201))) (node (node (lf 11611185315) (lf 774704906270769180) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035209) (lf 8265123235300205346880) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630361895557480490) (lf 1130525566220091472) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94567328481304) (lf 13153894456) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 40133852274697) (lf 12886040640) (lf 909831583300042808) (lf 40133852274697)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 125358687682646) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708437736) (lf 8560199052099731406856) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14026940557) (lf 15704342539) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813337) (lf 1053942375476838454) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909905947) (lf 16845471756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227941) (lf 8781343814799604269076) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957988797898440714) (lf 105561572507672) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 55531042086981) (lf 109959619084346) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1130507971080994852) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 936831191234314262) (lf 3424597) (lf 3424597))) (node (node (lf 161635054706722) (lf 10469457948) (lf 161635054706722) (lf 161635054706722)) (node (lf 129207314784459) (lf 12885934144) (lf 129207314784459) (lf 129207314784459)) (node (lf 1067481769849749676) (lf 7231790284410349322248) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 9329164312) (lf 127556905664586) (lf 9329164312) (lf 9329164312))))) (node (node (node (node (lf 286739) (lf 963864884028997643) (lf 1044925280483213348) (lf 286739)) (node (lf 127555161342116) (lf 8486529180390187106332) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301387) (lf 8634112164368642523208) (lf 121510062301387) (lf 121510062301387)) (node (lf 1666396739890462770) (lf 7674539163777948139528) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 24740957921293) (lf 13690830859) (lf 8781532989073698357310) (lf 24740957921293)) (node (lf 3959857203) (lf 8633941016587685855284) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 1035947769519194202) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 107761535320076) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 1116978477548142616) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559197) (lf 8633995060882726027318) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1103496267847827476) (lf 14832804045) (lf 14832804045)) (node (lf 3326257) (lf 7231916391796985692180) (lf 3326257) (lf 3326257))) (node (node (lf 990895282651873420) (lf 1117010363385823256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5839069251) (lf 1117012562409111610) (lf 5839069251) (lf 5839069251)) (node (lf 7449927779) (lf 1130517867088445482) (lf 7449927779) (lf 7449927779)) (node (lf 3539301) (lf 111061009776666) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 8560145025396877279270) (lf 1597587)) (node (lf 1053937981793255562) (lf 7084369473998944649260) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8707854107422429315212) (lf 1026932873683042380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 7010510420318724866056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 14362402902) (lf 8781695136252470034526) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 8043744285419708792884) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 1053967665586847844) (lf 14295802005) (lf 14295802005)) (node (lf 3326217) (lf 792710503989641228) (lf 3326217) (lf 3326217))) (node (node (lf 954862087519248530) (lf 1035926877187244056) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565935550638) (lf 123157516910646) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162959) (lf 16845586458) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 84672461881366) (lf 3506491) (lf 3506491))) (node (node (lf 15235063971) (lf 16643981336) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 7896107289032050409536) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 1130511271360757822) (lf 15638257893) (lf 15638257893)) (node (lf 3252619) (lf 11140530214) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 119856096297018) (lf 7674728333653995716650) (lf 13221568645)) (node (lf 130304007577741) (lf 7822338316140471222316) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 128657088397396) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 1044909887320424456) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 123154631475296) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 1053941277307781172) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950551) (lf 1130493675550572552) (lf 16711950551) (lf 16711950551)) (node (lf 3408153) (lf 82473304375316) (lf 3408153) (lf 3408153))) (node (node (lf 31337759285257) (lf 109955995090968) (lf 31337759285257) (lf 31337759285257)) (node (lf 5033730115) (lf 981890277923356730) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 16845766704) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 738672806019235862) (lf 3293515) (lf 3293515))) (node (node (lf 125906229436579) (lf 9150395794262824747036) (lf 125906229436579) (lf 125906229436579)) (node (lf 50032947060803) (lf 9150593972437638709312) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 1130534363252768862) (lf 129207851638955) (lf 129207851638955)) (node (lf 109960491499544) (lf 15570108472) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1188989885655097348) (lf 954873081494143048) (lf 909834881834975288) (lf 1188989885655097348)) (node (lf 16040452263) (lf 11543756844) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 1035945570495938646) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056413) (lf 8560289124092278980616) (lf 2056413) (lf 2056413))) (node (node (lf 936845489248239752) (lf 16644104312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 66524279136281) (lf 7527136373262611120182) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558297154224275482) (lf 1130500272888872972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 9932570644) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 1026930672914726936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840311491) (lf 1035940071326974010) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 1130534359360454692) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359063) (lf 7231979443291280621590) (lf 3359063) (lf 3359063))) (node (node (lf 12282355879) (lf 8412616103305648078876) (lf 12282355879) (lf 12282355879)) (node (lf 129207314768067) (lf 116561655005256) (lf 129207314768067) (lf 129207314768067)) (node (lf 1648378493627318350) (lf 8781316786604770230280) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 85765799510027) (lf 130855843250256) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1106053) (lf 1035922481624170540) (lf 8781505953182282924068) (lf 1106053)) (node (lf 1400875) (lf 126454307012636) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 9150639012831959007304) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 9127264264) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 1008922874092453972) (lf 8560289153779092930622) (lf 42334217805837)) (node (lf 12148170915) (lf 7822320306140008218676) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1117012562812010586) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 738667308461096972) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 954857684640038936) (lf 46732801122309) (lf 46732801122309)) (node (lf 864795044384964764) (lf 116560447045686) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690034775) (lf 1130488178931875862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 855765297222058004) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 14630469656) (lf 4228112411) (lf 4228112411)) (node (lf 6912925769) (lf 125352782102586) (lf 6912925769) (lf 6912925769)) (node (lf 1108016365787996386) (lf 1130507971886301232) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457387) (lf 8191102050933888303130) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 8560289140584953397286) (lf 872488965)) (node (lf 24741897609229) (lf 819749698637578284) (lf 24741897609229) (lf 24741897609229)) (node (lf 663631) (lf 136353133035596) (lf 663631) (lf 663631)) (node (lf 2007221) (lf 8191102041038283653128) (lf 2007221) (lf 2007221))) (node (node (lf 139275) (lf 1026940571136852058) (lf 139275) (lf 139275)) (node (lf 1098977826827436180) (lf 8265123228703135580212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054867) (lf 128658296356966) (lf 6376054867) (lf 6376054867)) (node (lf 3293453) (lf 909804095509299212) (lf 3293453) (lf 3293453))) (node (node (lf 47832447000599) (lf 100059450884120) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819284142) (lf 126456051843126) (lf 12819284142) (lf 12819284142)) (node (lf 123160269373646) (lf 1130500273828397082) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309887) (lf 91269531746326) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 6715389547731715719196) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 900825487046672448) (lf 14027399365) (lf 14027399365)) (node (lf 16712016101) (lf 1130531062570352702) (lf 16712016101) (lf 16712016101)) (node (lf 3539321) (lf 111062083518506) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074183301) (lf 128652189450298) (lf 855780690384846896) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 116559775957036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 8486484176279750525014) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 7674701293364533772296) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 900819985864540214) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711852233) (lf 137997836550152) (lf 16711852233) (lf 16711852233)) (node (lf 3277083) (lf 7231799298206673846292) (lf 3277083) (lf 3277083))) (node (node (lf 50029859676187) (lf 136347495383064) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235326147) (lf 1116998268757737530) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 16443326538) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 8560036930209727168534) (lf 3490125) (lf 3490125))) (node (node (lf 12148056197) (lf 8412535038512355262492) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 1026926276613275712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 7010393326728413020168) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 117653515730955) (lf 114361960628286) (lf 117653515730955) (lf 117653515730955)))) (node (node (node (lf 13490069641) (lf 1008916276754251848) (lf 1071964470836232248) (lf 13490069641)) (node (lf 1369129474381414416) (lf 8043600170231632674868) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322190992) (lf 1117010363788755030) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941693) (lf 82472767504396) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 1032203) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023577) (lf 8412580088802280210486) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 1130525561656688652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 114359142055956) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 954875276826345496) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 963886874261880890) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 1130507971215212582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 7674728322658879438870) (lf 3359067) (lf 3359067))) (node (node (lf 8486322024707295297670) (lf 8412670146501176623132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 8486466154184659615816) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877774) (lf 675614714654539784) (lf 131407344877774) (lf 131407344877774)) (node (lf 954848888546885643) (lf 765702100364902436) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1597573) (lf 1116987274916986924) (lf 7453250308979743342630) (lf 1597573)) (node (lf 10994736873683535806474) (lf 136349911810076) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301325) (lf 9150539935839179931724) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 14228185172) (lf 8191291225207982391364) (lf 81000834017453136398098442)) (node (lf 819754100241744018) (lf 112162266251316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1531270608053633044) (lf 126458870415456) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 747674507715854348) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 1035922479140667416) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 8412679167994082541622) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 1130500273559961622) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408183) (lf 999880487445397524) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 123153758814232) (lf 6375858207) (lf 6375858207)) (node (lf 1468229559387799618) (lf 15704342586) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1108016365787996326) (lf 1130525564072607792) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309935) (lf 999883785980280858) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 8560081977201117233194) (lf 1409392645)) (node (lf 1351106279510409228) (lf 11543199788) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 117661971955796) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7674611221371986198536) (lf 8121147479) (lf 8121147479))) (node (node (lf 1216014782356914186) (lf 119855828156506) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 34638441930791) (lf 1008905281033994292) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134423) (lf 1117019159881777254) (lf 14430134423) (lf 14430134423)) (node (lf 3260687) (lf 7453340366678639755276) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 963870381587218456) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691421873) (lf 1053942376819408950) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338129) (lf 1130514567479771162) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 107762206408726) (lf 3211591) (lf 3211591))) (node (node (lf 29140078338083) (lf 8264916049926136627228) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495625) (lf 954868682575216704) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 1130517869235929162) (lf 1925227) (lf 1925227)) (node (lf 3383707) (lf 104465416306736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 9329164346) (lf 1071953475719856176) (lf 1122439)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 981902374967394390) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147497) (lf 7674728314962298044424) (lf 8121147497) (lf 8121147497))) (node (node (lf 5435957257) (lf 15436177510) (lf 5435957257) (lf 5435957257)) (node (lf 1107986125593821334) (lf 981884780365168694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136353804878024) (lf 1130525561388253192) (lf 136353804878024) (lf 136353804878024)) (node (lf 3473693) (lf 8781325800401094754324) (lf 3473693) (lf 3473693))) (node (node (lf 50029859659795) (lf 1026926274868150296) (lf 50029859659795) (lf 50029859659795)) (node (lf 1613893) (lf 981894675969933370) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 16846225512) (lf 15504007331) (lf 15504007331)) (node (lf 3293521) (lf 8191120063133374562326) (lf 3293521) (lf 3293521))) (node (node (lf 125905692565637) (lf 918820090991296540) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 128655746220096) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 5534689829625983565832) (lf 15906726061) (lf 15906726061)) (node (lf 123154631229464) (lf 114362363281476) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 221195) (lf 13422362635) (lf 1071967769371164728) (lf 221195)) (node (lf 1369129474381414416) (lf 819754096684089396) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5839167571) (lf 9150593986731289870426) (lf 5839167571) (lf 5839167571)) (node (lf 8523604031) (lf 7231799293808627335180) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161191059) (lf 774704900767711256) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 9150449851752004452406) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 1130494775867523092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 7231862348601457147924) (lf 3309867) (lf 3309867))) (node (node (lf 156132597465100) (lf 1026937269984591896) (lf 156132597465100) (lf 156132597465100)) (node (lf 125907840311429) (lf 116556688949306) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 1130525563401519142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277151) (lf 8560226081394077073430) (lf 3277151) (lf 3277151))) (node (node (lf 11879637129) (lf 954848891365916700) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 7674521149379438624776) (lf 131407076245678) (lf 131407076245678)) (node (lf 981870490002604060) (lf 8560054952304818077732) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 855774093315080228) (lf 286725)) (node (lf 15637717129) (lf 8265123215508996046876) (lf 15637717129) (lf 15637717129)) (node (lf 1495237412451287052) (lf 125357748158536) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 963882479772155980) (lf 1071984262045827128) (lf 1400971)) (node (lf 864788446912544912) (lf 7379562419573154644020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 1026940570264436826) (lf 14698586323) (lf 14698586323)) (node (lf 991329) (lf 93467883945996) (lf 991329) (lf 991329))) (node (node (lf 14161240211) (lf 1035913683047514136) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 7896125297933001785398) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 137998641856532) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 7231889370199221420052) (lf 3211569) (lf 3211569))) (node (node (lf 846763051944411276) (lf 981902372551442456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670170696942895236) (lf 1035947767908483130) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1130507971483648042) (lf 7449944167) (lf 7449944167)) (node (lf 3424613) (lf 10335223834) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 954862086377865268) (lf 1044926379994841126) (lf 1335435)) (node (lf 8633859947400709554314) (lf 98967589650476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 8486529206778466173004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 1008923973604081750) (lf 8781695125257353756746) (lf 112710479093893)) (node (lf 1387137825643986964) (lf 116560312827956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 126459138850916) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 900818886352863256) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732696719620923899934) (lf 8486484158687564480566) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 105785658223678075989245982) (lf 1130517865746268182) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 7674755343157132083220) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 15435874328) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 136347898544186) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755017) (lf 138002668585016) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473779) (lf 111061680865316) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 109960491499578) (lf 1071950177184972842) (lf 9463472261)) (node (lf 97318390243469) (lf 7822320301741961707564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1026937271729553492) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 909801896486043656) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 15033491552) (lf 1433739) (lf 1433739)) (node (lf 93696104730989123407855654) (lf 126455917625396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150857) (lf 1130480481410842632) (lf 14430150857) (lf 14430150857)) (node (lf 3227927) (lf 8560199054298754662412) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 1116992771199516696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953551024) (lf 918839882200645690) (lf 12953551024) (lf 12953551024)) (node (lf 6913040483) (lf 16845668388) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 6125057705276382412822) (lf 3162443) (lf 3162443))) (node (node (lf 12148056227) (lf 8412526031313100505116) (lf 12148056227) (lf 12148056227)) (node (lf 15638012041) (lf 119859653066816) (lf 15638012041) (lf 15638012041)) (node (lf 131407546245347) (lf 1130531063778312272) (lf 131407546245347) (lf 131407546245347)) (node (lf 98965375057944) (lf 13556596792) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1188963496839159812) (lf 1116998270033264704) (lf 999903577189630008) (lf 1188963496839159812)) (node (lf 12819226795) (lf 128654404042796) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 8634112172065223917654) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056427) (lf 8781559980984648679432) (lf 2056427) (lf 2056427))) (node (node (lf 11879456905) (lf 15704612970) (lf 11879456905) (lf 11879456905)) (node (lf 66524279136309) (lf 12214288438) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 90169885884436) (lf 3309861) (lf 3309861))) (node (node (lf 85232590957989897410068490) (lf 918844280247222296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342723) (lf 954875276826345530) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139264581) (lf 1130514568150859812) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473749) (lf 999881586957025302) (lf 3473749) (lf 3473749))) (node (node (lf 161635054829607) (lf 85770363158556) (lf 161635054829607) (lf 161635054829607)) (node (lf 120410416439491) (lf 1116998269160849472) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 7674512142180183867400) (lf 69826438324327) (lf 69826438324327)) (node (lf 774704900767711243) (lf 130855440597066) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 548883) (lf 963864887586111532) (lf 1071946878650089508) (lf 548883)) (node (lf 127554490237064) (lf 125354795368476) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306155323595) (lf 126457259802696) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023669) (lf 8559982879317617229832) (lf 2023669) (lf 2023669))) (node (node (lf 42334217707533) (lf 13691347020) (lf 7674755366246876266558) (lf 42334217707533)) (node (lf 3959873587) (lf 105565196386356) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 128657491050586) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 111060070252556) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 85770362912792) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 112162400469046) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1130517865612050452) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 7453277320681902964756) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 117656200593432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6912811075) (lf 119855223881786) (lf 6912811075) (lf 6912811075)) (node (lf 7986864231) (lf 1130525563669954602) (lf 7986864231) (lf 7986864231)) (node (lf 3359083) (lf 114359544709146) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 98965375664180) (lf 7674728331454972461094) (lf 1597603)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 126457528238156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 7231871349203642138632) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 117656804900950) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 8265105214304626065460) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 136354743648356) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 8560081960708442816524) (lf 3178765) (lf 3178765))) (node (node (lf 954862087049461892) (lf 12080021528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12886466742) (lf 125356540198966) (lf 12886466742) (lf 12886466742)) (node (lf 122610245099727) (lf 1130493676758532122) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211583) (lf 7010456384819777716246) (lf 3211583) (lf 3211583))) (node (node (lf 11476983971) (lf 1032216) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 8043681241621995257920) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 1130514569895690302) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 111061815083046) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 123154631229498) (lf 8191291210914331230250) (lf 10000375941)) (node (lf 130303739076749) (lf 7896125292435443646508) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 136353669906516) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 1071931485487300616) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695919) (lf 15301927012) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711868617) (lf 1130494775062216712) (lf 16711868617) (lf 16711868617)) (node (lf 3490073) (lf 6124994653782087483412) (lf 3490073) (lf 3490073))) (node (node (lf 1261038683667218452) (lf 116553870163992) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 614467) (lf 1026926274868150330) (lf 614467) (lf 614467)) (node (lf 6913024067) (lf 2007096) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 7010501420816051503126) (lf 3342667) (lf 3342667))) (node (node (lf 12148121765) (lf 810733703289798684) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1008911878103760960) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 1130534363923857512) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 112155286503435) (lf 15972810808) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 1188989885655154697) (lf 963880280480464968) (lf 936856480001851448) (lf 1188989885655154697)) (node (lf 16040583343) (lf 1116987274044571692) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322191048) (lf 128657222615126) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056381) (lf 8781695088973470040072) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 7822284278442500816950) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558295504352788506) (lf 1130507969470382092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 104463537258516) (lf 3260711) (lf 3260711))) (node (node (lf 119857237680266) (lf 1053952271081603096) (lf 119857237680266) (lf 119857237680266)) (node (lf 125908377182403) (lf 1053954470104891450) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 1130496976098770982) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 8191210135125922136086) (lf 3408215) (lf 3408215))) (node (node (lf 15503581351) (lf 109961632350236) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478226456770) (lf 9150539933640156676168) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1648386740300070990) (lf 82472499068936) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 864776899690758172) (lf 130857453863016) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1138821) (lf 1053936880133685292) (lf 7674728330355460833316) (lf 1138821)) (node (lf 32438613270563) (lf 1035913684658733084) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301381) (lf 136352864600136) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 104462731952136) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 1026937272601968724) (lf 8781650082664010203198) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 125359358771296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3252619) (lf 7453223273088327909388) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 963864884028997656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 16845553686) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 882786895388934164) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 1117012562409111576) (lf 6375596059) (lf 6375596059)) (node (lf 1468220762757857346) (lf 1053968763756265530) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 9076870068535266394278) (lf 1130511270421233712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506539) (lf 8781415875692177211418) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409359877) (lf 981884783653765174) (lf 8781650069469870669862) (lf 1409359877)) (node (lf 26941055082509) (lf 864785690750566444) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 13691240524) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 1035947767908483083) (lf 253969) (lf 253969)) (node (lf 9002857884217955877012) (lf 119858847760436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054807) (lf 1053968765098475622) (lf 6376054807) (lf 6376054807)) (node (lf 3162383) (lf 936825693676175372) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856673923090) (lf 864791188308672536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1581121) (lf 1035927978309894198) (lf 1581121) (lf 1581121)) (node (lf 123160269340878) (lf 137999044509722) (lf 123160269340878) (lf 123160269340878)) (node (lf 3350935) (lf 93468555034646) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 7822338327135587500096) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 1130517868833275972) (lf 15638241481) (lf 15638241481)) (node (lf 3187075) (lf 114360618450986) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 475147) (lf 936845484885475376) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 9150539918246993887276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 8634058128869695373398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 8191210127429340741640) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 1053968765970890854) (lf 3288473613) (lf 3288473613)) (node (lf 855784546461073558) (lf 918834384642457654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950537) (lf 1130507969201946632) (lf 16711950537) (lf 16711950537)) (node (lf 3293467) (lf 7674521155976508391444) (lf 3293467) (lf 3293467))) (node (node (lf 32437539397651) (lf 8456192024) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 105561572507706) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 16845979722) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 6494019608349008805910) (lf 3178833) (lf 3178833))) (node (node (lf 15369412773) (lf 100066027552796) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 8634112159970596012096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 7231754255613330292744) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 117657073008664) (lf 127556100358206) (lf 117657073008664) (lf 117657073008664)))) (node (node (node (lf 900799099506311300) (lf 1008916277022687304) (lf 936859778536783928) (lf 900799099506311300)) (node (lf 167130062790700) (lf 8412535051706494795828) (lf 167130062790700) (lf 167130062790700)) (node (lf 1008921229322158224) (lf 8412724223781565628506) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 6051207673089068548108) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 1138814) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616408) (lf 8486367065097252634678) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956933029675162) (lf 1130534357749841932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 122055723565076) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 1026932871938015256) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 981901273039798330) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132933) (lf 1130511269750145062) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 8560172038198548529174) (lf 3391835) (lf 3391835))) (node (node (lf 11879637157) (lf 8486457122796149047324) (lf 11879637157) (lf 11879637157)) (node (lf 8634058123378647646346) (lf 117661166649416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344877742) (lf 7010438362724686807048) (lf 131407344877742) (lf 131407344877742)) (node (lf 954848892238331932) (lf 7010528450110397169700) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204359) (lf 94567329153068) (lf 8781415882289246978086) (lf 1204359)) (node (lf 10994736881380184383498) (lf 10470015004) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 130306155323533) (lf 8043744298613848326220) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 122054918258696) (lf 2023603) (lf 2023603))) (node (node (lf 112709673787525) (lf 14227767307) (lf 8560226106682844512324) (lf 112709673787525)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 128657893703776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3416479) (lf 7231871351402665394188) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283283) (lf 1053936877918584856) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 117659958689846) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 137998776074262) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 1044916484390191124) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 1035953265466703896) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 1117021358502264890) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 1130534360165761072) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 1044919782925074458) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 12214951990) (lf 855777391849963562) (lf 2483134469)) (node (lf 97318390292645) (lf 94566456180780) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 119860995244116) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8781415865796572561416) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 119856096591962) (lf 1187979) (lf 1187979)) (node (lf 34638441930775) (lf 8634103146174271488052) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967038103) (lf 136355146301546) (lf 14967038103) (lf 14967038103)) (node (lf 3293455) (lf 8781505939988143390732) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 1026920777309929496) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115624304816) (lf 136351656640566) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101321425) (lf 1130517866014703642) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 111060741341206) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275619) (lf 8412490002516081475612) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595131529) (lf 8486466149786613104704) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076604459) (lf 1130525565817438282) (lf 61030076604459) (lf 61030076604459)) (node (lf 85763786211339) (lf 111062486171696) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1237127) (lf 963875882702389312) (lf 7674728336952530599984) (lf 1237127)) (node (lf 11879702695) (lf 8634085127377715462188) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632368042000) (lf 8486511197877514797142) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121032761) (lf 8191237149027105013768) (lf 8121032761) (lf 8121032761))) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220062870) (lf 1008906378532044854) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354475983048) (lf 1130534357481406472) (lf 136354475983048) (lf 136354475983048)) (node (lf 3490077) (lf 84672327663636) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 1035933474257109016) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 1053952271081603130) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 16846274670) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 855766396733685782) (lf 3342673) (lf 3342673))) (node (node (lf 125906229436549) (lf 954848888547131420) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509478091) (lf 9150639008433912496192) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 81372987424776) (lf 15906676941) (lf 15906676941)) (node (lf 1105944) (lf 127556503011396) (lf 1105944) (lf 1105944)))) (node (node (node (lf 352267) (lf 13422911560) (lf 999913472794427448) (lf 352267)) (node (lf 11879702701) (lf 954862082686664756) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1008926171754922074) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7453160222693544607756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 819740897712504856) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 864791192469504054) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1130496974890811412) (lf 15101305051) (lf 15101305051)) (node (lf 3375405) (lf 747678905762365460) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 1035944469373550616) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 981902372551442490) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 1130531060959739942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3318163) (lf 8560289131788860375062) (lf 3318163) (lf 3318163))) (node (node (lf 15637815463) (lf 8412679153700431380508) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921869) (lf 981894678385999944) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 8191029983444245594120) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1008892087766876188) (lf 792723698129174564) (lf 1008892087766876188) (lf 1008892087766876188)))))) (node (node (node (node (node (lf 548869) (lf 85771236130844) (lf 882795691481956388) (lf 548869)) (node (lf 15637815433) (lf 119857237147676) (lf 15637815433) (lf 15637815433)) (node (lf 1495239061920055308) (lf 9150611991234194735176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 693629113164054536) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 1008918476045942860) (lf 7674728344649111994430) (lf 1663115)) (node (lf 1466419) (lf 7896071253637961613364) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8634112174264247173210) (lf 14295916739) (lf 14295916739)) (node (lf 991297) (lf 9395699724) (lf 991297) (lf 991297))) (node (node (lf 7748434236364146507923) (lf 1053928081825431576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 8043699250522946633782) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1130507970007253012) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 8191120062033862934548) (lf 3244337) (lf 3244337))) (node (node (lf 990878240020267148) (lf 1008923970718318616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 1053962166686400570) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 1130511270018580522) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 104463939911706) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 963869282075574283) (lf 1071947978161717286) (lf 1597579)) (node (lf 1053937981860438154) (lf 9150395803058917769260) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707800064226900869260) (lf 125358016593996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 7674584199774221926408) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1035945571099918422) (lf 8560289163674697580624) (lf 112711552966797)) (node (lf 1387139475112755220) (lf 9150539922645040398388) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832804037) (lf 9150621013826612281444) (lf 14832804037) (lf 14832804037)) (node (lf 3260681) (lf 7674611223571009454092) (lf 3260681) (lf 3260681))) (node (node (lf 810733704834072708) (lf 963869282075574296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11732696719070832541726) (lf 119858981978166) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123710025195735) (lf 1130525562327777302) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 8560199058696801173524) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 126452293746712) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 7527172407557188288576) (lf 5436416009) (lf 5436416009)) (node (lf 66527500738633) (lf 138004279394360) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506547) (lf 122056797306916) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 116553870163979) (lf 7453340383171314171946) (lf 10000343173)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 126458065109076) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 936823494652919816) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 15033171979) (lf 1695883) (lf 1695883)) (node (lf 93696104730989123407855638) (lf 128654940913716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711868629) (lf 1130488177992351752) (lf 16711868629) (lf 16711868629)) (node (lf 3277079) (lf 8781559983183671934988) (lf 3277079) (lf 3277079))) (node (node (lf 31337759301653) (lf 100064014286872) (lf 31337759301653) (lf 31337759301653)) (node (lf 1597507) (lf 954868679756480570) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 16845684774) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))) (node (node (lf 15369281699) (lf 8486313007608072929308) (lf 15369281699) (lf 15369281699)) (node (lf 1044949476249731208) (lf 981890280339488832) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407546245323) (lf 1130534362313244752) (lf 131407546245323) (lf 131407546245323)) (node (lf 100064886702104) (lf 13959299128) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 9740205143287027277828) (lf 105562445430848) (lf 1044939574134423608) (lf 9740205143287027277828)) (node (lf 16040452267) (lf 1053936879261270060) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 126458199326806) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056411) (lf 8191291192222633558024) (lf 2056411) (lf 2056411))) (node (node (lf 14026940553) (lf 128651921178730) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558553) (lf 1116992771199549494) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 1130494775330652172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 91269397528596) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 954873077803057176) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 963882476215304250) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1130517866685792292) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 1044917583901818902) (lf 3490133) (lf 3490133))) (node (node (lf 1324114369164140578) (lf 105563585773596) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129206509461699) (lf 112163608428616) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324303) (lf 8191020976244990836744) (lf 69826438324303) (lf 69826438324303)) (node (lf 774704907143184412) (lf 122059750096976) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548899) (lf 981879286095626284) (lf 7453340379872779288612) (lf 548899)) (node (lf 127555161342088) (lf 1026906485403975708) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912724082829) (lf 1035937873914544200) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 90169080578056) (lf 2056437) (lf 2056437))) (node (node (lf 24740957888517) (lf 963886877818667092) (lf 8560199081786545356862) (lf 24740957888517)) (node (lf 3959840803) (lf 864790092957876276) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 136354072559706) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 114358605185036) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 810742494416699416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 918834387998048310) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1130525562193559572) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 8191147083631627206676) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651824268) (lf 1008926169741606936) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5839118409) (lf 15033172026) (lf 5839118409) (lf 5839118409)) (node (lf 7449927719) (lf 1130531061228175402) (lf 7449927719) (lf 7449927719)) (node (lf 3391851) (lf 738675005042491418) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 100064886734902) (lf 8560199068592405823526) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8633895976193365557292) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1035940072937799756) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7453232278088559411208) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980976582794) (lf 117657073336406) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098981675319574692) (lf 117659824472116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 15301853284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 855760899175546892) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957683957892) (lf 1116991671687872536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466734) (lf 1026920779055136822) (lf 12886466734) (lf 12886466734)) (node (lf 1008928926708973774) (lf 1130494776270176282) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244351) (lf 8191048005539336503318) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 136347898544152) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 8412616123096857378880) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 1130517868430622782) (lf 16712016103) (lf 16712016103)) (node (lf 3408249) (lf 127554489745446) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 125353654517818) (lf 8560289142783976652842) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 8486421102795223040044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978771065200842) (lf 14228111444) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130743) (lf 7231979435594699227144) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837190414745734) (lf 15301640203) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 135802505322663) (lf 12080627764) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101239497) (lf 1130496974085505032) (lf 15101239497) (lf 15101239497)) (node (lf 3195163) (lf 6272568606372032331796) (lf 3195163) (lf 3195163))) (node (node (lf 1261038683667202056) (lf 119852807700504) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 13624713411) (lf 1035933474257109050) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 2056248) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 7231871356900223533078) (lf 3375437) (lf 3375437))) (node (node (lf 11611185285) (lf 819740897981153308) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 8634103152771341254720) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498218) (lf 76974940848136) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 116553869885451) (lf 107764890763326) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 9731907717) (lf 963880280748900424) (lf 999906875724562488) (lf 9731907717)) (node (lf 8781505959783715651750) (lf 7379517383576880857140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8265082710607389065360) (lf 136353804124246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007229) (lf 81373255860236) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 7896071254737473241142) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863))) (node (node (lf 981870491076804746) (lf 13422362648) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747322053) (lf 1117004865827602490) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727093284) (lf 1130500274633703462) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424599) (lf 8560145016600784257046) (lf 3424599) (lf 3424599))) (node (node (lf 15503646887) (lf 112160655638556) (lf 15503646887) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 8043744296414825070664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 6124994647185017716744) (lf 131407411994831) (lf 131407411994831)) (node (lf 900805696709787676) (lf 747687701855387684) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 8191291207615796346916) (lf 1204357)) (node (lf 58827831877675) (lf 128653330300956) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 13422805064) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 107761266884616) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 1035944471588290644) (lf 8781695118660283990078) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 7896125296833490157620) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 9150612004428334268512) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 7674584201973245181964) (lf 3293443) (lf 3293443))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244535) (lf 954863185017077814) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 1130494776001740822) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522869) (lf 909808493555810324) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 119855223881752) (lf 4228112407) (lf 4228112407)) (node (lf 1468229558850879554) (lf 15435874362) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 1071984270166999206) (lf 1130514568956166192) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539307) (lf 882790193923817498) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483101701) (lf 1035927978913873974) (lf 792726996664057898) (lf 2483101701)) (node (lf 1351106279510458404) (lf 981879282807029804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 1117004866230616140) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 8781397851398063046664) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 1053962168901124186) (lf 647185) (lf 647185)) (node (lf 1098981675319459988) (lf 981883683269722164) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104422856248672278) (lf 136354877866086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 1044912086343680012) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044749778962) (lf 900819985864507416) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 35738356228145) (lf 128655075131446) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610177982670) (lf 1130507970409906202) (lf 122610177982670) (lf 122610177982670)) (node (lf 3547567) (lf 10066788374) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 918839885556187200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 1130525565414785092) (lf 16712016073) (lf 16712016073)) (node (lf 3219847) (lf 130853293113386) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 1138746) (lf 999895880608186416) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 119861129461846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1117028512710705334) (lf 8560145008904202862600) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957261) (lf 15436144742) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 954863182198292534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159665344712) (lf 1130514566271811592) (lf 123159665344712) (lf 123159665344712)) (node (lf 3375389) (lf 8191029990041315360788) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442067) (lf 900825483422728216) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 918844280247222330) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 16846028880) (lf 15772475619) (lf 15772475619)) (node (lf 3211601) (lf 765694403783507990) (lf 3211601) (lf 3211601))) (node (node (lf 15369281669) (lf 819740902544556060) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 126456722931776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 7453115184498247565320) (lf 15906726117) (lf 15906726117)) (node (lf 119852807421963) (lf 130854635290686) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 1138699) (lf 1035937874518523976) (lf 999910174259494968) (lf 1138699)) (node (lf 167129056116752) (lf 8633895980591412068404) (lf 167129056116752) (lf 167129056116752)) (node (lf 1008921229187940496) (lf 8486511200076538052698) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1126034063100707004) (lf 6272568601973985820684) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10403094675) (lf 136348502573176) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404376) (lf 8633941017687197483062) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9224371956933029609626) (lf 1130485979774369812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 127553281785876) (lf 3244331) (lf 3244331))) (node (node (lf 156132597514260) (lf 13690830872) (lf 156132597514260) (lf 156132597514260)) (node (lf 125908377247941) (lf 1035944469373550650) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 1130514568285077542) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440987) (lf 7674755344256643710998) (lf 3440987) (lf 3440987))) (node (node (lf 11208532105) (lf 116558702215196) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478159274122) (lf 963880279876485192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 7231799291609604079624) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 963856091493089308) (lf 7453250307880231714852) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1335431) (lf 819754097556504628) (lf 855775192826708006) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1116978477951549468) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 8412679180088710447180) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 127552476479496) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 14228217940) (lf 8560289157077627813956) (lf 95118293082253)) (node (lf 31339638464533) (lf 918833288486420532) (lf 31339638464533) (lf 31339638464533)) (node (lf 186922681532436) (lf 136354475212896) (lf 186922681532436) (lf 186922681532436)) (node (lf 3514795) (lf 7674593209172499939340) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626117) (lf 11543085080) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823216705567) (lf 9150548930943806783542) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 1130507970141470742) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178809) (lf 1071938082557067284) (lf 3178809) (lf 3178809))) (node (node (lf 2617548835) (lf 1053967664244621336) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 128651317035066) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 138001460478008) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 7674728324857902694426) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 909820588183715882) (lf 4630618117)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 778319) (lf 123159530176596) (lf 778319) (lf 778319)) (node (lf 8523800679) (lf 7010555456314998652936) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 1026943869671735392) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 125356405981236) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650839) (lf 15704506474) (lf 16577650839) (lf 16577650839)) (node (lf 3326223) (lf 7674728317161321299980) (lf 3326223) (lf 3326223))) (node (node (lf 117657878806662) (lf 1035927976698888216) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953567420) (lf 12214845494) (lf 12953567420) (lf 12953567420)) (node (lf 15101305041) (lf 1130525562596212762) (lf 15101305041) (lf 15101305041)) (node (lf 3293511) (lf 114359276273686) (lf 3293511) (lf 3293511))) (node (node (lf 55528894341157) (lf 8486276978811053899804) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 117660629778496) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545429098570) (lf 1103509465611436106) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85771235328024) (lf 130853695766576) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1368199) (lf 1035933476740448320) (lf 8191291214212866113584) (lf 1368199)) (node (lf 12819243183) (lf 123156845821996) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 123159664394326) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264484920) (lf 8560172030501967134728) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 9731940489) (lf 126452897923174) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1026920777309962294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475966664) (lf 1130485979237498892) (lf 136354475966664) (lf 136354475966664)) (node (lf 3522845) (lf 693635710233821204) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 1053947873035026456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 13422362682) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 1130494776941264932) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 882787994900561942) (lf 3375445) (lf 3375445))) (node (node (lf 8412526040113556504708) (lf 981870486714007580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 1053947874377547840) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 666607515399782408) (lf 15906676909) (lf 15906676909)) (node (lf 1138712) (lf 114362765934666) (lf 1138712) (lf 1138712)))) (node (node (node (lf 614411) (lf 109960223506504) (lf 1044949469739221048) (lf 614411)) (node (lf 12953460911) (lf 981883680853540916) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 8486529214475047567450) (lf 5704933443) (lf 5704933443)) (node (lf 1040505) (lf 7674521151578461880332) (lf 1040505) (lf 1040505))) (node (node (lf 12013723795) (lf 85765799510040) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 109963377180726) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 1103478675661520916) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 7231871355800711905300) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 14227767320) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670172896167502018) (lf 1117010363385823290) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 1130534359494672422) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 90170288537626) (lf 3514795) (lf 3514795))) (node (node (lf 15637733513) (lf 117658213859356) (lf 15637733513) (lf 15637733513)) (node (lf 42336231399437) (lf 123158724870216) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 8559964864919107715080) (lf 974947) (lf 974947)) (node (lf 1026906486276390940) (lf 7453277329477995986980) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 286731) (lf 954857688331354156) (lf 999889283538419748) (lf 286731)) (node (lf 96768164659336) (lf 123155772080156) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 1026930674659786824) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7010456377123196321800) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1035940073810214988) (lf 8560172060188781084734) (lf 1155085)) (node (lf 3691421747) (lf 8043645206227906461748) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 794689) (lf 104463000387596) (lf 794689) (lf 794689))) (node (node (lf 1220629) (lf 10469212184) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 8486421108292781178934) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1130514567077117972) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 792714902036152340) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873428) (lf 14362001432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670172896167501956) (lf 14630469690) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047274535) (lf 1130514568553513002) (lf 7047274535) (lf 7047274535)) (node (lf 3506533) (lf 107762474844186) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 12080021515) (lf 8191210143922015158310) (lf 1335443)) (node (lf 1053936882281627786) (lf 819749694074175532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898132620) (lf 9150611993433217990732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 6272640657369000624136) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 1035945568885194763) (lf 8781695128555888640080) (lf 6346382602072256233604)) (node (lf 103915996995749) (lf 954862085505450036) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832803989) (lf 128658162139236) (lf 14832803989) (lf 14832803989)) (node (lf 3293449) (lf 8560054939110678544396) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 1026919677798285336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 981884782781349942) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 1130534358420930582) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473723) (lf 8781695095570539806740) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 15704342552) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 7822320312737077985344) (lf 7047028745) (lf 7047028745)) (node (lf 136904835916005) (lf 138004682096696) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539315) (lf 130852890460196) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074084997) (lf 119855827861562) (lf 8781505956480817807402) (lf 11074084997)) (node (lf 103915728511117) (lf 9150485875051465343020) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1035944470984310868) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 999873890375630856) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 9150639001836842729524) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255881) (lf 16845438984) (lf 15101255881) (lf 15101255881)) (node (lf 3293463) (lf 8560289126291302236172) (lf 3293463) (lf 3293463))) (node (node (lf 31337759301641) (lf 105557411708952) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 963875879145439290) (lf 565315) (lf 565315)) (node (lf 6778806339) (lf 16845717546) (lf 6778806339) (lf 6778806339)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363))) (node (node (lf 125905692565667) (lf 98966515908636) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1130531064717836382) (lf 131407411962027) (lf 131407411962027)) (node (lf 105562444922904) (lf 14898937912) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1188989885118226436) (lf 918844284475113544) (lf 1071961172301299768) (lf 1188989885118226436)) (node (lf 12819226791) (lf 136350985551916) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 9150621006130030886998) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056429) (lf 8560226073697495678984) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 128652189614186) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023607) (lf 7379562420672666271798) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275530) (lf 1130496974353940492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 93468420816916) (lf 3211559) (lf 3211559))) (node (node (lf 85772310036618) (lf 981894675969933336) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289283) (lf 981896874993221690) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 1130525563267301412) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539285) (lf 1071939182068695062) (lf 3539285) (lf 3539285))) (node (node (lf 12282290339) (lf 864776898818342940) (lf 12282290339) (lf 12282290339)) (node (lf 129207314800843) (lf 9150503904843137646664) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438291535) (lf 8559955857719852957704) (lf 69826438291535) (lf 69826438291535)) (node (lf 810733704162213916) (lf 127557308317776) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 9518817198302440800260) (lf 1008900883859898412) (lf 7674701308757696561188) (lf 9518817198302440800260)) (node (lf 127555161325704) (lf 8634112140179386712092) (lf 127555161325704) (lf 127555161325704)) (node (lf 112713566560397) (lf 128656283091016) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 91268592222216) (lf 2007267) (lf 2007267))) (node (node (lf 42334217674757) (lf 981901276328181844) (lf 8560226103384309628990) (lf 42334217674757)) (node (lf 12282405043) (lf 7527172400960118521908) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 14630764634) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 122055186694156) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 819749693805658136) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 8043735279319965663286) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 8781442893991406600212) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 1026940568519524376) (lf 2080595991) (lf 2080595991)) (node (lf 6912860233) (lf 15301640250) (lf 6912860233) (lf 6912860233)) (node (lf 131407277777063) (lf 1130534359763107882) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441003) (lf 7010510430214329516058) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1089541) (lf 864791193341919286) (lf 8781559997477323096102) (lf 1089541)) (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 128656551526476) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 7674593206973476683784) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980775231620) (lf 1008926172627337306) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098981675319574676) (lf 963869284760207412) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1761367) (lf 1117018060370149476) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 882782497342423052) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248516) (lf 98964502642712) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565935550638) (lf 8634112154473037873206) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373654) (lf 1130496975293464602) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277119) (lf 90170020102166) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 6641602571436743295004) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077006856) (lf 109964048269376) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257865) (lf 1130525565012131902) (lf 15638257865) (lf 15638257865)) (node (lf 3449251) (lf 104465013653546) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 126453166161978) (lf 8781695107665167712298) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 112161729380396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 7453340364479616499720) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 15301959780) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 864791188308705334) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950549) (lf 1130500272620437512) (lf 16711950549) (lf 16711950549)) (node (lf 3244315) (lf 7010438369321756573716) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 475160) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1053947873035026490) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 16845881406) (lf 15772459235) (lf 15772459235)) (node (lf 3457357) (lf 8191102048734865047574) (lf 3457357) (lf 3457357))) (node (node (lf 15369347237) (lf 7084369465202851627036) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 125357211287616) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 6124949611188743929864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 116557561364504) (lf 111063425695806) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 13490004101) (lf 981894679258415176) (lf 1044942872669356088) (lf 13490004101)) (node (lf 1450033) (lf 7896026217641687826484) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 14362329174) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941725) (lf 7453151215494289850380) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 1106046) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 8043645207327418089526) (lf 66524279119897) (lf 66524279119897)) (node (lf 120410684874907) (lf 1130517865075179532) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 111060607123476) (lf 3326247) (lf 3326247))) (node (node (lf 119857170497674) (lf 109959619084312) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840344261) (lf 112158642372666) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425541) (lf 137999849816102) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490135) (lf 7453367393773962166294) (lf 3490135) (lf 3490135))) (node (node (lf 127005875298467) (lf 8043735265026314502172) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 8265105225299742343240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 6272568599774962565128) (lf 131407411994799) (lf 131407411994799)) (node (lf 918820090991050763) (lf 7010510435711887654948) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1335429) (lf 11543863340) (lf 765703199876530214) (lf 1335429)) (node (lf 10994520700901422022666) (lf 1053928083168247836) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 111059801817096) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1053958870366240852) (lf 8560199085085080240196) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 8486421107193269551156) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 1026943868799320160) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 8560027917512914272268) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 1026915279751708696) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956091) (lf 8043744286519220420662) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 1130496975025029142) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 936830091722686484) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 15033171992) (lf 6375596055) (lf 6375596055)) (node (lf 1468229559387799624) (lf 126452293746746) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1108013067185963174) (lf 1130517867491098672) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3285391) (lf 936833390257569818) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 1035927979182309430) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 1351104630041640972) (lf 1053936877918699564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 647243) (lf 8043744303011894837332) (lf 647243) (lf 647243)) (node (lf 8121147495) (lf 7010528434717234380808) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 15436071014) (lf 14967038163) (lf 14967038163)) (node (lf 3244303) (lf 1071933684510556172) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044239291965458) (lf 918834384642424856) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362543153) (lf 9150639002936354357302) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 104463671476246) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 116561118134336) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 1130534361507938372) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3416479) (lf 11811618864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 136348770959418) (lf 1044931877552980016) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 9150548925446248644652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 9150566962934502342742) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161174) (lf 963870381587251254) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354475983060) (lf 1130517864806744072) (lf 136354475983060) (lf 136354475983060)) (node (lf 3440925) (lf 8559964871516177481748) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 963875879145439256) (lf 50031738724379) (lf 50031738724379)) (node (lf 1017928978064244931) (lf 954873077803057210) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 16846143582) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 7453250300183650320406) (lf 3244369) (lf 3244369))) (node (node (lf 125906229502117) (lf 864776894657544220) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455107) (lf 1035933475868033088) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 7674476113383164837896) (lf 15906726093) (lf 15906726093)) (node (lf 119856096296984) (lf 111063828348996) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 106507) (lf 13422878792) (lf 1044946171204288568) (lf 106507)) (node (lf 167130062790672) (lf 100067638165556) (lf 167130062790672) (lf 167130062790672)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 8523735103) (lf 6493929530858903093260) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013707411) (lf 136348771008632) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242387992) (lf 105565330604086) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9224362949183415074970) (lf 16845537300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 738671706507608084) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 981901273039798296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289221) (lf 1117009263874179130) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 1130517866820010022) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490139) (lf 8191291199919214952470) (lf 3490139) (lf 3490139))) (node (node (lf 15637733541) (lf 9150539909450900865052) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 8265123239698251857992) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 7453160220494521352200) (lf 131407344681134) (lf 131407344681134)) (node (lf 981870486713761803) (lf 7674611236765148987428) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1597575) (lf 864790093830291508) (lf 882796790993584166) (lf 1597575)) (node (lf 129204361715875) (lf 7527082324569524437036) (lf 129204361715875) (lf 129204361715875)) (node (lf 130305886822541) (lf 9150548943038434689100) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 738665109437841416) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 981902375839809622) (lf 8560289160376162697290) (lf 112710479126669)) (node (lf 1387139475112869924) (lf 8412670159695316156468) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916741) (lf 15033417824) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 765688906225369100) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 94566456066072) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732417495893935570974) (lf 963870384271835190) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 69825364418591) (lf 1103492969447112726) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277113) (lf 7453367392674450538516) (lf 3277113) (lf 3277113))) (node (node (lf 2885984291) (lf 15301640216) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 16643981370) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 138001863180344) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 11006312484) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 100064887291958) (lf 999892582073303082) (lf 2483200005)) (node (lf 103915460059301) (lf 864785694911365164) (lf 103915460059301) (lf 103915460059301)) (node (lf 909391) (lf 125358553464916) (lf 909391) (lf 909391)) (node (lf 8523800663) (lf 855758700152291336) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 65424767508503) (lf 1026919679543509044) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 1117021358905032810) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195157) (lf 7674755338759085572108) (lf 3195157) (lf 3195157))) (node (node (lf 963870385950048390) (lf 1053942375476805656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115624304816) (lf 1116992771602710582) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 1130531060154433562) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342663) (lf 122055857782806) (lf 3342663) (lf 3342663))) (node (node (lf 10773132750418740527108) (lf 94568469331996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399305) (lf 963875881829974080) (lf 14027399305) (lf 14027399305)) (node (lf 1630363545429098538) (lf 1130534361910591562) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94560952975371) (lf 12751192120) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1122313) (lf 12885426187) (lf 882809985133166648) (lf 1122313)) (node (lf 16040468655) (lf 125355869110316) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 9150593984532266614870) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130793) (lf 7674755336560062316552) (lf 16712130793) (lf 16712130793))) (node (node (lf 11879456909) (lf 126452293746699) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558581) (lf 1035927976698921014) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 8191048004439824875540) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957989897477251082) (lf 12885426200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 1117002666804314170) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 1130496975964553252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 909809593067438102) (lf 3391829) (lf 3391829))) (node (node (lf 161631833481250) (lf 1053928081825677340) (lf 161631833481250) (lf 161631833481250)) (node (lf 129206375243971) (lf 136352327729216) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 7010429355525432049672) (lf 15906480301) (lf 15906480301)) (node (lf 136348770959384) (lf 122059347443786) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 1155211) (lf 954875280517398604) (lf 1044957166320730168) (lf 1155211)) (node (lf 12953460909) (lf 1053941275965210676) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 8634103167064992415834) (lf 6107619411) (lf 6107619411)) (node (lf 1040481) (lf 693631312187310092) (lf 1040481) (lf 1040481))) (node (node (lf 14161207443) (lf 981870486713761816) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 900819989488533558) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 1130500273425743892) (lf 14832853197) (lf 14832853197)) (node (lf 3522861) (lf 6494019607249497178132) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 1117009263874179096) (lf 103914386137229) (lf 103914386137229)) (node (lf 7822338331541218279556) (lf 117656200593466) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1130500274902138922) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375461) (lf 91269800181786) (lf 3375461) (lf 3375461))) (node (node (lf 11879620745) (lf 9150548916650155622428) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1008916276150272072) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 84671522357256) (lf 974931) (lf 974931)) (node (lf 1053928084040663068) (lf 7674638258362913259556) (lf 1053928084040663068) (lf 1053928084040663068)))))))
set_option maxRecDepth 524288 in
private def p33772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e606e8072a31b1cfc8b386150c3a166c8928d2f231a03948d291aca36301fc02180a6a35b19946438b9502ae28428d2c05b00e6468e33586692333010c022818aa31b356c21f912522d61cfc8b386150c3a166c02d8d490cca362406d8c87172a302c8d3839d017e46346c2473fa2ce185430e859b224a356c6a4866507361cfc8a9913722d646646738d6b01a610fc8cd8ccd190e2e544d183c32362469a8cdc03122de019c0f0869f001a1a2c39b8394a333449439f91530736459c30a861d0b36356c6a49199235a466c1178a60a3373394661919d087e45ba8ccc0d701a6466c661473f8736459c30a861d0b3644946a48d5b234a09048b591b90e7e45a48d1473f8e7e44d622091348e7f10fc34b80d7198d1a5e39f919d0dda45bc34b8cd50e7a466239fc6650cc634b46ba85bb06962e4c642839502b61a6639f80b90d321af28b7c6e50dda1a2c34b869f0e7a45ba8dcd167048201fc30a861d0b3644946ad8d491ad6333421f80d7236a03848dc80cb226a361c1a583950e6e1cf434586970d3e1bb4033800303c146e68928d2f22d6016c19880cd056e110c0f18d8b0dd2064c349c693236f1adc05c424180fe198c13182250482081a8dad1690cca45ac6978ccd087e321c5ca815b236702e435986b70d161a4c34f873b22df45bc03351a58736459c30a861d0b3644946ad8d490cca198c8d291ad11ae32c46438b95196e17941dc91a704c634bc6c2815b068e02e41ca86b70f521cea8d8c2630c2a18343308cb51b020ba41788b31064e45ea8d3d125065a0cc419982b704ee1c0434586b30dca02e40f191a6a35f090411251ad87360efc8d151a98dda1dec39e51a38c2a18742cd91a323524674372868b0e0246ae3318cb1172a085413a51a980f6198c6bb8d2d1af210d40c98cb1172a02e410a86bb0e0e09d28d1c07b0cca198c8d184351962321c5ca821504ea1c0434586b30dca02e48ce91a782b634b28d1c6651aee467421f91a2a34b466c6a451a38dda1a5c39e8395072e0d2c2578db92343111c29a519f833608a28cec1a103c1466e06d83bf1aa946661a58394a26b01fc3328663226946568b39194a32f08545ca51958cd6188430a82d906860caa8c9c34b09660e628c8c0270451463e2c681e0a31b01240395125810244928c5c66314c2298c2f18a68a2eb03c48ba518980c6461e0008132a30b16ec6d05183812609c435687038f6a1c0a8c0c085088203328bfc66315c628bc10a8b34a2eb45d405c517d8f521b0a8bdc66317c22f642f18bd4a2f31b0c8bbc7a90d6d45d635c90d7a1ae04ca383c6970e0d45ce8b88d3d032e34428b8c18f032634928b7c005072945b62dd8d20a2d701e403d8d2ea2d3036c06b8cd6a2cf099c8875165853a051417981330e3a1b063d986c0a23b447434f5163856e0ccc86e516184ba09fc196515f885a03328aec0b922461adc199869306561ba415b81dea2b7063c09950dd84e243740ef51598f661b92887c66b221d455e3da86cca2a719ac333866304a6095c041826322a5455612b9153834a08a2860c3f70cca103c2068db71b8a10c41a3839d229e372422385310a6a14dc25790c0a2a31ecc39b514f8862064c05c86b30d6e1a2c34987530e76114c2888392a29b1b348a5c7b50d6944c605c91310d7545263329147810205aa8a2c66b0656450e198825d06854466310861500b6017416c9118a2831a2c34f80628d8b1b143cb86eaa27f04cc031913d8d821ecc34f513b8f6a1afa89cc7b90f3d44de331912b810644aa89ac40d07e144ce14e803f037d44c60ef912f8d2e1bb23c6c7b70f1944b637680b90d2e1aea892c665224944ae1318224a253020489251278342077a892c0fb02dd448e13891218172447e380911d8f661aca88dc201068544660638330a22f02fc19851158c2a18342d88660a22712a40955111a21a299a887c3430659443633e8a68a217074c87051098cca43fe040816e835f43fc39041ad835a06bc3145107813e10aa882c15702e91c363db870ca20718c414782aea203069c01647178f721c5a87fc7b90e1543f623d84968f4304c416247778f4218223b0c6d70d971ebc3b0469b826213a43b9869b0ed612d234ec69d0d951ca63bb877d0e511dc63dc87708ed318243ba87af0f411d763ae87b90ed143ee15090f98e261a743b28496a1ef43b431450f5854243ce36b870f8f5e1c3a878c47f09d143be2648534a1db009c014855ea1d7191c09884b4a16b187430790b4a1d30c2433a50e784c60882111c261044511d62eb84ff07c21082235c46b018211d2872c4790929438e00a802906fd08fe0d2823f0441438631883050559437e13a90dd8dca436e3d98700a1b30c1c33a50d78f2e1b120d4c0c5019200b20d3c1a7035218a286ac3bf00e5434e22580cca1a303e424950cf8a0a109a866c05921970ee403950c981e6049a863c505085543162218472a187198c5ce50c18726114c39b87b30ea542fe12f85f8a17b33542718cd8a17702141a690ba876b016407283b500e542ee203844107d942e60ed81c9005942de286830f0ce9184630f8611216b0c24859c50d0ce942c60d582208f031edc3c044698a0a19d2230c46108d203320b4c10302d142be2428487005942b6145831505fd424e849858d204d42ae0d5826103e1139e288847f09cd) (ReplayFast.packedGroup 6 0x451468e80810456183430a86631ae20b0c5448d6103ea068c0fb81f319a6089c3308d9123e2051c6c180d7045e018c67586a123de1ed468286bf01da05ac16f82e317b52a2688486210cd618340db82ad056e4514040822b0c2a198c01380f5044e34146c1829d045a2a246c882e703f62aee3308ac691cb0adc8a291f888770adc18e91451a690c76115866315760c7415b831b11ce239421d8d2f044e009c0d58d2d058204ec688443b8cc6239c1159125087629d61138749804e442221dcd170576360218ecabb062608ac33586650c4218543318749062e0c74040912505ae2bd419d827d02de089407a8d171b02465467d431d8456198c697831d010610ea3a4cabb062608ac33188e723e64494697831d0877066c113428da3da0c4c55d8303051a0a2c144831d224a0204335860d0cca188430a866305ae29d415780f502dd0c7611586650cc634bc0418227044a005c01581a5035602fc065825904ca0fd46958d2d1a62350469c823303be01f421d8cdf0dda02ac3bd83f70d761d241e983491a6e105c69d80db01720c7465e4abb862647dc8fd8ac9062e2aec115860d0c4218543318d3315822f340f9820105aa198459b82ef127d2f36335866306762f62560c66b0c1a188430a866315820cec5448af503a60b545e681ed03ee2f4c3308d3f0b3e2f6a560c6210c2a07cc16a917e957719ac30686210c3a185433386631a5608b469882ad19520b540f681fb0cc234fc2bc91fd15762b042cf8ac6a3fb19ac33181bd067a2f32654c66b0cc60cf457a4ac98626198c59c91fd1a5608b4698866b0c1a188430e86150cce198c16a82ad03f62b242bc81bd195147f6189866b0c42185433182d51a6607cc698833b066a2f728fdd1f70cc60c6c18a8bdd23f60c4c335833b1a6607cc15c8d2ca3f71834310861d0cce198c69590e1159206f465485790b6234cc1718cbea3ef0c4c33191f706360c545ee91f98cd60cf28fbc31323eb449411586210c2a0b5c8bf51f38c42185433182d7167147b6180828923d905ae040866523de3414089817102d547be040866523dd47c60408665006200cc6758d0523df03d40bd816ca3db47a469451eb84d6097404e51e9a3a219ac30686210cc60abc56251e785160c6c18051e5828633da8f1c66304d6478622285f6a3bb34bc2dd8d38a17b42f466251d78cc645a622585f68e0b09bc04e826b066244dc8eb826f013a09ac88c86210c2a0adc16c832d066644948b58705019e02d406980db23ba477c0628449088a112c8b48d7719de34ec6e08db9224e010c055834b09c61bb41fb877b0e920f428efc6630bed47766738d8900fe476622280cc8e0b449413887050f521ba48b5866323b2078c8edc5810be547663318d2d0bee10b42259123032635e28ebc26f22cd47561a5800ea3a703748d851d181ea44228e7ccf71a5205cc67050d78cc617ca381c7031a25179e86b86b90dd602e42f381e4a39b02e48a586f29abf1ecc3784cb19abe32c4673515d8106098c3318225045208ac0cd915ca39716340f151c98172179489351c78f521ba28e2cd1719f633348e1c1430265357e119822f1abd1a8e3d486a2a38316ec6ba4137817245e409b51b98cca12bc25985351af146ae06d80b88e431ee439051978b1a318e2598c628e07063c69442758de61c0c13a5195828a24fa658c22d19c5027604e91948d1700cc03142418c42185416c8330813b459c331809d0106098c11282290482070410483c3196109ce2c68d74813b02748928d5b1a92459c8b5919704e60cdc8d58d75087e46e434585e3237946fe3da86aca37b19946478ba1042a056c890d12104e91a2e8b38d492372356c2c1868b1af546e606d80d3234f35dc89a8ce48d17356c8b386630cca10fc6a491a704ea1c0434591b91915469e3318665045a08bc6ae8ce5040644d46658d6f1aee322c5cc83a50426303c8d385b50d1632ec34f870100d60bc413b5139856e449a139d125013a459c6ad8273066f163469642739ab6465c04e8d4922ce46ac892916b0b76199433185831af6322c2dd843b066e46e4345870104e61a0489c51b98d661bc410c821b033e056c6ae80b90406035c66543378b7610ec331822d1aba080c6658d6f01ae0cdc13b87010d16469c1098b98a357356c2c6809ca34f1acc37880b902b6087289cc66319791dfe30491390efd465e04e8d5b22ce46362c68d6aa31703848bbc04d014d32c68a9805b008646e239fc07b0342467410c86e70d1f1ed437945e5a2ee1ba204ed1670c3a18542cd918d013a198c8cb8cb0813b46f48c6807b22ce185430e859b224a356c6a4809d1a5a06848ce86e50dce1a2c34787010de608642dd8d39226a34ec06d91aa813b46348c591bd00f61cfc8b386150c3a166c6ad8d49237e47048e1807f224a199433191ad1962321c5ca8cb7013a469405285e522d20fc406591a6a38701ec3328db9087e35d406d81a122ba321c0ad8b94a37f46348de873f22ce185430e859b224a356c6a480e1226a47048d691a5237d470633185bb196146fe6ba8cd5233a035c86f518ba2ce185430e859b2316356a8ded18d22ce185430e859b1ab635248a98ce1045e462a8c6d167231a09046a351bb8d661ecc35542418cc6020c13182250482454a8c6c73f00b6198c8c6808304c608941149153002e)) (q (ReplayFast.packedGroup 6 0x35c21e8587240d14760d086630be21604896851d174148c68fe826904be032c06184e3032601e43328663246249541f883f507ee0d141a682bf24b1496e1d0921ea4b3064c03c922f1b2e36cc06b843d24af0e848d952558cc636e46ba80d908660684928c2bf2259491e0789204a3fb198c8f091fca477198c0418229003a48ea8fed245246249442718193229e01e433192211b7203c406c843301721acc35a87b30f6a1a7c3a986cd0de605742fb8db901b2031406083a523fa491c10b52518cc64784928523b8cd6199c3318083044a08a406681a5247549468a79231248a198c92885f6a4a710cc06c83a508b214441cb525180f2138c6dc80d9032610cc05c86b70f521cec35a87b50de61b3435987b30ea61a7c02d80c501820e948fe8217248e0574075800b249f0e4c926c4af0279491e0b886690cce08ac92380a7015a013c21052479b7210cc3348667084e33b40488b6f0a26114a8a7d14f1aad48de21685f6a29f055c0ad8079246e453c227924704be09ac13291ff1b0610f46c880d1006208bc8618092a49711148ef5249803e03328a7d23700f219a433286670cc6490c042844907e20fd41fb8345069a10ac043924704d6453c8ff5247a486491622491dea487138c6a952419b8201e421792412392362a920cdc1085e01e43318083044a457413f8d98a3ab02e435a87b50d1a475291fc4490bed48f613585f6a477038412b52398106198c13282290056199422483f4a46f0bec918d2311a8e48d622292338cc609942fb523189c619a433286670cc6354c042844907e20fd41fb802b068a0d342158087245e48941328228a45f01e48a7c0d9074a453a90ec0b9006a4872916cdc90966349a915c61f0c2a12fc3328d831a2e362c6c784b30cf63162914ccf1226a3702913ccf3226a37128ffcdaf1b5a33ac27191fea44b362c6738d8909c644d46c3522385f6058a5cec2fb0cc62e72910cd2509c63482906c7a90d21443e1fa920d069a36a255dd16b0cca443c5c5816301e22aea887d10f05f6345c6c5867b0966148a90fc0b9243b1acc3d9869f00cd486e1fb83f0a4330e940a18064a42f0fdc2295215828604d26acc3a703f63562909c02f00cd48460b591dd1a810f562dd83d4a41f02e4906c6b30f661a7c905c0370742019a5cec5bb0cee2e72904c2fb001600340b183cf0439481e1d391b2a40b12cc09b5203887e10dc6df52018d6602e28ffd1351b5547f60018066a3f745ac69791f9834244b288fd11f04ed47de3328d831b0e19ec2718c88a3eb16348ce512da25a07828f9c77b0dda0782593c665164e0c5418c8b8a978b19945778bc506362d2218fc2fb063d47b629d8daca3d312bc29b852ea3cb00d403151bb8b0217ea8cacd8f17ba35a28c4c07b1a8d44fe2dd8dba8d8f1b1c3bd86ed03be0024001913e8d8f1a9c36391888bcb17940f14b278cca2c9c18b8ad8a2ff351c5ee8d42a2834504359517b9b220b0468c517784ba0cc2367c0f1031e01ec17d82c102ba2f348be86cea297003c05c914b0d191be63bd86f8a29b03cc88e510fa21e35025eec1a517b9447602d84bb0279443e17d8d8e8da7064403c86d2a1b709646b5423d80fe198c11e82248e63097c2fb46d3863e0574398877b0da5430e8dd80b89b3b1ad405c4d6185f602e48a6815c9a7f35fc17d8d909953020c3db4bdd8cc6020c11d822697b719f46564bd38d461aba5e6c0f102652e6e23f851109d12d3e12e832c967301ec10b4b37a21203d40c64ac784b208a23dbc663158d1c8e3db87228def1e5c37b4af5a21203d489291e51a251ac637c877b0d612b2603f80df048645da563c1ab04c208a2560c77b0d292aee692867b1a4d29fe05c911d00c929d600a8043031a05b23b9c7b70ee5299635d80b891cb34d48928d1c8ebf1edc3af46f185120a8218ec289060105ae0b5831d1a52353c892866b11ca1bc4310861505ad2396310861505ae0ccc3318a6514ea430a378c33b11c909c637890db04e123963318a65169d0c7618e816b82d6198c472827f14c523960b588e5123747ac19648e591ca198c48d8d3514fe0c5c65e4a7f91ca246c69a8a7f04fe299413d86210c2a2aec0f682d49577198c2f9917b1a8129fe3318a6294cb198c532831506362f72532c66316720c5c57a4a2d8d0232f248dd1250102239433286210c2a198c16b8a7f04fe2994516831b02de34746ce80f51a0a051448d4a7f8cc62f64310861505ae23943318a7f062e0c5459c4a7f8c42185416b86631a3a2cd46ce866b0c1a188430a8663057a0b7c1738d7103e607ec1568aba91cb19ac30686210c2a198c8618a3704fe09ec5a7832d11ca449416b8ae1063234746ce82bd05be35c453f81f30559239669a88e51a6505ae331816b17312a263d486e9224d29d618c8ae091cb430c335860d0c421854331831915c20b540f981fb055a198453f82ed17351c6e10e86f50f521ba435fd19d057f16042f8416b8c421854331816b23d634a4892914505b207b415f860d0c3a199c33181f303f615e48f48d43037a329a21dc4c302550c768f5910e857f17cc04e428d85120a7a0b5c16b063a34d411582c323ea360a0b5c31d051a1c943d7871b056e0a2c21d9125228a347435f8d9d057e23940b546bf856e45148928d1d057a3672161c0810cc629d20b5d125056e) (ReplayFast.packedGroup 6 0x1cec192c0850cca198c1d2845908aa14441fb8393068a0fca190c19300f20bec192825b21820c9412d8320864b01740428325019e035c06880d9019a489c220867b1b2e1cbc06c808500ba033c066844101ae365c2c181fb1b851cbe30e8615229d0c9619283219b520c8222bd21d072e0d14288921707e50c8621e80b90d721e5c39786b70f521cec35987b30ea61aac6cd91ad08ae0c8419a8da6a35b02143328663244e37148d3c22f08821e8e90d926c864b36a42c4843d01721ae43cb872f0d6e1ea439d86b30f661d4c34f805d1b8a115c1d28325056e17ac2c081f1034635a401a80668bd70e948d944e18132490c0ac85eb09c2469c06b80d101b247fc12e87a2a34f056492180990bd6356c04286650cc6032c1fa834d068a10f40c9807901721acc3d9869f24ba16349058d7289c30214332866301960fd41a683450c2a18742cd843d032601e417d84e10172034406c92270cf62e5c2c691a689c3064c6d486b90f2e1cbc35b87a90e7610f46be8db709c20e8428d83928bd7490c2f580d701b21e8c3ccc5891aa917ae04c81590bd6356c33186652486021421e819300f202e435986b70f661ea43a986e90f3248bc8de91ad217611041fa8345244a496a8dec43d00f2064c6ad80b90d6e1ea439d86b30f661d4c8de858d24a546f603c86631ada46f465e522f8dd21cec04286650cc6144c22b91ad217611041f883f5003e0d14066925b08ce178c64d479982b210f403c8193013217ac6ad80b90d6e1ea4374873b0d661ecc3a992430b1246b422b8798a44b16346a2479980f2064c05c8d450d761dec3cc9262a43f0adc1984589810a19943318588a35b35dc6d681a10b1a0cc415b81e48bd705649218099032601e417d85eb1b5319ec5d04693869a037c21545eb8bd6034406c92268bd735f40d086630cca021421e80b90d661ad435b86b90f661ed43d487970d3e1d4c379873b0e5e085c2f58d9b0b1608bc1a68cf3081e0fca2f5c6630cca021421e84e108ae37142c4c44101ce49241fa4457874a115a270c3250572369a22bc0850cca198c28d85130726114c1a283f707e50266921843d032601e404c84571952360c133833124d60adc16592471a2d115e0ac80991ab6490c042843d032601e4332866309c2115c065826304b20fd46b88d91069a163406b92571b51115e27081591ab6490c93586650cc60214114802b07e60fdc1fa8441044a08ac30a861d0b3610f40c9807901721acc3d986ab0ea649b4934840f014a17ac28991ad08ae16346bb44e18132490c0ac843d032601e46c78d6b1b061624935869309c1162692180850cca198c06583f107ea0fdc1a2834d245e4962270c6e906620adc8e54099a486021421e819300f2199433184e101960fd41a680991952096c6c28d7f006e0e8406b921e8133490c04286650cc6138406583f50056162412c82270132430606b80d90f4733a489a8d96813308ac0ac86630cca490c04283f5069a0fc421e819300f202e435987b30d3e162c33d85eb226a2e8403c80b90d661ecc3558663010a19941f883f702ae0264672858d248917ae3348667085602949378a1a8b17482c6db4589a4860214332866309c2032c1fa834507e20fdc0ac8d8f245e4994068922489c3490c0ac926b2182138427182f99952363c33d8ba1195210f403c819301721aec3bd87991b1e19ec33182f90bd616242c586090f461e743c885c1197949ae0428663019e035c06880d9244a08a400e80cd0882365c11e8ceea183056433186652486021421e819300f202e435987b30d56430433d9265044a08a401583f507e61104935926f82ae2e82936c031012d49ae1fb822b01721acc3d986ab013249a40528a1aa4d333bc67283a524cf16348d952658cf610f403c819301721aec3bd87991ad6498e2c685eaa183021403c86650cc6363c1128229045600ac0d283f31ad20fdc8608035012e33ca930c4af0281491605c86bb0ef61e642f5514f972e1c6e0fd85908a3b36fc30e86150b3609cc5cb413381e2051c099415980f21994331914f0a3a0564042844924720fd46c5834d1b6a00dc1d0871b1b8244d467880d1248a097c1348d991af208bc0d0821700ce494635186f48e3701e406c843123be09ac6d78191243d056628e914f00f2198c6dd8159088a498412f826904d609946cc8d791b5e362c06b81a1032249441e6871aa4a311143319250a4c3492c0ac525f81ae10dc90341598a3a36ec03c86631b8203642178159019609a413582651af236bc6c581a1032249420acc66302b217da918c42f069648761d2839482b314746dd8dc1085e036433180c506960e949188daf06620adc0ac8d8b243a45c41658d792483449c8ed916ea43b0e9428e8dbb069610bc331921d1b7610bc06c80790d31056619882b7065a370406c80790cc61edc1148d79033606946b3803500ce1a7c3d98689001e05649205231874a0d2c21780d900f2198c0c880b90d6e1ea439d921da3b60e528fec6630452069490e8d668a3b48c422791fd04ca09a412f80cb0186138c0c9914f00f21994331851d07e244d420383f5068a496467486630be2160492ec43d0d26496a674c0d701a233a292dc73b0dd20e541d0919d1ae549660c98079244a36140688031087a496a28ec26504d2097c0658d871b2a35d406b851ca4ab))) (q (q (ReplayFast.packedGroup 6 0x1adc3d4873b0d661ecc3a983a50cca0d2c90d46978132112c6ad8155074a111c2168079029e017c30e86150b362e546b482730d2d35a604c844b1ab6339e33185bb17312e5610d80990896356c0aa8447085a032c03c815b01721adc3d4873b0dd235140d0858d2462079490f8daa82ab086c0aa8b951952459c6c14b958132112c2218155074a356c223842d019603140a7861d0c2a198c2cd8ce7044a08ac6b4815b1b522e526b4c079222644846ca4ce780be35fc6b5858d236905560aa8b6b9952351a0aac0990896356c22384430c3a18542cd815516d6495c356c6690cce021c1fd84270d592dae1398b948d5b198c5b58b6f0bc62da20aac099085a01e40ad81571ad21ab40aa823d1a8d055604c844b1ab6111c216815519cd35a604c844b1ab6111c21681551b0d1ab6018834b07f6025435786ad0f521ed439d87551ae5086e10d80d101b2338403f80d71a92495c17d80cf1ad2496419091351aa9496602e825b019935a604c84471ad10c8630e86150cc643042cd8d531ab635142dd8320879336e46e285bb0791495e6a3823d19c14926677823d1b1146f66c7823d19e535a610d80d901a2035c04c8443234e36e46cb8cef047a2e746c443c98c3a185433183c91aed086e92480990436111c6b48663087e10c46ad91bd1b6702143328663088e0fd41a683450052007c298853b00f235dc6d981a1006e0e84033869f0f661a24372800f224e03c415b813b1a45492633280990436111c2988535095e021433183f5069a0d141f883f7032201e405c86b30d6e1ecc3d487530e764922929c0850cca198c1fa834d003e0fc4333825b0b12033406f90c6a49335cc1c983a10a7636ca10dc0992486086a922d0c12405490e332842d0a6210dc2189208a45f198c8de522784b6477a909c3a5241314ec6dc421b9ad2086c17d867717411cc613991f8843702643318731043636fc22591bc843735a403c819101721adc3d4873b0d6a1ed437986cd01321994904821b019609a429a8531095e0e4c1d291ac8e631cc46b48079032202e435b87a90dd2026433192131b7e35d422586bea42735a403c819101721adc3d4873b0d6a1ed437986cd0d661ecc3a982fb04220c4c04c86650cc6482491391a723d214d413684af057e0e62398c0990cc61cc412d821b22d236fa10dcd6900f2064405c86b70f521cec35a87b50de61b3435987b30ea61a7c17d80990cca198c90491e9074a35cc1c983f707960fec257921310a2086c29a822b0182112c0558cf28e630264331922f1b7e112c398522f9ad201e40c880b90d6e1ea439d86b50f6a1bcc36686b30f661d4c17d80990cca482491391a723d214c412f91aca44f19941d28d7307260f2c257821d0a6a06842258d7ca3d3199433191a70a6a14c425783990b0217ec8d6c53b1b89469e221844b1b8935ce33283a5072647a42294d698322026403c86650cc635a4042844707e20fd41fb802b069a35cc6a39239044e08ac21f84311b6e489c2c5803717a6025a6b9c665088e14d425780850cc60fd41a68345234e1edc91c80b90d661adc3d987a90d3e1cec2c5839307320e842c68d72a34f199422380850cc60fd41a28699234d35a604c91ad2406064404c807901721acc35b87b30f521d4c39d8d69245332a46c38ca90cca0d2c8d384431b120e9490dc45923d20e4a8d3c6650a6a14c42578393074a469a6b4cd690132486c0418079032202e435b87a90dd21cec33191131aea09cc0f081e30336003415b82c104520e6469080c724c1444e03c80b90d6e1ea439d86650696056467180cb0a6a14c42578393074a358e29d8d7699c7020c35a87b50d1a1acc3d986df0d3e01e43318225045208ac00b8027033606946ae8035001e06fc03380ef05360e8467c91131ae505661a5808301721adc3d4873b0cca198c2c68399095e14d40658229033644b20aac0830cc609645ee823d044a08a4115819b00f202e435a87b50d1a1acc3d986ab02b200d46da8d7519ca0d2c0aa41598d6a1ed434686b30f661aac03c8d6302b2338a0aac1550125486e03c819101721adc3d4873b1b0e35ac332834b0b1a0e6491884af1b12110c29a4d69813246b46df92031b1e064403c80b90d661adc3d987a90d3e1cec6b45217895e04da6b4c665069635a41d28dc52417110c8d7c53b0a6135a604186650cc60e4c03384af006200d429a8cf31ad2032c8d751ff8d6e1ea43748d8f01061edc6be8663232a09640ce822903be007401382b7058204ec69351bd84d217da8d6d1ad236710dc2188d87246a36e28d6c19100f202e435b87a90e7619942258535095e14c43318d5306960e641c98581074a17ec13291a78a7636228a7c44b2183198c3984db58b1a44b2270cdb500f2064417d84e09b6b034406c922889c33724270843f236636a63318ba10bc62e625c9c3f708a9138633283a1074a36d485d8dc08793166c190c58d172508f612c823c813302646ab4159806249b404983c902ab0554007409982b2490c04c84e1064236a406880d923fe099c3cc91669b5302640ac924309c20c84042843d032601e4332866301721acc35b87b30f521aac3a9873b1b52459c6c883251b5a469c8ff47a3845e1e8a6d4c43d248636a42704457874a0214332866308ad36a612d807903261e64397c0b90d661ecc3a986b70f52) (ReplayFast.packedGroup 6 0x199433182f905f62e2c9078b5902be058c33d8db702e203ac077834d1a1e0fcc029836d024d0be635c87970ef20f1c0f1809923fe148c25882f8a2ff112c10d90db8322064c6d7421b80f202e422481e304b6086a45cc6b70f521cec0aa921c83c7078c21690c107d710fc6ad41e383c622e41f58d451ae6436a2f2c5f71ab5078e0f185e51ae6110c6aa50db80f202e435b87a90dd22aee12e8331056e077c893819d22fd078e45c8abb1ab6097419882b7074a35142c6916f03c5179655d8d5b1a8a22e412e8331056e01e42c685e4957722e412e8331056e01e422584451ae62aec6bb8ce70bcb179405c4abb88962aec6b9c1931aad2aee6a288b900f2097419882b701721adc3d4873b0dd22aec90e800d03c92aee12e8ce6917322e404c8abb2182356c6b886650c3a18546b94abb957622e46d68d710132199430e8615088a166c8cf8d5a91732aec45c842d21b64304332842d0a6210fc8d650dba1b610f421f8dc8a1b710b486048b991722aec86d819100f2430405c86b70f521cec6b192678cca46b429850db8132199430e86150886112c8d38d771ae7166c8cf48b9957602643328d732182499c6bc8d771afa19ec0738b8b117222ec06682fb21b5499e0c880791ae6430405c80990cca187430a859b24ce467e2c68c869ae72aec6b9819100f202e435c87970ef20264332861d0c2a166c8cf8d791aee35f4934c67b0a4632241c8858317f60ef46bd519f832201e405c86b70f521ba406580c50132199433192690b1a2e0c64482fb063619ec6c5919f03c949a60c880790172499e04c86651b9247fc889c2fb0cf22e2a6b9c0cb0192064455d80790c42185422484451b7237041a580b90d6e1ea439d8ce723260e6469184af2225339e33191da957710c46b98d711576199493385350a6243042578537074a339c8fe5267813201e422584471ab636ac2c6834b24622e4c39c92658f6a1d126b9c431157635cc3328535095e430403c819101721adc3d4873b23f9497604283f0a3fb0e948fe4d7383222aec04c80790896111c05c86b30d6a1adc3d987b50f521d4c3a2873b24ca35d46be834b24ba35ca932c3a50c2a112c30e859b019201e40c880b90d6e1ea439d86b50f6a1b3404c866524ca0bec0b18b8301d6002c078858d07264934693526580f2064405c926723fd498e17d800182c60004033526181721acc3d9869f00ce000c8964b9387aa0f446c183fb047a33aa290c5390a41148e33d85229577026403c86650c3a185421883a5157643042cd8b931b5e35c46ad81930b1a02e464486b30d6e1ecc3d487530e76116428b91fc97272aec218807903222e4c05c525d87aa0fec912cd6b047a3392904c67b19112e4e21883a521821adc3d4873b0d661ecc3a986650cc6356c904808517260fc2904c43102aa489490e51fd87260e5c1a2834b24b609cc6df4abb874a10c404c80790cca187430a8abb1b5e35c40c991fd1ab6166c2c680b919121acc35b87b30f521d4c39d84590a2e0e5a8fec0cb086201e433184491b561a648ed9230a3db33ac11e8d8295770e9421880790322482405c925d095e47b403c819101721ae43cb87790d6a1ed436680cb018a02640a78663157648b48fe82290966066c6da8d14a4bb1adc3d4873b0d6a1ed43668191074a10c404c807907260e5c005816305f648948ff5209832210c46d4c0791b5202e28f6c0c90c421854889c2d5028136a622480cb0862086e33186b70f521cec0aa91db243905561a58d528133026410d8155019e035c06880d91a9e3524670825d00fe3554221921a972b055c3de4b5b8cca46ba1f5c6650a6a188430a825d066212ec16c4321817245e409a415b8cc648f20aac3210436055404e8d4e82ab056c04c866502aa14c410d8663247a47b20adc6650132055429885370a6a12bc03c8431074a0fac9178d5b08b21d5c3ad87a90e661cec35e83970172056c6d443eb874a10c4332809902aa14c429b8535095e086c03c87371ab62d6c0ad80b9172a0faa5adcda922251cde1d2843123be09ac1328d831ae2068439b8393068a0d2c92d8daa8e6f198c39e877b0dda0afc0f043218cca02640aa85310a6a086c03c832124a6096c39b9227240646d405c8b5b241146d60a787031a9e3566165833096b70d2c25786b70f521cec6ac83928e6f0c84332809902aa14c49298d5302aa02643328535095e14c429b83a5086201e4331834b07261cdc39d87b30f521d4c35b8453079602e40ad84c716b535a62c08d688643086c8da83211aa6353c3ccc25d0f310c860aa90c11ab610fc03c91b50132358c39d87a90d6e02e40a8815b0e6e1ecc355814f0cd619a433183c70642495c0438031012a0f2c0c489de9ac710fc3328535095e14c46b183450696496c1399213072d496e3328663243f02141fa521ba23203326b1c43f0cca14d42578531073216346b151b582aa43046ad922502aa02643328535095e14c429b90c11ab60e94889c43f1ad3339c1cb43eb887e199433186b30d6e1ecc3d487530e76114c1c9839707ee0d141f5827299cf1cdc3d9875308b1055604c844302aa355234bc67f08b1055610d8099088e10b40658079029e1a5c0aa8dab06620b2c15b8da10e0634840a3917482ab35a404c844b1ab6339c0aa4d698132111c6a9842d00f202640ad80b9172b)) (q (ReplayFast.packedGroup 6 0x26439b83b30b160bec6b891f51ab5162e30a861d0b36026403c86650cc62e145c5884902c6057c5c1800901de05c42f182171a1e162c115822f00a633cc07080a68767055415f800b00f2198c1d98d711b06356c041858d225a066c11384e1845644821d9c0990002055439b86150c3a166c15f807901721ae43cb87790d6e1ea439d8665076635f46b584e11ac649a46bc44e181961104671834b1ae90ece04c81e30002055439b86150c3a166c15f807901721adc3d486e909c21a5c91d80bf0c2a18742cd80991b6e0264000873700f202e435a87b50e8a1acc3d9869f00161994933858b1b9242ec92a8dbf1b960d2c1d98b588d2f19946c791cb0b1a2e0c18d8c8889c3026400081550e6e185430e859b057e01e405c86b50f6a1d140058663018a032c221844109c208a434b822489c3363c270858d23ed1cde30a861d0b3619946bb919f1b8905560aa82bf8322353a0aac155057e002c04c80790cca02e435a87b50d9a1bcc39b8d7105f621240b1815f001205c410b822b045e08b4672918b1ab91cde35b87a90dd2111433186be857f078c00080990cd6199431086151b5a0bec16a833b164e2d220aac09900f219943318737088a48d46c1819101720afc35a839b07421ed46c28745217605542fb8d53017e2d661e883f708dd1cde00580010cc635dc6c48dad01060994114822503221a5e0cd822b0d2d002e0f1800b013a002c00081e323c6365a005c1e31b22064403c800b01721adc3d4873b0d6a1ed43a280011b2e02643328737195235fc629920b09c11cde6cd8d970e6e110c6b1400b83c636440c8807901721ad43da86cd03c636440c880011b2e026403c92351afe34fc005816302be0e8407580ef02e2364c67f8053117312a409340018862000234bc07901721adc3d486e90132448c0ef82b7164d12c633284b08003078c04c861d0c2a000434b916721b91a5e0008b59074a0264332869721b6356c29a85311b6e12bc29b8d688e6f185430e859b0cca36446b68d9b1b32001633d858d191100065ac8663247a2d6491786650002064486d8535095e1cda000cb59074a01e433188b901721acc35a86b70f661ed43d4869f0d9a1cec374800105f635c4930912700ce01ac2c082b7000a17ec1c980c7095e04c40a08d1c801701e40f180b90d6e1ea439d86b50f6a1b3410880990cca34fc423816301d6002c0788393249a346245ccb59074a01e433180b9057e48e413291bb11710afe03c86631ad60afc9304b5983c60264332866316b232a46d491670d2e064486d8d5b1b06111c6d585bb19151a5e04c83a500f2199405c86b30f661d4c34b8c8e8003026403c80009b532d64065844b1b52436c6ac9170a2ff36642598d1896b3026430e861516b243762cd8d5b1b6f19943318c8f1916178c6434c539b220be46cd4b5981960e940f18663089636a40c990db1af23664196833106660adc5ac92411b152d6606580c50cc608a4112821b833608ac86e41e383c6086c2f5c431085a096c21b843d0a46162492245238cca37046dc92530a61086e0f1825b16b2086a17cc66505f619ec5c5421b83c6096c03c866505f20cc415b821b23be356c6db80f10bd6355c90b853484370be40f1825b06620b2c15b821b1952026403c85231ab636dc2f58d570886111c6c48c531b7136de17c81e304b60cc4165821b1952026403c8d231a2e16246908c5381720f5493286b48bd701e4923452380f2111488792471a450be610d81e304b632a404c80790cca0be48ef80b90d6a1adc3da87a90e8a1cec8bf85eb1b6e138429892530a46484c1a583d523d117ae03c81e304b6086c17c91df0172017404c866518a60bec5c588490cf603340738dc485f3086c03c82f9017217ac6d684431b5d17ae35a87b50e8a086c88781e31952026403c85eb09c2110c22391a707aa36e2887c44b088a370217cc21b03c6096c654809900f20be405c86b50f6a1d14887917f9b0636b46ad858907aa36aa887c07901720264332911318a7026433291ff096319ec64742f98cca11146d691131b11086e0f1825b16b2086c0f1825b06620b2c15b82f88437086c0f18ca9013201e433283a518a612c405c86b50f6a1d146db8d831ab636bc1ea853124a636aa6dbc6b70f521cec35a87b50e8a1b340f18ca9013201e433284e10a6a14c425792530726148c005922289c3026403c8dc91b1613841ea8dba98a7086c0f18ca9013201e4332866318a602e435a87b50e8a36dc6c18d5b07aa36ac042910e9b6f078c65480990cca356c33d8b8b05f6351a629c21b0963489c0f142f980f202e435b87a90d86344c5e681471a99086e17c81e304b60cc41658313236a026403c821b1ab612c46ab844718a602e435a87b50e8a354c1eac34b07a9314e5b581e289630e9404c80790c2a187c28784bf01721adc3d4873b096212cc68944b18cca198c258421b85f2078c12d8313236a086a5c9c4b302690be60f1825b05f22d660c891b485f345fc04c807901720be435a87b50e8a2d646d78d5b088e36ac1a58b9296b3078c03c80b90d6a1ed436686b30f661a7c17c83a50132498c2f5cca91b16111c291c6b70f521cec35987b30ea648a217cd17f03c601e417c8d5b0bd6160c0fd8db08963314c1cb85e318b10be603c80b90d6a1ed4366844f0a1e11341d280c50132) (q (ReplayFast.packedGroup 6 0xecc39bc1951a4e34842f3c5bb1a2d0ece06c842d000205ac2f386b900f602e435b87a90d860ecc2c68d271a1e1cbe16091c28bcf185430e859b01b210b406580c5001236fc6ba81551a42341c0d0807b0bcd0be689286210c2a0b740658663018a19940b78027045203d40758029074a0364227842d0002026422683f307ee1c0417c922b00f602e435987b30ea61152380c0010132185430e859b1b92362c6bc8d251a1a01ec2c681a10bcf0b040a185e716650be606c82f90d7201ec39746b9a31a363a17cc6150c3a166c06c852100f60be2290cd8f1ad6345c22bc67b05822cca1f5c0d9085a00040b58d4107d632a48b591dd088e026469e80b90cf61acc35b86b90f661ea43cb87530e761de4192852087d700046a083a501b210b40b586650c3a18542cd8d2d0b1a0fac8ee84471a7a0f5490443eb800208f48cd8cde87ab00046a08d2d0b1a185430e859b01b2113c2168099089a34f433d88df05f302e435986b70f661ea43a9873b08ad056e000866b0cd2199412f81630a46056c69a8dad010245240b7801b01ea0fac00088e51a6a1994040816f01ea34140a191f1085a11242258dab1b5e0d2c17c415b8cc6097c2fb815b02c6148c00086650c2a187c062842d0892112c04c83d51a76443c6dc912502de01f43808d2287ab00042258099089210b4062815b02c6148c12f86650c2a187c1ea81551a7236ec03d912502de3484380c4bf01d612cc62c8b7b063604da35dc4b324291a66310861505ae07c21eac0010896026421681630a46097c005415b82c6148c12f80010cd619a4332815b1a6a36b4040914902de006c07a83eb0002239469a8665010205bc07a8d05028647c40b5842d0892112c6d583d51b5d1a5e040914902de006c07a83eb87d603320adc66304be058c291815b0bed148e06c8d5482b700042258099089210b4062815b00f6058c12f866501721adc3d486c30a4634ec887912502de348c07580f50b1712cc90a8d0a8a470004332800b1a7236ec892816f1a4203ac07a84b3242a341a0adc16302b50fae06f818c87ab0f3c17cc3a50966019410dc39303c7454434f4163888a4302099c0010cca198c69a8d83010204ca0add0c102c6097c00080c50892112c0aa809902b5058e06880d92491056e03e842d04be000405c86b70f521cec0058d3b221e339c89291931a45055600086650cc634e46c38133a32205ba04cc195033234948928d3c8017198c8ed800980fa1a6491840018002033c06b80d90012002c6748d9700fe027413584452435002e004800101b2034405a80b3019e026403c825d0f320cc46aa8d5319c20adc03f823d223235340668d47088a356c1ea87470f521b0c3748abb1a8a0b2c0998d128013000406b8d4902b6026400080d701a2036400581550cca187430a86630012096c2c481631ab636ac2dd81fb1b6216442c18c8482c7026400080d701a2036400581550012096c2c4815b019e199433182fb170a212492c844302c60be489f41638132002c00486650c1a187430a866703e607ec2bc8dcb0b2219845c08b830b3e2e22004cd4f0132056c17d800b0cca2e2c3318b850c42187430a859b1706178c6be82d50012369a0adc00101ae352400080d124ad0556332861d0c2a198c6cb8dad1b8a492417d82f9170a2e2c6e085bb0bc636e45c184470a46166a005c155088a430400080d7019e33a403f8665013203640058d9105f6211c06682691ada44d46ca80b5016601e41a5815b15b245ec0a0894d027612bc03080eb0726058c8ab873882b7055422290c10002036406b800b1b220bec04c8665019e33a403f8847019a09a4310861505a9055600080d901a2035c04c866b0c1a199431086151b2e36b492482fb02aa07cc0fd82ad1b46198453e8b8905de25320aacdad0cca188430a8d7705aa368c004c2b915b100060f18001013a0004004842d02b5000600483eb001200041348663246d00062c5821b02aa00242168665087a00048d78dae8003002421e84370002078c04c82fb0d2e36cc9214697842219ac33286671b7644d41298cf1045e28d22c5c155001210b49178001086e10f46dc8db31b81086e004842d245e086c0aa42bf964e2f1210dc0090002078c21b843d1b2a36cc6cc4155801210b40aa843d043610fc33291af1b91086e0048001087e37120aac0091a8e10b4919400b9b2e35fc132923a8013078c004809d0cc6002413580010662002c8f082b700f235dc165922f1a46443c078818f2409002e005800904d60cc415b800100f2198c89386ed0ef61aec05c8193221e17da005c00b0002002413591e306620adc19683330cc6362404187b7226e08a410d8d76801305540048001057e01e400580b90d6a1ed43a286b30f661aac04c86650cc6162c6d68d5b07aa36ac042913508821e8c675458b82aa026417d8665170d055615f80790016055465480b90d661ecc3808d831b020cd413b400980020afc03c800b02aa02e435a87b50de61b3433182690b1600246d684450bf616042c792071b6100261348001013201e433282fb1092058c0af800901de05c410b822b045e08b49258d0b19de359491780510182029a2c5c2691952198c6c484450bf616042c792071b190ece8e08d7c82ab000415f807902aa02e435b87a90dd21ad43da86f30d9a1acc3d9869f0016) (ReplayFast.packedGroup 6 0x19946988d1122d6350406b843f01721acc35b87b30f521d4c39d815b24b60d141a68d3707420e4c25784b30a6a34f217cc001224a34c48b58d4101ae10fc05c86b30d6e1ecc3d487530e76056c92d8029068a0d3469b83a1249d056e0008d41087e34c406b8441088e34ec69e832509610566224922e800f19940058001000e055604c84470a6a12ec1f840078012002c09a86630cca021431086150c3e001c892816f05ba00a41fa82f90882111c6918d771b8a370425f82c10cf612cc58f4007826a00046a08d311a5a0cdc21f80d723f6055492d834d1a6e0e84930916f000e07820aac0011a8210fc19b8d2d0cca185430e859b0882111c3498d3b07aa22ca09ac6630002112491c925b00520d348848d371a6234b469780370742035c033869f0f661b9435f400b80160024000816b02b232a434c912507661cdc34c8665010205bc07a91252406056c09a8d871a42341c03d8033028602e435987b30d3e01941d292130ef214c209ac665010205bc0759125000205ac03e832101721adc3d486c302aa14d42578af50269055603e80b90d661ecc34f800102d64494332808102de03d4221815507d716ec6ad415b8d321994040816f01ea03ac8929203000205ac0ad807d01721adc3d486c306420fac2dd922d242a343a1f5ccfb0d76362a190c5e71a4d056e6c38d211a0e36ec03d814309660c820acc133224a0fc4004800b02661994040816f01ea03ac01386210c2a449416e83b324061cbc0ad85350a62131c29d8af50e360e949098dc51aee01f40ac870082b7002c0048133010244941d9866502de009c07580f50e5e480c39880b90d6e1ea436183eb0016002409991250e621994040816f01d6188430a82dd0766480c0ad852109c20b0a398c61f0c2a12fc30e859b00fa36fc6908dbb04e612cc45345219b2a45ec68c917f00fa04da0adc133010244941d9866502de009c07580f50e5e480c0ad85211ab601ec398472f8cc6032c114872e8d27020c0008663019608a40cd912d03c202648b783a50ef1163e19f82be8017002c917800b026644941f8800907661994040816f01ea477c132815b1aea348468382c102861b1a1f8c1951a250ece06b8d4882b70d2c21b807d0cca02040b780f501d6449405c86b30d6a1adc3d987b50f521a7c34686c30dd2056c1d983eb9a2a33e48dc921487671994040816f01ea03ac89281a1001e00cc67a82c1224d056e332808102de03d48928cfb02b6345a099c0011a51002e00480cb0cc60314332813302de009c11480f5224a00042258099088a002c86b85810b1e0fac6e18d891b72365c03d925e82ab148c67d8d171b1200cc90c400b8196198c0628665026605bc013822901ea03ac8928001089602642228523085a055403d80b90d661ecc34f83b3001634840ad8d068767148c6918d0b02b7050c345400b885a00042258099088a148c065800a826700042258099088a148c21680cb1a72002c69d4009800205ac332866302b6002469a88e51ab602040b791f1005203d46828143026601ec2dd8dab07ea10b422084470a4636b46d783a5032e29fa099c009026609646c1400982b619a433286670cc60ecc0048ca904b61a5c3d18699089e02141f883f50d264962380c00102d616ec6a3400982b60ecc00086650cc6002429a84af0e0202141fa802b00520d148848d411a5a0cdc21f83990e7a1dec3768ac7000246746974701876619940048535095e14c40ad800102d6188430a8701224a1a5c16e82590a76131c57a8d5b0e360e9490985bb1b111c6e49a896f06362522380d203000235046968d390d3216341a58bdd073234ac39e819d23e5002630a815b0c3a166c1d980010cca198c04c8009010a0fd40148345069a442469b8d411a7a0cdc1d0843f0cf60e5446f873b0f521adc05c80d10a4644d466f40098c2a056c30e859b076600040b586210c3e002438091250d2e0b7425f82590a42356c2dd82731b76348433d87468e03185430e859b000234ec6a08d2d1a7a1a64073867b0b1a020c12c88dd019900260ad9203000202641d9816b0cca188430a80d900120204892816f0d2e0b7407580f504b21484380807b01721adc3d4873b0d8647f439c84b322d9002606c9203000235046968d390b1a002234bc66b0cd2199434b4699800248421d9c3b30e8a032c064815b19521e8c8928665018a05bc01386990c3a185438d47a3800205ac69d8d410b1247723a2c3b30e8a1de606580c5000205ac33286630886469c2238d3b1b7205bc2dd8027045236223a2c61502b618742cd83b30196000430f87450b12371469d8d771b821634892867b1a4612fc3a3c4b318d11d16000809902b6032c062816b0cca188430a86630e8a44940b782dd004e08a42908d5b0d7316ec6a945218c2a18742cd8d8b0d7214823a2c42d01960314000816b0cc635046968d3923ba01f411e822919be066c0688db48e5f10b4000816b02aa01ec05c86b70f521b0c39c85bb1aea34843978d068e73349c687872f1af9055621680cb018a017c0aa8d6b1a2e01f416080b922f247121f5c3a501b210b406580c5001205546908d0700f600cc0a18a7e876718540ad83eb224a0be40648665018a05bc013861d01961c6c34c42f98196198c062866502de009c11480f501d64494000816b0c42185416e82f9088e))))) (q (q (q (ReplayFast.packedGroup 6 0x331c6ad804301ba0c9421f80830cc6032c22182251aaa08ac10bc0db224102ce0c880790cca02cc0658535095e35146ad843f19c2034c05c86b70f520d2c2c6873b073102ce041866b0cce198c8aa8224803b0014003819100f209b400e815f012e0164059807f01ba03342218d4705f60f2419b86b50f6a1bcc10b81a10481085e1f5821c816735140028216803b35fc5ce8d9a8013187430a86630011001e6a98005000e199c3358663010609941128229034a095c0cd801d012e037406684451a8a01e40c882730d6e1ea4374866323b60782003c0050cd6188430a80b31b2a361c17d82d5067636840038335159d0c96298853500b20c92059c0b3088a19948d7815e842f064403c866b0cce198c1298d4705f606846a4834519c208bc0698a37042e0f348e6415f800a04cc0af43458cca28d41178ce0816702cc6a24337885e46aa0afc66b0c42185416a858e8167001404b80590cca02cc06e804302be112c2988535064b131c039415f81ba064403c8d4705f6068413986b50f6a1b343798217045646c411e817102be0574078922084e7355421780b901b6352211ec04301ba01fc3348667236202ac8d2815987721082059c66b000a19a433286210c2a199c213818902b2112c29a84bb05ba02ca0acc66b0cce094c3328d4705f6355c27189dd16ce28d40488ce0816719a433384271a8e0bec0058d1301330b046a240978002331a005c6650cc62b8456c83cb15a5001600580830cc60964114801d0002001466280e3019a02646a08d2d1a7234d411e86690c42187430a86670b36163405982dd1a220b041928b33084e19ec2218d3c800b353c04c800b0cc6020c12c8229003a188430e86150b3602cc16e8005026e025c6ba8d211b7e09cc1608158812f199c334823d084e020c12c8663044a08ac11486150c3a166c0cd8211012e0cdc1a28d15057635ba1a2c6670cd2109c1608d2319ba0fec356858d063630b219bc2110cc60c942c69225066e35da192c6650cc60c94591433787f62c242f18b0c864b2cbc1e58b06812f01e46938dc5237a46540788096800b188430a80b305ba026430e859b000a35d46908dbf04e6115c6dd40058016198c0418259045200745ee823d044a08ac04c80790322001430a82050166188416e8337064a0eca19bc6150c3a166c33283371afa35e46bd84e30b062c8a19bc61f0c2a12fc332833716462c5c2c6922c866f138c6e4858d02b10016901800119aa0cdc002813781ce110c06640b38016198c0418259016608a2002c6150c3a166c00086651996336c85e800519b10266005866301060964114823d0cd2188430a86670c3e058c21381370896026469e8d351a7234b469d8cdf01660fec16e8d11097e0b042598b028133002c09b844b0cce19a411e8163084e198c04182590452084433286150c3e02646d58dad23da36bc05983fb09c6347425f84b3183504de33182590bed026603c809902c6198c005808304b208a411e8211229e46cc05983451aea34846dc8ced1b760b0407884b301aa04da1a2d14f0c2a188416e8079047a058c331808304b208a40cd822504562f741a280f10726138c1d9c27f057d0e4e6e08d6719e2025e1a5803b07f6035404b800f241a1aba1a2c6670cd2109c33292211a4633741fd8b6718420c6c58240b3804e0074310861501650cde0008cd71992330c01d83fb01aa430c04b4099866e34d48a78098866f453c86d432589c648841608d7885f3273418c89d684832e746be41598cee2cca099c4e31aad002e0058133242104d613e80cc8267351c00581331b5636fc17d86770a3904ce0058d471a9e2e746ad40b385aa04ea032ca890e59002e69490c11a8e112c6a78d531aae138c33291128013165c2f940079aea0ae46d04001800e0194005826706620b2c00080090e0604cc2238696801304d4000c00b000e459c00480070016099c6548697000204cc2258d5a8013001c005826706620b2c654806522e6002434c400b801602cc09ac007013a001c331826b247d02ce059800b000e04d404e4001800205ac35c8d46826b001c892826b048104ce89280651a26065c6ab40b38016019405980070002198c6968d310266020c89b8263045208ac19683310336458a099c0011a72001c33186991a5e09ac19882b7224e1bb42fb85f30ef611142c0873d246234ea032c007026a459c0998159026a0be4099800702b204d4133858906620b2c15b8ca9000245ac6998d111a7617ac0a383a501721acc35b87b30f521a7c361918700c9056600380d90f320eca09ac1330016001c09a809c826700040b58159195204cc2918d530766058c190c3eb1a8d04ce003815904ce0cb4335813306860be600391d104ce32a434b8af51a8e10b403d80b919ee00cc8a04159800e188430a8159026644941d9815b85b245da0acc00702b247ac8928241000d056600580011a6234e46968159085a10e42178d3d16b634ea0acc0011a7201f400380b922ba1adc34c8d2f0f5209ac3748155a2720cc2005c0070002188430a825d06620b648928d288013112c91740079a9e002400086650016001c02e8ca902b205543318665010a0be40ad816f076600a407580f507ea0fcc2168441088e0fdc190918901710c8635986b70f661ea43a986c30642348c2c58dc086430e9422a415b8002) (ReplayFast.packedGroup 6 0x56628681870ce2056239ac58720ed1cce013813c8e63161c218912c8e5f106c055472da0e61b147ba471f81960cc238dce8b045e09d2375c6eb0c1a0bca128c2ed12550936128867104991c567e186c51e751c0e066826b1fc510f621e8a648e03009c07e82af03b91bfe1b785db216a15da1d9cd211a3e0ecc7ba46c5857a449c36285ce8d5b1ab42f546fd8d82173a36dc41701551ac60cf8035043249440314271845e01ec36d800304e1024e01d819f01261ac410c46f780f608b40cf827086a30adc197427584ea0862125c24b0ce90d3e1a8834f0c51092e026824b083e02aa379c063227a173a376c7170e151ba601f86e5833e0a7410c81bf0d761bd2371c13d0ca60b5216dc21d0dea471c0ef42d385a6186c16d46e1a3520e5236ec3c304111b6e03b91828da3011419b46cd80ee49b2363c0012179086603d8218812701dc04943d380fa0f4a1e8c07d07a1025603b8094843b01ec10e416180f20582361c7af0eed1afe3d7876c8d7b1ebc3c145e58f52179235dc7a90dc11ae63d992008ba31ecc2e846b78f661d0a35ac7350e291ace39a86fe8d5f1cd436e46ad8efa1dba34cc77d0ec91a5e3be87508d2b1df436d46938f3a1e42348c79d0e9d1a363ce87848bcf1ee42f3468b8f721e2a344c7330f3519e6399875a8cc31dec371460d8f2e1c7a2e9c7b50ba518263d386088bd71e9430445e78f3e1822007c695001d1796348800e8ba71a3400745d18d12003a2e7c0f122b5088e04182228b9b020c873423f810608fa1f6c08507d902be03f80ae815701fc05545798c5a15e2158c63105610ace31882b287df02141f743f3810a0fca2e5c6630b9907c602e81f08453020c114422181060882112c0830449163e04190b0844f020c11344f38cca13ca2c5c6630ba113d633284f489ef199427b44f18cca13c20a0c05b028101ce02c8072815301fc05440a780fe029a056c07f015904fe02d813e827b016c09e45778c5a15da2bfc62d0afd15ee316857a8afb18b42be44ad8c5e12b22c4c6630b9d161633185d28a47198c2e542af8c620aba15ac63105690ab631882ac8a4318ac3304169810205a20b3c08102cd05b6040816c89f3199427c4009878e002228ec05d215513860008cd88963000466b4457800233521fac00119a10fc60008cce87d7000466643d58002332a1e7c00119910f360008cc28793000466243b58002334a1d9c41b0ce90e6613591d8830b06147e7427184e208621c9c55b00590d16079813a866b175c33a43218e220c7e3ce86fc85bb035c345423d8bb619d20c2cfab047a3ec20c1c1850ce6060a15fc2b91d6102e607580f3017209ce74581731ddd08f67c481a102bb01ec17d815d043904ee02d813a82bb1bd43d486e9224e0ae47e140b980f6064417d80b902b905be2c3873e82c706441608bcc82bf2a2437a40b9817208720adc5310a66122427b40b98dee1b42032c19100ca0c7a059c18f057a1b1a005c2c105723d7a004c0050c421854004912502b50026002825d0662001412e832d0016025c00286150cd619a430e80b9031202cc0b58009229e166c6ad8db702be198c0ab8a1482bf198c5cc400982d6097430e861503fe081400485931ab6057c2718db682bf35e46c58cf11ace371c11885850e7d02e607180050c2a188416c911904ba01fc06680b922c2001205cc04300fe02ac8d8823d08ba4692059c0b3229e0c82059cd29000a097433180b3018a351c2dd85e4816700146b9809701c6446412e807d019a10b46ab8d4719c2138c2dd8d5b02c609cc6aa80b907f60d2c35e83d10e661d2a005c27f226d00166a98d4f000a002c04b815f03ea02cc884819501d603d46a48d4d1a8633dc19a82bb22c9057e00286210c2a449416b800b0cd60cec04b82bf040644940a7816b02be026402c80810cd619a430686650c421874333914902de009c07a818d055e037405281dd0aee0dbc03942bf8cd60cfc89286210c2a0b7403e814f02d60afc1e780b3010219940b780eb01ea35146a18cf70582067401f81df001e2b0437640b3a24a344a005c0b3001504ce01483848017353c00280810cc604cc005415f82be0afa005c005012e07fc071800b012e038c04c833780b2435204cc045010219ac334866514e9002e335833d000a4494310861505ba354c30e8621036a0afc02c9125029e05ac04086690cce01f41e783cb1a8e344c04c800b084e10848f780431a8a068489386ed0ef61a540398363005a03ac0078cf7007e350a0afc3cb1a260264005c00b15d104ce12c874904510016000866b0cce001465481331a6a3314697921104d2057c69881f523ae0cec6998d2b049e34f419a822d0cf228fa099c1331a9d0c9663d8681178104ce6a9809702660efc002809702662dac17d832501ca01740394133826600140af8097032232a402e8d4705f607d43358667049e0c948b59203066e037403f86690cce02ac8658420866f0cdc6a480d319c10cde6a48cb122410c9633486650cce198c0228043234601248e7842913ba277c1e589d882670014134815f0cd60cfc331922f089617cc0f68133057d09ce6aa80d519c109068e6821c82bf0014059c1f9012d00160028d28803b01241da4005800a353a005c00b062e2c32003d11f017100166a98005000e064403c80010cca00746a4815f0166)) (q (ReplayFast.packedGroup 6 0x2c618682ac80d701ec17d824080033ec47c4806b03ca0344745806b03ca036400080cf1f56044c03f80b10096058c6a88fdd03020b6c38a839907663f8a0b1c0b1009601ac0f280d900023eac0d080cf02263f3c6a88fdd05f6060416d821d0dea45f435d81631e7603cc3a7804b1592029c0928fa304560a6c01a81be816301ac0f28fab049601fc06c81a10162033c7778fdd01de00cc38a83991fc616348ce873f0dce08ac2e983471fae013c36d424b80d607947d581a101623f3c77782fb01de00cc10e86f50d46471c2f28069071646720f2c1e51f11091e22183bf08e507960358fab0226079412582471c2e011412e81a1019e1c54079813b03fe0adc16491270dce1a3c10c822b05060ce487081250d6304ac219c50b0311091e12582471c2d0ece2c6873f04561d3c05342478096033c0bf871501e604f40ff813b0dca01ca0bfc24702fe474a16dc2490e5d092e1258e171dde07fc01cce8b1f8600e47d142bf9d1603547ee424b9c2e033c12e81a1049608ac10c86f5238e449c15b827f0651092e021825d0f0907967d581a102261cd40f2415d834205747e741e59c9e390c0aac2fb05720b6a05cc6970e2502de1cb81e481670a3c156406b9f623eac08980b9057e3e2412e806b1d1600c40aa406b80d6037c03f8193016e1e747ef805b0eca1e0c7f18fdd0b1a0e948b7919c80d7092c12e807b00d6039c0598155006200cc75f8e6f01e644743588ec10d3e10cc35c415580c61a7c8ac815480d7097403d806b0d3e456435c9127085a0adc059879905fb008409d406b80c601ac17e8031074e080476142fda3ca018c0188e928497097403f80df00f6092c34f86b9085a1e64059cf3b01663f0a125d1e500c601ac01780370066037c7d18ac904860804055850d0d9e05fc00082fd212e36f412542fd875a0ecc07982fc87670ecc39680b3082e41a2367cf251e3e0eb439c42bf9f121e6c15f438f84be0a0a15fcfab01720afc7e743518bae162a15fc1a100f60bec10e86f50d1e1a8c8e3838f1b3902e67d5811301723e2415f8e1706a21c54367808704ba06840b882731f86011407981ff0ea604947d18333053600ec118854b0dbe06fa344c54f0aed0d4638a83511d1517a6261813c86a3016412e807f019a10b41a881931fbe1d947f1858d233a1bbc34485e886a3016412e807f019a10b402181a100f61e5c8db8a6506a2471c37c8339224e086415b822b015614341a281868f3b063c79d4351834201ec8db91c706a11ba611586e88f2f01643d140b9822602e415fc0e31c2d02e67c48fab02260afc05c8e170d9f024c0ff8fa28173021c0d0817104e6385c7e7804505f6087437a917d0d76058c79d80b903fe04947d1829b007608c40df42bf9f56068403d8113057e1e6c3cb8e4f1baa0bec367807f043a37dc347805b1b3a10b4066825f087e398a3cbcfab02261cd67e781a105f6087437a91c7040a449c8ce82b90e690afe7d581a100f61e5c3cd82bf1c9e375417d879c857f06843d28eb905f6087437a91c7057e449a3d2c0590f3605c40d087a380f601fc8e9822b04321a3c8af8d9c8f3f09fc8e9479d80fe087437a868f22fa36740b1842d1bee1e6602d80cc8f2f3eac08987971baa09ec3cc47978f36097c0d0807b0f2e3ae476282fb043a1a3c21f8d9c8f2f05c43cb479b83223f3a3ccc17123a6385a3cbc27b23a51e462a1856a8f17034401880628f0b474c055850d030e0ce4141478384ba04da3bec127025e03dc156477b8bf217dc2aa858a8dcb0b24156843a807300e4372477981e604fa1ccc05b0731044e0898fba8dcb08c43724777869e0e0a089c1131f611dbe15e85ce8edb112c3a142cf859e0b24314476584d6434a3adc54f0b150e5e8d48396871f01ac1c7919c8ea703cc09d8125056e0a6c375c6eb224d024e11880928ea30a2417f474f82fe19d23a5c0bf065906060708181083202a2089c1131f111d2631586748e8f009c0ee4745822e070c016474384d617e239ec4bb02810cde02183368e37162c2a7855d03b91c0e11580aa82273eac0d0870301ae044c38d46b180c601ac01883a51d7d152e0d0915906a30d440ef41138e06035c7d58113087b3f0c03d81851dde051c79d80f30276447415b8fdf224e064c897843c830b05247e141138e06035c7d586b11f46044c7e186c51e76152c0708fdd01e6013409d82b7224e44bc3538063030a00dc04f88b91fad152e7e186c51e7603cc3588fa301ae0bf602681a102760adc89386e7225e1a3c353821900c601ac115803701563f5c20b83a51fb90616031806b006e0e6c1d68fd71fc215d42548386822b142433a41138e061ac47d1804d01ae3eac0d0807b030a3bbc07782dd00661a7c35086a722b2357c2e8913b0e0e077c8ce8219043a152c15b864504560bf439e8113022a0b7c13b473d82e2445c053473b834e077223ec6a300cd0456089847d02291ce620b8f228d63035c11686b088fb0a3423e85e70e151c0e7d581a10e063a2c11780d304e91c0e7d581851c2e0374021807307361c0c05a80db1fba00741e08fd71fc20d1c2c386e123391c0e06e804300e60efc7e180dd008601cc1cd805900fe06847ee82750456474c05583f702b21cdc79d80f302760adc89386ef0cf2115421684350e051cde03d818f057a449c897843114c9) (q (ReplayFast.packedGroup 6 0x1f5c28887d89123020443f8891172a1f5a448c1311e7d22160ab887f9f323cb415e8f9090e721cc457851b119121ce28888b690d3031405d8472871b030c01185ad03e1023e257883b05fa02140408823173a0e3427a84f70a1e11dc40b8521101e031405d808500fe00940098083071211b41bf808f0fe6224443f8869012211447528ebd042a0d74449408f901e023c439480f810a01fc40783bd076e108a407c0c50176021403f80250026203c06280bb010a01fc2ed89d690e712bc57087fa901f11cc1c18422871b12bc5ce88231076191c145807f004a004c041866f09fe0e241bf838d10e6203c3fd8891110a0d6c0488479117a3a8c10a88c0871b13fc41184af173a0e2417e8817113a023e047888a871316d4290408f818a02ec03f8075004a004c041808108da0dfc43d835b08a23e747b890491d7a063c078821307120e34047808b22952e7606280850102186429984f89717030c4e6867317130cc419e4b858b6a13525c1ce7f04623e325c0c67d11e52d660428083012601fc01280130bae2d6245ec0850106024c2c588bd0a820d845bdc5eb16d71a6424a48978d3217aa449c8970126224a5b3c50d084d2d6e2fc858496b310a4213846307052a265328a3505f62a225a4c68d0e212ce60e7824c964f0a1c08482a096470a1c1504b05861201fc0408b04951302045448a34962f15142b44b098ff222d410a8a658106299458481731dcd2c2603f80831d052c1e061808506620012582c50703112c0e1e585bc9577151410a85be9047021404084fd15751f9e3f388230f86043c3e748238216042441147e78f7a1f9c08687f295eb191c3d04ae18fb22b3c4514ad98e261a643984acf8c8e04c408584b50eba125a563c2a115831ad43b346b180fe008400980810d62060a55dc48309ed2a2653f82c11e5129fe0408f7e94fb1a4c3934a758d1a159a532c08301023e0245dc31b10c920ce45d831b1065090621b8240946b01fc04089df9f0a3bac0b98e8693bb02047c149d983fe0d0a36cc6310db1275e2398426939b0214040848909ed253631d828b05c60a844a4c6ed05892396339834291bf013c05548b9836206cc31448b381ce11c2453c199236d08ee12c823b108f06941104047808e01ca3dcc67d196d1ede2d28c0a8f6b168c2cf8c028f6719f460a47af8f5233043408bde8f5319f43428be08f4f15142b547a59e163c3c2dd8efe8f4716142eb83ec807316ec01c479d89c60f423cdc05102551e5e05f832e8f0b020c13180cc8f07175c2e5475b845e068459c475380aa00b23a7c28f061a0aba164c091080a0b240bb473f84921ce606f80aa8e6f112c85f47358a8615a2398c479092d1cbe24484f2825f03d40b34129825e0054094472d84ca08fa1c3c0e108e10df61be8019070d1c5607080aa8e07185c2bc46f98d6a0a7a37ac3e101691bbe3af87810ace180c24a46e9890612b2372c653097d1b7e32982d68db70c140e982b48db30c1433a46d1851e0ac2367c305055d1aee1ba857c8d7306bc37846a38d961c92347c54f0a4517a627f83e109e1179603c807d05b611ec3ba86cb092d152e08f84ac887b154c2a8802c8877120c27843b382420aca1ccc31f0e4d0e5e0878176872b1acc11b43938a9e15e21c5c28906050cde03e807b066d0db613f833a866f15142e042db88f613aa164c6910db10afe3388673084109ce27f84f68497013c054424186960e9c0f1c39503c6019a10ec5550a450866283818c8303010c054417f81f604ea0b7c52b091213c20aec0fb02cd05662ef842882ab15542fb41138202059a05ac48909f6149427840938baa1d6a030c167228e040c2784039845a067c13a400180023ec2005c079032244c2000c0011f56002c06780b50072018406c80d11f123f74745807f01263f0c0a381551e763f3c07983991fc604ec09e82b7095e16341cb912680733e24005811302b200e470b800b019e1b4201cce1703fe0efc0678073008600e4777415980163eac089821d02b2385c15f804b01e6033c0ff817f00e605bc0ae4159857e033c0d08e1703fe010c039815d04ba090410c854b0dbe06040ac87028483097415f81ff0342474c3cf822b0a961b7c0c0421d8016033c7d581a100f6044c10e8e171e7607fc02280f11f863e8c03982bd0772449c7eb86e7068e01042e9421d80023cec77781451f85002e7c4800b1f5610f400041e58aba0e4a0c2c4df0a69024e0c28eee8017002c70b406b8a1619d2005c11300163e2407186d103fe024c071833680173e2408980e31f560794022807303fe0904035800b043a03cc0b7c13b027a0b24058843a80d7044c7d580e303ca01fc035825d02de064c3ce914d1fbd05be7e1816f00f603cc3cc813b085a0adc8e4406b840a068403d879b00d605548458731211905560d0815480d706848309073086201aa120c0e303ca0114039821d01e617a4093421d9f8605be7ee87371e75002e10281ff034205bc17d821d0dea471c89382b7068a002a0bfc0e3008a01cc0ff817f23a602a43be82490a120db421041e583fe038c7c481e50306010c0398eef1f86056405586e91f4508660c1830904fe061c28680aa83cb07fc0f2809384e63a2c0498fa283cb06848e9822b04321bd435d81819f463bbc8998fc282df3ae4806908d046205ba0b1c07b1ac1) (ReplayFast.packedGroup 6 0xc3c14148318012115a3edce5f07fa375a3aec3a51fb116661cf8e408b2b0e7c72c43d18a9a15e21dec67f11e9078e2cc86170b2905561d0906a81930d2c1e840bd9bb637340b98dfe80b706f42b6400d91aa0e444544003801a000c0f1401180221f6a00fc5430acd004600d8011003e22bc02d812b11b901761ce8de080b702f406484c509a214cc438805b00b20e941ce8e471bf6396c0a284a91bc9007e05e805d074a007c268887680bb007c26288a9107204c426280c900b601642998dfa803f055402e83bd0b6a007c00885b1070621dc02d8059113220e4465835f1c820af46fa43bd82aa2e1405e84cb074a21c202ec155017a18ac02e805b00b2007c00d801107aa0ef425784cb106220d443a8149028e3b2c7a6812b024e0dfc3ae88c890eb017400f80111126407a41ac037075603640338431068e086a418c05d00b2383a3aec01f002215cc1c143bd970a055605e844f00b2277441884cb09a20f141ac805b0a4218cc3248155117e0ef43ae85871ef6051c83f475d906a2254452847902621d721dec05b00b2391c6fd8e69057a0ef2418c831017a0164290815510d70e941d18e689063017402d883110d61484324815510ea3d3c2c38f7a94ff177433a486b826221ac532c64b0a4127c6086849c915f193445741558192192c29940c78b2e05542cc40bd8fb6031c05e48dd80b621f402c88a39bd6376c0a28e1090fb21f477481471d9121f60a181491e6902f606480bd08e6228a1dec5871069031e3ed80c9099614cc1de80c702a621f245fc05d00b601647188f4f028e4082063c0c9018e01742c085f9115640c42c190329157161c2c690a8877b016c02c83bd20f63ddc0a38e64914322ac33f88a090fb237433f88be90e321f433f887093bb193429049c38e1a0a82464c30d216523062808674917b04343ab88b195821bc23aec4b50eba1252457c05d00b60a3c16c48a39f8a016c02c8e19028e3cf244fc05d113b15342cb48938b620e0a3abc10d0e6111f68b781e088a7114c23e87569123010c06e8072911f099c6ac488d869a0fb2442c3550c51220e02984a9070921fe27f83d902dd05f60be812e90e7119c29f486d861e062410c80f521fd21a6345870a8ac71c2c35a85e70f62158c32e483b907621a4480810d13e121a6084810f12f120ee49389c302162a7a419c05b027a0084066480f921e024447d44818902202e3298628900f0d7c3ffc5450acd17fe2ff860121f51ff6283853e8ff7122425f47f586ba16942b347f38cc6356c13585f28fdb19c43378189030e012c055472d8a9e024c39685228fcb0f8421447d98526046c159437386ca0dcc0164133802a04ca3ebc04f015d1f062a285690df31be43c445ab8c9216ac29041d780fe020c2ee81d704a91e8e03f808304fe072c1264539a0823ad411790568113022442a419385763fba044c2fd10760224582846d0992064c40587e50042004c2678127100e1f0408581311d91064e2648b0505fa064c3fa85390ffe085405d80210026020c26784d3024e1ef403981311d9a3d540a48dee8a7313243fa80bb010a009401080130106024c3fe84cf09a61fcc09387bd0fda01cc1c1813106be3b446fa81491eb9064e0c98b05099e14e23bdc0c50186021404186170c922d6a29cc0210026049c17e80c306622a2228ac10b0e6111b65c088ec81132e0404488ec88670af4835408981120c240618b88871b041c24b408f861201fc04084328113023c044819310760bf41c68823098a11b43fa438d900202240c9883b05fa0e3429c8157116d11b60628081113e14b4442438d83260bf403f802500262e2c5ce880b111a14841c4886d08da220c048835b06fe0e32236c4ff101d0e3673c8eaf057a3a6a047c089018a02ec042807f004a004c040850f011e208c5c58b9d09ea0e3440588a30fea223427f838906fe11b4441886d01220d6c2288ebc811f022441d82fd010a009401080130106023c28a877b0ff2227c45a84c50996024c44781270fae21bc1c188b102160d7c776477b8326021404080830002138c29cc0811e523e0c15e8f7e8a2b1f6404180810b72145429c84c510161fd410a81571f0114e60c980810a721f940ab89dd1e520af453f45398712085401080130106049c53287fb10d214e47d945158042004c406889f098a049c584408f832620ec17e808f0a1a145447188b7102e021404182150ef63d5c81e82bd20311dee1e5888a8a2b023c33780850106162406280c3010a020c3bd408f861202243ec85210c562c1c03f8081031619d4047850f0fb2148417e80c50186009404185ad0bf21e8c31184bf0a291f663258515913e228c28988ac811f2c1c3158675018a02ec042807f0b6a16c42f08473101e12a421140898112023c2878873071b0214040850109e9084e1098e7d07f239e2109c3fb07fa3dc2047c83b095e064c17e80c501860cc4299808e8327030c01181f1071a054e3248520811f020c040887f011a0c6c17d87e102623d62044c4af10760bf406280c300460204047852d011219240f8833110e621fc046831b1066055c402408da0c63dac15e9026811312bc062808f0a5a20ec17e80810a420e3444887d902623ca404487fb0a221fe2044c193010a01fc03a808302ae054c40688af0a2a3ccc7388f3b0426022404691d48fb3)))) (q (q (ReplayFast.packedGroup 6 0x1dac0c3875f07192f9e0de8acc960f030429a4a7397861a04647492786be2f9a233c46708be0332369cd2514e60ba449340ef81de1b4a300c6010ad1155e2ab8b069b270d9c2564d918c0e13a26c7c1c303a200b26c6c65103da362e2ab85969b1316bc2cb46ab8d6e1aaa3c7c78f1aed1a6e323869a9b0f324c6c2c67f19592f961b0835f17c9360e14382e1158d1e9e64c87a6912f225c24d4c5398a6327a6bfc14f030d35f62ce81529af706dc1564d798a26145c62a49838a26145c4c14d778a8a16fa6bac2df12751f060de87c09ae71c343644465802e009c095445d88ba11926b8c5a10e6935be1e58400973706f468246bf88fe144435f8b9a9adb0d844658d6b993215b26b4c18703123596025812a912704344494b7b88f22dea6b1c0c10a651be624590b889cf1be42734d61888e49726afc48b0c513576220925c9ab3148432584d49aaf11fc28890ea9aab186c2904ac7821a2b1a6a9c44707dd35462a6857a9a9f19442cb4d4d8f5a19726a4c01700560dfa6a3c553038a15f26a2c5b30aed350e28685db0032028c1bc8cd29a83111c29949d780fe021405d80c513ad2ad631a863b0c6e2cca557c13d05a52aa65548ab50a222aba554c5170a262aa269fc5130bc60f2c8504d3d810201fc0c54cd399a610a269dc42901c211ca69cc1d50af534de1a683ee9a6b19440f6854d0b52164a65cc4770c0e32e42564d338b5a054a3bad1d307891afe3ba86bf21d534c61a683f28df31afc3ba46018c021be2697c04b014d34b609d84be959f04245674d2b96921cd2694c04b01be029a62fc51b0a26317a693c17b0959349617182ef1275348e143810905c243d40bb4d218aa607142bc4d1f89fa120c68ec05500a212b25b5c7ff16d61e1a68cc6730855345e28691069a2b07c41034c978d06325a689c10d092d125623d835f092934461b086ee9a1f042c4974d0d8ace342e67187869a0f193416a4645850e19142f34d05850e0a7a67fc1e905a533ee32882d899f319446734cf786be1272563cac70ead33d632d856899e70a1c16f829e99df01340574ced850e0b8c14f488586a62212675c59d0a4133a61508ce30e2532be2a485e30b793256657867f192933963c387890d6a1a6467282a299cf07b42cb424f839e093a672c6070935338e34c849c99c30d542af4cdf821e0d8424e4cdd88820fba66dc36121c9336608785e499af11042394cb1860e32c266ac5a5152527ae2d289ea99a7487c220842a8a9714241bb854a99a30c1c3a4478f8f1e1af43ff4ccf982a32dc2d08cac999b313433e8c4a9997313433f8c3c993b332c666867d1939333664f8ccb8cfe1a0c6604cc9993619fc65e4ab7956e2f2e33f8acc97932f2434186850cfa2f2a5e4cbc90d021a1c6504bc997c619fc5e44cc7804e00a411480cb243d33160148019025531f62f18c7c9987009c87f4cb9820e0a825ecc68517b1119623280cc996309fc12b41af835e1d4264cc6990f0d322e3d6870d0ebe0a843038496990b073c2bf4c7b84fe073c12b45a78b4e054a62dc5e31815314e2f18c98985b178c6224c21821e04344854c1b891a18a2600c51b18b52f8624681390dc92f763878774978f182c33a4bb7976e1a046264b9d8512225a361c6c30f1e1702462cb9d0d0e23125cecbe10cfe2f1a5acc35f21c928b65168bd8959f0b8c59141d986f207642be48e9997a19f465d48e191de19f447448d7959a1a0454548cd8cfa2b32462cc9f0d022f1a449c893093909860d582610451226e566867d1595114e06c845290db141c436474583a21d120b1c19102c51c0607987009113036c13b4853888614ca138c0d304e116561d385948e5b19c439647e589fe1f92240c62f09011ede2cf87b6902b11e456747938a0a2d6237dc64b17391b3606886cc8d1f01e403e8d3900f634bc6548d2d2472350430e86150f25163e2ea868e866f098c11f41d78616075a181c2610b1d08de413807700f60c0c2ec85d5102a23340de82370df61c8419b4727809a0772201d25d07de120c1a684ac800716340014395918a19fc478433790f2214a181c82711c20e541fb807900f60cdc40a85e110a6100c144872706050cde4708337072921e603c807b07151e56225826501991e4e2c6859b11ad100e03e807700f60c7c3488693046e100c2e081b706b215042a4857b0b52235a34bc67d11e10cde03e80770bba233419b87930d2e100c1b0835d113621e426684d1118a1a0c4754395872a176c4444395919a01dc03d8bdd1112175c4708815066e06f41ca879497bb177c4444bcd8c4a165a5e2c54f0baa15e25e0c62705b111f607080ac8007000c23e4b9580a204b25c9d077210616ec8204b8b8c8618e431f8cb89713267c4ba836112f91ed660287b51801060606e8180970b01148644b09890613ca583c55900592b8607283c100e5088e0d58222953f175c2ad83df0a4517ce0d181f08be317c406585f295133c1c6ee81ff1ded23d602780a6877701241dd807291bb14340c648d58a1212b2465c47b0929078637381e09193137c296453d8a7a19d245fd08120ea16ec81f4197832e2e4a2e9c07b0342174a457c5771153188c25648a59c2a0e7470c4899883611ba44ac39d1bf116561d1859483bf06740ef48938ece1ad415248758c3612fa438c1bd054a20e65a4856c906b) (ReplayFast.packedGroup 6 0x22a6284837511521aea882c029091e059c13950fb87b2149c2784ce7810602140494bd388921d0a366cbd30d99183e0f685b68c17183c3058ce6a1eb167c4d14da99b522af2879c605053d41d620680e120e91dfe3bf85669b93105c12549f793ee04344e449959b9226544cc400781b6001a875d0231eca0b04832406b8c5e0c3c03550e781ee00b286fc62f05b2398c240813ca1bb04bc13950db809602ba86bc1cf0af317742bc4c1b983600b2737c4891cdd43561c284cd0701434e337867103114336317866509fa19d206ec04301b9432e02687149ce339c41a68004a1870c6c14582fea183112c91e4f839d0a05cc7c150bd8466034c86f50b38bb615fa80ec50b0959372e2c3901c9a8b18c4157866b0c512f5e2ea8d44969b18646e54af397ae2d3418d8af2800710fc00150a381a2019a817c1ed041140b61ae85669f0f3e1c816858d21453e1e2c38583205d3a267c381731d1123464688819037a20a2858c027024942ae0128380a14319f44d5509b8cfa286a84bc0f7024942361848188a11722e41104d558aea355283bc8b90b9941d6220846e879345241e44d37888234da833c16720670054819506185160c02824ca230de228e281ec055005a0dac6aa503585960d02819c0290701409e015802905320d3a10bc431042d3d0e7a482b91e85407e02490cca0330c3c2ec8dc2a01b16d444840fb81f604f27fec04502553f761aa84f709e615ec1a68d529f6317547d845d38a9a3f720f0c5d303c10db6183836c9feb22441034ff187c209ca4e1c10d138518062fe86009fdf0a1c1718ac688ab10bc22a4d5580aa0772381c1d31aaa0ab433887029fc704843a743558c4613cc27b83551aa53f8633185d70e911c0e38185209fbf0c140594fdd8b5215e27ebc3051f77074c059472987d213c2384cd330b62277428e8208870f10341c344e98e5213a2112c6790e1106ce11282210366148a1c9c5d50b660e4a7d9c5d90b66153c0e785789f63153c2e54b0989fa2c227d5c75f0e812b6656c8b229f3b16d44ee401191861a0c00848a18b5e078a008c01111413e660a18f3e8023230c00888c30a2e23ba7c8c14f06393e362c690668dc310fc0ce86e09f130e8484d43bd8a1643a2008c01107793d3e15d82b91e9d3e060a18e1c9eff189430b82d89ef70a242f340a98152095a63dc30718f5056605281589b1b16bc6c641d98bbe076235dc5db0d751f962eb87e49d1713ec7454a878a022a1a0e3c5dd038d3dde079813c884b0c2419e4423884a19bc21146e18b1a1b848c74f5f80a6438c0934f59808a01ca7abc30b03960ab27aac10f0de13d36029837e9e7b441487986f09a7311ec08584970ec2441244fc297052a194444f854d1b1a0dcc69c8df69e67013c02981829e5b020403f81889e4b01fc04284289e4704e416c4c1b9bee306a3efc7df10c60bac41440dd81ba02aa77fc5011dfd3c7e312861705ad319e31a8c669e1f0c2410c4931862e24c2785c5270a7d3bfe0b780cc96a30dec5a84eef865a0b5a766c483090e43fa0e3c553038e15e26fac18d031203d43cd4c7980a604aa62fc29721fd2f8e62f8df518f12cfe59f8be29abf122c1ab4c698ca6357a5c5cb8b18d13b0e186818d0312045c7614235842a08d2745c5250e5d21a643485be96f715241448b7a87e30fc474583cc9d971ad43d8865c9d8b0dac24284ac9d8702040164e939d263ff41178ff49d3f40d47f882331d3d330e66182209cff021473f4a2786320c5c5134a8782ca2a1a760c2590449202e244880a9d7f2cdc33a415b82b613d275cc25904be172a752c25904413a8e10a82fe9d374144756823320053a2e89b8705045e0faa741c1a5044d2cde59b81889cff0d340164e7d87e615441a6857c9cf3098c1144e71a4b60012737c35307d9068e25684c10c32189c24390af0346350609e82d88df318b4737862d18361be2633cb8b18cd32fe6a084f681df0bec0774ba3997e29aa59fcba3062a2cfa737c28f10151b8e37182d29b8f19446fb862895f3371c57c4ad1862e2b42731c2d91cbf03fc3144cbf997e08545d1486b90d6429260dc6531835386608b802c9c2f0a44149802c96a30c341b58b509bef0a546fb44bd897a12e43144df7852e00b26f2c4b31bf92d460908de495f32d4418d8af89beb145c62b4de58fb20acc148802c9baf048415a4dcd8ca6123414b86289b97189c16a4ad7862e0c6456b4b73862e2dca4a9c31512a537264c1898d0a3626124cac995168b14444c54aeb968a0c6c5754dc786320c5c5724b7396e2146c5b94dc58c9a36fa6e1c5070e9103de07b80f90c5137062ec86630ce936fe14b82d482b314340ac4dbd8a0213c256dc289050e2b6a543c49109e52a16543851b150931a631b8c689b7719f45d04db98c5a36de2ec830f0cc6141c33a4db592be1a044d54d25804234926d9c40b0ce928f65348681147920e641c829e9b633dc41d28df49b5f133c44d4ba997522b9c09889548feb15143fa4dad8c6a18e46374dab8c6a18ec59e4da98b3e2b0a2e0c2110b81319e31e8c668b830f1c2e04da397be0bac4d44d9d841a011c1044d9b8b4232d26cbc47b08f231526cacd8f0559249e1b089269a4b004c0958d3c8f4f30543408bae8ed7299c0de8aca8d371e9c46544b583ee0b621c6c4790c8e04c434d84b5029e)) (q (ReplayFast.packedGroup 6 0xdc1d5806691770e9403348b78a9e15f2456c0e7115922d690f83ef09fe13ca379c1470de522b612f91d883c708140fc81e2914722e4114488b880e11ba443c503095909de383827690fb03f472f4753869e1d4a437c03500cf0364033486581b61162431c07b23f121862038d3690bb1ae418e485b855a440c028812690b33e0c77448579df23c0c1168f0890ab2bcc5cb83151665213e5968bd1062a2e42426c84d15e20c6c5a5484d86320c5c56e484b95e60c6418b8ade9087210c5148a33063628fa421ca2714620c5451d427581b609d2420c81d12a625822f9c5f3041d207640e8944907f2be459f483d907a08c41168e76907b39cc1178f46906f206c4c0482f905e20dc4da810d135d20de084810b144120be48888f9021e24323aacfc1028e3ce222ac3f908aa16ec3aa926507a504b6029812c88ab0fe422a482d9e9e023240fc90313e604344e2481d926224ca40dcc211a1e272a0adc53102b6033240cc0e51eb1204618c8ad0901b2c545bc8315177120165bf8b1f062a2efa3f5c6d9061204a23e9c87d11451f1e1d2839d1cb91f160e28bc48f87005c01583828f471524581432982420ca2376d0f9054519060f6820c86530c342858d3c8483176c12042c588f6042c24b42418a120dd4792400f9702003a0ebc5dd18f5067e0cf87c3033e0bc440f419f85da0bbc3e3415b8cca0314042808102b503c62ef90b6801f03c43e282c5018a030c011859d05fa07c42968329001e215c420882d109e1c0c42685a110b2210c37684d30996372c290884b0a660b940cf89830119003e162852d0f8a003c02f824110c6075c42e452d8f460222120c7c5058a003c02f8333048223b40ebc0c30652008c0f880c5010a020c040859d041614b40e586410a42192c3bd819f0a6a17ec7c381d72126138c40c880c8483030c162833306521f1401181f1001e017c2ce88db106e0c5410582410396204410a88d30ef614823e2c59d02a623b2296c52d117620ba296c6ed062a20fa120c07f01063a8401880d1010a020c1209044858b003c16288ec880b024420242c5858a0084045813b0a5a16743e280c30026020419487d3024a1fac40286ed1e5628d40a187bc900b004c0108125105621643f0881b10091fae0408eda8fa7030c2ce87c501160ca41628021027614b403f80130102060c09584c50d02216441f88ad0fc20c540988f2a858b0084045852d0b3a1f1403f801301021f4c0c18107058a04aa3e9c7c7103e00840098081024a1fac0848eda8ddb0c5c18c882c8c83161c7c7452d8b3a1f1403f8021002602042968183020e04ac4ee84c5058a1904340883f10561f84456885905160c54378864702622522320c8870f860b9440e42c5903e1f1c417884110ca221c14486f10dda190418d82c5098a04c442d47cf88fe19123e2c0c313ba0cc4889452d818a030c05d87c50fce14b426288328a5b208c268852d0f9e0e9c3e447cf810a050c7cc8f3b09c620f23e2c013004204942ce83a710aa1f0c3e484cb09a204f43e987cf1d921cc43b386b513ba030c01187c516460af469981f11dc921562ce802113ba04ec43e483d874e21ba414ce811efa05cc771481b810602040848edb1dce0bec775452d818a208c26784c50a590c8619082349033212410a88b483af160c2c3901a801f03c400740758b3a153467c400f801e167403a81d70a9a206486b80889033153486b80c301760a0a0ebc00f00ea01fc2ce881b03ae177463d90d70c2e206240dc0c30176022414148198a42030c194802303e220f4431882910ae236c16f83151b9501d6061833100e9094e312857a80eb003c12988550d0220fc40c80751035206618a8ce711ce01fc0418215215a3a8481b872504661c3c7f98cf303a620aa129c86100fe020c04485dd060e094a03ac07f01062ce2007c00f01e201d447646fb8c362f320cfc085010218640b186fa80eb0314042808119d618643258075033e14cc0b1c4fb09ed01d667580850c32020427c80c3004619240f8861b06621dec05d8013222601d4269807280eb030c05d80210026008c2ce881900ea19bc33885df050608240ee82af00e63cb4268812680eb01fc01080130106008c0b186730a12143403a81ff04a6077409382ae80eb030c05d807f010601d410448198be22062443c887105e0b843e3488785be0bac3e2481991b2222c04288f3118e238c69f88b682c7021403f8427077e275a007c00f01e323b4045c59d13b9003e007808b0b0e2362045c0c3018a17e4061802303e20214716843700fe373c0408e010106389c0638e350b06234c2c485d90bae2044443833101e2024404581631c5103c60408e01004203c409d8dec8cc30314061808501062d6a063ce270b7638d2007c0c3001e031c3288330818f1674063800f01861982063c0c50186031a330c1ed066106fe2548382801f35f4007419f818a43bc298407584aa0a0a007c8f7010a01fc03a80830102167488c882910ae443c41e82fd063637cc6e88e4f1c0e38dc71f80f1057a0d2c71488191c4200ec0cf8231001e19840df4819810638dc03f8dd103e6072c71e822f1031443e2ce910ea2334464887c651221d446641e91192226218a88cc31905be38fa889c36d0111443e0f685970c4a0b5240bc81711c6085442a51078bb615da3ecc3050fb1) (q (ReplayFast.packedGroup 6 0x1dfe23c86430a860d7c3bf4f2d8eaa3852795cd0b0ad93bc67f6858d20153a8615d82b91ea1399e7509028992f0dc45eb40118996134c00847c78f8e3e247334ab19b364252555c5230b16099484548af8bb60dd428488ae803700a400d874f0e8a02ca554c8dd0a1a19c421546b38cfa325a0b9ce8d02e63bc221acaa915562ac2003c435000d034e0698eb301b63aa2069c0d301aa414a11ac6b304693ca60488e6c9dcf08b47484ee587060dfc2ed83d09db701e48ba46358c7218d2767d0af0959306e6348c1a9cf719f46194bbf8cca18a4248c491091e00b2109c213177e39ec1ff8f749d930c1c1a14eab9fd616347d64ea78a9e39a64908bb092a7254c0024de5972a04b42be49478a9e251a0cacde51cd106460c8818f032a3e120c8cf2903223cda71fc51d0b95377e7538e3f028a377a753c143028e3c426f9cecf1eb605246f94c5398a6326a74ac30322560b523cac0830f292ae61e18f1a8ee300d422942f985f21dc44f1422f9fee3a541178ffe95572ae428d8aaa97eb144c2888bf4822b18bc08a4193857a064a750c2bd1ed9016602c804521cd3a5e48c8391122539de2ad83e90b0922ae45590309ceb2be4483810f1255205640a8c6c85bb1a9416e4e738616072c15a4e6381ce11ca6cdcd9b19812ce61b08d0b1671108621388f5084139765818402928f073c4a34d918b42150c8164d0d8aba06d224dca7509352d861af8d0c954b3b2c3784a7b90222d8241bc0132155112622483ec9037206c41b89f902122a9a4f3c021024927563128623139f04e408249218bde0872274c15708f613a483042f985f21dc64ea877113cd23f6871812c8ee30c6c4e746d58daa23f449046d58212042c53d417582ea1b5c36a870f0ee2364415049f7860e39743d7492d925a27dc0858109154924b64bf8909021e24b272fcaf31351335666a8aca93ab0c5c18a89d49cbb132418388c49cb33bd47c08f409caf132446249db822643dc0b3494b86be22c247ec94b13b6043447e494b821e04244a54c9183f609841264ac1893a2b0469b484f82ce3a2a397c4bb02ba1cba426c84d109d27ae4f58a0a963f059c27b4101820205b231ac63b0c6a2c7a437cbe31921094e0e982528f8f0e8c3e3460b8b5e182a21bc3dd2209032621b80c8875b0eb44374e4f81ce35f2642c5df19092ee63318bb89c7b039c1c74d938a12364a1f8d15307e138de27d90fa97af153c5eb4dc98cc640626c5c03121452fee3278d8a870f11041c34b8b8cae2e2a439c50510e510ee27e843a877f0efc40c46898baa1a22381c5b10e052fde33186150c3a165c2f84bed81c237220d1c50303452cde14b8e62901719ac59b4701802a1c023efc6651015067e0cf87de971718d45c5451797da2fec28b8bf69c5301448804e27861e3a92445c4411115381e19c8674978318645e04557823e04642ab4e0194ea2d626bfc1071afd32161b785b319092f462d98bd09ba307b41694dcf86c2336c53aca750ec5093e2ee830704fe093a6e5c37d0706013c8674bdf8ad22d2469b4af7991e055c50d42eda0863adc117905885cf0bb45458acb05ce29da176cbdf15ee0bb459d4bdf85be0b8c5ef4d9b996a178c65d4d7d888a11ca6b9c3e1228d356e77f83e701991f961f090dd0922049c029804b0fc92ec62c5852304ca17e2550c4a9176106fe02981be907b2a8441e8e74829704c40a54d3f80a612a4871812a9a6f0a241514d318b622772687c20703c3099c0f841a18342078237cc28f0df122de2ea88b699e712242f44ceb837a1e043868ca1a1e615a260bcfed20060b047a44be597ca2fa41ae8c1699070c2463fc281068531f632b8c9c98f7132c64e4c519606157c8768017024920e6144883898430c1419e4bd186de42ca5e6ce5907f6395a5dfc2131edd2ec60298cc507052a86043883d1e8a08cc7a9403d810e08bc74f403b806200ec01e8e2294fb005c013812692f716b44ee481f903e25ec085810f125125ee4bd8109154122ee18a831b17611e7622083ec887310e43ce421b917610c410d45bf8312012c0c342ff8b7e29f417f4bb98bb233420a5c10905c2052c6b98b2297232b5c5764b7f97c632823dac7b516fe16942d18ca296ff366c6554b798b5e083a54fc02b0442089c1328a9e96b710f42bd4b4b990631f463f4253a21616cc1294b3f8af615fc312867105652ce61b0856686ef0ddc46a4b2d860a3f7c0289102914307b445042fba0ca410417d8f9a962b0c2c0e580b2960700a400c812495f32be4085810d138d2be64fa81091545238e4718eab1d2e08b47534af3943204245654adf8ce20cea56ecadd1da63d840a48df895bb2b746f181471e2d2b760a281431c892b462888c6e94ff314428b8c74947f31dc6bc8c8e947719cc19e4a3580520fb2519cfc71e7e051c70d4a298c32189c16b4a278c5a29fa510c30902cd27ce2aa854f0b6d260e0fd833a92c3177c23749538cc643046ad494981ce4312458c10f116212724a3c5dd0af90ece18683b2928b2f147ee4933842a430a498c14f071524461f08350921b038405348f78c4a185c16a48e78bba073c2e94841881e34c240ec81d10820c6418d8946867f0c2419f48e391c640e4118900091c708cc1178ff88f6f0c1488147b58f6a1edc60948db8be217e4224858a91b30f6c2eb821c80cf) (ReplayFast.packedGroup 6 0x40de53b82ef12813dbe00782f10db6442c6eac36b052222f2540cac514462a044998acc91270e8c1d38e4487a3140c2418b0909ee149c6ea404f9ffe1ea47b78893212640dc0e986570b3a35441e885db21c6013c00c834d10ee1cfc26c90d3016a43fa849cf6f1126074c2ce83d10bb635448718305056a014c0934ee5829e021c846404f9dca3d340278f0ea0d704a473650679cea33a2449c7b320ce06dc7b7854d0cae167444d867d20d6224c4d5506b86b20d6c8838c32a0cf3dbc2ce8d5106b2006c32b889b0cfa196c59e828719d204344d5506189f62c7a82cc681179d414e05f81eb1b393dbe33e8f6e98530d6c6144f6f995a169460a45718c5a15c47b74a27861e289a5ddc0c1050518de31c86370d0a2eea38ac71521a541161ab8df684bf097c106503d8cae136281cc0f7024d40de32b84dc95170dac545455386ea441a178c1d30aa5006e178801b2063195c800c4cd193932be1e38cae80eb12142438dcc803740043dc807500350bc632b801b05e23f5a449c2ef11250bc61788fff8cae3332178d0a11ffe19f463782ef05e140b628390e89f2708540ab8f929faf226c7eb87aea03709fc43b4fff98fa006c7ff87b90b46406633e84c7182940062d187b29fff194c2ce889d83da22726e6c1d5038a00b259fc32705a5154e007859d0af62cfc2a8c5510aa622f25f7c36917dd2a2e2a6837b1515368631686630a9e3732004c0091b413dbe24f86288df33dbc2a886f89ff343b407b4901920225cc04889169fef43b46e6456b993215aa7fac4fb0ce93fce00a80aa9fbb2c242238dc68b7f16fc055908c9eab35740024f4383661622758c6e920ce2c226e3c48309fa363658f80f509ed27ae4f582d89a3f3d843144435932a0bbc21a4cd5809e06325fdc62f0cca120c3144b41808a12b2545c62f1ec2371a4f5c28f027a03cc15748bd82463ac2305c4831a3d006e5ed859f0f72006c5ed85a50c161eca00dcbdb0b3e006c3dc456381f6061a00dcbdb0b4a1ecc00787a9003607b432886571b1a2d0444d401b803619f4637401b97b616943d98c7d00361334177867d189a0bc645e8ba080372f6c00d8c7d0cb6253c6d682f1099a25f2178c28908f23d542b188b0803707b43288c7d17b6169432b800f0f522a2c178801b13d6271c6c68b408037003c00d8bfb19a92a2e4fe8bfb17e50bc63d48c7d05e227ac48389e105122a2c26689f495170bbc56342f197b616940078bfb0f650946128895f05de2a2a128c2f104a13ac608d802c9d5f0a041a04bfb86120cf41938343050211843fe876511411d1629384f11c6e1ff41f183e719b907be0f78d4e80371944186828f001e16743a7801b016607b43a282d917f604f2305c59d03da2fec328800f0c1633e4450861d0c4a15542ac88f7218248f42228be1035201bc10587530789347e31786651a3e1cea72ec11900192d0614787b7168203cc16c4de7966e35025f7cdf718352d066c78fde929b0a2c0988af5129a1c640838f4295ff145c289851b17dd29ee13f8ff5196122ee3d98c128bdf17b42f780cc90232044573881111762d02408ca7b062a204457f4dd59cba354a536d033001924d60848aa48d87085436143bd8c5e0ef2491c93514da0b9449148ef820a0ddc01647db828e05146f343ff809e1cfa1fec1e50b09084e10987db028e0fee1fe83ff07f60fe475743ffa0d20ffc75847db91de1f6c1fc83ff1ba90ff6759907307fa41aa7d6d0ff03153e6687f908c869f0d3c0064f91837a20e249ac2df05d624d27c7d0270701372e1878dca9f13082c7c282089f0f082c10480491f0b038c0394f8391220862307c60f041d0ace53e82b29f030a0409a4ecf81be02b2006c00d1d9d1e560068794892300342484c1b801a306a714c00d1c51155e00685569ab700346ad4b5b801a2d6a7bec00d23011d4e0068752915b00344564dc7801a371a21ec00d0879056e006815a826b003409a4f75801a40f277fc00d1dfd39fe0068e7e834700340d14ec3801a3b0a37cc00d0df1385e0068e1696a300345a84467801a119a6fbc00d1bed1176006845c9b1f00346c74373801a0dca3c2c00d0f091d1600687448ecb00343b24137801a04da7b7c00d2171033600680cc88c30034230402d801a00b27b0c00d215d3d4e1b089629e9706f45ef4d119a2235327a1c7231f22061a70ec5df19a133d60de810f21fa1d8c3b3868d0d6a0a8c152860519e93866184850d1fc11a8e0ab82c50d46418211ac235162d374e182827f0685372e2ef80a504a908d611a8788980b02bc3eb804b0959244605787d7009a22da23acdcb08e91db62eb83e1122216242aa876c97d713fc1f0806109e9249e5f5892718091ca600684910e5200b20f2c00d03c936560068d94982f0d845d34bbf801a070c6c7855b177d1fae33887ea8eb7176c863415f82be1d6a5e6c00d023a386243ec87d027923be5e68dd291c30e848154193982e064c7a18f4a8dc3051c70e4347868e1b82461c5d70a0a1b6243bc30906850ece09083b30c4e4072008c10b16710036006801111c1003600688c30cfe23ba3c7c2150f1d00364708877099234cc0064e0186be150c7004f518baa19d2374c4fd0dd13d3e26f83ec9e93189c25647fb8a4a1fea7a3c7810ffd3d1618780a50bbe095a79dc121061a407479cc627055d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ce408d83330c620a6c1a1833d01ce09745da8f7d027a074c0f988310a7a21ec5c08598931326244c9851b13593fb656483429ec742b426d4c5b88160d5a607cc5b181d342e70b8d0a9e8311444ba44ab89560d9c4eb88bc9e733ce42564f318a1210a2746c50321b138d618289d89c5731fc237421d843a37b270ac5d91961087613e821d1fbe38aa606cd3309b12fe62c385832049087610e8e8c97e3161c2c18e348edf1b840a385871e611d566068bf10a362fe22ccc76f0eaa1664370839f1c291d561d087548edf3d043b785998b3239227a0c3a1074e3f6a10ec20113ba13620f5c1eb043a033438f8ade9d3334cc707421d8bde07ac10e8e8f87ca0332719c9dd1a66429a1fec46f088a3df406283fc9c631e2c74748db91b6172a132c265044138b62e58589010a07926f6c305068535b6290861b21c1318e029838292cf25a44b289631ada259a063ce331c6238d46f680c70b06318a5c9cb931eca420c8cb907e97eb43841488e0e85e70af4179482d81a23a12160cfed1d3208c480b408d905a02347b182c120411b863708f4091c323845fa4e2b86623082712c42b24b9380e0148019024d37be3be82b48dfb445c23746eb8e3e445c23942f385e61bac38e8def0dfa380a29ec53d08ce17825afca47042a2d7a711c595117527ae182828f0ca227aa5ffce25073a388a5face2b1c5d2bfe13583308a2f2bfc28b8bf517fd38ae1ce8e2a91c30e944704033806600c473640c7818e38b2853c20d03c20cea746d17718411f1e182911a8b2b16543e34e61828e0e846d8476f85ee1c74360876e9c1f343c19d43f187e20cea705c3a515b937fe0298055056937ae1d28e8c8edf37ac707876f1bfd16ee854904d0b76427a62bc3a5214d065673081951c16138c62b50c998da323428d8cc09127011c039812305691f6644990e687670c14864853b068608043ec90e10166189c3128291022614b41d98b0906ae102c6ae50c9860a12a42b991030bc202248794155a192055472250f389520e361b3838ca1df0dd423550e98bb604525fed0c317f9439e72483a520f942b68568ad198420c148a14a3f95a228fa62ecc5d0cfe31ba86ec9ab0cfe265a6bcc62506ad342e45e82ae993f042c403c35f1a16201a62dcc5b182928fe62e8c9f0a3628fa568cd7915a228fa864c3a5073a3902861c67f182942e638f8532855b0ab41578051219142de8128587210535ae1af8d6b16b142be02981bf0052049a856c9dd0c9a0a3c7ef830503ee27aa855c4a10c513eae1ad810b075e3eac24e48c18cca2302851c43d1bee1202849c165005942362f18b30a0ef15342d49106982f0d7460b48c18bba18b44604fef8cca23026bdc2851af53f7627691a0871b0e341574e75827e1f4a6c9c11f023210f26a8cff9024d2be673a8af912f9325604e80048fd7096c0f8411d83a604722a8c6bb04821544454438d8c4e0e32359c66b0fd509ee3598c94823b09ec194811c9187198c4614b2785c22c9a405c669101511562428d92813302648d1442f885e115242dc28f10b5086e1d2821a807b09bc01e489fa26e41da2e0c5af113d154e2d4855282b3372c2e0815899a7012c66946cf8ef204fc14986ce96a316a46a8427b86522d4212ac25704aa09ec11443ef9b8e0fbc0978fdc841309ec104497186be0d744b84dd78c4e121c2428d8f05612d8e1af835d16c5346e233853e98b30c346eb473981860cb22f5c41f04310ece45e8d8f05690e3614888bd06ee385a1b9c3050c4e121c2428d9485e3073c129c27f041d076e2838f0f01ea42320e4c2831801013e0278c7c823b04841d9901d03b60722027c04f099a31f47ff804f098e094c178811d009e003c32b867d18b242841b984630f5e0c342838877084a1ff412e82810a1e03342938c8f071a31ba1b9c67d18b2196c00d86570f5e141c43b827f028231bc2f081311a361b6208ecc7d023a013c26382538cae333400d867d0cae226c6378fef16790476178800f009e1ea436d910b04a60474851424384861ce2178c04f212617ac17885eb2126013c00783730f510bc61b882f086e71b6c885825314fa0a4c1b94c5980362cf22f5cc590bd5196687a899e8bd719f432b8a1b199a19f400d8b3d18fa19f44d5810b0cfa196402784c7195a19f432b8c6f0e6211e434c90ab11d215142f550ab85162e82851c3651c2d424e4668c7d009e13340278c7d098e006c818c67d167a31346378fef9fde26aa62cd031009d167e3dc859f19592c6631c863b163121561438ae2838343f43988c588153005c0e080a89097212c42a4c018be6083253fca7f0a2630025dac113025e0aba5b7cbb5062a2dba49bcf6f03a2070c49b4d2d89122a1c6964f6f861a02c415a811d1c2d24de1868bcd1c2e0aba407c80f126d0ace14882b29d2313345e44ce9837a024474846c385161b0a2d1c10f19d1013e3d985a3009e1ee20e4c1c91ec1013e3d9804f11ce424a691c5df022925367c38d50809f013c3d443d1960e14fa027c04f0b4a2f6c7b7867d159a013c63e83d11a46196c260867d0612140c5d089ab18de2534189833ca12b037c198833e9a47006c57bc67d16790f4602790931ede013c63e90950036195c33e889b167a286c5348c33012226ac691814f07a22bdc5d050958b3a013c84985538a9a154a849c5a517b5) (ReplayFast.packedGroup 6 0x31c6f6416f87ce05ba27cc3611895117665b873519590e3659e867f1651031e1c680c685ef0d8c22e83c485e71b847e440c7860a219c06390b90679031e3c78201060a070c0e8852d0f92342c43384d70a42185c02a85ab0cae363c07a80f90396074c38081f303fe0a6c11d877b217e0bcc1e280c711050bce85f823b03e608040ff88b3018f1e0c45a84f90b7608ec56481f3040207fc199833d06261a8c4ca89a7117e0bdc30686a51c62031c1798dfa8d4728cc3518bf10ede2fe2351ca7f172e311c5998c890d46284a2ddc9ad132a16ec4d3486798f601523e4c78f03a200a409380550f8f134464e451197c62dfc437851118e11e3e87080550df3186c1c48c9c8567245433f891e848b011c03980450569022612682570bb2228a02ac0551c6a0222109c39d1ee50226182834300aa0c1415a80451f09015602a83050c620acc0448fdf165a084c582850710ee109419382450cce3afc06f8243019a119c29487fc848b10941938877160a1edc08b828f1fbe0c14318902d0df2091449b8c7f18d203342ad85290a7a1ff2245c5d711b5084e04482b31fc63f7c26e87c713b90226159808910ee109412e8055160a0c1449b8c7f042600a424580cd221604ec294887484270acc0448877084a097402a84c1160a0c1449b8c7f0052122c066813b0a521ff425f84671efa185c1be8d5e823b021403f87c90426219a044c52d01120acc1828937039609fc0158c590f1d022604487030566022408e84dc811302246f6478f9d32137210ec4c519390226044878f043a01541008a6509b908761598055060a142c0908f3b055e37fc10e8381069a09f4140829304863bfc7d649eb86ba0d7c5244433a05610cc7b8478f856602c430d830500aa022462c8f6f056a1374290828104fa34cc2ce82911d4a18943138107068a033425f8447089616141ab835913d6430c3c749eb8f1e3614664880719951e3e6498c53171a29743c78c9a856737b456882b300aa1304329828f1fbe0c1415681f305b1224e0aa887b9cc22292129c253184119a633486650cce198c0028e711c4921ae1828bf4906f315c735444d889a0332159c055060a0acc7ef828f0ca6327426284b593ba0ab425a42b38566327402a864b0f8e1482159cc9d00aa131418282b50efa004c1598e9904fa0a04066877b8e3e308237dc4a91ebd065637d83a103291bee84283a51c99050e2cc8143114912ae05e83a11d1212aa36cc88d176115461d283a11e41050e0a184aa80bb01746f144ab87423bb21d9c02907050e368bb842484a73f7c8bb405580aa094c43b838d1fbe08044ee438d80aa0dce2128329a2ee21da129c05510ee109426c8fe322ed08761948121071907ae29a853e832b0e747284055843a0c1402a8c7f1125015610e83050ef61b643bd8055043a074c0e181950a5a20dc3db88c30bae12aa0cac1eb060a08743bd81c306e606541068dff04a60154685855b0766429c82988470b160cc456f43b38052198c1828631051e21ec3a943739bfe02141a68d0a832b074c2a8821d00aa07ac3bd81f304fa0a044f586cf0a5a0c140e18dff1a160d9c1d987b50ab600a41b988bb0476162c2c2866f163e059c1fe84a90fb21cdc6d8886b032a382c4c443b3860a1bec1d949eb8ef6087425487b68ef707ac2a88055043a0c143bd8fdf21c20ad4107820b0a5a189c14888bb024609f41408d0b03e227cc1f283df08de16523bdc1eb00aa198c10e83050c6207440e189eb041a2d4485387b7051e1dec08d808503ca0dcc314887b859a0cea3bdcb9300fe02ec062877b08de165443d4b938f6e046c18283731a1607941ab4b5183d627ac0e181d100aa154410e83050c8214b41b98d0b13e60f941ef8e2b1c4527ce2aa835693d701544f58305043a070c0e880851a160f940f583df050211bc2ca8551117527ae0f981c303a2015410e830513d614b41b98d0b0ab60d5a4f5c3050f6e27ac08d813d051e0b645e086170cc20d5c685477b8bae3cc2129c1cb04a515460f58055043a0c146b685210aa207440e186190c2e1dec7198b511a1507ae0f5821d060a1f1c36cc4a9056917167a0899683d7015410e8b9313e61f1c45b85b7060a438414882b502463f7c2968d0b0c36189c33184a70db207ac1ab85c50b3507ae63f81fb03d52e4e02a821d060a1f1c7ef90e1056a14b431386250522048c6858e9916a309f41408e8f06ad154618285210c360ece25482ae80ab08741828dd31ec6140c02a8fdf21c20ad404486210522048c36c8d0b07660d9c6ea85e0876701545a8820704fa2e4c91f8f631ba601547ef8089060a087415a812321c20a446858c7f16a2081c13e83b31726405c281820b099e189430d859b0b6e15446b0853ea02f0f8c0664db18cfa26ac1748b3c9727015410e90e1060a374c15a81230c4e3f7c04482911af2342a1d9cb5100aa3d8c10e850321c2188436c820b1ba60eca5a8c21d1ec6015426783051fbe2d445c9833b04ce0cc25c9c1fb1c452d467b1805521c218846e982911fbe0224182863106860cf412d81e116a214f244ac2bd0b3336c41d0889480ab08742cc8dd31ec601545c94f3983da27aa5c9c503060a12a43db82af0112188470b90f30db20dac2f045999ec6087426787c70b32388a4d6c6e11726408a2cccdd30f8e08747b183050a06)) (q (ReplayFast.packedGroup 6 0x4fc38042f7856a0be4283825309920f440908029027e1c0c43a80c706560a1430d85210b3a1c0412fc7c9109a212c402877f1021094e43a81470be2031c3d48d9b0f5220fc1958fd4828f031c1958875056a0be412980b1055e06dc0e98107022e048436784c909a604fc1c78147126e02ec3ee824508b9051e17c8253055e048415a86cf09a602c40e986631b86175c1be855b0f2e0ad436784c909a621d417c825301623d5c2ad80c7036e074c15781070242198c6e1838f0bae0df408b813f03a20cac28383e90a42097c30c835707ca3f4c1e890ff0a6a1c540ca8db505ee051c84485830ea90f46122881907a10fa626985d706fa06dc2ce820308ba259c0ca90ff0e290e3e3e4884d10220d7c24c425385f221d43128661126e006415a8507071e072c0e9891504a60fa436784d3099e0df444a438f92120be443a86250cc224dc00c82930cc60ad462c86cf1b921c0c6e184d304a60df444a83e907ca372400c90ff0a6a1c543fe42f797ca300a134c5c3071e0bdc134820692130be430d82b50a0e242448a82f9056a132443a86250cc224dc00c82910cc6141c31884c70a5a3d442db491585520a4c87f81868a5b1edc7c4852d0489097e43a80c704bd21d606388749213149469648e1856a031c461c4c90f5d0cbe065832e84bf170c122825e916b31346168c489167189c6bc48a383a622da2b5c55b07bf2a7c1ef4499909a1f24425880508f2150c2b58498828f3dac729814720c5171e5d880cb0269170e05f80c10bf106a62f881e50b8e170c06181a8912b189c31283570cc224da12fc89504d2097a44ac5f9177630023edc7d9103a213441f8e0b0b4a1f6c6fe488384060652402c80517220c6c56b8b4690eb34cc3d7486fa11a2cba435c155112a238242dc0e7050520561f48356901b39541d2908e8efb16dc3da8ab08807100c3be8c408fd7134c3d747c9901a2bac18b831915a91ef62f88c0f148a404482382311d751ede10787eb04151e5e1f4848f06ad1e3e2eb835104ca148a3bec35b06be309a201c35d06be30621f1c45509fa0d8c58f83e308050be617c876f856a134c367459f8b3e3302351c4630bae431a1ebc6230cc23d8217cc2f9048a031c03686db1bde07d410181d301ca03043cb80bf0f5e34cc1eb45918b223f9c1ce90868b230e8c1cf908487af17e41eb87a689d31a0460a43d78b2210dc755884a85fb140c29f42f9856a031c19582f90026008417e8127099e0be406383158f5223b217cc0c7056a0be415782930d9e132409f87d31b690be636d86cf0e0642bc15a86cf09921de4063832b09d218c415a86cf062a141419a8d3309921de436d80c706560f5c29d87010e061de4063881d05f2213435184371466197c3b78015003236543c786270efa2ed4279478f993e28b23bec80d16e62baa3b7c6310efa049c15480f921da025c31443358cc60cd218ac6cf056a34cc26487790e06041c06386db06560c543b7477b8cca3fd23b7c32b09d10c5618a870188ba36d218ac84d109610dc37c85430ace36441af8b6316020c545d946f98f0e1a6467b8bb68db70ad426786cf818e1eba17ec2fd00fe02043e9881d13be1ef2351c81d086e0bca2c8cfd307463f42296c0bf03e113a6408896d08bb3efc79b81471c25022631882451122038c05f808884a7385c54f8252886f212c2d0884c87af0cac0ca889310390456331811486c700a427e830587d22c7a17bc2831a290ad606388c484a718941ef8e16826b088446d40c7860a031c63f80550c62094c36d8e730f6e0ad4157852d03a2188430d84c70df2385c1b983890d9e029c17b845d0b220d8c21b846308460f1c1eb813506261a8c3b784e88b230dcc2f0867509f60cf41a1831303fe1f4c85084e888bb189430d85af0b221c0457f81f306750bde1298e73060a031c15a81d10f6e0abc1b980550c360e2436d81c30a5a1be426386cf1c2e0a4c312862711860bdc22e869b87d2418222ec45d067a0c4c27489d90fa5117622e86598e3e0cf222ec1350b9a1d0c2c2834d068608040ff87d30cb104d663f813506750bde312861b18fe16bc2f7859084a70c140638c7f00aa18c412981c303960aa4568845d022e109443b8b05179a131c19381f3040207fc09e80cd08c20b643fe8615078a0bdc293902d11be43fc869445d860a2b4440a885b0042031c63f825305520ab43bd8327019a03e43c78e370a0a01542308f9d03a61f247f681b7020e131c79c845d10d6108c1ac869a90d70c1442d802100aa0c9c2308867888e14fa22ec01b0cfa33340e08c9908b91e3e182834304a6074c40a8305018e2b4415482ad0ef6015442d813300420c9c230878e902b1be406347c984a6074c06388c300aa2b441548305099a216c156802102661dec193846106861e3e10081ff07891dee19d81f305a51dbe8648c4b1676205450c46598cb22e247ed469b91d2312c646869b19551be6266805484a7031c18280550c62438405986210c3618942668373207201bc1298305016601545bc886a89d324244c48993128625fc27489508d472ad44748ccd0cfa44345ed8d97167a1a8c5d040c780aa0c1406386f9055d1c06312861b1b111b863308c1a8353156c71681a90bf1031e02a80c70d873e7464e43df87be0d42351c5450d8516ee1dc83b7041916ae65f84f2818f) (q (ReplayFast.packedGroup 6 0x12d2185c1f70a410b4601482bf00720a3c06384d90c9a0bdc0f48f771ddd0afe01480c7051e440c36881d10f5e19c44ee864d03ee0b5419b832d019609ac7168a350b1100e601c8029018e3e747484291826a032c36c4039808a048c063802902360c2c0f28b150072198c1478631057e070c1eb86290c9a136c014864d0b6e1ed4155811b051e0a44063850307a2128c16882f31351128e1068b4f0dc50afe3318029051e2c5431880b30ce206a46f3864d057d06a60f381e9026901160148b150072440c36886710ce6070c0e881a90089126627c8c30886f2f3c3438c92862f0c5c01643ef8c46156c1c084ac870b0fbc4428dc6826707440998385004a0be2208ca0b171e30fc6408d39133d0fa67448eec87cb13343da40538b8a25b201cc28f03a61b447dd88a30726153c0298ce70ce202c40638f5f036a0dac45e86d9018201cc01c42b18c62048c08d82b087bf43b46f34357889614fa18cc1d10386198c14780c70c62194c37082d905aa156c09c87391b1d0c5e248881485ef0a3c05882f6836b1b4408d812303ca0a3c05880c709060d8c45e81e7036a087c19686e2860b0cb4182431583ca0f7c016430b8e721984182c13d1e3d0bde14782d5018e1b445a782f685f3070c24883051b1d0bde16c8b85040d0ac6339866b0ce20ac42af802d0c52128c79241ab9bae00346a290ed03550afe2db8f88856319c41b388851e62243415f42a7851e18c43f283e10562070c3c786230c2e3fc42f4815d054e3c7a154c44b17610a9e44f876c852713343d94291818e1ea208ac5d7022909b66148c0684d322941d0875c839721fc1f08bb0835718c43a982b0824f25947a9896882433d643db4105809201ca014c76f0051018e7df8eeb028a3cda022c26d095a070c0e883d6806b018c2648703061619ac31884cf06fa00d415881d1039500d618586730cd619c431886270c3618941544029818e1e9c43a82b5018e00d4185830d0ce619c402282ab03a607440828269024206ac1be838300520d3426482f9065604fc09391d3003a109a0d5c0c710ea01140e98105056a09a409084c905f20cac0d54269818e00d41958045061621d4318866b03a60744153810503960ad43d784c905f206ae0d5826901ca011a134c0c70656011443a81d3020a0ad43d784c905f2050422e80c71b69072e3bb81cb06f9041602281d310ea0ad40638105099e04862f887a906560482082c2b5006a011415584c110ea031c339830b0386074413482a703a60c3433586710c6206a41eb84cf0caa0aa4044829123a6050400e81051ae6433a148c7b50b6e0cac0a08105228e17a429d87db101909a600684cf0629011615a803506160c3433886cf0e06011413482b10c360a4414984cf0a420df417b91d300922b8473f90ce85ef031c43a86cf0e060ad426482690562133c17c832b052604fc09342a99556101c1ed83e103d509a615a86cf008a1c0c01a830d099e42ba031c7030616133c17b837c808b0ad436784c90e0621d4063803506160c34339804504d2474c158829304da0be4195816700c509a602282b105260ad436784c9006a04fc06388750e0619cc13682f90656049e1f28db4808b049c15a86cf099200d4185830d0ce619c4267826923a60efc154804484d3031c1958875056a1b3c2648703099e0c5a093c2b50d9e13243818875018e00d4195830b061a19cc3388127056209b4312829105f204d475c811304d2474c031c9df120e274c03189e484d309a471f8206824f0ad436784c90e0621d4063803506560c2c18686730cd619c426782f906ae0c62022c0450a7e049c03980f91b1a2c1a1abc3bf008a474c08384c90e06031c318842b0b22197c2ce90390a820d5c1c7cca3072231821abcbe50df2159a18cc32b09920c5e17c87790e010be6426884b086e1f24700880485ef15ac63142af82fe1cf458442a9885614fc7018d5284db3d24158425f8aaa2484423858a84a7094c18d83191685094e569831715d10916039820683970e0c30b83de8357220c2c841a9870240cc73f855b0b8d058e3398671085610a40728f7c828f335c2144121907e1df2044c1e50352020c716406385ca3efa01cc0cb0182236c14181ab040d00d617c82b50a0e00d449b8023002601fc7614035818e0ad43f58147056a0be431882530e060bdc3bd80351ce60abc2f083dd0bd622ca01ac2f910ea0ad412984c905ee123c318877b0e0600640158147018e0cac0838121007200d429685210396185c2f083570be23f4c7e88fd50746303a01ac0c710ea094c38182b509920bdc08382f9024200e42478029027e199419580351eae072c30d80890e0100e6426884b1022168412f4035818e21d40a382530e060ad4264863105ee1dec08382f90242167412f8029091e04fc01585f10656089c2f083dd1c6e058c0bd8035040a080c12280cf1faa3e847dc8faf00723f3a01ac7030bc200942f8817108ba00d4058820103ee09b423380e9019900d61fb862505520d5c3de8035201e0e9471040359c2600d40688e86806b00d403186a1237e02546f5425f871e35ec12f42f7856a094c3818029028e0be428382f71ce60abc7d686211b861784208841f11650f966ef8df286af105462d42f785f20ad412982f7018e0cac28384c907a221d43818107024202c40db838f0052) (ReplayFast.packedGroup 6 0xba4248865706aa0a4402182e9050209f464e8b05019a12ac25185290ffa110477f8be121fd12ae28383090b7d128e5c586570cfa3f5c4748ccd117639ec65b8c6f17420d6c5bd448181ee37921aac2e909020d52248c6510b522272240c5a903da25321aac657193a0d5421ec2e900520a9c85086571fae333457c82ef06c51046281853f09822c1a1f8c66b07e1010e17480430b5240ba1e5c4b70a7d09861308579038e39e447b404390ee195c64e804306ab00a415384c1171619f44d58a1b159a2e841778934808731f443b804283b7141c0ed8f988087010c18cc671068504e6329884f02721fea0aec2611cf20b52021c65709b20ba418c857d02ba00a409483cb170210f41aa8043040e40d43e990a086ab0c642be82e90afe189430b815d005204a41e582a7170210f402b805f00da07f416a82d9064e1e6429483430ce614fc22786570cfa333445d8e7b14363eac4d5415d8632195c148857d0c2e13ec1aa815d0ff613621e5d14713a90c6643b8ec9207a1f5c6a48291054e0c642b9822708210c6614885f10fae00a447e90e31a92195c113884f1cfa19f4474910d1cf62be418c8c8f07961e941198e928823238c88643df8352081a148c29118f90f461848fee85230a442ea85d30a9e0ba445b837b19ce0dac6fb83710cc6120433e8c1518de0e4465b429185220e1613f8ec885ef195c44d8ccd15f20d8a148c5d50cc618b4816854f116e339c17483930ba635240d48291026a0bdc13e8049040d0ba6014838505c740dc17182e912550e1657b8657193a0c2c283862d07a217741c283df0f5239f486c800515fe100e13f809c87bf0f446dc830a870b0e141e843d7890640741eb8f0e87a30a9c014863b0cba0f4418587a90612141c3d6872315021c8c3868b23020e061c0a78dbb23ce0e2c65e821514d10f5e46f80bf21290f462ea830b0c5a198c81687a8870b0c2c18788c086ff043c1b1c5ff19161972164c15705910cde13f88e70bba0c1c3168e8d0ef6198c73e85f119290c660948af91cd90c2e1538305805236ac32b867d1136286c59e82e30cba1eb43868b272141044e08985aa85f31b343c542f7a1c635241bf84910d350b5e402881105a30e4442542b5888a1082158cc4518720e445f442ad944626fc5178acf12390aae52583911481004600885fd1a2109ce33e8272854f16745e2804e851f13ec2794273989a344473d42439f62163c11080cb111908b68e9816283a707942eb8f2483a302bc00a8166836b15542cd41ab89fe08f2091c0911861031e32380c6822f013412140c78d5a355a059c5031d89011652b8091183d00e61f0872c806b1674344804e805321d43678029018e395a014c6cf006a0c34014828f0c9a1d3c0598117008900d601a8029035600e409186cf02373e7426a40398d9e19341478b150e0600e408d8d4103ce0ac40da80b28357048c36780290c9a00d401c91030ce219cc7ce89d703561352091c0350d9e00a458a864d051e3a5438180c709a614842ce84cf0be2048c08382ad03f607dc0e88c0f148a3e9c7da822d1f7907460e88bb7100e28b20e8d0591959048e367864d0a420a3c381863122061b4433581f707be048a01ac2b5007200a458a80c70d9e19342eb870309a614842ce84cf054e00d415681a90a821e9c083841116c22eda01ac029162a1b3c01c84d30e06133c15385050c620cd401a864d0a421674063828f0cc61b440db81d103ee080c16c8de705aa05742a0874b014e074c4b68c030ad21e1c5db869909d227941628baa83a712ac50585690f0e1a644fa84951409070e3b0851482f712441ee82731b7a05ec4298b66807300e418680c700520a3c3a780b3022e1b3c72b8122836b07dc4ee4133817601ca091c64d008b14840fb8d4080731dbc01c8029051e031c367864d008a048c0e982ad03d204cc18580b2826719cc196872f0dbd011601486cf0c9a1c0c01c8665051e18c40228133070a06d40e88d50836b18c401c866500521b3c326828f008a04cc1c28703018e0bdc0f381e91c06157c314832d10fa28a2099c0290c9a0a3c06391030da219cc0e181d113ba07dc17c82d91a8a05741aa404580521b3c01c8045026606d41558336836b04cc014864d051e2c5406380b305ee19c40f481a9065a0b5c0798304826700a4241882306c6046c6c781b4808b00e4014828f0d9e193458a8703018e440c36880450ce606dc677813313ba16740fb820305b2057418c8be505a10c6682c8c0709562832168c3e905a215b43c38bb70d322794872868114010b464fd89e9072228220e9c63100520a3c3ef84890cca440c36886730386074c1688ff719c22c7a168c029220619cc4e686d103a2194c14780c70c620c645df81e902720cb436f41238052194c01c8665051e18c441183d10236048c168838487a300a402281aa85f3124439c8b4c85a3208c27e802905f206d2156c029051e0bdc16c82ab055900e6470803883570a3c88186d10cd619cc0e181d303a206aa01cc6db007200a436782d10c9a1c0c147863114fa380c868855f0c5219ac19b80b285a300e4014828f018e440c368866b0ce6070c0e981d10d9e3e7432689dd03ee0b543a5873903560cb4065846f019607ac26a42bf8806249a01cc02900723e743674039857e00e401482d105561b3c19bc64d051e)))) (q (q (ReplayFast.packedGroup 6 0x119c1ed809f0ff91bd643b827d0dea3e022e2c32719fd04562e28309022a1d4a36cc6630c4606a421d438185c614cc22581e501961b641c041a78cc60a540f381a7117234323aac5431e951d4e43b8c8304fa0cfc25a474f8612320c19d83271ab51cee6da8317862e0bac39d4317862e1d141c88bae8e770c5c3a283911525171e4b689870722268a21dc64d0c560f7631186271bcd05ee374848309fa152c08c802d07ba05ec21d84f70b8e214c2114317955a0bac5de41e58dd2047c08c81e5062d126e3d78e570f5e1934014873b118a134c290897b0b3a36d43a7854311ae0bac0868baf177a0d7c23c849a8e9f1d146da47478a7617a23a2cbd505d62b0a39dc7af118a133c5db4739974e25941758a908e5b2a3c4b182eb17491b8614b80f30dc11ca66d18aca8e2b29846328c0b0e2a2b0a026c04d12191c560de8d6a8e07404c1d28bfe8dfb13f437e45cf9dbe173c76a47018bae142424185e907c2358c86284208b2715542c946418b5e190237ec4830b551be631783770d41180633e86008deb141c3a2852709121ff423084d88dc307b467d46db83d2081a36cc2211ced1b5602881dc8b2719440f685af0bde164a32dc3db1e8518ee0148362891b12344e7420983d20822300c7e105de20aa2d2c20504063d120c0c1ed0ca206020dac5ef03690d46013829503ce350204fc5d7219e148c1a8809f0f2913e625587a888eb0f842eb847485530aa429144ab80520a4a171c501150e13e2149cc7d052616943d984c7099a1b62149c2e30525116e43f8f80860b450c19e4293844a0a4c182862f08b602942ef8c7d10163a3222dc3050c5e0894149850d0612158463e84cd08b60d641b384c1037e18d478781870cba107c0a787ad205a3d1c0b5445b860a0894149830909560c1463e84c10c6a0c141128293020e0c2408a865d0f5a1e04386845b162e412433e8be68397175c0e543e787ce01ca255c50d0956061a2e3c50d083e349a255cecd11a9116e5628ceb154a28da1f3c0e51a2d0f5e30a8bc6860b0894149850d060a02942ef83091bea32c2182c8cd060a1eb4675910c860b19f432e863b0c0228c2156c6f11afe0c72149c657193a0a4c13f887704490a4e1828561055a178411283090b8e0ef486682931ac2001488b84b485271ff41498f54855b0ab4182c4cd0b8d0ab61128b050cae0ab4140827d060a033425a83e709b10cfe24185d2860b2c146ad84b4855b0894582833f05260cc42e380bf04c609ac25584b509da0f5c73b81650b0a047c2ae802c85271c7c37e87fc84f3163481442258f5200a432b82ad060a169402782930f663274183822b0bae198c19983f70a6e14142e284630cea04a457c8d0904fe33f406d8279044a116a149cc7d060a169414983050cfa286c32d8acd14d2323c67a8c4c8cb7013c15686f520622b32300c1bd0c010ab60148e7b055a196c32b8c9d21361b44156837f036e195c33e8b3d1a0a1c4c34c8cdf0db63332156c7a905c60ab2367c0510e8e0492156c67d119a0ab463e45bf85122152156c2ad06fe06dc32b85be8c1f3b2c682431193ee0c422c7c1090c722a921bfc7a9002331f41bf8fdf00220d8e46682ef214109ce4b9897906b625a2093c971024d004600886d4830337446df813c802300441bf80430cae09cc266818084e700441bf8fdf08fa233433e8e7b221a33a450d401186c60dfc00d8fdf002209fc26382730b5e40ba139cb8b04e500462c7801086c70dfc00d8fdf0086195c1b18181860e09fc1b68c7f0302183c103418184fe06040398e15049a005c73c43638022010c1be81290cfa206c77b8f1306c606f44f58a42802319f45538a9d13960044497437f80520dfc36786d50db7169414946cf8d9e1b6681888cc8d9f1b3c36ac04317b51b3e1bf85a520310dfe021837f098200a436a86d316323b2c36746d586fe0ab601482ad0b8a1b441718dab0cba1eb43c0870d0db21ffc36d84cd0da91b6e4ba8b0b164e27b236cc9a7142a2c9c59a42ad85c636ac4668d4d05c61c3467582ac8dab0d743d946d1805223322c7c67d189a30cc50d8a6906c2163a1bfc02905c60dfa367c99f14162af45938b2a86ff010c01485c706fd0d5633183548d0f175434346b38ce61aca366d14913b51ac622a88ee8d5b198c55546a180521cea34dc3b91f0510be1a4842e89f313e4394418f831e3b6a343c0cb1d4d191e0fb8c9082e305c436a437f8cfa0dfc62146378ffe007c65945fd961205f475845eb99d61eb22dfcccd05360d842b687890d6a16fa2e9cb050a0e1d1406645c79b5609ca2e2c62f0cc6176474645bf90360a9223ec7d708fa436c05686e90821163e08788708af32d2402d452d86c215b21bfca0d06fe2afa25ac4b5095513e6040808509e912de06e8182894718dc32e43e78a4e0f9c21d435599ce22dc6d08354887b11e47bd432d88fe3dea174c0cb0659010e02187a88523188c6c9901c8087010c14882e90b6610f4130c261049d10f6021843d06120ba4014865709460c9c25b82810d623274274c0cd095611843fe8527096912de43b843c8947109421ecc7d0086133421e435586f60dac8514113890613f40898bfa8087195c0218c9c866f142c00a811f1f59010e1aa84a30a16010c5828337050209f42558ecd019a1d1425ad0ff1fe6076a251c04304fe) (ReplayFast.packedGroup 6 0x1a410a8e3a8293016c3c3869911962642044c59d00520222053c001012e126c64e80291a663e744ee859d070a2be4044cab71996022424e87630d1a18dc3ff805b0cfe296a044c1e506be15142a18c088003052424d8001011214040b740898936000404b8c9d1a663e744ee8e19070a007e2ce8333005218ec15b801f0b3a11ac2b0837d00522adc6658089053a2f9408686ef04020bd402989670e8218341d782dd20b50226235856106fa2adc665829d17ca04340299012803f2adc6658be5093a1d8c346805b003e2982000c0011939017614b8f228003158424d8149000234cc24486530c56069c02e80971f3a0df4014812917ca2be4776405d891213fc2f481cb17721cbc78f85cd0ed900be2a8805c8003327404b80290252052424d85611a663e741c2800106fa02247678be5228e00ba044c56106fa00a4094834106320c9c8a3855b17ca0304056802f87d2281c776867f103500062eb8269228e0c9c4ee859d1f3a12bc01480890ce60d0c14081fb040a3e041ed8f431c9e2be409485b902be108c0538017005e1e3c11085410002074c0f2cab719960d7c5ae8bdf037a29120e9cf211bc20d2c10d415f8ad615841ac8383002e1e3c2a085670f0e338c66540898bae09a419389dd1f3a34cc31586631fc2381c044809b81820f6c15a8f428113175c2b5859d005204a42b085f9019a14c47a1827501362be4044409ba01a058a044c029156e175c5f082b703ca188c2e481d30dca026c1658e6d048a022477e8f0902be3c0a13ac38321761d82134c9dd1a660d0419e836d0e8e07ec14a8d06848b2adc665808906be2d720f2c5d7091606a44238206811315042ae808917be06dc02b4149812e046c26b4097893615843178c9d1a6619342628149048a025c24186fd0d9a0f442f0827f0631025e122849b193a13140a4864d13ba158404b8309068609fc0fd85e10eee0b6431083bc812f09140a4849b193a34cc13485f1098a19341a889dd1f3a18bc0148561012e08140fe809d03ca3dfc13a8b0300b109d62978a3f04ea3bcc0a28f3e84eb11ac3cc4097898a158432689dd1f3a34cc3178333005218ec15b877d04ea08043cb813d1eee43b404b42758ac200a41998f9d098a451c3be852f08d634cc2f883270c9a2774317809d068619cc18381e504ea436c58180e907e6113213ac0290c760adc1f782750959091664e84c5029219341a88d330c5e15842848245090605ec1b3c6cd0df90916284849b193a1934262835113ba3e74699802907020c2464185630a9601cc1a1827f03f6080412283668703052424d8c9d1a6609a4262864d06a227747ce862f066600a431d8561056e11542af838104fe08041028097048b3ddc1224097a28e0fbc04b887c87031584699864d098a0d448a3802908aa157c28485f1064e27743178333013a0c641a18e1d10fa173c1c084a901ee334c0924381805218ec2b082b707020fba2e7c64d201a07f40b18049166e00b21f7c52f0fa60bd44ca8ab70e3a1b042e7829d1f490e0632686f904eb07dc21d4269993a0e0424d41e5827a43b443e41bb93ba0d040fd82ce829307943318c9d0c9a126c262835113ba3e746998029029214247f085d71c3a1d1c36c870106820c9c2e68135228e18940dd8f771efe07dc0fe8245947e14bc5198fa5156e06f474b8a448377126c2848c9d1fc213147ce86631c3a1c042978d330c9a0d444ee85d70e8e16e419985610df21ac41658a3f040e091407280cf07de00a455b8fa5053a06f40dd8f0d04ea3c120a4c1e5193a193424d84c513ba3e740a4826887df417480a86f7209509a61c085611f3a19342628113064e0d444ee8d3300520c641a18673060e1e5436c81350182189413484ad1eee0b640fe879684d30eec3be411389fa044c37e812f02ce00541f74149805215840fd82050aae14bc3be87971eee09a42358fe51de6386c0a4805284d311ac13485168f2f14bc235879714661e660298fe48f2f145c43d89948efb14bc23590331a7e04f43e98053132a3f922abc4fd0aae044a1c0c9dd070207ec1a04381898a0b3a0f2cc9d0c9a126c26289dd1f3a1584184850b1c322ee43cb8343023f142c184866306a218bc3be81fb01f60b6462f838103ca047c66a4797861227744c182ce88ab2c0c22a455b8bf23d0c1f6802b0ab604d23cac6730ce21d0c7a183ed069a00ac00c8b0300191e263e989a88eff2b2c3b58bde8efb09fc14087ed1c0d1dde285876fa2523ddc0c3474f8502117e2f7859a82df05bc7c0874e859f371455740a3899219344ee8d330c5621dc2128c8304fe07ec1028f8103b612d422f80a30ffa111c418902d0876107c1678f7f208a0b62167c62b027a43b4167476180da026c07445ab8cca21dc184827f04fa14f47858f808aaf188c7bf80fb0b5509161bb86f904890cfe43b8425190609fc13e8ec1099a0cfc0ed875308ce22443fe90c10aae366c3da85b7106e413c5af8c108aaf19440f6859b0c4642d42ab841f110d158e243849f09421d821b3c309098a193422a8df70ac60b620bdc4830a9605ec2d5836721251d8600680a31f591b6e03986da8ebb175c06083db08be10822e2c13d0a6a21cc2e280cc8e8f09f419c81fb11ee04d223ac74708e9174e26489dd10ee320c13e81fb096a10ec2e9409f8bae21dc85a827d1f02)) (q (ReplayFast.packedGroup 6 0x10d42884089827204742648089038e406c3d741c7838e04e4461811c838f04e408e84c90112000416781478152073c5e885dd14f6093c0f381e9045218b4331854f128e07645f7411d811204e408e81c7028e2f220e3c1c7039e08f42d98260838f17740e78a7b03ce09fc127870909ba093c13f81cf06aa39e41a0405d8ca6017209cc08905ea04e4269824b039e3ecc2d981c704120c043d7424b85ea04e42698001059d04e617a8089027234c41258507066e1eba125c08902720cfc69887af01531774183827f049e075c1b68c7f0152092c4a38e78867f0bd409c80890a0a0cdc698825184a21ca219bc5dd039e18b41278a7b1952436209cc139070a0222180c229049d0b3e1678caa85eb0c0417a8d3117910c0617a8001086d0bd6361808904fe04740e7824f0e12136a044c36301110b3e55e82ef133d0ad614b848c82bf153c0af88b6848b080c2be40898112091469887ae848b022409cc001039502260f28089048a048e15184c9092213044968129059e286409c81231cda24440e88d9b0be2323415a8ee08247048c53342cf854612442608129099224b409c81d31b3617c48a38ee1191a286415ac157173d074e282862d0bb60a8c329854f1b421d740e98bb11a8e069c20383ca848b079412280888547132443b8c83098209f47c086f50a5212d423387fc848b132415a411586121094698811505450166122805909b102260f28089059e06a62d984cd035209a443b8c830dfe09f427441a98b6618b40d442699f3a24b409485b305ba09a45358a1d186a024473691d31d9e33bc10742698b660b747ce8c6705ea31b44d48acb196a312c5cf826919750bd67ce892d025224447368a670246286216ec4630bb60dbc3ba90c6859f02247ce82b48597198c2ea902c856b000465542a38ea6366c3f990e88113022413acd310922304c6368391196904d62ed83751a8e153c45b813503aa3ddc0d14089800232ac0008d3304e90166044805884eb0e3c60142698eae11e42a48b9c848b133c08a833e847b2f5c1c98da106ca37320d4c6510b8207b42a68d3517ee379a09ac1a9167e04d210dc54f11b507960a38c9c83a715ac0168dcd06f222da0e5cabd133e0bac5e7417b8c9a1314305835103ba1c9c19b416f8a1a08f20afcd49026905261b483791bed051e0008d311b0d04760008d86823739fc21341119eee0b4a053cce50ad9025e1af8a7480d3051c235403b8a160f440bd85e0804b01fc0098023010223440ee8828800318ec00088ed0076134c012802912f6132439d403b918a009600080c5018602ec0128021002600a42b082b71a663e740398069160a1324267812510660e0c3f38097070a030c06285f50ac201fc7368013004a0e0c00780230102077401d80a70222303c40388b4822337a40688ee11db21bcc6f440a7801e234c40988510eaa2b1204bc0bb002601cc061802101061e4c1fe802f023901a600088f3000219fc46340598c56141c04b400189360004014863b00d2016443b8425070a09bc18983090a0e226c5338b9f037a0a240538d37020e3c3c0c38087029e08e41cc8300814f1c44385831f0e4208e4772831c80b3126c1c280588147055c18e405980d200a431d80591cbe226c53381bd11d22e7c69b82150e221c2c34987211aee1d4433b8cc080b301a4014863b1cbe00a424d800100d2226c31d8a6700b23334051865103da15546c481bd11760d7c5608b9e814700a431d80a7199a226c53381bd0ac2028c2cf8b9f196a34dc14485430c7a1ad43048479098e31b2053c0290c76029a02cc0291136299c0de8663022219440f6855521be0a1415187110d1a01642ce859680b3198c32881ed0aaa437c313862f166e13041a880290ada0d644438b031c5201643a782068223133401480a78ac21ed4051cb9f196a150c3bf40698002126c2b0862b00d2141c04480978b56028a044c3850cc638642e9406989360e14000849b099e00a457c84cf13ba16742648f9d1a6600a40348089014e022404b81110b8e1c542a18bdf13c22e6464f8b5c822306f4053cac5100e2a4a04bc5c7137e291464f8a6280d3133c01481290c9a13241a889dd0b3a3e74699862b0ac2022403482011d4a025c1be80a71d9e39b408d81111df20d8454c411b837a08c454c83611e05025e28285d70e8e0cd2034c0291a663e7426489dd0b3a133c04481290ac201a41be809702222a641b08f2a8223044430186050dd904465ef8b3916aa2da41c88b64812f34cc4ee859d014e19341a88029036e06f454c83611672215c2a085cd15be025a053ca4f1672150c53040978c9a0d4469981a9026a0c9c16740698c56141403483348113294455181bd01122f7c2a18c4481132d5c5ba839116e101a62648d330ce21b64339864d06a2133c7ce80290ad61d7423a85350b8a21cc00a80cd03ba1b6a000c001070a126a000c0011939007e0f680290dc21e6c7fe820a8003029c000849b012e15843158d331f3a277403485e107a2007a034c0970002126c05383091a663e744ee850d0112041c08d862b066600a431d8561056e2adc665829d021a044417a860d0d4a01a422d8201040a0f3c7fb90ff1ad101a60148ab70a1a27742ce8c831a6617c47ce862b0ac20c2419d83272256027448e80cd1fee21fc7d6900d02920d7c6078b5d12d6) (q (ReplayFast.packedGroup 6 0x37dc2b882cd068100fe45480428077000c01b8503066e07b408a8003006e140c19b830303da079c698800100760d0416382cd007e083c0ea8571001900fe281862d03ee22a423e803f0ade0dec68f403f80ae003201dc1fb03e622bc5e2847d0be2366c725908320163adc82183a70462291a01bcd3109b5000e000803b07363e7403680ef00ce000c08381290d66044480d86f510ee141c64184b5064e1dbc0ed8f8108c2027c6b2804b0ffa44ac01380eb052e1b843b2844703ba0b6431983d7083e00dc102803f1b36006c8049023068e41ba01fd0252106402c83c907120862fe41a48041034100de1e2859d01a619f432e87ad0ebe3f2c0e088b48007019c077806d00763e74000800300e200dc1938461019a036413f81ff040a0ce405b86f50a0e12d43fe8187203e027c3b2844721fe330c45080eb007e366c00d8fc8807f409478e9083201641e4838904317f200fc1a481a0816f00dc01d806d01de019c001832708c201c406680d904fe3e74000879f01fe08141378071019a10b4230805f0736000415b892d1a023bec5448f171e3639b4067819d01aa04742c086510b26422c0f18f010eca02dc4318ba30a3e3c6208ecefb07723c4c2b285871949036621685371f3a0e6c000887701b203fe00d80db95f22ae206cc92d00020ccc06c40659dee42f40ef40378006019c077803b066610941b6803715f20b4c07d80650e663a9201bc06f06da0b4c09e802703ba1b72001c06701de01b401d8f9d0002036c1938461000609fc19c8f81006e1bd428387fd0ede112c3e988a113522e2c00d867d0cba047c48f4037807601b4077806701b6000c7c0842d064e118429b8f9d0736000401b801b15f2377478b8f1b04023bdc00883f70ee100de000892d1dd1000e01d806d01de019c06d832708c214dc000864110ee2be46ee8f171e0e035c77d839b0b763c4c01b800308623c742298bd307f23c5206dc333084a0b4c07d80db01fe2be4032c001056e3bec7888edd00ca3c0207fc36d1d4a009c14a86e281b70db408e82d280cf03bc036803b1f3a00040f481ed00ce04a4662901b0dea109464190d1058e0b340ed84e91aca027c8768d4b0c51019e0f4853707360ccc000806700e207e443b8461019a10b457c80d99e0e3c5c06d886504ee1d62033c1e901b211847ce800101fe006c03381fb1f91019e199887715f23c6c6ee8f0700ce3c5a07fc88f0f11019e1db8f1300ce1a9c383888881b3036400d842500020bda06cc42503d23e74000892d1bba0d040fd81f31e363bdc29b839b08c23e0478b842d01b20eb4354867908b103be03684cd0075034e6cd8fca819f18641ee40598be214bc288805880db1b0c01d40599b364202028c001056e41948208f1b01de3e6a01dc0cf03da014401d8281040a01cc00a813d1efe33e201dc05101a6033c328835100b20e142e681ed00760d0c33980ff19f62f0426c887700da02146ce406d852e01b407284111bee04941f140ff868619cc43b8891070a19441a881ed0666000415b80fb027a3ddc42c801501d601cc0ee80e50a7e2c1c26f89bf05823a7c5c191270dce455c0b082151d0a09c47db405181a6033c3288059070a07b4193803b00a20a0419c8f81036a03fc67d8f7f0c26057426c853d05f90576225859a81ff033c02880d3027a016419c80ff01f63ddc01d800109b218bc28188871c0e061c819841f10b204ae84d8a1880a30e14328835103da00041a18877040e0774393801500a204f451087d310b2241a067c03b019d047e4d085eb125d0476103813d0227009c00a81dc81a700ec0c080cf8002030e2db87b51f9102267cd80652081020e21685f9087e420a02cc4db0077195c01d8059099e04a40008af91dd100ee4ee84d50376020c21d80c3077a142c6418085019e0e1432684d506a218ac000803b0a5e0222067c30909aa19344ee8e190bb205ec08f82068187020c32684d50aae14bc0008089947e3f1a042c07307762d02041c9dd03f621dc326862b1a6606ec16389dd03f607dc0fe888f064e13541a88001010a0e142e680830186022462890aa811314bc3e989951f8d020e1a1867306320e1426a8d330c9a0ccc00085b90db2026c2358c0501a6044c235852f0efa055428b8082810b19343158d3303760b1c4ee81fb03ee07f4447832709aa0d4400085f90a660334067808902ba030c19983430ce6021400c8b03069d021690f855f010a18a44ca84a10fa5030e241836681130e142dc8327019a033c29984d50c9a0d4419980010b9a020c1a18a3f17d617f2042c8bf0107415481f86f7200d0006014808301120004698819e8107020c04480011a6a339c06280c30bed020e014808901020004041824f1a6202140f28e8b160a339c30080830102082205dcd311939021604480c5000234c467380c30042004c2fd80bb025604944118b050a5e021426d40bb800202240628ce7018617ec698800f03d616cc05d84cd160a1f9c79386011b3502ee062853309ae02162d9839b001e031405d808500fe020c120882306e211c408e8ec72152427c852904d213a035421741eb8112000469884db09b202ec06282411046140c23781ea8003022400088ce811300a404442099b3617c45338a19173e23a47c98c8c83b30c4c00241c78c5a05ba0b9c1731f1504e633f8a1a823b) (ReplayFast.packedGroup 6 0x1440a2418b901a0e8c1d38e50828b109400082d708b9014629084d3099e027c00081451eb202fc64180290bf23ff407f802703e2062c3a28eab0b0601420c5c00101290516264800109a605044488521099e027c787832b028a1a6c18680ff012a0004195806305a220120a2c4d311223c3c264800102821484267809f0a0e185c0c58671061a15dc2158145016a06220a2c00112461cb44088ba9175a305c7b440b5800202d42c88145109621342d08ef48317134c7c14189865620742c84095812a2502044c5a10112062416f8bd483131684598416989de05a206ac65700020a4c17340a58a1a0c3c05280d51b9500ae015801903b906066d48aca81b715242f182150516036a0bdc7b9196905ce7d4858d216d05c626f921e82df0c3c6e0416188a203fa0afc029000605020a3c3c3112104d6364814c82670c84146412596920a32091cd3306da17c420140d583160844498409f8c92193c26c400b839e321409290d70c2e002c290809f01a9002e31685dd0016073c09290b3024601644624123860e09fc0914125990a002c2d88133060e016409241338b621eba092d0e909b9048e33a841d04ad03564fb84d88017047c2ee861f0cc6185430e86210cca19ac47381cf21ae17c40688123000a39c44208407085a095c12a8647040a066c1ea83c9079a12c41da83f501aa0ae400541238806246a08fc62d014a202c078411d8c5a0b2a080c40708d6133c1be40e9a10212cc7b340d18c5a15f43338628812b24ac16f895e806300c406884390d560252061c4a918f102d605a82131ef102d61cf83a31ee102262d08ac28103005c858405187463fa2011d0eb1d42399a010c4df0a5d004601486630002008400184c901020a0413f82a301121304094805100460084014866300060204140808904fe0a8c19c83270baa048c02c821b04760042040c0290cc600840018023064e21dc26080810a9e175411e8491028e236c0e9884702bd020601488770cc6008400184c1025213240008081060e31fc02880898ca602d2040c0290cc6008400186530102022405ac55503da117a044c0210052198c001887709821324094800100a32be42638050810300a443b86630042000c26081290ca6132401183270002030463f86710cda19cc05a853f0796131c29281a7228e0ad4061855b010215540f680891a9d030e3b08314810304a41be8080816b030432984c900520004233846101ca02d410381ed018502d633686710cc608fc05a871b1cde1a8205ac0150032059c745855b0f3a097a044c2030e4e03a2040c37f057e24b47894021960a004c0148021024a01fc040800110b22002011c0230111024e4568356811300a43318003004204f478f8dd10cc101462db87b51e35008e01180511d5e0cf41a0867304fa3df443380cc804700a4011836d19ce004c0ee80210992109400084c10fce04943c98ef706fe2342028c0b50ca613241b68eaf084a00a41998001056e130409480930c4e184c312829502021ab42ea8adf1d4a161426385ef00a216dc3da902301124192049c029084a1304094836d016a194c19986df05aa44a41818093068201460f684c9005200040fd84c70f6a3c6c17d817100a1045610a8111835e1bc207fc8bb12da04445ae8c1505122ff407f84c915fa2fcc170831b15ea1c644e1811481b31c343af80d881ff03fc08ac4cf17d103fe07f811180522a4a07fc96d00020a242648ac717e503be2d8852081d7042479e40db86360bfa06cc2a10c0e344a06bc21510d21bc2069c92312a9033e0098132817706340c480f51ff902de7218e4709c63812054c0930d0e211a041c10f02ae34dc5ee82da80e306f43c840598c5a0162037c4091b6501b619582d70769019e00a83b280b3176c2344041817a0e940b9403f92de26941c8898a807711142fc4037918a000e0008003007600dc1cd85b30176133401f81a90036010402b81ff10ee04a406d405797a2010a020c001204618b415b820d0416392411d9041224e456434f8d8b1d6a2b2408b830902dd00fe80d8c85015100de0018d3109b2000401d80670036000c01b8491007e015c7e4403f8a0600fc021804110320dd4448875a80af2e2c00d8d31000206dc0ea85750346041c32e87ad0e1a0a947eb40418c5a081c02185db0d76381c47b4037806e000a01dc00303ce07b401d81f903fa07d4020806f17a2010c02c805710ee02a4134405997a2010c5e28d31000213341b88f6111ca00345ad805901ea2512020c1fd03ea2f140fc81ed1a6222440eb822309b22f140eb8d31000202dc2f88d9b05da299a01dc0031a6218b401d806d0b660bc402081290d66135c37a8c7f02de12d2036c0031a6213640018d310c5a136c281833700da0c240b7875280db000400181ed00ce006c01d81e900da02dc0f9808300e102de021809f86ea42ca038c0011c920adc82b8f77025e035c7b28f9b05e6063a036c0011a6207b426d8503066e07a40fb8043026a0dd423385f102aa303c7e5406784ea000a025c5d5043500ee0f480031a62000401d85b305e2012c033801b1e36135c03686ff190613a2036c0011a6216cc00d84d703d220bc16e804303e6211c677853880cf06a402bcd3109ad012e001803b008334c4800403b800634c426c81e7000600dc0598503007600fc0ea81f3001a))))) (q (q (q (ReplayFast.packedGroup 6 0x76656e83a31cb1016638686f1020e1434391830900b23c3c20781d9055909863a5866884bf195c64e801b0002097c6d6865c84bf006c000867d1356197401488cd04be1304626425f821a17fa03bc62d0901001e03b8006842f01dc10b425b80ee229a12cc0770ba109562e185f1007611144458e6884a312ac5ed424f8cfe323a125cc8f0cfe0c920d1c683034508de04b89a88457360c59041c392ee2c3c4f7814b186d036608680d8807b3a7c01e82311ff506a62038f4c83472adc56d822882ef16fc12540a5820e0292085ca9b13920244512407d8ce2107c869818d01ea030a03dc04f0cb901de34b88f10d0201dc42f40799aba3374247828e80ef0e5447584d3099e015403b83090a0e063c0bb807d00f6372412786650d1e0fac22b8cc7221101de1ca88eb09a601540d18827046e042c2698055099201dc1838251035208aa03bc07900ee1f8c3df81c3101108de8a4868e835318ac11b877b03521eec66c87d4835301e403b810d0bca06a43fb87670d5e0e5a128c5051c3908ae03c80770fde1f2c44081c383860e5a0d1c39511d6133c269805510421f343f880970345042e2698055099e042c41087cd012e08ac3f881a38212068c422422b89a60154267822b04a1042e2698055104e13242698055021608ac267825504a21eea12ac4c909a60154085822b099e025c08681a30fd209461848507031e05de0bb824f846e370a0bbc07b0d1e0b0c1f5410b82161b5c38786cb02ee043c24b860708f20a8404b87d082ef24ac28a8824821701e403b839702ee042c49541a38d7221e2069c0cb0cb502c688b83408027004c4f34097812e0b845e5809705c2068455b819b016216d407f84c907222ab2058c19b012e0b840d085ad1585025e0a2824f0b5a025c0008b30812f093c0a285b5049e02c406980ff099e13240a280010b622cac0a2859d0002150c58d8b11012e1452069c24f01a602c40d180011679068e0a285b501fe16c426482eb000209442a185bf1636133c588810d06be068a128c00115e20dcc4e8424f8002034c1778b3a81a70004069424d8e060e845ff424b853e226a121c66f095908f62e584490b1501ae2ec866300d50876260821c84530a7c55b42239072253a10dc5791735084e20a846a842319fc509810f188d083e2d080fe841b1eb438682a5113506d60148002818f1afc0da84e5018d08263af86ef21ca27ea0facac5009e2c5a0f9c00107e907be282891d0bbe36d40918cd083d7141c5134125824a35c2091c663024507963178e8c816b195c05a41dd8ab207ba0edc5ed11b1002e0e7800b0085075e325838883a7032c1f641cb851206f414687110e161a4c3908abb0cee3a8a0e4ca110b42282a022c04513fd07061838dc0837713343e341b589ce355a0d7c371006906761328242816b02d40ce41a98e6227c41ad8bf2834718fc23c8896834300a444d419f82521f4a0cdc14503360b8401189968337008c0148ab6828b008c058c0b100022ca2069c02914ed02d600084ab0da502c6000867f1679008e01180b10c7626a2058c5210c92134c26485c7004700046d88029004602c4264889a8163008c26482e101610226496906a804700a431d802301120b8456540b180022cea044c0010c762cec011c02300022c6c000815300462cc42698051872203fa011c4d301fe0b8402884d300aa2ab40988023099e014426980550252054c0008391103e050476b83a3073e0e9c7698ed1003a3762028c19d09a614843248029062d008e00080d3033a132426984cf00462fcc01489230e722a0c4aa8d8315cd008e069819d09a6051405f8023008e13240008141016a014429d84cf01121f4c5198029016200043cd8a8703360b945428a8c833729bc53c851b14e102c6000829b05c20bac3cd8aed15f62a1c28d8aee8113034c0ce84c90a42192400080b103160b7c0148088831724e41c8893c8163255c1c8895a811324941c889288047034c0ce85210c3602c42648001028a050405f80b509a6192430b80510a76008c6ce820f0a3a099c4488f59003a09342bd80ff0112238c42180631eda42440c4c4b31225008e069819d0a42186c05884c9000205140a080bf016a134c324861700a214ec12e8259217e096c07f846f1f0e1e0c2bd808900463fac59e886f115619ec13c4089800202240e5414581a6067429080b500a219242698189061e216c000814501ca01cc00b81f11b39062600080b501a6067402885210c92062407380e5180106260008507016a034c0ce84d300a214841eb864912c222640c683bf0391034e43b8b051f0202d600080cb016a0cc421240b5816a110c2838441033a148430c84f10c920004197800501a603040658c0105060c3c3a4824910d9034e05a84430196031423084410182141c44880731eb20054787819d0a42060c30c84f121fd02d6069819f0a42192430b819b000213240a084d30182032c07f8145203e02d20a2c001180102d621280010b2a06240238f590af602d2069c19f0a42192430a819b084a00042648141099e134c315850700520684338818f028a20740c580d28343030406588350ce9067e0008373033b00a4128419b80021c7a0c7c89101750146000805106520caa028c42500a2134c26480010282063c40e818b12aa00a4491418f8992134c2678521013e) (ReplayFast.packedGroup 6 0x1e043d5801b049a18e45ac823d0cfa02942a287ff162e0d640db815913c63dec65c89f8814b19f411e82650da213e412f87ad0e461c341268a17014a2e6211ec67d0332093411e86650d0a1a0c5c680d116a508f627c825f0f5a1d7c0dd80ff16b218e40cc84ff0cca1b4438687810f56006c12685df05121bc4083823d0a8a1ffc2f3835908ee23540598307176d08f627c86d10036163c0cc84ff04ca09342ef86650d0a02cc183895c8333099436884f904be1eb43b987230e1a1eac15b83f7049a04946dd80a504f208f423f85450a8e19f43428a1702ae43c418e84eb0a32066419183d324ca1caa13cc6d109f2097c3d6870d1b761c8c12680a504f208744fe86d109f2097c3d6870d0de2042410e898684f313e412f87ad0e1a1b446dd86f10e460934052875f037603fc092849513ea042433e898084cb195c3d78663049a034463e41bb849a06ec36884f904be1eb4391870d014a19f4342901b16a506ee36884f904be1eb438681bb0de236ea0ddc1bb0da20a6c57c424d849a4432128c4f1024909363d484ab0036000412f87ad19d61b42120cb090249035601480d4847b18e419641f5994207d2115c2b704a62dba017c0ff0ce219bc33384cf160a08ac2128877031e00bc12e846684770d6c07f40418536010211bc47f21e2190c3b4420d804e29b20f0c6210cc6000474a8d8081a3177c28280d0831727dc059402f899e062c3fe8029025200ba0cad06d20d2138c7ca418b832a062c2ca41958e7a00040aa418b8992133c10681551126062c53e8029005f2be4017418b800216b40c5859910d60aec0f08194841b13240aa8599112600042d6818b10d60aec0fd819510ee0caa0ecc1bd054907260e480fe8287134c07f8015027a050c0aa824d005e0a7449540a5851a1bc40db80a483a70a3c6db41cf851e3fe20e3c28f1f1d01be147806e834f0a3c0d341c5851e37020e0c28f0ef506b6147833483570a3c25e41a5851e3fda0cec28f205905de14786cc82df0a3c7034165851e409a08fc28f113d0466147908a81e30a3c07840f7851e03da068c28f21b102d614781ac81670a3c33a4075851e18a202cc28f0381010605a823680733ddc09e8487095900d6147803903550036006804303fe011c05887a8801b0a3c02c80430052094432b80750cc6153c63e81d5001a425c26084a90caa16a4344400d84a2010c01a807518fa140c01480590166073c2ea80a903aa0f1c677854f19ce06dc6d880ff001a0d642ba80d1055e0104276853f089e05dc38886910cfa10046194041961214ec33e81d90082242a068c5d50a9e0672059cb030165003600686e9034a08f203ac657193a130402180291b62013c0db863504f100d60218db1005209441ba8035036e154c55a827880b3094406885d500b2010c014811f00ea0c240b785751a420dac673850b1eea04640c3816503a505be02c825101a201d408e846b008636c407f86890406055203ac6571792047c12880d119ce01640218db1005201d41b5837b0aea05bc7ba8119038a3ec411d8847060602fc6ce41c58baa153c07f8265047a0594171853b096e1f620b7c251008615d43e2407584a20344673804300ea094426080d10d1200d432b8043036e36c4014901d020e16a410684a2823f0a3c068850b02dd03460148db10086013c0db86570cfa226c6d5860f16790166147804304a2195c2ed8375023e19f402c87a9197a3a0c1de83d122222e8410a8d4307ce0faa02cc24106ea0a4408f856b0389010e3d48251050636c40148309008614342ed82a70cae19f444d8c9d038e0f5c85a86111b562e8431080d10cba01643d642838616094212dc4ff0249094612887a8847f0a3c68e86a084570a3c03e902c8137032c04d41c3847e236a092ca73038604941b9421f861244540e34125845634cc643822b14e634c40148001038632045598b872036087c07f8a59037a049210fcc8f0456134c33f8c7683bf077c8e3825a83a7153c2ea823d108e074c054419d847a067410f8846849f133407f41c383862642125c35f01fd070e1258c8d0d0a070c5e1424b849e092c2678283005204a404b8ee8849f00a4559424b8496070e11581c300020a8c1278d311f3a03fc5c38a051876252c640424f8386134407f84c5053e25ec1278c4f072231d2151c029156e0a7e0148ab30386000426784d301fe34c414f897b002217c4014812909920a0c6818f1d00062d2c61d87f91296212214fc0291256263c4a78977129623fa141c109021a27ba0e1c1c304570a7c64641c380522acc0e184c918aa26441158d83164908ae0e184cf1875070e0e180ff005208ac262864b049e2adc5018b21187a263414380970b460d7c141422b98aa08ac647428381de31ca115c67f00522adc5018b21131a0a1c04b8b270e161c5c1418b8c8387134426984cb0546070c64782ad0cfe08ac4c642a380520a8a156c67f189d08ae33f822a8547134c55b429f8cfa323a123c0e50a76091a14bc0e51af90a564d5810d18990a4e1d887b4851f352c31880970c5a18ac05a89a88517329c2f18cac850718fc18d87a0838b143435d837503aa071472e8dcc807b3a7c01e8ee71d5109e632e87ad0e1a05de32b8176848b1754122868884ef175434482010af905de0bb88cc84eb08041a04271818639d2134c6430879)) (q (ReplayFast.packedGroup 6 0x68408e8011009604a428e8f1b1f5216cc1028ddd0572163478b803b1e39068605381c511d205ec2a4813f04fe00a40538225012e001488880d781ae020a0c0c0050de2020a09fc0a70341021e053817b04fe09bc0148225012e000c043889b04fe00a40538225012e001409f871103b2444209fc68d03ea1cd2043c3e5000605ec002813f038244440c0859f037a076403881d50e220d64231831f0d2608e404386a3084632bc47441c1800a226c0019111037a34ac0ec413f80061ed409f824b199904fe001889b10e24442053c029027e025c49584cf004616c42ce84d3000a07044cf897d0496029a0e0c029027e025c49580230b620e144cf816b837a247206dc99b122e26744d080db1275049e093827281d303a478d413f8992134c2678029027e141c1848b05031e21dc21283f5036a45da0a1c2bf1bb904fe2678005022f00a4083c1291dd103a61538f13055e0b046ee8f1701ca0412055c02915f100160748029000a2be2017c27704a100160838f0f2036141c017853f01c20c240c38005033a045c20d84c7099203740559075002a0c240c38229052e12e41284005829e198c30a816b226a00148a28327000207848f091851b4d045e58281b506e500be08385070612061c0a78117005e109208bd01b160a000443b8f81088e14a40da861502d6254c8c281e0805f00a408380e9228a0674017822511360434666402f8052406c78784d3099221dc641802f0a76224408b80ab11be050a074c4cf020e133407484cf0982140c78783091122061c07d822881d308940748109099e04aa074c0291b5d010683d84e31f2d00b64a7890311f2242c47d80db1209009e013859d02a600b2013c041193a16740118c9d06e2009a020d0010052226c64e8041004d022e13d8250805b022c016813d052502e63408bbc811700b41d8813d0202084c04582b70b3a148426281410c2e214c05c8255199e148c33f819b18a603a205ccc65041e3182045c02d011604f405c8b2a827b0dc487740b981720ec410740b981162cc2016c3b1005901c60ec8b4900e100b6267817b0f6a1ebc1ba818b003a08942ce80230052113c1ac802d0baa23a443080b91ade1d3434585830f4502e6281800b0a760942016c18b1136113c0418289005a09940f2819d22220704095840501720a82016c18b089e0fd404181e5033a44440e082c90255009e26784c10952089400e87d305b605ec0138015003204fc328802c804f1674267800f098212a400e82250fa60fd416d817b004e0b74281801d044a1f4c07d81dd041a04f216eca8b02810b6e26084cf00a200d2016c4c1095200742ce84cf044a1f4c07d83f5093e009c0168015027900b6007802d01fa01d42a690d503bb105c42c81830255009e01381dd027d0b5615c907c813f136404f852085a3110c46442cf8b1a4202166c5051a350b2e12d828d052903fe1d780fe85870e7407f42c1874603fa15fc3a101fd0ae61d280fe856b0eac07f42af874e03fa156c3a901fd0a9e1cf80fe8547137c249429f89be14c214dc4df228d0a5e26f90fe82db137c0b6412589e6049214ac4f502490a4627b8124851f0f64092428d87c20492145c52702490a0e295812484f713f4092427989f6049213bc4890249099633281248137175c04d41a9869a06a204ac0010129034e2eb80d284c30f0414b425f8a9e09da122c54f048905560aa80fe812703140494095812e0252042c3c30109049e2b0812682b3009c040813f0451015e62681590636015a127c9bd141227143e08a0e849b0a642af807480f70a24143807a8007000c655423d80062cea085c003021508a60018788844b000c4d4404580060112044c00301110096001802483eb000c3b541d5800612620e2c0031b3507060018af28377000c40141af80062c720d1c00316f9062e0018c3082b3000c589410f8006294a057c003198102a60018c70814b000c5b6408380062e7a03dc00315c9015e0018b76809f000c52b40438006360c59d403598da000e00187a880372a1c092400d8516328a005c4830249000e63e800b0052003426084cd00362e04001401b8016140c00d863b0c3e19ac6d283f518fe0212006c00b001a1334005800d006a130c00540358c7618d4005800d014a06bc32e87ad0e1a015c0db80290345002e01a800b009d00d663e867d02b2010c0db86d10c7636ac59e8ced0d6a1ec403d804f174229a40ac804303aa06dc7ff86d10cc6175405483c70f52047450d810f0106049401a81c1186602bc3598f2882b31b4431d825f0f5a1c345d082950de1013e0278bda81ab030413040a58cae013c13d406b99e60492027c0d5014a0934027837f09f2406c0c580a5009e0dfc285824d061e097c3d68781038a05640c58bd918fa1fd4127404f836e013c126818b00d606dc0ac818b044a006c12f87ad0f0215b41ae80ff099a089400d825f0f5a1e042b486050e1a00a4114404f8052013c27c825f0f5a1e0438681f483331ba4092418b89f23ffc12f87ad0f02006c052824d0f52056429681b720360dfa0acce7b014b066427f8665049a177c0c58159014a09946354159814a066427f86650da20a6c27c825f0f5a1e343c0801b049a177c2a287ff162e0d640db81590d0a02cc1838311177902960cc84ff037603fc36884f904be1eb43c6875f0e1a) (q (ReplayFast.packedGroup 6 0x11ac02980591fc9020e004808313ba45da041c009070a148430b86191a66277401284d100aa0cf451d8671095a15dc04086cf0f6d01ee69d846a80e305540388086804b0024012830913ba0c12012c0090a160c242688c83004a02140398ecd233100960048c8306121344267807b004a1964239405d80ba0652012c00909a20094041815480f701ec10e808f036901f603e893a811338e47178df90d8a3822043c0871cb60b0c732408785720afc84c408380020dca03ec93f121e01fc11a407b8012009428584d100aa133c10e861f04ca12b40108c831eb201ea012c0090a160c242688055099e0874012874904ca0084641810500f70fd42708071812e0162012c0090a160874184802513ba050425484d100aa133c0a98c83020a084c03d807d00820024268814501060abc03882bb0572423a03ec26700fa17ca041c009028a134402a8097043a253c01f808306363952041c03f05820c6c728407b801213440128c830a160c24254805500fa3672012c0090b5a087432f86670a160c242548d3d093e134402a8c83036a041403d807d004901fe48781bd127501f60c6807d07fd01ee004821d0cce142c18484a91a7a06d42b9865f093e134402a823f039a348c0e34025804a383a03cc10d01b204d202cc059168a266202cc51b00b101c615c8f7880bb0afc05b40598a26261202bc5ad0011010e13d8042809f002c045404b851a175c16582910c460aa2022c28d1761010e0b38290800b001415c80b68083010415782c11c89010616a8e488077050c78940358522354c092402f848615fa012c0b5040d007e74a81b1044d003e08680708013327400187ae800f0a0c0ad4005808241ca001c0050626000c1a04005827e029c02280430052089404b801f027e0044007804500860e140538007000a09e40128009005e07440978e6c805f09e414a80790a7d009613288e90052089404b86f105122174088870b029e205c10a8721048204940878277158e06d401d401f83021c2c39080a301050046053802911360e140538225008a003c0038029012e004411e80430a0a007c4748029012e001411e8b2322221c2c3908287010e020c2a990771d46015c1ac85a2803f0014591870b11d205ec2a4864508ee1c4434981c50b7a0f1c12887cf08f6009401a40118a0a029c00788e9008a010c0148385000e089404b8005002207142f88f1d1b4e004c09484c1036900460f6800522220604041870b042a1c84088838b0626053c0ab8b4d0249003e01480a71136003c0088045008600a40538007044a025c002801f00f61c2c38b823d005e00d457a8083063602ba017c0050a0a1304025828d005d003e00880a7047a029c1c28045027e010c0148225012e00140078b228097025c00f8ccd0e261a641624045800621da021c0a7025500ee0d7804f015224cc0d1402589823332003c003000e0d0200fc07b0541001e0148003014e001c012801f1135009628280d100b2430404e401f800e029c0018877044a00a404b8005003e0c4c198807b04d6098c150870b0e42020c888812b1d46028c47485d7051a162200fc313000a00444749111022a020a003c0a7044a000c0148097000a001c05f838506820c4c44d911101060cc40888011042a23a2003c0a70052226c1c280a70052089404b8003068221dc05691110256062c0488ea90a1e0014199801f08960a2c0ba81511d6e110c0038eb2803f21dc05680050f0a00f40db82a5001f1c4c34a8179222202440c54009809628e2001c029014e226c053800904fe00ec13e826f0052089404b800500060a1c591870b0e2e0adc00480a70052089404b800f08da3e04294844b006a05040988af50cee3d9a007c0a7015d000e888823d0022020c4749169026634d40de80028013003c26080a7199a0024053818b000a029c112800f0052131c00f87670d6a025c0c0889a803f08ec24e400f801200ec1408029014e089404b800f003e140c29f846f018a024c0f183f5036a057c38f845d1f9628cc33d80ae803f029c26c400f807600a40538225012e001426685af004a007c6818f1b001e06d2012c009050209fc053802906e602b41128089199a042c0218044801300ec13e8029014e089404b80a5004a2c147c082cd01ae45dc22381ed001206d2012c0a504fa0cc401d8029014e089404b81ed004a01740b380d700fe06ec009885881af09f47c085290599009601d865103da09f413f80a7005212440128f81059a06d430e815c804b06ec0098024814b141413e80a708da119c29f803b0052029c2368f8103b6141413e828104fe04dc2238425044a025c21085db010f000c057889b11d244440e5808280970244052403b84fe029c09f911104fe00ec2ce811d010e029c6908029044a025c0bd827d000a3a9402588e9038a152406b411d814e00a41128097010e05ec13f80050baa23a40e285492222035c44d403b810e029c13e828104fe00a40d08503007606740e2811d192e004412f804b020a13040ac8ea4833b029c112819d0052025c84185b3040a15cc72582bf20e1067613f80a70382140c1408029044a025c0028ec11b4e06740b790831e3a410c13a8d2f20163adc1189110838300a40538225012e001408e8c9704be0dd437d8f1c80771cdc01d853e8343021c053817b04fa00a41128097000a) (ReplayFast.packedGroup 6 0x1846998d3103fa0e0c3a088591f522a7c01d820913690066004846b000e006407284730196007c1a18305040a277200fc307045900660048d3300120064015801f0c9a0c14338806901ce02c200fc01f005711ac00386730812096c472830505362524000805c803f11ac003801f0ce20c64205830512920004030805d0529007e0048007070a11ac01785210032001421480690882014c05f80e70b863abc1f88331000200ac146801f009a081c16381e719c201d413b84d4809b0e140038029000a07dc0898fa9172a013c4df803b85da1634508402b86620d0c1f8838500520a7c026811900aa00ec015817080770024000852103ee3ea41c28007004a00a400281a70daa013c01d8a0700b20bb42c6821080b319fc4e04055800a081c44784bf09a90136311835302e2070c1ef4019801211ac00380250052001420c841b070e038403d90c50196018414a86c700ba38740008097009a243404d871f002e005400c834103e20a64137802f0416157c2ce865f00ea0a8c0d5894f01b601f40b5819280a70a6c0b4828d02ed013e1f482bf0179010e80282bf1c3d00ce012800501d625f2013c009004a00a400289e1141627d44fe828903ae092c83340118b620022003c309068609fc0048011000e0c241a18005004e03740718f59043208146ac402780120044003800308d600a40028d590b620df4013800506fa000c2358053024e3f62013c09702a90046184833d06860974008400786120cf41a1825d000e00460048f9d0661001e2868309067a00a4002818f004e002410f8c831a66001400884d50c9600a4184850d1a4a386419e834304ba013c0198043052e001a027c0091c3214341848029000a061c0e78d6880870cf41a1825d019a00cc14b8277051e0942019c1a5060900be00480ef0b62185c88340258052000c55b402185723772005c0090c96148410281d71122132400e80e511ca01a2002c0090016129401284d1099e0874010889117da00bc3eb88f5081e00cc6b18061000a013a019c021004a002c01788f501be0d0405f8001066100be004802100161294183802f0e9209241a14021870a0082017c1230011009e0f9914480430024017800b093e00942688055099e08740108027012e24ac09e8101129e0a2401981130106010a019c00909a2015401380970016133c010801d043a04f4080892b095200cc706829d1bb500ce000814108d60fdc0198e6d1dc60be401cc1bd133d00ce14e8fa31d023cbc3c580ed0d3e1b0435b819701920b447d2402f9a660022013c0090016008400e821d07ea009c25284a9093e134402a84cf042604f4235810107ee275c0af87d312563f2432f823f1c223ba479a8f9f1d0a3f0c01980ed0f160be41a5869f03720962010c009004a134402a8021005e016448e8a23021226fa017c91d001200942688055043a28bc52a8a23029626fa010c00900160d6401284d100aa133c017800113ba34c42ce80590072008486e40598012000410e84d1001612a478b8d03036a0ae40678ddc8073282c4e38f9113c100be004800b095200942688055099e022c04b802f0b6203a455b8109006f04e4503402f8012022c2688055012e08740058d3306b20094017859d006e2b0c0288aac806f00dc5958a0b0296318201bc21b10e204244e9402f8012134402a80971a66002c2548359004a133c07480970042072450589d30436271a010c109156d004e4cf820f1345002e004802509a20154267821d005e004c0678891040a080c47280390ce219ac1838059006e07f40a0802100160664042808110323abc2e6842b00e200f441e80971256014c117807f037a0af44808e9c80e301c47e28097056501c6043807100a5021e0b08a5c80e328ac50f8a4b029626ca010c009005e00e433584cf09a2004c067805500b2087401b8307004a081447285ad0406008403884ad090a121c0b68341012e224442c8087007a098c2e68163002e11ac03980c11e9e0fec4f64087937626c44d789b7137a26e41438543018d01c600480390cd6134402a8013043a133c06780371eb202fc1988eae80b30024017865f01dd00e60178013040a0d0a010c009005e004c101820509a22244267821d0042016401c86670cd633c46cc8d6704ae0cec11987048073002410e84d10026033c0da8009005e133c10e8059004213440098141011208144728891063210ac043401380121344267821d002601c4235850900721f4c045c009099e4372044c009099e13440448e63016211ca044c009129e134402a892b099e11ac2848025070a16c42ce871f01360d0413781fb011a01f2041c99f120e261c4d1805902ae150c11b40718012004c0cc84d100aa133c10e8070802700242688055004a004c10e808303e606d2041c00909a20154012802f070a16c4367821d0b5a129c25080810cbe133c3bc808303f60a0413e8d29011e0cf4338866b00d210ac08c8155012e014c045817d057e0222047c009005e0e1401285ad09a2015404085b10d9e45dc041408b8866203c75e4071804201c2041cd0f068100be004802509a201544ee8d330a42186430b8385005e0c641a088e50aee12b488b86cf01020482017c0090a421864699802509a20154267821d0502020c7c281ff1eb20ddc0178199010e025c0748ab7021207247e440878042)))) (q (q (ReplayFast.packedGroup 6 0x80c0fe803d1f52006c01780238006000415b8f0700ca39b200fc0a10e85006e00180691782047c1694017800600047e04013800600047e54011800601a40f482d88007007c0088003003605fc25d807500160874009802900ae04ec1a280fd00ce005c235804707ea06ac876806b00ba103403781830125005e014809502a9004600d80610022017a009c0030282005c001817f005200bc0a381410306004a00fc01700370504001401780c2017a009c029043a001e04a8006800700ac01a8047004a00a400180131036002c00c881f00a2007a009c029004a041c001c03500160064001806d004a004c00b801106fa00a401980710b3a0d643e9892b0012020c4a7816507063ccc0a7831d0e4a1af402d899e802f01dc00180130046010429d80190016009401487d304e20bcc0d480f500360abc05b4013806a002c00c800300da141c0128029002e008c02f81550c2e00e402180130fa6119436a87b68087441c2bd8577219619c46fa40138032008c0aa853b009a004c15f8e48807300640aa853b03d6074c021804c802f000c01c87d30022267c00180390fa6004400b853b004a0064014809512fa092c0264039806a000c00880170a76002c00c806d004a011c026803914660afc6f884b318c2092c1584043804a00642f880371f9500e6012802908ca0064495812701e2002436a8039008501360058f2d1eba41b42598986808f00a404a4017804a0064014804f02aa014c04b801712560014026824b0572393200bc0970105000e29b80290006025c0cd80110076020c00b403b803222440128029003a2a8401d4017803200a400180970a6e066c008892b009a0094002824b00a63f32001c047002e0064448802500520074082804f0006445c16090650066004401dc03b06f9011e00c800b014600d6012800b0032303200bc019004a002c0298035040a027c00b804f0146029a00bc0191f0a002c0128205013e026400b80e31eb207fc0fc80531122141c01480bb00b2389c03f8173010a400c7568063207608c448c403580a600644488507004a002c01480350a760efc07280bb00e6011c1878017011a0244040803d044e091403e8f5d096641b2046c00b1eb63a6c031818920c500d602980191122141c012800b0052013c0468f591ffa119466280bf018203d407c87fd017606140c8830f00aa00d41108245022600f4040821720a1023600c889115520232053c2c320bd023602780191122023402980250032020c82f82ad024e0044832408d80a6002c3fe818300c63f741fd808c8083006402040a5985e30cc2f18c2a809301240a3811a80f32dac03c408d814a0234586408794be03c4612407d80fa092c043400983de0022001c00301a90296001822a8147000c16b40a180060ba204ac00301290276080800880db000c036409b93ba0022049c003062102460018804811f000c82c408d8006094a045cd31001102264bd8008810f000c42640858006212a041c00310390206001884280ff000c71e407d80061f2203dc003147901e60018a2c80ef000c6da407589960022038c65f001101a6326800880c3192c004405f8a42002202cc30f01e2063405980a10e7d01563388d1880a7000c19540458bae0112027c003005202547e2404d800600046ba895880772aa446e804900ce1f0c3388e7f16cd00de006824b116900ce0618aa10012197c2b780f6805f03cc7fe821d1eed00b670882bf1f8100ae00188c4804f000c46b4025899e002200fc00301710066269800880171324004400795f2045a002cbb70007002400c81d70016001c0128005000625f461c8b11029627d2001c01f0006437200fc00b00060e34004801f003200940eb80030296317200fc009000e00a400c8097004a04340eb800b13a62b644fe40198006001c01b8009000600146ac85b11b0e00140018ccb001200a4002800700062be46ac859d004a092c24e87630d1a016c00c8385123900660028029000e2be424e87670d6a00940058097164e22c4571400b803e002c33f8ba0801700240148007000a04a47ce800b0002006478b800309aa12bc69880271a0627742ce80250de21c4c34e8699005600b4789849d10e20df40198a5104b63872016c00504960ad40a6897c805700940028c3f133e22c415a8078803f00240008007000a34c47ce8003004a30f45038b8d1162092c6c34019800a001c055400b80060024003800508d600642098417080e002c18286eb0cd60c1c1a089491cc6018404d82951ab200246998341000e009401480050cbe09d410285b102ca019c3e181bf0abe0a6412682a30356067c4a7802d01b605ac414400b801211ac00c82130826275c2038417000e000432689dd001607cc70e802f1cc60d0400f85a70ade05245d88075225600ac0818166803f0d04003800500ce1f0c0b385cd003d00be0048029000e11ac00c8413001607cc70e89dd0b3a193400082b7080e105c1098005019610b42218445013606cc0308295016e20b4015816f040234cc69881fb00ce3ea4683812d050a21641278ef1059e077c7c6402b800e00a4002801f0aea15bc01e807710b226fa00fc0070052001403387c3025a355442c803d137d002e00489dd0b3a00042358019080e105c209821306b20014227800700be081412383bf0092002c13080ff1d92) (ReplayFast.packedGroup 4 0x84086800f10e2328a010c99f037a088a007c0030002003c047401d801a0014001808b011200040148cb7135632b4534800f1599004600680d30bae00ac28280030112002c146804500963d0c31280fb00210036001809b0002007400685a5008100360158003011200740e985f100720014045809b0b3a002c00c8021007a003431b87870d3230cc66d8c6e803b00e400280030056022c0128019000200a4094881b003a0df47898021849609b200ec0030056009401c8029103604a4002800b00d20d4404580890136006400083f70a0a177c0118f13007e019c00e8ddd0042013c29d8bed013a3c643e98e6d1e2a03ec1a5885900623b7201cc02b004a00a401c8006803b007402440238052000c01281290116026c00c8001049620ec0a18891040a080c0fe80231f5100e600280030056022c044809b0b3a002c00c800103a617c401c824b007a010c6cf80f1014a011c2a185e31b9e31aa023cc6508f201e2021c003004a0064000803b06fa01061fa80f0807b000c01280190002369c83880f106f900e601580030112074c2f88005011600940058019000200346d380f106fa41c411d80359846014460e4005805600940024033800600041fa80190016026c014803302aa3ddc29d82bf0099006e0018029013600640008891040a)) (q (ReplayFast.packedGroup 3 0x240038019004a0df40028001047601ec00d80331c81003e002802900ee0434013400980560064001808b004a001c1be800500023c4c125823b1849001e014802b004a001c001802b0116022404d800903fa00ec00982d3003e003c0084013803222440058029005e03ec0c14011800600ac0458089004a006400b80370025003e01580030116002401d8019112214140d685d7002201541f383bf002a0a5c0c140098012000c000802b00320d640164009800600041fa801d0056000c044800d000a022c014802707ee002c00180010052003c043800914aa29842a1810d14724124134870a801f000c04d859d0002) (q (ReplayFast.packedGroup 1 0x41558a4c800300640018089013616740058001005221c454a8051152d0046004802b0006022400c800b0116001c01a4009800600ac045800d001e) (ReplayFast.packedGroup 0 0xc015800b00320224002800d000e003c00480110496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33772 : (runProg 6 (evenMask 217) (s33772,get4 s33772 0) p33772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h35 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s33772 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4112 u56 56) u120 120),Z7520,(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),(R Z5028 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5693,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6766,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4519,(R Z7767 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2112 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z6932 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4745 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5454,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z6130 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,(R Z7108 u92 92),Z3545,Z3545⟩⟩,⟨⟨Z696,(R (R Z4867 u76 76) u127 127),Z696,Z696⟩,⟨Z1761,(R Z5560 u93 93),Z1761,Z1761⟩,⟨Z2613,(R Z6456 u92 92),Z2613,Z2613⟩,⟨Z3776,(R (R Z7295 u16 16) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4275,(R Z7594 u92 92),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),Z5198,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1971,(R Z5731 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2960 121),Z6797,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,Z4594,Z7841,Z290⟩,⟨(R (R Z1311 u30 30) u58 58),Z5377,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),(R Z5852 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩,⟨⟨Z485,(R (R Z4785 u76 76) u93 93),Z485,Z485⟩,⟨(R Z1577 u23 23),Z5481,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2425,Z6212,Z2425,Z2425⟩,⟨Z3589,Z7147,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4893 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 Z1822 35),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2669,(R Z6548 u92 92),Z2669,Z2669⟩,⟨Z3837,(R (R Z7402 u16 16) u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4372 u93 93),(R Z7650 u92 92),(R u1 Z45 1)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R Z6840 u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4660,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5408,Z1358,Z1358⟩,⟨(R u108 Z2269 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3422,Z7024,Z3422,Z3422⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z4810 u56 56) u76 76) u120 120),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5509 u93 93),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨Z2507,Z6292,Z2507,Z2507⟩,⟨Z3653,(R (R Z7200 u16 16) u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u84 Z891 84),(R Z4936 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1863,Z5625,Z1863,Z1863⟩,⟨(R (R Z2744 u54 54) u61 61),Z6680,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3984 u76 76),(R (R (R Z7445 u16 16) u80 80) u92 92),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4460 u56 56) u120 120),(R Z7735 u92 92),Z159⟩,⟨(R u71 Z1167 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,(R (R Z5804 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R Z3119 u92 92) u128 128),Z6872,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4711 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1397,(R Z5427 u93 93),Z1397,Z1397⟩,⟨Z2308,(R (R Z6044 u16 16) u80 80),Z2308,Z2308⟩,⟨Z3491,Z7067,Z3491,Z3491⟩⟩,⟨⟨Z624,(R (R Z4837 u76 76) u127 127),Z624,Z624⟩,⟨Z1729,(R (R Z5531 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2560,Z6368,Z2560,Z2560⟩,⟨Z3710,(R Z7252 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z4976 u56 56) u93 93) u120 120),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1905,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1905,Z1905⟩,⟨(R Z2821 u120 120),Z6740,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R (R Z4048 u76 76) u127 127),(R (R Z7477 u16 16) u80 80),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4219,(R Z7529 u92 92),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5042,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1952,Z5698,Z1952,Z1952⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6774,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z261,(R (R Z4543 u56 56) u120 120),Z7775,Z261⟩,⟨(R u57 Z1242 57),Z5348,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z5831 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,(R (R Z6938 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4749 u76 76),Z452,Z452⟩,⟨(R u126 Z1542 126),Z5460,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),Z6150,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3551,Z7120,Z3551,Z3551⟩⟩,⟨⟨(R Z702 u80 80),(R Z4874 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u35 Z1767 35),(R Z5564 u93 93),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u35 Z2625 35),Z6476,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3783,(R (R Z7301 u16 16) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,Z7603,(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),Z5209,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1975,(R Z5742 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2964 121),Z6809,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R (R Z4610 u56 56) u120 120),Z7852,Z295⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨(R u108 Z2177 108),(R Z5859 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3359,(R Z6982 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z489 u76 76),(R Z4794 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5491 u56 56) u120 120),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2432,(R (R Z6236 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3595,(R (R Z7173 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5589,Z1830,Z1830⟩,⟨(R u84 Z2696 84),Z6572,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3854,(R (R (R Z7413 u16 16) u80 80) u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4392 u93 93),Z7662,(R u65 Z65 65)⟩,⟨Z1118,Z5258,Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z5783 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z6846 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4672 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R Z5414 u127 127),Z1379,Z1379⟩,⟨(R u108 Z2274 108),Z5976,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3433,(R (R Z7038 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z560,(R (R Z4814 u76 76) u93 93),Z560,Z560⟩,⟨(R u1 Z1666 1),(R Z5513 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R (R Z6308 u16 16) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,(R Z7205 u92 92),Z3668,Z3668⟩⟩,⟨⟨Z899,Z4950,Z899,Z899⟩,⟨Z1876,Z5636,Z1876,Z1876⟩,⟨Z2764,Z6708,Z2764,Z2764⟩,⟨(R Z4004 u76 76),(R (R (R Z7451 u16 16) u80 80) u92 92),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4476,(R Z7742 u92 92),(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1174 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,(R Z5810 u127 127),Z2074,Z2074⟩,⟨(R u126 Z3198 126),Z6881,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4722 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R (R Z2318 u46 46) u61 61),Z6060,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R (R (R Z7072 u16 16) u80 80) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u79 79),(R Z4843 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1744,(R Z5537 u93 93),Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z6400,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3716,Z7257,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z948 84),Z4996,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1914,(R (R Z5669 u56 56) u120 120),Z1914,Z1914⟩,⟨(R (R Z2848 u23 23) u56 56),Z6747,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨(R Z4067 u93 93),(R (R Z7482 u16 16) u80 80),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4236,Z7538,(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5048 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1960,Z5703,Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R (R (R Z6783 u16 16) u80 80) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,Z4564,Z7794,Z267⟩,⟨(R u121 Z1270 121),Z5353,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5837 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z6949 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z460,(R Z4774 u76 76),Z460,Z460⟩,⟨(R Z1547 u93 93),(R (R Z5470 u56 56) u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2402,Z6172,Z2402,Z2402⟩,⟨Z3568,(R Z7128 u92 92),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u35 Z1773 35),(R (R Z5576 u93 93) u127 127),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2660 u99 99),Z6500,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3806,Z7329,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,Z7630,(R u1 Z36 1)⟩,⟨Z1082,(R Z5221 u127 127),Z1082,Z1082⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z5750 u56 56) u120 120),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6815,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4628,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1338 u92 92),Z5390,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u35 Z2200 35),(R (R Z5863 u56 56) u120 120),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3378,(R Z6995 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z503,(R (R Z4799 u76 76) u93 93),Z503,Z503⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5500 u56 56) u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6252,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3611,(R (R Z7189 u16 16) u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),Z4922,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1855 108),(R Z5597 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2707 84),Z6596,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3864,(R (R Z7428 u16 16) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4408 u93 93),(R Z7688 u92 92),(R u65 Z69 65)⟩,⟨Z1125,(R (R Z5274 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2041,Z5791,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z6851,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,(R Z5419 u93 93),Z1387,Z1387⟩,⟨(R u108 Z2282 108),(R Z5992 u92 92),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3446,Z7045,Z3446,Z3446⟩⟩,⟨⟨Z603,(R (R Z4824 u76 76) u93 93),Z603,Z603⟩,⟨(R u65 Z1695 65),(R Z5519 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R (R Z6326 u16 16) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,Z7225,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z904 84),Z4960,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,(R Z5642 u127 127),Z1893,Z1893⟩,⟨Z2770,Z6722,Z2770,Z2770⟩,⟨(R Z4015 u76 76),(R (R Z7456 u16 16) u80 80),(R Z4015 u76 76),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4486,(R Z7747 u92 92),(R u84 Z186 84)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5319,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2080 u120 120),(R Z5816 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3208 126),(R (R Z6902 u16 16) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨Z2342,Z6092,Z2342,Z2342⟩,⟨Z3517,(R (R Z7077 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z652,(R Z4849 u76 76),Z652,Z652⟩,⟨Z1752,(R Z5542 u93 93),Z1752,Z1752⟩,⟨Z2596,Z6416,Z2596,Z2596⟩,⟨Z3733,Z7267,Z3733,Z3733⟩⟩,⟨⟨Z969,Z5015,Z969,Z969⟩,⟨Z1921,Z5675,Z1921,Z1921⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6754 u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z4083,(R Z7502 u92 92),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,Z7572,(R u65 Z23 65)⟩,⟨(R Z1046 u23 23),(R (R Z5054 u56 56) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1965,Z5715,Z1965,Z1965⟩,⟨(R u121 Z2956 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R (R Z4578 u56 56) u120 120),Z7809,Z271⟩,⟨(R Z1282 u93 93),(R (R Z5370 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5844 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3328,(R Z6961 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z473,(R Z4779 u76 76),Z473,Z473⟩,⟨Z1560,Z5475,Z1560,Z1560⟩,⟨Z2412,Z6192,Z2412,Z2412⟩,⟨Z3574,(R Z7134 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4888 u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R (R Z5581 u56 56) u93 93) u120 120),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R Z2664 u99 99),Z6524,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3824,(R Z7359 u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4358 u56 56) u120 120),Z7641,(R u1 Z40 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6824,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4646 u127 127),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1346,(R Z5402 u127 127),Z1346,Z1346⟩,⟨(R u108 Z2219 108),(R Z5868 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3386,Z7003,Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z4804 u76 76),Z535,Z535⟩,⟨Z1634,(R Z5505 u127 127),Z1634,Z1634⟩,⟨(R u64 Z2462 64),Z6272,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3644,(R (R Z7194 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z869,Z4930,Z869,Z869⟩,⟨(R u108 Z1859 108),(R Z5616 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2719,Z6656,Z2719,Z2719⟩,⟨Z3881,(R (R Z7435 u16 16) u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4420 u93 93) u127 127),(R Z7696 u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),(R Z5795 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 Z3076 64),Z6858,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4700 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1391 u92 92),(R Z5423 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6020,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3455,Z7052,Z3455,Z3455⟩⟩,⟨⟨Z612,(R Z4832 u76 76),Z612,Z612⟩,⟨Z1712,(R Z5524 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z6344 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3694,Z7235,Z3694,Z3694⟩⟩,⟨⟨Z909,(R Z4968 u93 93),Z909,Z909⟩,⟨Z1899,(R (R Z5647 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u126 Z2807 126),Z6731,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4024 u76 76),(R (R Z7463 u16 16) u80 80),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4503 u56 56) u120 120),(R Z7758 u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5326 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),Z5821,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3221 64),Z6909,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4734 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,Z5441,Z1459,Z1459⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨Z3524,Z7087,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4862 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1757,(R (R Z5550 u93 93) u127 127),Z1757,Z1757⟩,⟨Z2608,Z6440,Z2608,Z2608⟩,⟨Z3754,Z7285,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5020 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),Z6759,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4092,Z7510,Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R Z7522 u92 92),(R u1 Z6 1)⟩,⟨(R u84 Z1012 84),Z5029,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5695 u56 56) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4520,(R Z7768 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1232 u120 120),Z5340,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),(R Z5827 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6934 u16 16) u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4746 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5455,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6132 u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z7110,Z3546,Z3546⟩⟩,⟨⟨(R Z699 u80 80),(R Z4868 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1762,(R Z5561 u93 93),Z1762,Z1762⟩,⟨(R u35 Z2619 35),Z6460,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3778,(R (R (R Z7297 u16 16) u80 80) u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4276,(R Z7595 u92 92),(R u65 Z29 65)⟩,⟨Z1072,(R (R Z5205 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1972,Z5738,Z1972,Z1972⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,Z4596,Z7842,Z291⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5379 u56 56) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2171,(R (R Z5854 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩,⟨⟨Z486,(R Z4787 u76 76),Z486,Z486⟩,⟨(R Z1578 u23 23),Z5483,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2427,Z6216,Z2427,Z2427⟩,⟨Z3591,Z7158,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1824 35),(R (R Z5586 u93 93) u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2674,(R Z6552 u92 92),Z2674,Z2674⟩,⟨Z3839,(R (R Z7405 u16 16) u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4376 u93 93),(R Z7651 u92 92),(R u65 Z62 65)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z5778 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z6842 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4662 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1363,(R (R Z5409 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u108 Z2270 108),Z5956,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3425,Z7025,Z3425,Z3425⟩⟩,⟨⟨Z548,(R Z4811 u76 76),Z548,Z548⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5510 u93 93),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u57 Z2509 57),(R (R Z6296 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,Z7202,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z892 84),Z4946,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1864 108),(R (R Z5629 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2746,Z6684,Z2746,Z2746⟩,⟨(R Z3988 u76 76),(R (R (R Z7447 u16 16) u80 80) u92 92),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4464,(R Z7738 u92 92),(R (R Z162 u3 3) u20 20)⟩,⟨(R u71 Z1169 71),(R (R Z5307 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,Z5807,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6873,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4712 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1398,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1398,Z1398⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3495,(R (R Z7068 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z625,(R Z4838 u76 76),Z625,Z625⟩,⟨Z1739,(R Z5532 u93 93),Z1739,Z1739⟩,⟨Z2563,Z6380,Z2563,Z2563⟩,⟨Z3712,(R Z7254 u92 92),Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z4978 u93 93) u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1908,(R Z5652 u127 127),Z1908,Z1908⟩,⟨Z2836,Z6743,Z2836,Z2836⟩,⟨Z4055,(R (R Z7478 u16 16) u80 80),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4220,(R Z7530 u92 92),(R u1 Z16 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5044 u56 56) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1953,(R (R Z5699 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u121 Z2949 121),Z6777,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z263,(R (R Z4544 u56 56) u120 120),Z7782,Z263⟩,⟨(R u57 Z1248 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z5832 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R (R Z6940 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z453,(R (R Z4750 u76 76) u127 127),Z453,Z453⟩,⟨(R u126 Z1544 126),(R (R Z5461 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z6152,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,Z7122,Z3563,Z3563⟩⟩,⟨⟨Z703,(R (R Z4875 u76 76) u127 127),Z703,Z703⟩,⟨(R u35 Z1768 35),(R (R Z5565 u93 93) u127 127),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R u35 Z2630 35),Z6484,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3801,(R (R Z7302 u16 16) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4312 u127 127),Z7607,(R u65 Z33 65)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z1976,(R (R Z5744 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6810,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R Z4618 u127 127),Z296,Z296⟩,⟨Z1331,Z5383,Z1331,Z1331⟩,⟨Z2180,(R (R Z5860 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3372,Z6990,Z3372,Z3372⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4796 u56 56) u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5496 u56 56) u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2438,Z6240,Z2438,Z2438⟩,⟨Z3608,Z7179,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5590,Z1831,Z1831⟩,⟨Z2700,Z6580,Z2700,Z2700⟩,⟨Z3858,(R (R Z7417 u16 16) u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4396 u93 93),Z7679,(R u65 Z66 65)⟩,⟨Z1121,Z5259,Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),(R Z6847 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4682 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R (R Z5415 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u108 Z2276 108),Z5980,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3437,Z7040,Z3437,Z3437⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R (R Z4816 u76 76) u93 93),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5515 u93 93),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u57 Z2521 57),(R (R (R Z6310 u16 16) u80 80) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,Z7206,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z901 84),(R Z4951 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R Z5637 u127 127),Z1879,Z1879⟩,⟨Z2766,Z6712,Z2766,Z2766⟩,⟨(R Z4007 u76 76),(R (R (R Z7452 u16 16) u80 80) u92 92),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z4478,(R Z7743 u92 92),(R (R Z166 u3 3) u20 20)⟩,⟨(R u71 Z1175 71),(R Z5312 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2077 u120 120),(R (R Z5811 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3199 126),Z6883,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R (R Z4723 u56 56) u120 120),Z387,Z387⟩,⟨Z1406,Z5433,Z1406,Z1406⟩,⟨(R (R Z2320 u46 46) u61 61),Z6068,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7073 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4845 u76 76),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1746,(R Z5538 u93 93),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6404,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3718,Z7262,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4999 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1918,Z5670,Z1918,Z1918⟩,⟨(R (R Z2850 u23 23) u56 56),(R (R Z6749 u16 16) u80 80),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z4072,(R (R Z7488 u16 16) u80 80),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4240,Z7541,(R u65 Z20 65)⟩,⟨Z1028,(R Z5050 u127 127),Z1028,Z1028⟩,⟨Z1961,(R (R Z5705 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R (R Z6784 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,Z4568,Z7795,Z268⟩,⟨(R u121 Z1271 121),(R (R Z5360 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,(R (R Z5840 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3322,Z6953,Z3322,Z3322⟩⟩,⟨⟨Z461,(R Z4775 u76 76),Z461,Z461⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨Z2404,(R (R Z6176 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3569,(R Z7129 u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R Z4881 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5577 u93 93),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2661,Z6504,Z2661,Z2661⟩,⟨Z3808,Z7342,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,Z7631,(R u1 Z37 1)⟩,⟨Z1088,(R Z5222 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6816,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),Z4631,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1339,(R (R Z5394 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u35 Z2207 35),(R Z5865 u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3382,(R Z6996 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z514 u3 3),(R Z4800 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1606,(R Z5502 u127 127),Z1606,Z1606⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6256 u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3613,(R (R Z7190 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨(R u84 Z2708 84),Z6612,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3866,(R (R Z7429 u16 16) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7692 u92 92),(R u65 Z70 65)⟩,⟨Z1126,Z5275,Z1126,Z1126⟩,⟨Z2052,Z5792,Z2052,Z2052⟩,⟨(R u121 Z3060 121),Z6853,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4696,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1388 u92 92),(R Z5420 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2285 108),Z5996,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3447,Z7048,Z3447,Z3447⟩⟩,⟨⟨Z605,(R (R (R Z4825 u76 76) u93 93) u127 127),Z605,Z605⟩,⟨(R u65 Z1703 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,Z7227,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4963 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,Z5643,Z1894,Z1894⟩,⟨Z2771,Z6723,Z2771,Z2771⟩,⟨(R Z4016 u76 76),(R (R Z7459 u16 16) u80 80),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4488,(R Z7754 u92 92),(R Z189 u76 76)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),Z5321,(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R Z2081 u120 120),Z5817,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),Z6903,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u20 20),Z5438,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2344,Z6100,Z2344,Z2344⟩,⟨Z3519,(R (R Z7079 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z4853 u76 76),Z657,Z657⟩,⟨Z1754,(R Z5543 u93 93),Z1754,Z1754⟩,⟨Z2598,Z6420,Z2598,Z2598⟩,⟨Z3735,Z7270,Z3735,Z3735⟩⟩,⟨⟨(R u84 Z997 84),Z5016,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1922,(R (R Z5677 u56 56) u120 120),Z1922,Z1922⟩,⟨(R (R Z2873 u120 120) u127 127),Z6755,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z4084,Z7503,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4252 u127 127),Z7577,(R u65 Z25 65)⟩,⟨(R Z1047 u23 23),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1966,Z5717,Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z286,(R (R Z4579 u56 56) u120 120),Z7810,Z286⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5847 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3331,Z6963,Z3331,Z3331⟩⟩,⟨⟨Z476,(R Z4780 u76 76),Z476,Z476⟩,⟨Z1566,(R (R Z5478 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2413,(R Z6196 u92 92),Z2413,Z2413⟩,⟨Z3575,(R Z7135 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4889 u76 76),Z811,Z811⟩,⟨Z1818,(R Z5582 u93 93),Z1818,Z1818⟩,⟨(R Z2665 u99 99),Z6532,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3825,(R Z7360 u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4360 u56 56) u120 120),(R Z7643 u92 92),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5234 u93 93) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6828,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4648 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1347,Z5404,Z1347,Z1347⟩,⟨(R u108 Z2222 108),(R (R Z5869 u56 56) u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3388,Z7008,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4807 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5506 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u108 Z2485 108),Z6276,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3645,(R (R Z7196 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z873,Z4931,Z873,Z873⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨Z2735,Z6664,Z2735,Z2735⟩,⟨(R Z3975 u76 76),(R (R Z7438 u16 16) u80 80),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4436,Z7707,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5294,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2056 u56 56),Z5797,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 Z3089 64),Z6860,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u92 92),(R Z5424 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6028,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3456,(R (R Z7053 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z615,(R Z4833 u76 76),Z615,Z615⟩,⟨Z1723,(R Z5528 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2550 121),(R (R Z6348 u16 16) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R Z7248 u92 92),Z3696,Z3696⟩⟩,⟨⟨Z910,(R Z4969 u93 93),Z910,Z910⟩,⟨Z1900,Z5648,Z1900,Z1900⟩,⟨(R u126 Z2815 126),(R (R Z6733 u16 16) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z7466 u16 16) u80 80),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4504 u56 56) u120 120),(R Z7760 u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1209 84),(R Z5330 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),(R Z5822 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z6911,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4736 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5442 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6124,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3527,(R Z7097 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z683,(R Z4863 u76 76),Z683,Z683⟩,⟨Z1758,(R Z5551 u93 93),Z1758,Z1758⟩,⟨Z2610,Z6444,Z2610,Z2610⟩,⟨Z3756,Z7290,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z1003 84),Z5023,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1928,(R Z5686 u127 127),Z1928,Z1928⟩,⟨(R Z2877 u127 127),Z6761,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4096,(R Z7512 u92 92),Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4120 u127 127),(R Z7523 u92 92),(R u1 Z7 1)⟩,⟨(R u84 Z1015 84),(R (R Z5033 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5696,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6769 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4528,Z7771,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5343,Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z5828,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R (R Z6936 u16 16) u80 80) u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z436,(R Z4747 u76 76),Z436,Z436⟩,⟨(R u126 Z1539 126),Z5456,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),Z6136,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z7115,Z3547,Z3547⟩⟩,⟨⟨(R Z700 u80 80),(R Z4869 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1763,(R Z5562 u93 93),Z1763,Z1763⟩,⟨Z2620,Z6464,Z2620,Z2620⟩,⟨Z3780,(R (R Z7298 u16 16) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4279,(R Z7596 u92 92),(R u65 Z30 65)⟩,⟨(R Z1073 u93 93),Z5206,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1973,(R (R Z5740 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2962 121),Z6801,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4602,Z7846,Z293⟩,⟨(R (R Z1314 u30 30) u58 58),Z5380,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z5855,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3355,Z6977,Z3355,Z3355⟩⟩,⟨⟨(R Z487 u76 76),(R Z4790 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1579 u23 23),(R (R Z5485 u56 56) u120 120),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2428,Z6224,Z2428,Z2428⟩,⟨Z3593,Z7161,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4897 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1825 35),Z5587,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2680,(R Z6564 u92 92),Z2680,Z2680⟩,⟨Z3840,(R (R Z7408 u16 16) u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4383 u93 93),Z7654,(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5255 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z6843 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4663 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1364,(R (R Z5412 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u108 Z2271 108),Z5968,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3427,Z7026,Z3427,Z3427⟩⟩,⟨⟨Z549,(R (R Z4812 u76 76) u127 127),Z549,Z549⟩,⟨Z1659,(R Z5511 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z894 84),Z4947,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1867 u99 99),(R Z5631 u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2748,Z6688,Z2748,Z2748⟩,⟨(R Z3992 u76 76),(R (R (R Z7448 u16 16) u80 80) u92 92),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4468 u127 127),(R Z7739 u92 92),(R Z163 u3 3)⟩,⟨(R u71 Z1171 71),(R Z5309 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,(R (R Z5808 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6875,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4718 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1400,(R Z5429 u93 93),Z1400,Z1400⟩,⟨Z2313,Z6052,Z2313,Z2313⟩,⟨Z3498,(R (R Z7069 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z632,(R Z4839 u76 76),Z632,Z632⟩,⟨Z1741,(R Z5533 u93 93),Z1741,Z1741⟩,⟨Z2576,Z6384,Z2576,Z2576⟩,⟨Z3713,(R Z7255 u92 92),Z3713,Z3713⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z4988 u56 56) u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1909,(R (R Z5660 u56 56) u120 120),Z1909,Z1909⟩,⟨Z2839,Z6745,Z2839,Z2839⟩,⟨Z4056,(R (R Z7480 u16 16) u80 80),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4224,Z7533,(R u1 Z17 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5046 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1954,(R Z5701 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2950 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z264,Z4556,Z7785,Z264⟩,⟨(R u57 Z1253 57),(R Z5351 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R (R Z6941 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4768 u76 76),Z456,Z456⟩,⟨(R u126 Z1545 126),(R Z5463 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z6160,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z7125,Z3564,Z3564⟩⟩,⟨⟨(R Z704 u80 80),(R Z4876 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u35 Z1770 35),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u35 Z2632 35),Z6488,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3803,(R Z7310 u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4316 u93 93),Z7621,(R u65 Z34 65)⟩,⟨Z1077,Z5218,Z1077,Z1077⟩,⟨Z1977,(R Z5746 u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6812,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z297,(R Z4620 u127 127),Z297,Z297⟩,⟨(R Z1336 u92 92),(R (R Z5387 u56 56) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2187,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2187,Z2187⟩,⟨Z3373,(R Z6992 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z491,(R Z4797 u76 76),Z491,Z491⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5498 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2449 u79 79),Z6244,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3609,Z7185,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4903 u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨(R u84 Z2701 84),Z6584,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3859,(R (R Z7421 u16 16) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4400 u93 93),Z7685,(R u65 Z67 65)⟩,⟨Z1123,Z5263,Z1123,Z1123⟩,⟨(R Z2024 u99 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3048 121),Z6848,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4683 u56 56) u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1385,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1385,Z1385⟩,⟨(R u108 Z2279 108),Z5984,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3443,Z7041,Z3443,Z3443⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R (R Z4818 u76 76) u93 93),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨(R u65 Z1692 65),(R Z5516 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R (R (R Z6312 u16 16) u80 80) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,Z7219,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z902 84),(R Z4952 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,Z5639,Z1885,Z1885⟩,⟨Z2767,(R (R Z6716 u16 16) u80 80),Z2767,Z2767⟩,⟨(R Z4011 u76 76),(R (R Z7453 u16 16) u80 80),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4480,(R Z7745 u92 92),(R u84 Z179 84)⟩,⟨Z1177,Z5315,Z1177,Z1177⟩,⟨Z2078,(R (R Z5814 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u126 Z3206 126),(R (R Z6886 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4724 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1407,Z5434,Z1407,Z1407⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3505,(R (R Z7074 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4846 u56 56) u76 76) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1749,(R Z5540 u93 93),Z1749,Z1749⟩,⟨(R (R Z2586 u54 54) u58 58),Z6408,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3719,Z7263,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5009 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1919,Z5672,Z1919,Z1919⟩,⟨Z2863,Z6751,Z2863,Z2863⟩,⟨Z4076,(R Z7491 u92 92),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4243 u56 56) u120 120),Z7558,(R u65 Z21 65)⟩,⟨Z1032,(R (R Z5051 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1962,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2954 121),(R (R Z6785 u16 16) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,Z4570,Z7796,Z269⟩,⟨(R u121 Z1276 121),Z5364,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5841,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,Z6954,Z3325,Z3325⟩⟩,⟨⟨Z462,(R Z4777 u76 76),Z462,Z462⟩,⟨Z1554,(R Z5472 u127 127),Z1554,Z1554⟩,⟨Z2406,Z6184,Z2406,Z2406⟩,⟨Z3570,(R Z7131 u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4882 u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R Z2662 u99 99),Z6512,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3809,(R Z7354 u92 92),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4350,(R Z7633 u92 92),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5227 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5752 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6817,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4636,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1340 u92 92),(R Z5396 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2212 u44 44),(R (R Z5866 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,(R Z6999 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u3 3),(R Z4801 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1611,(R (R Z5503 u56 56) u120 120),Z1611,Z1611⟩,⟨(R (R Z2453 u79 79) u127 127),Z6260,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3620,(R (R (R Z7192 u16 16) u80 80) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z859,Z4927,Z859,Z859⟩,⟨Z1857,(R Z5607 u127 127),Z1857,Z1857⟩,⟨(R u84 Z2712 84),Z6620,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3868,(R (R Z7433 u16 16) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7694 u92 92),(R u65 Z71 65)⟩,⟨Z1127,(R (R Z5282 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z2053 u56 56),(R (R Z5793 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3069 u127 127),Z6854,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4698 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u92 92),(R Z5421 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6008,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩,⟨⟨Z606,(R Z4826 u76 76),Z606,Z606⟩,⟨(R u65 Z1704 65),(R Z5521 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3690,(R Z7228 u92 92),Z3690,Z3690⟩⟩,⟨⟨(R u84 Z906 84),(R Z4965 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,(R (R Z5644 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6725,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4019 u76 76),(R (R Z7460 u16 16) u80 80),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4494,(R Z7756 u92 92),Z194⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z5323,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R Z2082 u120 120),Z5818,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6905,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4730 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1419 u20 20),Z5439,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2345,Z6104,Z2345,Z2345⟩,⟨Z3521,(R (R Z7080 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1755,(R Z5546 u93 93),Z1755,Z1755⟩,⟨Z2602,Z6428,Z2602,Z2602⟩,⟨Z3737,Z7278,Z3737,Z3737⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5018 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1923,(R Z5679 u127 127),Z1923,Z1923⟩,⟨(R Z2874 u120 120),Z6756,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z4088,Z7506,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4256,(R Z7588 u92 92),(R u65 Z26 65)⟩,⟨(R Z1049 u23 23),(R Z5056 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,(R (R Z4580 u56 56) u120 120),Z7815,Z287⟩,⟨Z1302,(R Z5372 u127 127),Z1302,Z1302⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5850 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z6966,Z3337,Z3337⟩⟩,⟨⟨Z483,(R (R (R Z4781 u56 56) u76 76) u120 120),Z483,Z483⟩,⟨Z1569,Z5479,Z1569,Z1569⟩,⟨Z2415,Z6200,Z2415,Z2415⟩,⟨Z3581,(R Z7136 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z814 1),(R Z4890 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1819 35),(R (R Z5583 u93 93) u127 127),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2666,(R Z6536 u92 92),Z2666,Z2666⟩,⟨Z3830,Z7372,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R Z7646 u92 92),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z5244 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z5771 u56 56) u120 120),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u57 Z3029 57),Z6830,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4652,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1349,(R (R Z5405 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u108 Z2225 108),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3390,Z7011,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4808 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u108 Z2491 108),Z6284,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3649,(R (R Z7197 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z882,Z4932,Z882,Z882⟩,⟨(R u108 Z1861 108),(R (R Z5622 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6666,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3976 u76 76),(R (R Z7443 u16 16) u80 80),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4452,Z7724,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R (R Z5799 u56 56) u120 120),Z2057,Z2057⟩,⟨(R (R Z3095 u44 44) u58 58),Z6861,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4706 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5425 u93 93),Z1393,Z1393⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6036,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3458,(R Z7058 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z620,(R Z4834 u76 76),Z620,Z620⟩,⟨Z1724,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z6352,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,(R Z7249 u92 92),Z3707,Z3707⟩⟩,⟨⟨Z915,(R Z4971 u93 93),Z915,Z915⟩,⟨Z1902,(R Z5649 u127 127),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6738 u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R Z7474 u16 16) u80 80),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4510 u127 127),(R Z7761 u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1213 84),(R Z5332 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),Z5823,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6912,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4737 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R (R Z5451 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u126 Z2380 126),Z6126,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,Z7099,Z3531,Z3531⟩⟩,⟨⟨Z684,(R (R (R Z4865 u56 56) u76 76) u120 120),Z684,Z684⟩,⟨Z1759,(R Z5557 u93 93),Z1759,Z1759⟩,⟨Z2611,Z6448,Z2611,Z2611⟩,⟨Z3763,(R (R Z7293 u16 16) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z1006 84),(R (R Z5026 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1931,(R (R Z5690 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6762,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4100,Z7516,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4216,(R Z7528 u92 92),(R u1 Z13 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5039 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1951,(R Z5697 u127 127),Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z6770,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,Z4536,Z7774,Z247⟩,⟨(R u57 Z1239 57),Z5344,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z6937 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z440,(R (R (R Z4748 u56 56) u76 76) u120 120),Z440,Z440⟩,⟨(R u126 Z1541 126),Z5459,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6148,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z7118 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4873 u56 56) u76 76) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1764,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1764,Z1764⟩,⟨(R u35 Z2623 35),Z6472,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3782,(R (R Z7299 u16 16) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4303 u56 56) u120 120),Z7602,(R u65 Z31 65)⟩,⟨(R Z1074 u93 93),(R Z5208 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1974,Z5741,Z1974,Z1974⟩,⟨(R u121 Z2963 121),Z6806,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4603,Z7848,Z294⟩,⟨Z1319,(R Z5381 u127 127),Z1319,Z1319⟩,⟨(R u108 Z2175 108),(R (R Z5857 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R Z4793 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1584,(R Z5487 u127 127),Z1584,Z1584⟩,⟨Z2429,Z6232,Z2429,Z2429⟩,⟨Z3594,Z7172,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1828 35),Z5588,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2694,(R Z6568 u92 92),Z2694,Z2694⟩,⟨Z3841,(R (R Z7410 u16 16) u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4390 u93 93),Z7659,(R u65 Z64 65)⟩,⟨Z1116,Z5256,Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5782 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z6845 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4664 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z5413,Z1378,Z1378⟩,⟨(R u108 Z2273 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3428,Z7034,Z3428,Z3428⟩⟩,⟨⟨Z554,(R (R Z4813 u76 76) u93 93),Z554,Z554⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5512 u93 93),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u57 Z2515 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩,⟨⟨Z897,(R (R Z4949 u56 56) u120 120),Z897,Z897⟩,⟨Z1871,(R (R Z5635 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2758,Z6704,Z2758,Z2758⟩,⟨(R Z4000 u76 76),(R (R (R Z7450 u16 16) u80 80) u92 92),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4472,(R Z7740 u92 92),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5809,Z2071,Z2071⟩,⟨(R u126 Z3197 126),Z6876,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4720 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1401,Z5431,Z1401,Z1401⟩,⟨(R (R Z2316 u46 46) u61 61),Z6056,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R (R Z7070 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4841 u76 76),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1743,(R Z5534 u93 93),Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z6392,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3715,(R Z7256 u92 92),Z3715,Z3715⟩⟩,⟨⟨(R u84 Z945 84),(R Z4990 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1911,Z5661,Z1911,Z1911⟩,⟨Z2842,Z6746,Z2842,Z2842⟩,⟨Z4060,(R (R Z7481 u16 16) u80 80),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4228,Z7534,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5047,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1957,(R (R Z5702 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R (R Z6780 u16 16) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z266,Z4560,Z7789,Z266⟩,⟨(R u121 Z1265 121),Z5352,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,(R (R Z6943 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4769 u76 76),Z459,Z459⟩,⟨(R u126 Z1546 126),Z5465,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3566,Z7127,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z4877 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u35 Z1771 35),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2646,Z6492,Z2646,Z2646⟩,⟨Z3805,Z7323,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z35,Z4320,Z7622,Z35⟩,⟨Z1079,(R (R Z5219 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z298,Z4624,Z298,Z298⟩,⟨(R Z1337 u92 92),(R Z5389 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2189,(R Z5862 u127 127),Z2189,Z2189⟩,⟨Z3375,(R Z6993 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4798 u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5499,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6248,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3610,(R (R Z7188 u16 16) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),Z4921,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u44 44),(R (R Z5595 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2702 84),Z6592,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3861,(R (R Z7425 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4404 u93 93),Z7687,(R u65 Z68 65)⟩,⟨Z1124,(R (R Z5265 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2030,Z5789,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6850,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z334,(R (R Z4684 u56 56) u120 120),Z334,Z334⟩,⟨Z1386,(R Z5418 u93 93),Z1386,Z1386⟩,⟨(R u108 Z2280 108),Z5988,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3445,Z7044,Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5517 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3675,Z7224,Z3675,Z3675⟩⟩,⟨⟨(R u84 Z903 84),Z4953,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,(R (R Z5640 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2769,Z6718,Z2769,Z2769⟩,⟨(R Z4012 u76 76),(R (R Z7455 u16 16) u80 80),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4484,(R Z7746 u92 92),(R u84 Z183 84)⟩,⟨Z1182,Z5318,Z1182,Z1182⟩,⟨(R Z2079 u120 120),(R (R (R Z5815 u56 56) u120 120) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3207 126),Z6895,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1410,Z5435,Z1410,Z1410⟩,⟨Z2339,Z6084,Z2339,Z2339⟩,⟨Z3506,(R (R Z7076 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4848 u76 76) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1750,(R (R Z5541 u93 93) u127 127),Z1750,Z1750⟩,⟨Z2589,(R Z6412 u92 92),Z2589,Z2589⟩,⟨Z3722,Z7266,Z3722,Z3722⟩⟩,⟨⟨Z958,Z5013,Z958,Z958⟩,⟨Z1920,Z5673,Z1920,Z1920⟩,⟨Z2864,Z6752,Z2864,Z2864⟩,⟨Z4079,Z7492,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4244 u56 56) u120 120),(R Z7568 u92 92),(R u65 Z22 65)⟩,⟨(R Z1044 u23 23),(R Z5053 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1963,(R (R Z5714 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4576,Z7806,Z270⟩,⟨(R u121 Z1277 121),Z5368,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5842 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z6957,Z3326,Z3326⟩⟩,⟨⟨Z472,(R Z4778 u76 76),Z472,Z472⟩,⟨Z1557,Z5473,Z1557,Z1557⟩,⟨Z2407,Z6188,Z2407,Z2407⟩,⟨Z3572,(R Z7132 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R Z5580 u93 93) u127 127),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2663 u99 99),Z6516,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3823,(R Z7357 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,Z7634,(R u1 Z39 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5231 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5753,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u57 Z3020 57),Z6820,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4640 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R (R Z5400 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2216 108),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3385,(R Z7000 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u3 3),(R Z4802 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u64 Z1624 64),Z5504,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3642,(R (R Z7193 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z864,Z4928,Z864,Z864⟩,⟨(R u108 Z1858 108),(R (R Z5614 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2713 u120 120),Z6628,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3875,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,(R Z4416 u93 93),(R Z7695 u92 92),Z87⟩,⟨Z1128,Z5283,Z1128,Z1128⟩,⟨(R Z2054 u56 56),Z5794,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4699 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u92 92),(R Z5422 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6012,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3454,Z7051,Z3454,Z3454⟩⟩,⟨⟨Z609,(R Z4829 u76 76),Z609,Z609⟩,⟨(R Z1706 u99 99),(R Z5522 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7232,Z3691,Z3691⟩⟩,⟨⟨Z908,(R Z4966 u93 93),Z908,Z908⟩,⟨Z1898,(R Z5646 u127 127),Z1898,Z1898⟩,⟨(R u126 Z2806 126),Z6726,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4020 u76 76),(R (R Z7462 u16 16) u80 80),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4502 u56 56) u120 120),(R Z7757 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R Z5324 u56 56) u120 120),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨Z2083,(R (R Z5820 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u64 Z3220 64),Z6906,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4732 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1420 u20 20),(R (R Z5440 u56 56) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2346,(R (R Z6112 u16 16) u80 80),Z2346,Z2346⟩,⟨Z3522,(R Z7085 u92 92),Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4860 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1756,(R Z5549 u93 93),Z1756,Z1756⟩,⟨Z2607,Z6432,Z2607,Z2607⟩,⟨Z3739,Z7284,Z3739,Z3739⟩⟩,⟨⟨(R u84 Z1000 84),Z5019,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1924,Z5680,Z1924,Z1924⟩,⟨(R (R Z2875 u120 120) u127 127),Z6758,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z4091,Z7507,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4264,(R Z7589 u92 92),(R u65 Z27 65)⟩,⟨Z1062,Z5197,Z1062,Z1062⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z6796 u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z288,Z4592,Z7840,Z288⟩,⟨(R (R Z1310 u30 30) u58 58),Z5376,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3351,(R Z6972 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z484,(R (R Z4783 u76 76) u127 127),Z484,Z484⟩,⟨(R Z1574 u23 23),(R Z5480 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2420,Z6210,Z2420,Z2420⟩,⟨Z3585,Z7146,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1821 35),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2668,(R Z6540 u92 92),Z2668,Z2668⟩,⟨Z3833,(R (R (R Z7401 u16 16) u80 80) u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4368 u127 127),(R Z7649 u92 92),(R u1 Z43 1)⟩,⟨Z1107,(R Z5246 u127 127),Z1107,Z1107⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z5776 u56 56) u120 120),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z3030 57),(R Z6839 u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1351,(R Z5407 u127 127),Z1351,Z1351⟩,⟨(R Z2241 u99 99),(R Z5871 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3413,Z7022,Z3413,Z3413⟩⟩,⟨⟨(R Z543 u76 76),(R Z4809 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5508 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6288,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3651,(R (R Z7199 u16 16) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4934 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1862 108),(R Z5624 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6672,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3983 u76 76),(R (R (R Z7444 u16 16) u80 80) u92 92),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4459 u56 56) u120 120),(R Z7733 u92 92),Z141⟩,⟨(R u71 Z1165 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨(R u108 Z3105 108),Z6869,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4707 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1395,(R Z5426 u93 93),Z1395,Z1395⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3488,Z7065,Z3488,Z3488⟩⟩,⟨⟨Z623,(R (R (R Z4835 u56 56) u76 76) u120 120),Z623,Z623⟩,⟨Z1726,(R Z5530 u93 93),Z1726,Z1726⟩,⟨Z2556,Z6356,Z2556,Z2556⟩,⟨Z3708,(R Z7251 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4975 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1903,(R (R Z5650 u56 56) u120 120),Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z6739,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4044 u76 76),(R (R Z7476 u16 16) u80 80),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4516,(R Z7766 u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5336 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),Z5824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6922 u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4743 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5453 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6128,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3534,Z7107,Z3534,Z3534⟩⟩,⟨⟨Z695,(R Z4866 u76 76),Z695,Z695⟩,⟨Z1760,(R (R Z5558 u93 93) u127 127),Z1760,Z1760⟩,⟨Z2612,Z6452,Z2612,Z2612⟩,⟨Z3775,(R (R Z7294 u16 16) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u84 Z1008 84),Z5027,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z5692 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R (R Z6764 u16 16) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4108,Z7517,Z4108,Z4108⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33772 ok33772)
